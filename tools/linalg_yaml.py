#!/usr/bin/env python3
"""Compile linalg named-structured-op YAML to declaration data.

The generated `.td` for named structured operations is absent from a
source tree; its source is `LinalgNamedStructuredOps.yaml`, compiled
by `mlir-linalg-ods-yaml-gen` through a fixed ODS template
(`structuredOpOdsHeaderFormat`): variadic `AnyType` inputs, variadic
`AnyShaped` outputs, variadic `AnyRankedTensor` results, one
`AnyRegion`, `AttrSizedOperandSegments`, the structured base traits,
a folder, a custom assembly format, and an `extraClassDeclaration`
whose `getDpsInitsMutable` definition returns `getOutputsMutable()`
exactly. That definition, not the slot name, is the captured
destination-style init evidence (`dpsInitSlot`); the hook body
itself remains a body-axis reason. This compiler records that
template as declaration data in the schema shape `tools/interpret.py`
emits, so generated declarations enter the same reconciliation and
declaration context as handwritten ones.

What the YAML carries beyond the template — indexing maps, iterator
types, scalar assignments, per-argument shape and index-attribute
maps and defaults — is structured-op semantics the slot schema
does not capture. It is compiled into the record's `structured`
data in the kernel `DeclSemantics` shape and carried into the
kernel declaration itself through exchange serialization, so the
declaration-axis reason for uncaptured structured semantics
dissolves. An index-attribute argument's generated slot —
`DefaultValuedOptionalAttr<RankedI64ElementsAttr<[size]>,
"{defaults}">` as an inherent attribute, `size` from its
index-attribute map — is captured in the schema with its predicate
tree; its default text is a body-axis reason, as are hook and
interface bodies. The two axes do not borrow.
"""

from pathlib import Path

import re

import yaml

YAML_REL = "mlir/Dialect/Linalg/IR/LinalgNamedStructuredOps.yaml"

# Base traits from `LinalgStructuredBase_Op`
# (LinalgStructuredOps.td), in declaration order, in the classified
# shape `tools/interpret.py` emits for the handwritten structured
# ops over the same base class: interface identity is the C++
# interface name and namespace, and dependent traits are captured
# (`SingleBlockImplicitTerminator` is a trait list whose impl trait
# depends on `SingleBlock`). The template adds
# `AttrSizedOperandSegments` and the YAML `implements` interfaces.
# With every channel closed and no `RegionKindInterface` claimed,
# the complete list is declaration evidence for SSACFG regions by
# the upstream registered-op rule (`RegionKindInterface.h`), the
# same evidence handwritten declarations carry; an `implements`
# name outside the known interface table leaves the list
# incomplete and the kind unknown, never defaulted.
def _interface(name, namespace="mlir", has_verify=False):
    return {"kind": "interfaceTrait", "name": name,
            "namespace": namespace, "hasVerify": has_verify,
            "extraClassOf": False}


BASE_TRAITS = [
    {"kind": "traitList", "name": "SingleBlockImplicitTerminator",
     "members": [
         {"kind": "native", "name": "SingleBlock"},
         {"kind": "withDependents",
          "name": "SingleBlockImplicitTerminatorImpl",
          "trait": {"kind": "paramNative",
                    "name": "SingleBlockImplicitTerminatorImpl",
                    "params":
                        "SingleBlockImplicitTerminator<YieldOp>::Impl"},
          "dependents": [{"kind": "native", "name": "SingleBlock"}]},
     ]},
    _interface("MemoryEffectOpInterface"),
    _interface("ConditionallySpeculatable"),
    {"kind": "native", "name": "RecursiveMemoryEffects"},
    _interface("DestinationStyleOpInterface", has_verify=True),
    _interface("LinalgOp", namespace="mlir.linalg", has_verify=True),
    _interface("ReifyRankedShapedTypeOpInterface"),
    {"kind": "native", "name": "AttrSizedOperandSegments"},
]

# YAML `implements` names (`LinalgInterfaces.td`): the ODS def name
# maps to the C++ interface identity; each carries a verifier body.
IMPLEMENTS = {
    "LinalgContractionOpInterface":
        _interface("ContractionOpInterface", "mlir.linalg", True),
    "LinalgConvolutionOpInterface":
        _interface("ConvolutionOpInterface", "mlir.linalg", True),
    "LinalgFillOpInterface":
        _interface("FillOpInterface", "mlir.linalg", True),
}

_ANY_TYPE = {"name": "AnyType", "pred": {"kind": "neg", "child": {
    "kind": "cPred",
    "code": "(::llvm::isa<::mlir::TokenType>($_self))"}}}
_ANY_SHAPED = {"name": "AnyShaped", "pred": {
    "kind": "cPred",
    "code": "(::llvm::isa<::mlir::ShapedType>($_self))"}}
_ANY_RANKED_TENSOR = {"name": "AnyRankedTensor", "pred": {
    "kind": "cPred",
    "code": "(::llvm::isa<::mlir::RankedTensorType>($_self))"}}
_ANY_REGION = {"name": "AnyRegion",
               "pred": {"kind": "cPred", "code": "true"}}


class _Loader(yaml.SafeLoader):
    """YAML loader keeping the generator's custom tags as mappings."""


def _construct(loader, _tag, node):
    if isinstance(node, yaml.MappingNode):
        return loader.construct_mapping(node, deep=True)
    if isinstance(node, yaml.SequenceNode):
        return loader.construct_sequence(node, deep=True)
    return loader.construct_scalar(node)


_Loader.add_multi_constructor("!", _construct)


def _slot(name, constraint):
    return {"name": name, "arity": "variadic", "constraint": constraint}


def _ranked_i64_elements(size):
    """`RankedI64ElementsAttr<[size]>` predicate tree
    (`CommonAttrConstraints.td`): dense integer elements, signless
    64-bit element type, and the concrete shape, composed as the
    ODS class hierarchy composes them."""
    return {
        "name": f"RankedI64ElementsAttr<[{size}]>",
        "pred": {"kind": "and",
                 "lhs": {"kind": "and",
                         "lhs": {"kind": "cPred", "code":
                                 "::llvm::isa<::mlir::"
                                 "DenseIntElementsAttr>($_self)"},
                         "rhs": {"kind": "cPred", "code":
                                 "::llvm::cast<::mlir::"
                                 "DenseIntElementsAttr>($_self)"
                                 ".getType().getElementType()"
                                 ".isSignlessInteger(64)"}},
                 "rhs": {"kind": "cPred", "code":
                         "::llvm::cast<::mlir::"
                         "DenseIntElementsAttr>($_self).getType()"
                         ".getShape() == ::mlir::ArrayRef<int64_t>"
                         f"({{{size}}})"}},
    }


def _scalar_expr(node):
    """Normalize a YAML scalar expression to kernel data shape."""
    if not isinstance(node, dict):
        return {"kind": "unrecognized", "text": str(node)}
    if "scalar_arg" in node:
        return {"kind": "arg", "name": node["scalar_arg"]}
    if "scalar_const" in node:
        return {"kind": "const", "text": str(node["scalar_const"])}
    if "scalar_index" in node:
        return {"kind": "index", "dim": int(node["scalar_index"])}
    fn = node.get("scalar_fn")
    if isinstance(fn, dict):
        return {"kind": "fn", "fnKind": fn.get("kind"),
                "name": fn.get("fn_name") or fn.get("attr_name"),
                "typeVar": fn.get("type_var"),
                "operands": [_scalar_expr(o)
                             for o in fn.get("operands") or []]}
    return {"kind": "unrecognized", "keys": sorted(node)}


_ARG_KINDS = {
    "input_tensor": "inputTensor",
    "output_tensor": "outputTensor",
    "scalar": "scalar",
    "type_fn_attr": "typeFnAttr",
    "index_attr": "indexAttr",
}


def _affine_expr(text: str):
    """Affine expression to the kernel term encoding, mirroring
    `Essence.Exchange.parseAffineExpr`. Unrecognized text raises;
    it is never approximated."""
    text = text.strip()
    if text.startswith("(") and text.endswith(")"):
        depth = 0
        wraps = True
        for i, ch in enumerate(text):
            depth += (ch == "(") - (ch == ")")
            if depth == 0 and i < len(text) - 1:
                wraps = False
        if wraps:
            return _affine_expr(text[1:-1])
    for ops in (("+", "-"), ("floordiv", "ceildiv", "mod", "*")):
        depth = 0
        hit = None
        i = 0
        while i < len(text):
            ch = text[i]
            depth += (ch == "(") - (ch == ")")
            if depth == 0 and i > 0:
                for op in ops:
                    spelled = f" {op} " if op.isalpha() else op
                    if text.startswith(spelled, i):
                        hit = (i, op, len(spelled))
            i += 1
        if hit is not None:
            i, op, width = hit
            return {"kind": {"+": "add", "-": "sub"}.get(op, op),
                    "lhs": _affine_expr(text[:i]),
                    "rhs": _affine_expr(text[i + width:])}
    m = re.fullmatch(r"([ds])(\d+)", text)
    if m:
        return {"kind": "dim" if m.group(1) == "d" else "sym",
                "index": int(m.group(2))}
    if re.fullmatch(r"-?\d+", text):
        return {"kind": "int", "value": int(text)}
    raise ValueError(f"unrecognized affine expression: {text!r}")


def _split_top(text: str) -> list[str]:
    parts, depth, start = [], 0, 0
    for i, ch in enumerate(text):
        depth += (ch in "([") - (ch in ")]")
        if ch == "," and depth == 0:
            parts.append(text[start:i])
            start = i + 1
    parts.append(text[start:])
    return [p.strip() for p in parts if p.strip()]


def _affine_map(text):
    """`affine_map<...>` text to a kernel `MapView` record, or
    `None` when absent. Unparseable text raises."""
    if text is None:
        return None
    m = re.fullmatch(r"affine_map<\(([^)]*)\)(?:\[([^]]*)\])?\s*->\s*\((.*)\)>",
                     text.strip(), re.S)
    if not m:
        raise ValueError(f"unrecognized affine map: {text!r}")
    dims = len(_split_top(m.group(1)))
    syms = len(_split_top(m.group(2) or ""))
    results = [_affine_expr(r) for r in _split_top(m.group(3))]
    return {"dims": dims, "syms": syms, "results": results}


def _structured(structured: dict) -> dict:
    """Structured-op semantics in kernel `DeclSemantics` shape:
    arguments with kinds, type variables, shape and index-attribute
    maps and defaults; indexing maps; iterator types; scalar
    assignments."""
    indexing = structured.get("indexing_maps") or {}
    return {
        "args": [{"name": a.get("name"),
                  "kind": _ARG_KINDS.get(a.get("kind"), "otherAttr"),
                  "typeVar": a.get("type_var"),
                  "shapeMap": _affine_map(a.get("shape_map")),
                  "indexAttrMap": _affine_map(a.get("index_attr_map")),
                  "defaultIndices": a.get("default_indices") or [],
                  "defaultFn": a.get("default_fn")}
                 for a in structured.get("args") or []],
        "indexingMaps": [_affine_map(m) for m in
                         indexing.get("static_indexing_maps") or []],
        "iteratorTypes": structured.get("iterator_types") or [],
        "assignments": [{"target": a.get("arg"),
                         "value": _scalar_expr(a.get("value"))}
                        for a in structured.get("assignments") or []],
    }


def compile_yaml(text: str, provenance: str = YAML_REL) -> list[dict]:
    """Declaration records for every named structured operation."""
    records = []
    for doc in yaml.load_all(text, Loader=_Loader):
        if not isinstance(doc, dict):
            continue
        meta = doc.get("metadata") or {}
        name = meta.get("name")
        if not name:
            continue
        structured = doc.get("structured_op") or {}
        args = structured.get("args") or []
        hooks = ["hasFolder", "hasCustomAssemblyFormat",
                 "extraClassDeclaration"]
        defines = meta.get("defines") or []
        hooks += [d for d in defines if d not in hooks]
        try:
            semantics = _structured(structured)
        except ValueError:
            # Unparseable structured data is not carried; the
            # uncaptured-semantics reason stays, named.
            semantics = None
        # Attribute slots in argument order, as the template splices
        # them into `arguments`. An index-attribute slot is captured
        # only when its map and defaults determine the generated
        # declaration exactly; otherwise its reason stays.
        attributes = []
        structured_reasons = []
        attr_reasons = []
        if semantics is None:
            structured_reasons = [
                "structured-op-semantics:"
                "indexing-maps-iterator-types-assignments"]
        sem_args = {a["name"]: a for a in semantics["args"]} \
            if semantics else {}
        for arg in args:
            if arg.get("kind") == "type_fn_attr":
                attributes.append({
                    "name": arg["name"],
                    "storage": "inherentProperty",
                    "presence": {"mayBeAbsent": True,
                                 "defaultValue": None},
                    "constraint": {"name": "TypeFnAttr", "pred": {
                        "kind": "cPred", "code": "true"}},
                })
            elif arg.get("kind") == "index_attr" and semantics:
                sem = sem_args.get(arg["name"]) or {}
                amap = sem.get("indexAttrMap")
                defaults = sem.get("defaultIndices") or []
                size = len(amap["results"]) if amap else None
                if size is None or len(defaults) != size:
                    structured_reasons.append(
                        f"structured-index-attr-slot:{arg['name']}")
                    continue
                attributes.append({
                    "name": arg["name"],
                    "storage": "inherentAttribute",
                    "presence": {
                        "mayBeAbsent": True,
                        "defaultValue": "{ " + ", ".join(
                            str(d) for d in defaults) + " }"},
                    "constraint": _ranked_i64_elements(size),
                })
                # The default is an unvalidated C++ expression in
                # ODS; its text is recorded and downgrades on the
                # body axis, mirroring `tools/interpret.py`.
                attr_reasons.append(
                    f"attribute-default-opaque:{arg['name']}")
        # Trait list: base traits plus the YAML `implements`
        # interfaces the template splices in. An implements name
        # outside the known table is unclassified, which leaves
        # trait absence — and therefore region kind — undetermined.
        implements = meta.get("implements") or []
        traits = list(BASE_TRAITS)
        traits_complete = True
        for impl in implements:
            entry = IMPLEMENTS.get(impl)
            if entry is None:
                traits.append({"kind": "other", "name": impl})
                traits_complete = False
            else:
                traits.append(entry)
        # Body-axis reasons mirroring `tools/interpret.py`
        # classification of the same trait entries.
        trait_reasons = [
            "param-native-trait-contract:"
            "SingleBlockImplicitTerminatorImpl",
            "trait-contract-opaque:RecursiveMemoryEffects",
        ]
        registered = {"ConditionallySpeculatable",
                      "MemoryEffectOpInterface"}
        for entry in traits:
            if entry["kind"] == "interfaceTrait":
                if entry["name"] not in registered:
                    trait_reasons.append(
                        "interface-contract-unregistered:"
                        f"{entry['name']}")
                if entry["hasVerify"]:
                    trait_reasons.append(
                        f"interface-verify-opaque:{entry['name']}")
        region_reasons = ([] if traits_complete
                          else ["region-kind-unregistered:region"])
        reasons = sorted({
            *structured_reasons,
            *region_reasons,
            *trait_reasons,
            *attr_reasons,
            *[f"hook:{h}" for h in hooks],
        })
        records.append({
            "dialect": "linalg", "mnemonic": name,
            "operands": [_slot("inputs", _ANY_TYPE),
                         _slot("outputs", _ANY_SHAPED)],
            "results": [_slot("result_tensors", _ANY_RANKED_TENSOR)],
            "attributes": attributes,
            "regions": [{"name": "region", "arity": "single",
                         "kind": "ssacfg" if traits_complete else None,
                         "constraint": _ANY_REGION}],
            "successors": [],
            "traits": traits,
            "traitsComplete": traits_complete,
            "hooks": hooks,
            # Template evidence, not a slot-name guess: the fixed
            # header's `getDpsInitsMutable` returns the outputs
            # slot's mutable range. A YAML define naming
            # `extraClassDeclaration` would contest that capture,
            # so it supplies nothing.
            "dpsInitSlot": (None if "extraClassDeclaration" in defines
                            else "outputs"),
            "decorators": [],
            "provenance": provenance,
            "classification": "opaque-boundary",
            "exactness": {
                # Complete trait capture supplies region-kind
                # evidence on the declaration axis; hook and
                # interface bodies stay body-axis reasons. The
                # axes do not borrow.
                "declaration": ("exact" if not structured_reasons
                                and traits_complete else "inexact"),
                "declarationReasons": structured_reasons
                + region_reasons,
                "body": "unmodeled",
                "bodyReasons": [r for r in reasons
                                if r not in structured_reasons
                                and r not in region_reasons],
            },
            "reasons": reasons,
            "generatedFrom": "yaml",
            "structuredDeclared": True,
            "structured": semantics,
        })
    return records


def load(td_root) -> list[dict]:
    """Compiled declarations, or none when the YAML source is absent."""
    path = Path(td_root) / YAML_REL
    if not path.is_file():
        return []
    return compile_yaml(path.read_text())


def merge_generated(schemas: list[dict], td_root):
    """Handwritten schemas plus generated declarations.

    A handwritten identity of the same name wins; the overlap is
    returned for reporting, never merged silently. Every entry
    point that supplies a declaration context from a `.td` tree
    goes through here, so a named structured operation is not
    `declarationMissing` in one tool and supplied in another.
    """
    generated = load(td_root)
    handwritten = {f"{s['dialect']}.{s['mnemonic']}"
                   for s in schemas if s["dialect"]}
    overlap = sorted(
        f"{s['dialect']}.{s['mnemonic']}" for s in generated
        if f"{s['dialect']}.{s['mnemonic']}" in handwritten)
    merged = schemas + [s for s in generated
                        if f"{s['dialect']}.{s['mnemonic']}"
                        not in handwritten]
    return merged, overlap
