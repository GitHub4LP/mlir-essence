#!/usr/bin/env python3
"""Declaration-to-schema interpretation over a pinned MLIR `.td` tree.

For each op declaration this emits the raw declaration data consumed by
`Essence.Interpret.interpret` (identity, six slot kinds, trait references,
hook existence) plus the downgrade reasons the kernel interpretation
records. The kernel is the semantic authority; the reason computation
here mirrors its rules so ingestion output can be audited without
running Lean, and any divergence between the two is a bug in this tool.

Structure is exact: slot arities and predicate combinators compile.
Leaves do not: a C++ predicate, a `SubstLeaves` rewrite, an anonymous
constraint, a native trait, a hook, an unclassified attribute storage,
an attribute default (an unvalidated C++ expression), or an
unregistered region kind each produce a named reason and an
opaque boundary. Attribute presence (`isOptional` / `defaultValue`)
is declaration structure and is preserved, never collapsed to
required. Region and successor constraints compile through the
same path as operand, result, and attribute constraints, except a
sized-region predicate (`SizedRegion` / `MinSizedRegion` /
`MaxSizedRegion` in `OpBase.td`), which compiles to the structured
block count the kernel records; its bound is the constraint's
identity, so the anonymous instantiated name does not downgrade.
`exact`
requires an empty reason list; the standard is not relaxed to raise the exact count.

Each file is parsed in a subprocess because eudsl-tblgen can abort on
individual files or field accesses; a failing file degrades to a
recorded error entry, never a silent omission.

Usage:
  interpret.py <td-root> <relative .td path>... [--batch] [--out schemas.json]
  interpret.py <td-root> <relative .td path>... --terms [--out terms.json]

With `--terms`, type/attribute/enum declarations compile to the raw data
consumed by `Essence.interpretTermDecl` / `Essence.interpretEnumDecl`
instead of op schemas, under the same reason discipline.

With `--batch`, all ops of one file compile in a single subprocess; if
that aborts, the file falls back to per-op isolation so only the
offending op degrades. Batch is the breadth path; per-op is the audit
path. Both must produce the same entries.
"""

import json
import re
import os
import subprocess
import sys
from collections import Counter
from pathlib import Path

# Mirror of Essence.coreTraitRegistry: traits with a registered contract
# do not downgrade; every other native/parameterized/generator-internal
# trait downgrades by name. Divergence from the kernel registry is a bug.
REGISTERED_TRAITS = {
    "IsolatedFromAbove", "Terminator", "SingleBlock", "NoTerminator",
    "NoRegionArguments", "AttrSizedOperandSegments",
    "AttrSizedResultSegments", "SameVariadicOperandSize",
    "SameVariadicResultSize", "Commutative", "Idempotent", "Involution",
    "ConstantLike", "AlwaysSpeculatableImplTrait", "HasOnlyGraphRegion",
    "SameTypeOperands", "SameOperandsAndResultType",
    "SameOperandsShape", "SameOperandsAndResultShape",
    "SameOperandsElementType", "SameOperandsAndResultElementType",
}
# Registered as opaque contracts: the boundary is recorded with an
# explicit unknown summary contribution, and classification downgrades.
OPAQUE_TRAITS = {"RecursivelySpeculatableImplTrait", "RecursiveMemoryEffects"}
# Mirror of Essence.coreInterfaceRegistry.
REGISTERED_INTERFACES = {"ConditionallySpeculatable",
                         "MemoryEffectOpInterface",
                         "AlignmentAttrOpInterface",
                         "BranchOpInterface", "CastOpInterface",
                         "RegionBranchOpInterface",
                         "RegionBranchTerminatorOpInterface",
                         "InParallelOpInterface", "CallOpInterface",
                         "CallableOpInterface"}

HOOK_FIELDS = (
    "hasVerifier", "hasRegionVerifier", "hasFolder", "hasCanonicalizer",
    "hasCanonicalizeMethod", "hasFoldMethod", "hasCustomAssemblyFormat",
)


_PRED_CACHE: dict[str, dict] = {}
_DEFS: dict = {}


def pred_tree(pred) -> dict:
    """Compile a tblgen predicate record to the raw tree; combinators
    exact, leaves carry their C++ condition verbatim. The record layer
    is used because the CombinedPred binding is not safely reachable."""
    record = pred.get_def() if hasattr(pred, "get_def") else pred
    if record is None:
        # An unset ODS predicate (`?`, as in `AnySuccessor`) is the
        # unconstrained marker: it compiles to the constant-true leaf,
        # not to a fallback entry.
        return {"kind": "cPred", "code": "true"}
    # Repeated traversal of one predicate record can abort in the
    # binding; identity is the record name, so compile each once.
    if record.get_name() in _PRED_CACHE:
        return _PRED_CACHE[record.get_name()]
    tree = _pred_tree_uncached(record)
    _PRED_CACHE[record.get_name()] = tree
    return tree


def _pred_tree_uncached(record) -> dict:
    supers = [s.get_name() for s in record.get_super_classes()]
    values = record.get_values()
    if "children" in values:
        # Child names are parsed from the values repr and resolved
        # through the record keeper: iterating list-of-defs values can
        # abort in the binding on shared records.
        match = re.search(r"children=\[([^\]]*)\]", str(values))
        names = [n.strip() for n in match.group(1).split(",") if n.strip()] \
            if match else []
        children = [pred_tree(_DEFS[name]) for name in names]
        if "And" in supers:
            return binarize("and", children)
        if "Or" in supers:
            return binarize("or", children)
        if "Neg" in supers and len(children) == 1:
            return {"kind": "neg", "child": children[0]}
        # SubstLeaves and Concat rewrite leaf text; neither compiles
        # without interpreting the rewrite.
        return {"kind": "substLeaves",
                "pattern": supers[-1] if supers else "combined",
                "replacement": "", "child": binarize("and", children)}
    if "predExpr" in values:
        return {"kind": "cPred",
                "code": str(record.get_value("predExpr")).strip()}
    return {"kind": "cPred", "code": record.get_name()}


def binarize(kind: str, children: list[dict]) -> dict:
    if not children:
        return {"kind": "cPred", "code": "true" if kind == "and" else "false"}
    tree = children[0]
    for child in children[1:]:
        tree = {"kind": kind, "lhs": tree, "rhs": child}
    return tree


def pred_reasons(owner: str, tree: dict) -> list[str]:
    kind = tree["kind"]
    if kind == "cPred":
        # ODS emits `CPred` leaves parenthesized (`predExpr` in
        # Constraints.td), so both spellings are the constant leaves.
        return [] if tree["code"] in ("true", "(true)", "false",
                                      "(false)") else \
            [f"cpred-leaf:{owner}"]
    if kind in ("and", "or"):
        return pred_reasons(owner, tree["lhs"]) + \
            pred_reasons(owner, tree["rhs"])
    if kind == "neg":
        return pred_reasons(owner, tree["child"])
    return [f"subst-leaves:{owner}"] + pred_reasons(owner, tree["child"])


# Mirror of Essence.parseBlockCount: the exact CPred text ODS emits for
# SizedRegion / MinSizedRegion / MaxSizedRegion, parenthesized or bare,
# with a natural-literal bound. Anything else stays an opaque leaf.
_BLOCK_COUNT_RE = re.compile(
    r"^\(?::llvm::hasNItems(OrMore|OrLess)?\(\$_self, (\d+)\)\)?$")


def block_count_of(tree: dict) -> dict | None:
    if tree["kind"] != "cPred":
        return None
    code = tree["code"]
    # The parenthesized and bare spellings differ by exactly one paren
    # pair; a mismatched spelling is not the emitted leaf.
    if code.startswith("(") != code.endswith("))"):
        return None
    match = _BLOCK_COUNT_RE.match(code)
    if not match:
        return None
    kind = {"OrMore": "atLeast", "OrLess": "atMost",
            None: "exactly"}[match.group(1)]
    return {"kind": kind, "blocks": int(match.group(2))}


# Mirror of Essence.parseAllMatch / parseVariadicAllMatch: the
# exact CPred text ODS emits for the All*Match traits over named
# slots and the VariadicAll*Match traits over one variadic slot.
# Recognition is reconstruction from the slot names at operator
# occurrences; a look-alike leaf stays opaque. Trait position only:
# the kernel does not recognize this family in slot constraints.
# AllTypeIDsMatch is not recognized on either side.
_ALL_MATCH_OPERATORS = {
    "AllRanksMatch": (
        "::llvm::cast<::mlir::ShapedType>($",
        lambda name: "::llvm::cast<::mlir::ShapedType>($" + name +
        ".getType()).getRank()"),
    "AllElementTypesMatch": (
        "getElementTypeOrSelf($",
        lambda name: "getElementTypeOrSelf($" + name + ")"),
    "AllShapesMatch": (
        "::llvm::cast<::mlir::ShapedType>($",
        lambda name: "::llvm::cast<::mlir::ShapedType>($" + name +
        ".getType()).getShape()"),
    "AllTypesMatch": (
        "$",
        lambda name: "$" + name + ".getType()"),
}

_VARIADIC_ALL_MATCH_OPERATORS = {
    "VariadicAllRanksMatch":
        "::llvm::cast<::mlir::ShapedType>(v.getType()).getRank()",
    "VariadicAllElementTypesMatch": "getElementTypeOrSelf(v)",
    "VariadicAllShapesMatch":
        "::llvm::cast<::mlir::ShapedType>(v.getType()).getShape()",
    "VariadicAllTypesMatch": "v.getType()",
}


def all_match_of(code: str) -> tuple[str, list[str]] | None:
    for trait, (marker, operator) in _ALL_MATCH_OPERATORS.items():
        names: list[str] = []
        for segment in code.split(marker)[1:]:
            name = ""
            for char in segment:
                if char.isalnum() or char == "_":
                    name += char
                else:
                    break
            if name not in names:
                names.append(name)
        if len(names) < 2 or not all(names):
            continue
        chain = "(" + operator(names[0]) + ")"
        for name in names[1:]:
            chain += " == (" + operator(name) + ") && (" + \
                operator(name) + ")"
        if code == "(" + chain + " == (" + operator(names[0]) + "))":
            return trait, names
    marker = "::llvm::map_range($"
    names = []
    for segment in code.split(marker)[1:]:
        name = ""
        for char in segment:
            if char.isalnum() or char == "_":
                name += char
            else:
                break
        names.append(name)
    if len(names) == 1 and names[0]:
        for trait, operator in _VARIADIC_ALL_MATCH_OPERATORS.items():
            text = ("(::llvm::all_equal(::llvm::map_range($" +
                    names[0] +
                    ", [](::mlir::Value v) { return " + operator +
                    "; })))")
            if code == text:
                return trait, names
    return None


def arity_of(named) -> str:
    if named.is_variadic_of_variadic():
        return "variadicOfVariadic"
    if named.is_variadic():
        return "variadic"
    if named.is_optional():
        return "optional"
    return "single"


_TREE_CACHE: dict[str, dict] = {}


def constraint_tree(constraint) -> dict:
    name = constraint.get_def_name()
    if name not in _TREE_CACHE:
        _TREE_CACHE[name] = pred_tree(constraint.get_predicate())
    return _TREE_CACHE[name]


def slot_of(named) -> tuple[dict, list[str]]:
    constraint = named.constraint
    tree = constraint_tree(constraint)
    reasons = pred_reasons(constraint.get_def_name(), tree)
    if constraint.get_def_name().startswith("anonymous_"):
        reasons.append(f"anonymous-constraint:{named.name}")
    if arity_of(named) == "variadicOfVariadic":
        reasons.append(f"segment-attr-unresolved:{named.name}")
    return {
        "name": named.name,
        "arity": arity_of(named),
        "constraint": {"name": constraint.get_def_name(), "pred": tree},
    }, reasons


def classify_trait(trait) -> tuple[dict, list[str]]:
    """Classify one ODS trait record by official trait class, mirroring
    Essence.compileTrait against the core registry. Predicate traits
    compile their predicate; trait lists recurse memberwise; native,
    parameterized, and generator-internal traits downgrade unless a
    contract is registered."""
    supers = [s.get_name() for s in trait.get_super_classes()]
    tname = trait.get_name()
    values = trait.get_values()
    if "TraitList" in supers and "traits" in values:
        members, reasons = [], []
        for member in trait.get_value_as_list_of_defs("traits"):
            entry, rs = classify_trait(member)
            members.append(entry)
            reasons += rs
        return {"kind": "traitList", "name": tname,
                "members": members}, reasons
    if "SideEffectsTraitBase" in supers:
        # Static effect list: exact structure. Effect parameters are C++
        # code; a non-empty parameter block downgrades by name.
        effects, reasons = [], []
        raw = str(trait.get_value("effects")) if "effects" in values else "[]"
        for ename in [n.strip() for n in raw.strip("[]").split(",")
                      if n.strip()]:
            erec = _DEFS.get(ename)
            if erec is None:
                reasons.append(f"static-effect-unresolved:{ename}")
                continue
            evals = erec.get_values()
            if "parameters" in evals and \
                    str(erec.get_value("parameters")).strip() not in ("", "?"):
                reasons.append(f"static-effect-parameters-opaque:{ename}")
            effects.append({
                "effect": str(erec.get_value("effect"))
                if "effect" in evals else ename,
                "resource": str(erec.get_value("resource"))
                if "resource" in evals else "",
                "stage": str(erec.get_value("stage"))
                if "stage" in evals else "0",
                "fullEffect": str(erec.get_value("effectOnFullRegion"))
                if "effectOnFullRegion" in evals else "0",
            })
        return {"kind": "staticEffects", "name": tname,
                "effects": effects}, reasons
    if "OpInterfaceTrait" in supers or "InterfaceTrait" in supers:
        # Declared interface in trait position. Identity is the
        # interface name and namespace, not the (possibly anonymous)
        # trait definition name.
        iname = str(trait.get_value("cppInterfaceName")).strip() \
            if "cppInterfaceName" in values else tname
        if not iname or iname == "?":
            iname = tname
        namespace = str(trait.get_value("cppNamespace")).strip() \
            if "cppNamespace" in values else ""
        namespace = namespace.lstrip(":").replace("::", ".")
        has_verify = "verify" in values and \
            str(trait.get_value("verify")).strip() not in ("", "?")
        conditional = "extraClassOf" in values and \
            str(trait.get_value("extraClassOf")).strip() not in ("", "?")
        reasons = []
        if iname not in REGISTERED_INTERFACES:
            reasons.append(f"interface-contract-unregistered:{iname}")
        if has_verify:
            reasons.append(f"interface-verify-opaque:{iname}")
        if conditional:
            reasons.append(f"interface-membership-conditional:{iname}")
        return {"kind": "interfaceTrait", "name": iname,
                "namespace": namespace, "hasVerify": has_verify,
                "extraClassOf": conditional}, reasons
    if "PredOpTrait" in supers or "PredTrait" in supers:
        # The predicate tree is raw declaration data, not only a reason
        # source: the kernel compiles it into the schema formula.
        tree = {"kind": "cPred", "code": tname}
        reasons = [f"cpred-leaf:{tname}"]
        if "predicate" in values:
            try:
                tree = pred_tree(trait.get_value_as_def("predicate"))
                reasons = pred_reasons(tname, tree)
                if tree["kind"] == "cPred" and \
                        all_match_of(tree["code"]) is not None:
                    reasons = []
            except Exception:
                pass
        return {"kind": "pred", "name": tname, "pred": tree}, reasons
    if "ParamNativeOpTrait" in supers or "ParamNativeTrait" in supers:
        params = str(trait.get_value("trait")).strip() \
            if "trait" in values else ""
        if tname in REGISTERED_TRAITS:
            return {"kind": "paramNative", "name": tname,
                    "params": params}, []
        return {"kind": "paramNative", "name": tname,
                "params": params}, \
            [f"param-native-trait-contract:{tname}"]
    if "GenInternalOpTrait" in supers or "GenInternalTrait" in supers:
        if tname in REGISTERED_TRAITS:
            return {"kind": "genInternal", "name": tname}, []
        return {"kind": "genInternal", "name": tname}, \
            [f"gen-internal-trait-contract:{tname}"]
    if "NativeOpTrait" in supers or "NativeTrait" in supers:
        if tname in REGISTERED_TRAITS:
            return {"kind": "native", "name": tname}, []
        if tname in OPAQUE_TRAITS:
            return {"kind": "native", "name": tname}, \
                [f"trait-contract-opaque:{tname}"]
        return {"kind": "native", "name": tname}, \
            [f"native-trait-contract:{tname}"]
    return {"kind": "other", "name": tname}, \
        [f"unclassified-trait:{tname}"]



# Mirror of Essence.classifyParamType: explicit small vocabulary, every
# other C++ type string is an opaque parameter sort.
_EXACT_CPP_TYPES = {
    "Type", "::mlir::Type", "mlir::Type",
    "Attribute", "::mlir::Attribute", "mlir::Attribute",
    "bool", "::llvm::StringRef", "StringRef", "std::string",
    "int", "unsigned", "int8_t", "int16_t", "int32_t", "int64_t",
    "uint8_t", "uint16_t", "uint32_t", "uint64_t",
}
_LIST_WRAPPERS = ("::llvm::ArrayRef<", "ArrayRef<",
                  "::llvm::SmallVector<", "SmallVector<", "std::vector<")


def param_sort_exact(cpp: str, fuel: int = 8) -> bool:
    if cpp in _EXACT_CPP_TYPES:
        return True
    if fuel == 0:
        return False
    for wrapper in _LIST_WRAPPERS:
        if cpp.startswith(wrapper) and cpp.endswith(">"):
            return param_sort_exact(cpp[len(wrapper):-1], fuel - 1)
    return False


def classify_term_trait(trait) -> tuple[dict, list[str]]:
    """Trait in type/attribute position, mirroring
    Essence.compileTermTrait: no contract registry covers these traits,
    so native/interface claims downgrade by name."""
    supers = [s.get_name() for s in trait.get_super_classes()]
    tname = trait.get_name()
    values = trait.get_values()
    if "TraitList" in supers and "traits" in values:
        members, reasons = [], []
        for member in trait.get_value_as_list_of_defs("traits"):
            entry, rs = classify_term_trait(member)
            members.append(entry)
            reasons += rs
        return {"kind": "traitList", "name": tname,
                "members": members}, reasons
    if "InterfaceTrait" in supers:
        iname = str(trait.get_value("cppInterfaceName")).strip() \
            if "cppInterfaceName" in values else tname
        if not iname or iname == "?":
            iname = tname
        has_verify = "verify" in values and \
            str(trait.get_value("verify")).strip() not in ("", "?")
        conditional = "extraClassOf" in values and \
            str(trait.get_value("extraClassOf")).strip() not in ("", "?")
        reasons = [f"interface-contract-unregistered:{iname}"]
        if has_verify:
            reasons.append(f"interface-verify-opaque:{iname}")
        if conditional:
            reasons.append(f"interface-membership-conditional:{iname}")
        return {"kind": "interfaceTrait", "name": iname,
                "hasVerify": has_verify,
                "extraClassOf": conditional}, reasons
    if "PredTrait" in supers:
        reasons = []
        if "predicate" in values:
            try:
                reasons = pred_reasons(tname, pred_tree(
                    trait.get_value_as_def("predicate")))
            except Exception:
                reasons = [f"cpred-leaf:{tname}"]
        return {"kind": "pred", "name": tname}, reasons
    if "ParamNativeTrait" in supers:
        return {"kind": "paramNative", "name": tname}, \
            [f"param-native-trait-contract:{tname}"]
    if "GenInternalTrait" in supers:
        return {"kind": "genInternal", "name": tname}, \
            [f"gen-internal-trait-contract:{tname}"]
    if "NativeTrait" in supers:
        return {"kind": "native", "name": tname}, \
            [f"native-trait-contract:{tname}"]
    return {"kind": "other", "name": tname}, \
        [f"unclassified-trait:{tname}"]


def parse_parameter_dag(text: str) -> list[tuple[str, str]]:
    """Split an ODS parameters dag into (element, name) pairs. The dag
    binding exposes only its printed form; elements are C++ type strings
    or parameter-def names, each optionally named `:$name`."""
    inner = text.strip()
    if inner.startswith("(ins"):
        inner = inner[len("(ins"):].rstrip()
        if inner.endswith(")"):
            inner = inner[:-1]
    parts, depth, quoted, current = [], 0, False, ""
    for ch in inner:
        if quoted:
            current += ch
            if ch == '"':
                quoted = False
        elif ch == '"':
            quoted = True
            current += ch
        elif ch in "<([":
            depth += 1
            current += ch
        elif ch in ">)]":
            depth -= 1
            current += ch
        elif ch == "," and depth == 0:
            parts.append(current)
            current = ""
        else:
            current += ch
    if current.strip():
        parts.append(current)
    out = []
    for part in parts:
        part = part.strip()
        if not part:
            continue
        if ":$" in part:
            element, name = part.rsplit(":$", 1)
            out.append((element.strip(), name.strip()))
        else:
            out.append((part, ""))
    return out


def term_param_of(element: str, name: str) -> tuple[dict, list[str]]:
    reasons = []
    if element.startswith('"') and element.endswith('"'):
        cpp_type, default, hooks = element[1:-1], None, []
    else:
        record = _DEFS.get(element) if hasattr(_DEFS, "get") else \
            (_DEFS[element] if element in _DEFS else None)
        if record is None:
            return {"name": name, "cppType": element,
                    "defaultValue": None, "hooks": []}, \
                [f"parameter-def-unresolved:{name}:{element}"]
        values = record.get_values()
        cpp_type = str(record.get_value("cppType")).strip() \
            if "cppType" in values else element
        default = str(record.get_value("defaultValue")).strip() \
            if "defaultValue" in values else ""
        default = default if default not in ("", "?") else None
        hooks = [h for h in ("allocator", "comparator", "parser",
                             "printer")
                 if h in values
                 and str(record.get_value(h)).strip() not in ("", "?")]
    if not param_sort_exact(cpp_type):
        reasons.append(f"parameter-sort-opaque:{name}:{cpp_type}")
    if default is not None:
        reasons.append(f"parameter-default-opaque:{name}")
    reasons += [f"parameter-hook:{name}:{h}" for h in hooks]
    return {"name": name, "cppType": cpp_type,
            "defaultValue": default, "hooks": hooks}, reasons


TERM_HOOK_FIELDS = ("assemblyFormat", "extraClassDeclaration",
                    "extraClassDefinition", "builders")


def term_decl_of(rec, sort: str, rel: str) -> dict:
    values = set(rec.get_values())
    reasons: list[str] = []
    identity_field = "typeName" if sort == "type" else "attrName"
    identity = rec.get_value_as_optional_string(identity_field) \
        if identity_field in values else None
    dialect = mnemonic = None
    if identity and "." in identity:
        dialect, mnemonic = identity.split(".", 1)
    if not dialect or not mnemonic:
        reasons.append("identity-not-dialect-qualified")
    base = str(rec.get_value("cppBaseClassName")).strip() \
        if "cppBaseClassName" in values else ""
    if base not in ("::mlir::Type", "::mlir::Attribute"):
        reasons.append(f"base-class-opaque:{base}")
    params = []
    dag = str(rec.get_value("parameters")) if "parameters" in values \
        else "(ins)"
    for element, name in parse_parameter_dag(dag):
        param, rs = term_param_of(element, name)
        params.append(param)
        reasons += rs
    traits = []
    if "traits" in values:
        for trait in rec.get_value_as_list_of_defs("traits"):
            entry, rs = classify_term_trait(trait)
            traits.append(entry)
            reasons += rs
    hooks = []
    for fname in TERM_HOOK_FIELDS:
        if fname in values and \
                str(rec.get_value(fname)).strip() not in ("", "?", "[]"):
            hooks.append(fname)
    for fname, want in (("hasCustomAssemblyFormat", "1"),
                        ("genVerifyDecl", "1"),
                        ("skipDefaultBuilders", "1"),
                        ("genStorageClass", "0"),
                        ("hasStorageCustomConstructor", "1")):
        if fname in values and \
                str(rec.get_value(fname)).strip() == want:
            hooks.append(fname)
    reasons += [f"hook:{h}" for h in hooks]
    return {
        "sort": sort, "dialect": dialect, "mnemonic": mnemonic,
        "identity": identity,
        "cppClassName": rec.get_value_as_optional_string("cppClassName")
        if "cppClassName" in values else None,
        "baseCppClass": base, "params": params, "traits": traits,
        "hooks": hooks, "provenance": rel,
        "classification": "exact" if not reasons else "opaque-boundary",
        "reasons": sorted(set(reasons)),
    }


def enum_decl_of(rec, rel: str) -> dict:
    values = set(rec.get_values())
    cases = []
    if "enumerants" in values:
        for case in rec.get_value_as_list_of_defs("enumerants"):
            cvals = set(case.get_values())
            cases.append({
                "symbol": case.get_value_as_optional_string("symbol")
                if "symbol" in cvals else case.get_name(),
                "value": int(str(case.get_value("value")).strip())
                if "value" in cvals else None,
                "str": case.get_value_as_optional_string("str")
                if "str" in cvals else None,
                "width": int(str(case.get_value("width")).strip())
                if "width" in cvals else None,
            })
    bitwidth = int(str(rec.get_value("bitwidth")).strip()) \
        if "bitwidth" in values else None
    supers = [s.get_name() for s in rec.get_super_classes()]
    hooks = [h for h in ("parameterParser", "parameterPrinter")
             if h in values
             and str(rec.get_value(h)).strip() not in ("", "?")]
    reasons = [f"hook:{h}" for h in hooks]
    if not cases:
        reasons.append("enum-no-cases")
    if len({c["symbol"] for c in cases}) != len(cases):
        reasons.append("enum-duplicate-symbol")
    if len({c["str"] for c in cases}) != len(cases):
        reasons.append("enum-duplicate-string-form")
    if any(c["width"] != bitwidth for c in cases):
        reasons.append("enum-case-width-mismatch")
    namespace = rec.get_value_as_optional_string("cppNamespace") \
        if "cppNamespace" in values else None
    class_name = rec.get_value_as_optional_string("className") \
        if "className" in values else None
    return {
        "name": class_name, "cppNamespace": namespace,
        "identity": f"{namespace}.{class_name}"
        if namespace and class_name else None,
        "bitwidth": bitwidth,
        "bitEnum": "BitEnumBase" in supers,
        "cases": cases, "hooks": hooks, "provenance": rel,
        "classification": "exact" if not reasons else "opaque-boundary",
        "reasons": sorted(set(reasons)),
    }


def terms_worker(td_root: str, rel: str, only: str | None = None) -> int:
    import eudsl_tblgen as tblgen

    keeper = tblgen.RecordKeeper()
    keeper.parse_td(str(Path(td_root) / rel), [td_root])
    defs = keeper.get_defs()
    _DEFS.update(defs)
    classes = keeper.get_classes()

    def kind_of(rec):
        for base, sort in (("TypeDef", "type"), ("AttrDef", "attr")):
            if base in classes and rec.is_sub_class_of(base):
                return sort
        if "EnumInfo" in classes and rec.is_sub_class_of("EnumInfo"):
            return "enum"
        return None

    if only == "--list":
        print(json.dumps(sorted(
            name for name in defs if kind_of(defs[name]))), flush=True)
        os._exit(0)
    term_decls, enums = [], []
    for name in sorted(defs):
        if only is not None and name != only:
            continue
        kind = kind_of(defs[name])
        if kind in ("type", "attr"):
            term_decls.append(term_decl_of(defs[name], kind, rel))
        elif kind == "enum":
            enums.append(enum_decl_of(defs[name], rel))
    print(json.dumps({"termDecls": term_decls, "enums": enums}),
          flush=True)
    os._exit(0)


def _trait_names(entries: list[dict]) -> set[str]:
    """All trait names in classified entries, recursing into trait
    lists. Mirrors the kernel contract lookup over compiled traits."""
    names = set()
    for entry in entries:
        names.add(entry["name"])
        names |= _trait_names(entry.get("members", []))
    return names


_EFFECT_SUFFIXES = {"Allocate", "Free", "Read", "Write"}


def decorators_of(rec, operand_names: list[str],
                  result_names: list[str]) -> tuple[list[dict], list[str]]:
    """Per-value argument/result decorators from the `arguments` /
    `results` dags. The eudsl `Operator.get_arg_decorators` binding
    returns an unbound iterator type, so decorators are read from the
    dag's `Arg`/`Res` records (`decorators` field, `OpBase.td` at the
    pinned snapshot) and aligned to declared slots by name. A
    decorator that is not a kernel-vocabulary memory effect, carries
    opaque parameters, or cannot be aligned to a declared operand or
    result slot is unresolved by name, mirroring
    `Essence.RawDecorator.unresolved`; it is never dropped."""
    entries: list[dict] = []
    reasons: list[str] = []
    values = rec.get_values()
    for field, names, is_result in (("arguments", operand_names, False),
                                    ("results", result_names, True)):
        if field not in values:
            continue
        dag = rec.get_value(field).get_value()
        for i in range(dag.get_num_args()):
            arg_name = dag.get_arg_name_str(i)
            try:
                var = dag.get_arg(i).get_def()
                decs = var.get_value("decorators").get_value()
            except Exception:
                continue
            for j in range(decs.size()):
                drec = decs.get_element(j).get_def()
                dname = drec.get_name()
                dvals = drec.get_values()
                effect = str(drec.get_value("effect")) \
                    if "effect" in dvals else ""
                suffix = effect.rsplit("::", 1)[-1]
                params = str(drec.get_value("parameters")).strip() \
                    if "parameters" in dvals else ""
                if arg_name not in names or suffix not in _EFFECT_SUFFIXES \
                        or params not in ("", "?"):
                    entries.append({"unresolved": dname})
                    reasons.append(f"decorator-unresolved:{dname}")
                    continue
                entries.append({
                    "isResult": is_result,
                    "slot": names.index(arg_name),
                    "effect": effect,
                    "resource": str(drec.get_value("resource"))
                    if "resource" in dvals else "",
                    "stage": str(drec.get_value("stage"))
                    if "stage" in dvals else "0",
                    "fullEffect": str(drec.get_value("effectOnFullRegion"))
                    if "effectOnFullRegion" in dvals else "0",
                })
    return entries, reasons


def worker(td_root: str, rel: str, only: str | None = None) -> int:
    import eudsl_tblgen as tblgen

    keeper = tblgen.RecordKeeper()
    keeper.parse_td(str(Path(td_root) / rel), [td_root])
    defs = keeper.get_defs()
    _DEFS.update(defs)
    classes = keeper.get_classes()
    out = []
    if only == "--list":
        print(json.dumps(sorted(
            name for name in defs
            if "Op" in classes and defs[name].is_sub_class_of("Op"))),
            flush=True)
        os._exit(0)
    for name in sorted(defs):
        if only is not None and name != only:
            continue
        rec = defs[name]
        if "Op" not in classes or not rec.is_sub_class_of("Op"):
            continue
        op = tblgen.Operator(rec)
        reasons: list[str] = []
        operands, results, attributes = [], [], []
        property_names = set()
        try:
            for i in range(len(op.get_properties())):
                property_names.add(op.get_property(i).name)
        except Exception:
            property_names = set()
        for i in range(op.get_num_operands()):
            slot, rs = slot_of(op.get_operand(i))
            operands.append(slot)
            reasons += rs
        for i in range(op.get_num_results()):
            slot, rs = slot_of(op.get_result(i))
            results.append(slot)
            reasons += rs
        for i in range(op.get_num_attributes()):
            named = op.get_attribute(i)
            slot, rs = slot_of(named.attr) \
                if hasattr(named, "constraint") else (None, [])
            # Declared attributes are inherent; native property storage
            # and attribute storage are distinct semantics. Discardable
            # attributes are undeclared and are not schema slots.
            attr = named.attr
            tree = constraint_tree(attr)
            reasons += pred_reasons(attr.get_def_name(), tree)
            if attr.get_def_name().startswith("anonymous_"):
                reasons.append(f"anonymous-constraint:{named.name}")
            storage = ("inherentProperty" if named.name in property_names
                       else "inherentAttribute")
            # Presence mirrors the two independent ODS `Attr` fields:
            # `isOptional` and `defaultValue` (an unvalidated C++
            # expression, recorded verbatim and downgrading). An
            # unreadable presence is recorded as unresolved, never
            # guessed as required.
            presence = None
            try:
                record = attr.get_def()
                values = record.get_values()
                default = str(record.get_value("defaultValue")).strip() \
                    if "defaultValue" in values else "?"
                presence = {
                    "mayBeAbsent":
                        str(record.get_value("isOptional")).strip() == "1"
                        if "isOptional" in values else None,
                    "defaultValue": None if default in ("", "?")
                    else default,
                }
                if presence["mayBeAbsent"] is None:
                    presence = None
            except Exception:
                presence = None
            if presence is None:
                reasons.append(f"attribute-presence-unresolved:{named.name}")
            elif presence["defaultValue"] is not None:
                reasons.append(f"attribute-default-opaque:{named.name}")
            attributes.append({
                "name": named.name, "storage": storage,
                "presence": presence,
                "constraint": {"name": attr.get_def_name(), "pred": tree},
            })
        traits = []
        present = set(rec.get_values())
        if "traits" in present:
            for trait in rec.get_value_as_list_of_defs("traits"):
                entry, rs = classify_trait(trait)
                traits.append(entry)
                reasons += rs
        # Region kind is supplied only by a registered contract that
        # determines it (`HasOnlyGraphRegion`); absence determines
        # nothing, since RegionKindInterface may be implemented in
        # C++ without an ODS declaration.
        region_kind = ("graph" if "HasOnlyGraphRegion"
                       in _trait_names(traits) else None)
        regions = []
        for i in range(op.get_num_regions()):
            named = op.get_region(i)
            tree = constraint_tree(named.constraint)
            bound = block_count_of(tree)
            regions.append({
                "name": named.name,
                "kind": region_kind,
                "arity": "variadic" if named.is_variadic() else "single",
                "blockCount": bound,
                "constraint": {"name": named.constraint.get_def_name(),
                               "pred": tree},
            })
            if bound is None:
                reasons += pred_reasons(
                    named.constraint.get_def_name(), tree)
                if named.constraint.get_def_name().startswith(
                        "anonymous_"):
                    reasons.append(f"anonymous-constraint:{named.name}")
            if region_kind is None:
                reasons.append(f"region-kind-unregistered:{named.name}")
        successors = []
        for i in range(op.get_num_successors()):
            named = op.get_successor(i)
            successors.append({
                "name": named.name,
                "arity": "variadic" if named.is_variadic() else "single",
                "constraint": {"name": named.constraint.get_def_name(),
                               "pred": constraint_tree(named.constraint)},
            })
            reasons += pred_reasons(
                named.constraint.get_def_name(),
                constraint_tree(named.constraint))
            if named.constraint.get_def_name().startswith("anonymous_"):
                reasons.append(f"anonymous-constraint:{named.name}")
        hooks = [h for h in HOOK_FIELDS
                 if h in present and rec.get_value_as_bit(h)]
        for fname in ("extraClassDeclaration", "extraClassDefinition",
                      "assemblyFormat"):
            if fname in present:
                # str() of an unset field is "?"; the optional-string
                # accessor aborts on unset code fields.
                if str(rec.get_value(fname)).strip() not in ("", "?"):
                    hooks.append(fname)
        reasons += [f"hook:{h}" for h in hooks]
        decorators, dec_reasons = decorators_of(
            rec, [s["name"] for s in operands],
            [s["name"] for s in results])
        reasons += dec_reasons
        dialect, _, mnemonic = op.get_operation_name().partition(".")
        out.append({
            "dialect": dialect, "mnemonic": mnemonic,
            "operands": operands, "results": results,
            "attributes": attributes, "regions": regions,
            "successors": successors, "traits": traits, "hooks": hooks,
            "decorators": decorators,
            "provenance": rel,
            "classification": "exact" if not reasons else "opaque-boundary",
            "reasons": sorted(set(reasons)),
        })
    print(json.dumps(out), flush=True)
    os._exit(0)



def terms_main(td_root: str, files: list[str],
               out_path: str | None) -> int:
    """Type/attribute/enum interpretation over the given files, with
    per-def isolation on abort, mirroring the op path."""
    term_decls, enums, errors = [], [], []
    for rel in files:
        proc = subprocess.run(
            [sys.executable, __file__, "--terms-worker", td_root, rel],
            capture_output=True, text=True, timeout=300)
        if proc.returncode == 0:
            out = json.loads(proc.stdout)
            term_decls += out["termDecls"]
            enums += out["enums"]
            continue
        proc = subprocess.run(
            [sys.executable, __file__, "--terms-worker", td_root, rel,
             "--list"],
            capture_output=True, text=True, timeout=300)
        if proc.returncode != 0:
            errors.append({"source": rel,
                           "error": proc.stderr.strip().splitlines()[-1:]})
            continue
        for name in json.loads(proc.stdout):
            proc = subprocess.run(
                [sys.executable, __file__, "--terms-worker", td_root, rel,
                 name],
                capture_output=True, text=True, timeout=300)
            if proc.returncode == 0:
                out = json.loads(proc.stdout)
                term_decls += out["termDecls"]
                enums += out["enums"]
            else:
                term_decls.append({
                    "sort": None, "dialect": None, "mnemonic": name,
                    "identity": None, "provenance": rel,
                    "classification": "fallback",
                    "reasons": ["tblgen-access-aborted"],
                })
    # The same declaration resolves through every file that includes
    # its defining file; identical re-observations are one declaration,
    # while same-identity observations with differing content are a
    # conflict to report, not to merge silently.
    def dedup(entries, key_of):
        seen, kept, conflicts = {}, [], []
        for entry in entries:
            key = key_of(entry)
            if key is None:
                kept.append(entry)
                continue
            content = {k: v for k, v in entry.items()
                       if k != "provenance"}
            if key in seen:
                if seen[key] != content and key not in conflicts:
                    conflicts.append(key)
                continue
            seen[key] = content
            kept.append(entry)
        return kept, sorted(conflicts)

    term_decls, term_conflicts = dedup(
        term_decls,
        lambda e: f"{e['sort']}:{e['identity']}" if e["identity"]
        else None)
    enums, enum_conflicts = dedup(enums, lambda e: e["identity"])
    entries = term_decls + enums
    by_class = Counter(e["classification"] for e in entries)
    reason_kinds = Counter(
        reason.split(":")[0] for e in entries for reason in e["reasons"])
    print(json.dumps({
        "termDecls": len(term_decls),
        "enums": len(enums),
        "duplicateConflicts": term_conflicts + enum_conflicts,
        "byClassification": dict(by_class),
        "reasonKinds": dict(reason_kinds.most_common()),
        "fileErrors": errors,
    }, indent=1, sort_keys=True))
    if out_path:
        Path(out_path).write_text(json.dumps(
            {"termDecls": term_decls, "enums": enums,
             "duplicateConflicts": term_conflicts + enum_conflicts,
             "fileErrors": errors}, indent=1, sort_keys=True) + "\n")
    return 0 if not errors else 1


def main(argv: list[str]) -> int:
    if len(argv) >= 2 and argv[1] == "--worker":
        return worker(argv[2], argv[3], argv[4] if len(argv) > 4 else None)
    if len(argv) >= 2 and argv[1] == "--terms-worker":
        return terms_worker(argv[2], argv[3],
                            argv[4] if len(argv) > 4 else None)
    if len(argv) < 3:
        print(__doc__, file=sys.stderr)
        return 2
    td_root, files = argv[1], []
    out_path = None
    batch = False
    terms = False
    args = argv[2:]
    while args:
        if args[0] == "--out":
            out_path, args = args[1], args[2:]
        elif args[0] == "--batch":
            batch, args = True, args[1:]
        elif args[0] == "--terms":
            terms, args = True, args[1:]
        else:
            files.append(args[0])
            args = args[1:]
    if terms:
        return terms_main(td_root, files, out_path)
    schemas, errors = [], []
    for rel in files:
        if batch:
            proc = subprocess.run(
                [sys.executable, __file__, "--worker", td_root, rel],
                capture_output=True, text=True, timeout=300)
            if proc.returncode == 0:
                schemas += json.loads(proc.stdout)
                continue
            # Batch abort: fall through to per-op isolation below.
        proc = subprocess.run(
            [sys.executable, __file__, "--worker", td_root, rel, "--list"],
            capture_output=True, text=True, timeout=300)
        if proc.returncode != 0:
            errors.append({"source": rel,
                           "error": proc.stderr.strip().splitlines()[-1:]})
            continue
        for name in json.loads(proc.stdout):
            proc = subprocess.run(
                [sys.executable, __file__, "--worker", td_root, rel, name],
                capture_output=True, text=True, timeout=300)
            if proc.returncode == 0:
                schemas += json.loads(proc.stdout)
            else:
                # One op aborting in the binding degrades to a recorded
                # fallback entry for that op, never a lost file.
                schemas.append({
                    "dialect": None, "mnemonic": name, "provenance": rel,
                    "classification": "fallback",
                    "reasons": ["tblgen-access-aborted"],
                })
    by_class = Counter(s["classification"] for s in schemas)
    reason_kinds = Counter(
        reason.split(":")[0] for s in schemas for reason in s["reasons"])
    print(json.dumps({
        "ops": len(schemas),
        "byClassification": dict(by_class),
        "reasonKinds": dict(reason_kinds.most_common()),
        "fileErrors": errors,
    }, indent=1, sort_keys=True))
    if out_path:
        Path(out_path).write_text(json.dumps(
            {"schemas": schemas, "fileErrors": errors},
            indent=1, sort_keys=True) + "\n")
    return 0 if not errors else 1


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
