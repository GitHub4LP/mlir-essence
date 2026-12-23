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
  interpret.py <td-root> <relative .td path>... [--out schemas.json]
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
    "ConstantLike", "AlwaysSpeculatableImplTrait",
}
# Registered as opaque contracts: the boundary is recorded with an
# explicit unknown summary contribution, and classification downgrades.
OPAQUE_TRAITS = {"RecursivelySpeculatableImplTrait", "RecursiveMemoryEffects"}
# Mirror of Essence.coreInterfaceRegistry.
REGISTERED_INTERFACES = {"ConditionallySpeculatable",
                         "MemoryEffectOpInterface"}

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
        reasons = []
        if "predicate" in values:
            try:
                reasons = pred_reasons(tname, pred_tree(
                    trait.get_value_as_def("predicate")))
            except Exception:
                reasons = [f"cpred-leaf:{tname}"]
        return {"kind": "pred", "name": tname}, reasons
    if "ParamNativeOpTrait" in supers or "ParamNativeTrait" in supers:
        if tname in REGISTERED_TRAITS:
            return {"kind": "paramNative", "name": tname}, []
        return {"kind": "paramNative", "name": tname}, \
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
        regions = []
        for i in range(op.get_num_regions()):
            named = op.get_region(i)
            tree = constraint_tree(named.constraint)
            bound = block_count_of(tree)
            regions.append({
                "name": named.name,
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
        traits = []
        present = set(rec.get_values())
        if "traits" in present:
            for trait in rec.get_value_as_list_of_defs("traits"):
                entry, rs = classify_trait(trait)
                traits.append(entry)
                reasons += rs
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
        dialect, _, mnemonic = op.get_operation_name().partition(".")
        out.append({
            "dialect": dialect, "mnemonic": mnemonic,
            "operands": operands, "results": results,
            "attributes": attributes, "regions": regions,
            "successors": successors, "traits": traits, "hooks": hooks,
            "provenance": rel,
            "classification": "exact" if not reasons else "opaque-boundary",
            "reasons": sorted(set(reasons)),
        })
    print(json.dumps(out), flush=True)
    os._exit(0)


def main(argv: list[str]) -> int:
    if len(argv) >= 2 and argv[1] == "--worker":
        return worker(argv[2], argv[3], argv[4] if len(argv) > 4 else None)
    if len(argv) < 3:
        print(__doc__, file=sys.stderr)
        return 2
    td_root, files = argv[1], []
    out_path = None
    args = argv[2:]
    while args:
        if args[0] == "--out":
            out_path, args = args[1], args[2:]
        else:
            files.append(args[0])
            args = args[1:]
    schemas, errors = [], []
    for rel in files:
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
