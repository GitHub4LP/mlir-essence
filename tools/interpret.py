#!/usr/bin/env python3
"""Declaration-to-schema interpretation over a pinned MLIR `.td` tree.

For each op declaration this emits the raw declaration data consumed by
`Essence.Interpret.interpret` (identity, six slot kinds, trait references,
hook existence) plus the downgrade reasons the kernel interpretation
records. The kernel is the semantic authority; the reason computation
here mirrors its rules so ingestion output can be audited without
running Lean, and any divergence between the two is a bug in this tool.

Structure is exact: slot arities and predicate combinators compile.
Leaves do not: a C++ predicate, an uncaptured `SubstLeaves` rewrite,
a native trait, a hook, an unclassified attribute storage,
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
Exactness is two-axis, mirroring `Essence.Exactness`: declaration-exact
records faithful capture of the declaration (hook and interface
existence included, as axiomatic inputs), body-modeled records that
the bodies behind declared names are modeled. Unqualified `exact`
requires both axes, hence an empty reason list; neither axis is
relaxed to raise a count.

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

sys.path.insert(0, str(Path(__file__).parent))
import tdparse  # noqa: E402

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
    "Elementwise", "Scalarizable", "Vectorizable", "Tensorizable",
    "TokenProducerTrait", "TokenConsumerTrait",
    "HasParent", "HasAncestor", "ReturnLike",
    "SymbolName", "SymbolVisibility", "SymbolTable",
    "AffineScope", "AutomaticAllocationScope", "MemRefsNormalizable",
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
                         "CallableOpInterface",
                         "LinalgStructuredInterface",
                         "DestinationStyleOpInterface", "SymbolOpInterface",
                         "SymbolUserOpInterface",
                         "FunctionOpInterface", "RegionKindInterface",
                         "OpAsmOpInterface", "DLTIQueryOpInterface",
                         "ArithFastMathInterface",
                         "ArithIntegerOverflowFlagsInterface",
                         "ArithRoundingModeInterface",
                         "ArithNonNegFlagInterface"}
# Interfaces whose verifier body is modeled by a kernel judgment;
# registration alone does not dissolve the verify downgrade.
VERIFY_MODELED_INTERFACES = {"SymbolOpInterface",
                             "FunctionOpInterface"}
# Mirror of Essence.modeledVerifierHooks: verifier hooks whose
# bodies are modeled by kernel judgments, keyed by operation
# identity and hook name.
MODELED_VERIFIER_HOOKS = {("func", "func", "hasRegionVerifier"),
                          ("builtin", "module", "hasVerifier")}

# Mirror of Essence.reasonIsBody: reasons recording a declared name
# whose body is not modeled. Every other reason is declaration-axis,
# and an unrecognized reason fails closed onto that axis.
BODY_REASON_PREFIXES = (
    "hook:", "cpred-leaf:", "native-trait-contract:",
    "param-native-trait-contract:", "gen-internal-trait-contract:",
    "trait-contract-opaque:", "interface-contract-unregistered:",
    "interface-verify-opaque:", "interface-membership-conditional:",
    "attribute-default-opaque:", "static-effect-parameters-opaque:",
    "parameter-default-opaque:", "parameter-hook:",
)


def exactness_of(reasons):
    """Two-axis exactness from a reason list, mirroring
    Essence.exactnessOfReasons."""
    declaration = sorted({r for r in reasons
                          if not r.startswith(BODY_REASON_PREFIXES)})
    body = sorted({r for r in reasons
                   if r.startswith(BODY_REASON_PREFIXES)})
    return {
        "declaration": "exact" if not declaration else "inexact",
        "declarationReasons": declaration,
        "body": "modeled" if not body else "unmodeled",
        "bodyReasons": body,
        "bodyBlocksWf": any(
            r not in NON_WF_BODY_REASONS
            and not r.startswith("attribute-default-opaque:")
            for r in body),
    }


# Mirror of the non-WF scope in Essence.bodyReasonBlocksWf
# (Essence.nonWfBodyReasons plus the attribute-default prefix):
# folder, canonicalizer, custom assembly, audited extra-class
# bodies, attribute defaults, effect summaries, marker traits,
# and audited analysis interfaces are not WF obligations.
NON_WF_BODY_REASONS = frozenset({
    "hook:hasFolder", "hook:hasFoldMethod", "hook:hasCanonicalizer",
    "hook:hasCanonicalizeMethod", "hook:hasCustomAssemblyFormat",
    "hook:assemblyFormat-custom",
    "hook:extraClassDeclaration:audited-nonwf",
    "hook:extraClassDefinition:audited-nonwf",
    "trait-contract-opaque:RecursiveMemoryEffects",
    "trait-contract-opaque:RecursivelySpeculatableImplTrait",
    "interface-contract-unregistered:PromotableRegionOpInterface",
    "interface-contract-unregistered:PromotableMemOpInterface",
    "interface-contract-unregistered:DestructurableAccessorOpInterface",
    "interface-contract-unregistered:AffineMapAccessInterface",
    "interface-contract-unregistered:AffineReadOpInterface",
    "interface-contract-unregistered:VectorUnrollOpInterface",
    "interface-contract-unregistered:InferIntDivisibilityOpInterface",
    "interface-contract-unregistered:InferIntRangeInterface",
    "interface-contract-unregistered:ReifyRankedShapedTypeOpInterface",
    "interface-membership-conditional:SymbolOpInterface",
})

# Mirror of Essence.extraClassWfNames.
EXTRA_CLASS_WF_NAMES = frozenset({
    "areTypesCompatible", "isCompatibleReturnTypes",
    "getSuccessorOperands", "getSuccessorRegions",
    "getEntrySuccessorOperands", "getRegionInvocationBounds",
    "getCallableForCallee",
})


def extra_class_audit_reason(field: str, text: str) -> str:
    """Mirror of Essence.extraClassAuditReason: conservative
    syntactic audit of captured extra-class text. Unauditable
    constructs and WF-relevant member names block by name; other
    text is a non-WF body unknown."""
    import re
    stripped = re.sub(
        r'//[^\n]*|/\*.*?\*/|"(?:\\.|[^"\\])*"', " ", text,
        flags=re.S)
    idents = re.findall(r"[A-Za-z0-9_]+", stripped)
    for ident in idents:
        if ident.startswith("verify") or ident in EXTRA_CLASS_WF_NAMES:
            return f"hook:{field}:wf:{ident}"
    macro_like = any(
        len(i) > 2
        and all(c.isupper() or c.isdigit() or c == "_" for c in i)
        and any(c.isupper() for c in i)
        for i in idents)
    if ("#" in stripped or macro_like or any(
            i in ("typedef", "template", "friend", "operator")
            for i in idents)):
        return f"hook:{field}:unaudited"
    return f"hook:{field}:audited-nonwf"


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
        # SubstLeaves rewrites leaf text by plain substitution
        # (`Constraints.td`): pattern and replacement are declaration
        # fields, captured so the kernel can apply the rewrite. Concat
        # records no pattern and stays opaque by name.
        if "pattern" in values:
            return {"kind": "substLeaves",
                    "pattern": str(record.get_value("pattern")).strip('"'),
                    "replacement":
                        str(record.get_value("replacement")).strip('"'),
                    "child": binarize("and", children)}
        if "prefix" in values:
            # Concat prepends/appends plain text (`Constraints.td`).
            return {"kind": "concat",
                    "prefix": str(record.get_value("prefix")).strip('"'),
                    "suffix": str(record.get_value("suffix")).strip('"'),
                    "child": binarize("and", children)}
        return {"kind": "substLeaves", "pattern": "",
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


def _subst_leaves(tree: dict) -> dict:
    """Apply one SubstLeaves/Concat rewrite to leaf text. Inner
    rewrites resolve first: a SubstLeaves inside a Concat rewrites
    the leaf, then the concat wraps it, so the concat's own text
    is not substituted (the ShapedContainerType lambda suffix
    keeps $_self)."""
    def rewrite(code: str) -> str:
        if tree["kind"] == "concat":
            return tree["prefix"] + code + tree["suffix"]
        return code.replace(tree["pattern"], tree["replacement"])
    def go(node: dict) -> dict:
        kind = node["kind"]
        if kind == "cPred":
            return {"kind": "cPred", "code": rewrite(node["code"])}
        if kind in ("and", "or"):
            return {"kind": kind, "lhs": go(node["lhs"]),
                    "rhs": go(node["rhs"])}
        if kind == "neg":
            return {"kind": "neg", "child": go(node["child"])}
        if kind == "concat" or node.get("pattern"):
            return go(_subst_leaves(node))
        return {**node, "child": go(node["child"])}
    return go(tree["child"])


# Mirror of Essence.TermPred / Essence.parseTermPred: compilable
# CPred leaf families recognized by exact text reconstruction.
# Interface classes are absent by design: membership is
# registration, not constructor identity, so those leaves stay
# opaque on both sides.
_REGISTERED_CLASSES = {
    "::mlir::FloatType", "::mlir::IndexType", "::mlir::IntegerType",
    "::mlir::NoneType", "::mlir::FunctionType", "::mlir::TupleType",
    "::mlir::ComplexType", "::mlir::TokenType", "::mlir::TensorType",
    "::mlir::RankedTensorType", "::mlir::UnrankedTensorType",
    "::mlir::VectorType", "::mlir::FixedVectorType",
    "::mlir::ScalableVectorType", "::mlir::MemRefType",
    "::mlir::UnrankedMemRefType", "::mlir::BaseMemRefType",
    "::mlir::ShapedType", "::mlir::IntegerAttr", "::mlir::FloatAttr",
    "::mlir::BoolAttr", "::mlir::UnitAttr", "::mlir::StringAttr",
    "::mlir::ArrayAttr", "::mlir::DictionaryAttr",
    "::mlir::AffineMapAttr", "::mlir::SymbolRefAttr",
    "::mlir::FlatSymbolRefAttr", "::mlir::TypeAttr",
    "::mlir::DenseI32ArrayAttr", "::mlir::DenseI64ArrayAttr",
    "::mlir::DenseBoolArrayAttr", "::mlir::DenseElementsAttr",
    "::mlir::DenseIntElementsAttr", "::mlir::Type",
    # Definite-instance interface fragments (kernel accepts known
    # implementers, unknown otherwise, never rejects).
    "::mlir::TypedAttr", "::mlir::ub::PoisonAttrInterface",
    "::mlir::bufferization::TensorLikeType",
    "::mlir::bufferization::BufferLikeType",
    "::mlir::DLTIQueryInterface",
    "::mlir::arith::RoundingModeAttr",
    "::mlir::arith::CmpFPredicateAttr",
    "::mlir::arith::CmpIPredicateAttr",
    "::mlir::arith::FastMathFlagsAttr",
    "::mlir::arith::IntegerOverflowFlagsAttr",
    "mlir::smt::BitVectorType", "mlir::smt::BoolType",
    "mlir::smt::IntType", "mlir::smt::ArrayType",
    "::mlir::async::ValueType", "::mlir::async::TokenType",
    "::mlir::async::GroupType", "::mlir::async::CoroIdType",
    "::mlir::async::CoroHandleType", "::mlir::async::CoroStateType",
    "::mlir::shape::ShapeType", "::mlir::shape::SizeType",
    "::mlir::shape::WitnessType", "::mlir::shape::ValueShapeType",
    "::mlir::ptr::PtrType", "::mlir::ptr::PtrMetadataType",
    "::mlir::transform::OperationType",
    "::mlir::transform::AnyValueType", "::mlir::transform::AnyOpType",
    "::mlir::transform::AffineMapParamType",
}


def _strip_outer_parens(code: str) -> str:
    if code.startswith("(") and code.endswith(")"):
        depth = 0
        for i, char in enumerate(code):
            if char == "(":
                depth += 1
            elif char == ")":
                depth -= 1
                if depth == 0 and i < len(code) - 1:
                    return code
        if depth == 0:
            return code[1:-1]
    return code


def _between(pre: str, suf: str, code: str) -> str | None:
    if code.startswith(pre) and code.endswith(suf) and \
            len(code) >= len(pre) + len(suf):
        return code[len(pre):len(code) - len(suf) if suf else None]
    return None


def term_pred_of(code: str, self_name: str = "$_self",
                 fuel: int = 64) -> bool:
    """Whether Essence.parseTermPred recognizes this leaf."""
    if fuel == 0:
        return False
    code = _strip_outer_parens(_strip_outer_parens(
        re.sub(r"\s+", " ", code).strip()))
    # Negation inside a projection lambda
    # (`!elementType.isInteger(0)`), only when the inner leaf
    # compiles; `!llvm::is_contained(...)` is handled below.
    if code.startswith("!") and \
            term_pred_of(code[1:], self_name, fuel - 1):
        return True
    inner = _between(
        "[](::mlir::Type elementType) { return ",
        "; }(::llvm::cast<::mlir::ShapedType>($_self)"
        ".getElementType())", code)
    if inner is not None:
        return term_pred_of(inner, "elementType", fuel - 1)
    inner = _between(
        "::llvm::all_of(::llvm::cast<::mlir::ArrayAttr>(attr), "
        "[&](::mlir::Attribute attr) { return attr && (",
        "); })", code)
    if inner is None:
        inner = _between(
            f"::llvm::all_of(::llvm::cast<::mlir::ArrayAttr>"
            f"({self_name}), [&]"
            "(::mlir::Attribute attr) { return attr && (",
            "); })", code)
    if inner is not None:
        return term_pred_of(inner, "attr", fuel - 1)
    for suffix in (f">({self_name})",
                   f">(::llvm::cast<::mlir::ComplexType>({self_name})"
                   ".getElementType())",
                   f">(::llvm::cast<::mlir::TypeAttr>({self_name})"
                   ".getValue())",
                   f">(::llvm::cast<::mlir::IntegerAttr>({self_name})"
                   ".getType())"):
        class_name = _between("::llvm::isa<", suffix, code)
        if class_name is not None:
            return class_name in _REGISTERED_CLASSES
    if code in (f"{self_name}.isSignlessInteger()",
                f"{self_name}.isSignedInteger()",
                f"{self_name}.isUnsignedInteger()",
                f"{self_name}.isSignlessIntOrIndex()",
                f"{self_name}.hasTrait<::mlir::ValueSemantics>()",
                f"::llvm::cast<::mlir::IntegerAttr>({self_name})"
                ".getValue().isStrictlyPositive()",
                f"::llvm::cast<::mlir::IntegerAttr>({self_name})"
                ".getValue().isPowerOf2()",
                f"::llvm::cast<::mlir::IntegerAttr>({self_name})"
                ".getValue().isNegative()",
                f"::llvm::cast<::mlir::ShapedType>({self_name})"
                ".hasRank()",
                f"::llvm::cast<::mlir::ShapedType>({self_name})"
                ".hasStaticShape()",
                f"::llvm::cast<::mlir::VectorType>({self_name})"
                ".getScalableDims().back()",
                "!llvm::is_contained(::llvm::cast<::mlir::VectorType>"
                f"({self_name}).getScalableDims().drop_back(), true)",
                f"::llvm::cast<::mlir::VectorType>({self_name})"
                ".allDimsScalable()"):
        return True
    for pre in (f"{self_name}.isSignlessInteger(",
                f"{self_name}.isSignedInteger(",
                f"{self_name}.isUnsignedInteger(",
                f"{self_name}.isInteger(",
                f"::llvm::cast<::mlir::IntegerAttr>({self_name})"
                ".getType().isSignlessInteger(",
                f"::llvm::cast<::mlir::IntegerAttr>({self_name})"
                ".getType().isUnsignedInteger(",
                f"::llvm::cast<::mlir::DenseIntElementsAttr>"
                f"({self_name}).getType().getElementType()"
                ".isSignlessInteger(",
                f"::llvm::cast<::mlir::DenseIntElementsAttr>"
                f"({self_name}).getType().getElementType()"
                ".isInteger("):
        width = _between(pre, ")", code)
        if width is not None:
            return width.isdigit()
    for pre in (f"::llvm::cast<::mlir::IntegerAttr>({self_name})"
                ".getInt() >= ",
                f"::llvm::cast<::mlir::IntegerAttr>({self_name})"
                ".getInt() <= "):
        bound = _between(pre, "", code)
        if bound is not None:
            return re.fullmatch(r"-?\d+", bound) is not None
    dims = _between(
        f"::llvm::cast<::mlir::DenseIntElementsAttr>({self_name})"
        ".getType().getShape() == ::mlir::ArrayRef<int64_t>({",
        "})", code)
    if dims is not None:
        return dims == "" or all(
            re.fullmatch(r"-?\d+", d) for d in dims.split(", "))
    for op in (" == ", " >= ", " <= ", " > "):
        count = _between(
            f"::llvm::cast<::mlir::ArrayAttr>({self_name})"
            f".size(){op}", "", code)
        if count is not None:
            return count.isdigit()
    nth = ("::llvm::cast<::mlir::IntegerAttr>("
           f"::llvm::cast<::mlir::ArrayAttr>({self_name})[")
    if code.startswith(nth):
        rest = code[len(nth):]
        for op in (" == ", " >= ", " <= "):
            parts = rest.split(f"]).getInt(){op}")
            if len(parts) == 2:
                return parts[0].isdigit() and \
                    re.fullmatch(r"-?\d+", parts[1]) is not None
        return False
    for cls in ("ShapedType", "VectorType"):
        for op in (" == ", " >= ", " > "):
            rank = _between(
                f"::llvm::cast<::mlir::{cls}>({self_name})"
                f".getRank(){op}", "", code)
            if rank is not None:
                return rank.isdigit()
    return False


def _negated_term_pred(code: str) -> bool:
    """Mirror of Essence.parseTermPredFormula negation."""
    stripped = _strip_outer_parens(_strip_outer_parens(
        re.sub(r"\s+", " ", code).strip()))
    return stripped.startswith("!") and \
        term_pred_of(stripped[1:])


def pred_reasons(owner: str, tree: dict) -> list[str]:
    kind = tree["kind"]
    if kind == "cPred":
        # ODS emits `CPred` leaves parenthesized (`predExpr` in
        # Constraints.td), so both spellings are the constant leaves.
        return [] if (tree["code"] in ("true", "(true)", "false",
                                      "(false)",
                                      "::llvm::isa<::mlir::TokenType>"
                                      "($_self)",
                                      "(::llvm::isa<::mlir::TokenType>"
                                      "($_self))") or \
            term_pred_of(tree["code"]) or
            _negated_term_pred(tree["code"])) else \
            [f"cpred-leaf:{owner}"]
    if kind in ("and", "or"):
        return pred_reasons(owner, tree["lhs"]) + \
            pred_reasons(owner, tree["rhs"])
    if kind == "neg":
        return pred_reasons(owner, tree["child"])
    if tree["kind"] == "concat" or tree.get("pattern"):
        return pred_reasons(owner, _subst_leaves(tree))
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
    "SameInputOutputTensorDims": (
        "(::llvm::isa<::mlir::TensorType>($",
        lambda name: "(::llvm::isa<::mlir::TensorType>($" + name +
        ".getType()) ? ::llvm::cast<::mlir::TensorType>($" + name +
        ".getType()).getShape() : ::llvm::ArrayRef<int64_t>{})"),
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


# Mirror of Essence.parseTypesMatchWith: identity, element, and
# getI1SameShape transforms, exact text reconstruction from the
# two slot names.
_TYPES_MATCH_ELEMENT_CLASSES = (
    "MemRefType", "TensorType", "ComplexType", "ShapedType",
    "VectorType", "RankedTensorType", "BaseMemRefType")


def types_match_of(code: str) -> bool:
    if code.startswith(
            "(::mlir::bufferization::detail::"
            "typesMatchAfterBufferization($_op, $"):
        rest = code.split("($_op, $", 1)[1]
        names = []
        for segment in rest.split("$"):
            name = ""
            for char in segment:
                if char.isalnum() or char == "_":
                    name += char
                else:
                    break
            names.append(name)
        return len(names) == 2 and all(names) and code == (
            "(::mlir::bufferization::detail::"
            f"typesMatchAfterBufferization($_op, ${names[0]}, "
            f"${names[1]}))")
    names = []
    for segment in code.split("$")[1:]:
        name = ""
        for char in segment:
            if char.isalnum() or char == "_":
                name += char
            else:
                break
        names.append(name)
    if len(names) != 2 or not all(names):
        return False
    lhs, rhs = names
    if code == (f"(std::equal_to<>()(${lhs}.getType(), "
                f"${rhs}.getType()))"):
        return True
    if code == (f"(std::equal_to<>()(::getI1SameShape"
                f"(${lhs}.getType()), ${rhs}.getType()))"):
        return True
    casts = [f"::llvm::cast<{cls}>" for cls in
             _TYPES_MATCH_ELEMENT_CLASSES] + \
        [f"cast<{cls}>" for cls in _TYPES_MATCH_ELEMENT_CLASSES] + \
        [f"::llvm::cast<::mlir::{cls}>" for cls in
         _TYPES_MATCH_ELEMENT_CLASSES]
    return any(
        code == (f"(std::equal_to<>()({cast}"
                 f"(${lhs}.getType()).getElementType(), "
                 f"${rhs}.getType()))")
        for cast in casts)


# Mirror of Essence.parseOperandElementSameAs: the
# `TCopVTEtIsSameAs<i, j>` predicate tree (`OpBase.td`) recognized by
# exact reconstruction — count guard, two shaped-type conjuncts, and
# the element-type equality leaf for the same indices. A look-alike
# tree stays opaque.
def _operand_shaped_index(tree: dict) -> int | None:
    if tree.get("kind") != "substLeaves" or \
            tree.get("pattern") != "$_self":
        return None
    child = tree.get("child") or {}
    if child.get("kind") != "cPred" or child.get("code") != \
            "(::llvm::isa<::mlir::ShapedType>($_self))":
        return None
    match = re.fullmatch(
        r"\$_op\.getOperand\((\d+)\)\.getType\(\)",
        tree.get("replacement") or "")
    return int(match.group(1)) if match else None


def operand_element_same_as_of(tree: dict) -> tuple[int, int] | None:
    try:
        equality = tree["rhs"]["code"]
        shaped_rhs = tree["lhs"]["rhs"]
        shaped_lhs = tree["lhs"]["lhs"]["rhs"]
        guard = tree["lhs"]["lhs"]["lhs"]["code"]
        if tree["kind"] != "and" or tree["lhs"]["kind"] != "and" or \
                tree["lhs"]["lhs"]["kind"] != "and":
            return None
    except (KeyError, TypeError):
        return None
    i = _operand_shaped_index(shaped_lhs)
    j = _operand_shaped_index(shaped_rhs)
    if i is None or j is None:
        return None
    if guard != f"($_op.getNumOperands() > {max(i, j)})":
        return None
    if equality != (
            f"(::mlir::getElementTypeOrSelf($_op.getOperand({i})) == "
            f"::mlir::getElementTypeOrSelf($_op.getOperand({j})))"):
        return None
    return i, j


# Mirror of Essence.parseBooleanCondition:
# `BooleanConditionOrMatchingShape<condition, result>` (ArithOps.td)
# recognized by exact reconstruction of its Or tree.
def _subst_slot_name(tree: dict, leaf: str) -> str | None:
    if tree.get("kind") != "substLeaves" or \
            tree.get("pattern") != "$_self":
        return None
    child = tree.get("child") or {}
    if child.get("kind") != "cPred" or child.get("code") != leaf:
        return None
    match = re.fullmatch(r"\$([A-Za-z0-9_]+)\.getType\(\)",
                         tree.get("replacement") or "")
    return match.group(1) if match else None


def boolean_condition_of(tree: dict) -> tuple[str, str] | None:
    try:
        if tree["kind"] != "or" or tree["rhs"]["kind"] != "and" or \
                tree["rhs"]["lhs"]["kind"] != "and":
            return None
        shape_eq = tree["rhs"]["rhs"]["code"]
    except (KeyError, TypeError):
        return None
    shaped = "(::llvm::isa<::mlir::ShapedType>($_self))"
    condition = _subst_slot_name(
        tree["lhs"], "($_self.isSignlessInteger(1))")
    condition2 = _subst_slot_name(tree["rhs"]["lhs"]["lhs"], shaped)
    result = _subst_slot_name(tree["rhs"]["lhs"]["rhs"], shaped)
    if condition is None or condition != condition2 or result is None:
        return None
    if shape_eq != (
            f"((::llvm::cast<::mlir::ShapedType>(${condition}"
            f".getType()).getShape()) == "
            f"(::llvm::cast<::mlir::ShapedType>(${result}"
            f".getType()).getShape()) && "
            f"(::llvm::cast<::mlir::ShapedType>(${result}"
            f".getType()).getShape()) == "
            f"(::llvm::cast<::mlir::ShapedType>(${condition}"
            f".getType()).getShape()))"):
        return None
    return condition, result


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
    if arity_of(named) == "variadicOfVariadic":
        reasons.append(f"segment-attr-unresolved:{named.name}")
    return {
        "name": named.name,
        "arity": arity_of(named),
        "constraint": {"name": constraint.get_def_name(), "pred": tree},
    }, reasons


def _placement_of(params: str):
    """Mirror of Essence.parsePlacement: instantiated HasParent /
    HasAncestor trait text naming parent classes."""
    import re
    m = re.fullmatch(r"Has(Parent|Ancestor)<(.+)>::Impl", params)
    if not m:
        return None
    classes = [c.strip() for c in m.group(2).split(",")]
    if not classes or any(
            not re.fullmatch(r"[A-Za-z0-9_:]+", c) for c in classes):
        return None
    return m.group(1), classes


def _qualify_placement_traits(traits: list, namespace: str) -> list:
    """Qualify placement class names against the owning operation's
    C++ namespace. `HasParent<"ExecuteOp">` in the async dialect
    names `::mlir::async::ExecuteOp`: the generated trait text is
    resolved in the operation's namespace, so an unqualified class
    is namespace-relative and a partially qualified one resolves
    under `::mlir`. Capturing the TableGen def name instead
    (`Async_ExecuteOp`) is not the generated class name and would
    reject a correctly placed instance."""
    out = []
    for entry in traits:
        entry = dict(entry)
        if entry.get("kind") == "paramNative":
            placement = _placement_of(entry.get("params", ""))
            if placement is not None:
                kind, classes = placement
                qualified = []
                for cls in classes:
                    if cls.startswith("::"):
                        qualified.append(cls)
                    elif "::" in cls:
                        qualified.append(f"::mlir::{cls}")
                    elif namespace:
                        qualified.append(f"{namespace}::{cls}")
                    else:
                        qualified.append(cls)
                entry["params"] = \
                    f"Has{kind}<{', '.join(qualified)}>::Impl"
        for key in ("members", "dependents"):
            if key in entry:
                entry[key] = _qualify_placement_traits(
                    entry[key], namespace)
        if "trait" in entry:
            entry["trait"] = _qualify_placement_traits(
                [entry["trait"]], namespace)[0]
        out.append(entry)
    return out


def classify_trait(trait, _path: tuple = ()) -> tuple[dict, list[str]]:
    """Classify one trait and capture its dependent traits
    (`dependentTraits` in `OpBase.td` / `Interfaces.td`) recursively:
    they are generated into the operation definition alongside the
    trait, so trait absence is determined only when they are
    recorded. A dependency cycle or unreadable field degrades to an
    unclassified entry, which keeps absence undetermined."""
    entry, reasons = _classify_trait(trait, _path)
    values = trait.get_values()
    if "dependentTraits" not in values:
        return entry, reasons
    # An unset or empty dependent list needs no capture; accessing it
    # as a def list can abort in the binding, so check the printed
    # form first (the same guard other optional fields use).
    if str(trait.get_value("dependentTraits")).strip() in ("", "?", "[]"):
        return entry, reasons
    tname = trait.get_name()
    if tname in _path:
        return {"kind": "other", "name": tname}, \
            reasons + [f"dependent-trait-cycle:{tname}"]
    try:
        dependents = []
        for dep in trait.get_value_as_list_of_defs("dependentTraits"):
            dep_entry, dep_reasons = classify_trait(dep, _path + (tname,))
            dependents.append(dep_entry)
            reasons += dep_reasons
    except Exception:
        return {"kind": "other", "name": tname}, \
            reasons + [f"dependent-traits-unreadable:{tname}"]
    if not dependents:
        return entry, reasons
    return {"kind": "withDependents", "name": tname, "trait": entry,
            "dependents": dependents}, reasons


def _classify_trait(trait, _path: tuple = ()) -> tuple[dict, list[str]]:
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
            entry, rs = classify_trait(member, _path)
            if tname == "ReturnLike" and entry["kind"] == "native":
                # The list name is the identity of the anonymous
                # native member (mirror of Essence.compileTrait).
                entry = {"kind": "native", "name": "ReturnLike"}
                rs = []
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
        if has_verify and iname not in VERIFY_MODELED_INTERFACES:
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
                        (all_match_of(tree["code"]) is not None or
                         types_match_of(tree["code"])):
                    reasons = []
                if operand_element_same_as_of(tree) is not None:
                    reasons = []
                if boolean_condition_of(tree) is not None:
                    reasons = []
            except Exception:
                pass
        return {"kind": "pred", "name": tname, "pred": tree}, reasons
    if "ParamNativeOpTrait" in supers or "ParamNativeTrait" in supers:
        params = str(trait.get_value("trait")).strip() \
            if "trait" in values else ""
        if _placement_of(params) is not None:
            return {"kind": "paramNative", "name": tname,
                    "params": params}, []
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
        "exactness": exactness_of(reasons),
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
        "exactness": exactness_of(reasons),
        "reasons": sorted(set(reasons)),
    }


def terms_worker(td_root: str, rel: str, only: str | None = None) -> int:
    import eudsl_tblgen as tblgen

    keeper = tblgen.RecordKeeper()
    keeper.parse_td(str(Path(td_root) / rel),
                    tdparse.include_dirs(td_root, rel))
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
        names |= _trait_names(entry.get("dependents", []))
        if "trait" in entry:
            names |= _trait_names([entry["trait"]])
    return names


def _traits_complete(entries: list[dict]) -> bool:
    """Mirror of the kernel absence gate: every trait classified
    (no `other` entry at any depth, dependent traits included)."""
    for entry in entries:
        if entry["kind"] == "other":
            return False
        if not _traits_complete(entry.get("members", [])):
            return False
        if not _traits_complete(entry.get("dependents", [])):
            return False
        if "trait" in entry and not _traits_complete([entry["trait"]]):
            return False
    return True


_EFFECT_SUFFIXES = {"Allocate", "Free", "Read", "Write"}


def decorators_of(rec, operand_names: list[str],
                  result_names: list[str],
                  attribute_names: list[str] = ()) -> tuple[list[dict], list[str]]:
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
                if is_result:
                    channel, slot_names = "result", result_names
                elif arg_name in operand_names:
                    channel, slot_names = "operand", operand_names
                elif arg_name in attribute_names:
                    channel, slot_names = "attribute", attribute_names
                else:
                    channel, slot_names = None, []
                if channel is None or suffix not in _EFFECT_SUFFIXES \
                        or params not in ("", "?"):
                    entries.append({"unresolved": dname})
                    reasons.append(f"decorator-unresolved:{dname}")
                    continue
                entries.append({
                    "channel": channel,
                    "isResult": is_result,
                    "slot": slot_names.index(arg_name),
                    "effect": effect,
                    "resource": str(drec.get_value("resource"))
                    if "resource" in dvals else "",
                    "stage": str(drec.get_value("stage"))
                    if "stage" in dvals else "0",
                    "fullEffect": str(drec.get_value("effectOnFullRegion"))
                    if "effectOnFullRegion" in dvals else "0",
                })
    return entries, reasons


def dps_init_slot(extra_class_declaration, operand_names):
    """The operand slot designated by an exact `getDpsInitsMutable`
    definition returning that slot's mutable range, or None.

    Only the exact definition shape is declaration evidence: a
    differently shaped body, several definitions, or an accessor
    naming no unique declared slot supplies nothing. A slot merely
    named like an output is never evidence.
    """
    if not extra_class_declaration:
        return None
    returns = re.findall(
        r"getDpsInitsMutable\s*\(\s*\)\s*\{\s*return\s+"
        r"get([A-Z][A-Za-z0-9_]*)Mutable\s*\(\s*\)\s*;\s*\}",
        extra_class_declaration)
    if len(returns) != 1:
        return None
    accessor = returns[0]
    matches = [name for name in operand_names
               if "".join(part[:1].upper() + part[1:]
                          for part in name.split("_")) == accessor]
    return matches[0] if len(matches) == 1 else None


def worker(td_root: str, rel: str, only: str | None = None) -> int:
    import eudsl_tblgen as tblgen

    keeper = tblgen.RecordKeeper()
    keeper.parse_td(str(Path(td_root) / rel),
                    tdparse.include_dirs(td_root, rel))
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
        traits_complete = "traits" in present
        if traits_complete:
            for trait in rec.get_value_as_list_of_defs("traits"):
                entry, rs = classify_trait(trait)
                traits.append(entry)
                reasons += rs
            traits_complete = _traits_complete(traits)
            traits = _qualify_placement_traits(
                traits, op.get_cpp_namespace())
        # Region kind from declaration evidence, mirroring
        # Essence.regionKindEvidence: a graph trait determines graph;
        # a complete closed trait list claiming no
        # RegionKindInterface determines SSACFG by the upstream
        # registered-op rule (`RegionKindInterface.h`); otherwise
        # unknown, never defaulted.
        trait_names = _trait_names(traits)
        if "HasOnlyGraphRegion" in trait_names:
            region_kind = "graph"
        elif traits_complete and "RegionKindInterface" not in trait_names:
            region_kind = "ssacfg"
        else:
            region_kind = None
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
        hooks = [h for h in HOOK_FIELDS
                 if h in present and rec.get_value_as_bit(h)]
        extra_class_declaration = None
        extra_class_definition = None
        assembly_format = None
        for fname in ("extraClassDeclaration", "extraClassDefinition",
                      "assemblyFormat"):
            if fname in present:
                # str() of an unset field is "?"; the optional-string
                # accessor aborts on unset code fields.
                value = str(rec.get_value(fname))
                if value.strip() not in ("", "?"):
                    if fname == "assemblyFormat":
                        # Declarative format text is captured
                        # declaration data; only a custom directive
                        # names a C++ parser/printer body.
                        assembly_format = value
                    else:
                        hooks.append(fname)
                    if fname == "extraClassDeclaration":
                        extra_class_declaration = value
                    if fname == "extraClassDefinition":
                        extra_class_definition = value
        # Captured extra-class text is audited for WF-relevant
        # members; uncaptured text keeps the generic WF-blocking
        # hook reason.
        op_dialect, _, op_mnemonic = \
            op.get_operation_name().partition(".")
        reasons += [f"hook:{h}" for h in hooks
                    if (op_dialect, op_mnemonic, h)
                        not in MODELED_VERIFIER_HOOKS
                    and not (h == "extraClassDeclaration"
                            and extra_class_declaration is not None)
                    and not (h == "extraClassDefinition"
                             and extra_class_definition is not None)]
        if extra_class_declaration is not None:
            reasons.append(extra_class_audit_reason(
                "extraClassDeclaration", extra_class_declaration))
        if extra_class_definition is not None:
            reasons.append(extra_class_audit_reason(
                "extraClassDefinition", extra_class_definition))
        if assembly_format is not None and "custom<" in assembly_format:
            reasons.append("hook:assemblyFormat-custom")
        decorators, dec_reasons = decorators_of(
            rec, [s["name"] for s in operands],
            [s["name"] for s in results],
            [s["name"] for s in attributes])
        reasons += dec_reasons
        dialect, _, mnemonic = op.get_operation_name().partition(".")
        out.append({
            "dialect": dialect, "mnemonic": mnemonic,
            "operands": operands, "results": results,
            "attributes": attributes, "regions": regions,
            "successors": successors, "traits": traits,
            "traitsComplete": traits_complete, "hooks": hooks,
            "assemblyFormat": assembly_format,
            "extraClassDeclaration": extra_class_declaration,
            "extraClassDefinition": extra_class_definition,
            "dpsInitSlot": dps_init_slot(
                extra_class_declaration,
                [s["name"] for s in operands]),
            "decorators": decorators,
            "cppClassName": op.get_qual_cpp_class_name(),
            "provenance": rel,
            "classification": "exact" if not reasons else "opaque-boundary",
            "exactness": exactness_of(reasons),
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
