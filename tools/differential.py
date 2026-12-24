#!/usr/bin/env python3
"""Systematic differential corpus, generated per in-scope dialect.

Each case compares the upstream oracle (`mlir.ir` parse/verify, from the
`mlir-python-bindings` wheel) with the recorded Essence judgment for the
same mechanism, and classifies the divergence under
`Essence.accountedVerdict` (`Essence/Differential.lean`), which this tool
mirrors exactly:

- `none`: verdicts agree. Essence `unknown` never agrees.
- `remedy`: divergence by deliberate Essence strictness/explicitness,
  recorded against a `modeled` mechanism-ledger entry.
- `opaque`: divergence at an opaque boundary (unregistered hook, C++
  predicate leaf, dialect verifier body); Essence is `unknown` where
  upstream decides, recorded against an `opaque-boundary` or `fallback`
  ledger entry.
- `defect`: unexplained divergence. Never accounted; fails the run.

Snapshot provenance is explicit in the output: the oracle is the wheel
snapshot, the mechanism ledger pins the llvm-project snapshot in
`research/PROVENANCE.md`, and the two are not the same snapshot. Oracle
agreement is mechanism-behavior evidence at the wheel snapshot, not
evidence about the pinned tree.

Corpus generation: every in-scope dialect (a `fallback` dialect entry in
`research/mechanisms.json`, plus `builtin`) contributes a valid module;
mechanism mutations of that module generate the invalid variants, so a
case cannot drift from the dialect template it mutates. An in-scope
dialect with no template and no recorded exclusion is an error, computed
against the ledger, not asserted. Decision-needed and out-of-scope
dialects generate no cases: scope unknown is not resolved here.

The Essence verdict is computed by the kernel, not recorded: each
module is imported through generic-form exchange (`tools/exchange.py`,
`Essence.Exchange`) and judged by `Essence.Exchange.verdict` under a
declaration context assembled from interpreted declarations over the
pinned tree (`tools/interpret.py` raw data, `Essence.declarationContextOf`).
Declarations supply schema structure, attribute-channel separation,
and region kinds; missing or non-`exact` declarations are named
unknowns that block acceptance, and conflicting duplicate declarations
are excluded and named rather than chosen between. Judging a
wheel-imported graph against pinned declarations is well-defined —
acceptance would mean conformance to the pinned declarations — and
the report states both snapshots rather than identifying them. The
recorded Essence verdict is the expected
computed verdict; a mismatch is an unaccounted divergence, never
silently re-recorded. Upstream parse and verify are conflated in the
binding, so a module upstream rejects cannot be imported and Essence
judges it `unknown` at the exchange boundary — there is no elaborated
graph to reject, and recording a rejection would borrow the upstream
verifier's decision.

Usage:
  differential.py [--ledger research/mechanisms.json]
                  [--td-root <pinned mlir/include>] [--out report.json]

Without `--td-root` no declarations are supplied and the context is
empty; the report names that instead of hiding it. `tools/breadth.py`
supplies the declarations it already interpreted.

Counts appear only in the output, computed at run time.
"""

import json
import sys
from collections import Counter
from importlib import metadata
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import exchange  # noqa: E402
import ingest  # noqa: E402

# Mirror of Essence.accountedVerdict: the accounted combinations.
ACCOUNTED = {
    ("accept", "accept", "none"),
    ("reject", "reject", "none"),
    ("accept", "unknown", "remedy"),
    ("accept", "reject", "remedy"),
    ("reject", "accept", "remedy"),
    ("accept", "unknown", "opaque"),
    ("reject", "unknown", "opaque"),
}

# Ledger classification each divergence class must be recorded against.
CLASS_LEDGER = {
    "none": {"modeled"},
    "remedy": {"modeled"},
    "opaque": {"opaque-boundary", "fallback"},
    "defect": {"modeled", "opaque-boundary", "fallback",
               "out-of-scope", "decision-needed"},
}

# In-scope ledger dialect directories with no corpus template, and why.
# Anything in scope not covered and not listed here fails the run.
EXCLUDED = {
    "Utils": "utils-level mechanisms are dialect-independent "
             "(spec/SCOPE.md); no standalone op namespace to generate",
    "OpenACCMPCommon": "support declarations for a decision-needed "
                       "boundary dialect; no standalone op namespace",
}

# Directory name in the ledger -> dialect namespace in module text.
NAMESPACE = {
    "Affine": "affine", "Arith": "arith", "Async": "async",
    "Builtin": "builtin",
    "Bufferization": "bufferization", "Complex": "complex",
    "ControlFlow": "cf", "DLTI": "dlti", "Func": "func",
    "Index": "index", "Linalg": "linalg", "MLProgram": "ml_program",
    "Math": "math", "MemRef": "memref", "Ptr": "ptr", "SCF": "scf",
    "SMT": "smt", "Shape": "shape", "Tensor": "tensor", "UB": "ub",
    "Vector": "vector",
}

# Per-dialect templates. `valid` is a module upstream accepts; Essence is
# `unknown` at the dialect's opaque boundary (declarations ingested,
# dialect C++ mechanisms opaque), so every valid case is an accounted
# `opaque` divergence, never agreement. Each mutation is
# (name, find, replace, upstream, essence, class, ledger id, basis) and
# generates one further case from the valid template; a mutation
# upstream rejects additionally carries the generic form of the same
# module as a ninth element, imported unverified for the Essence
# verdict and oracle-checked against the recorded upstream verdict.
TEMPLATES = {
    "builtin": {
        "ledger": "dialect.Builtin",
        "valid": "module { func.func @f(%a: i32) -> i32 {"
                 " return %a : i32 } }",
        "mutations": [
            ("unregistered-op", "return %a : i32",
             "%b = \"essence.unknown_op\"(%a) : (i32) -> i32\n"
             " return %b : i32",
             "accept", "unknown", "remedy", "ir.unregistered-ops-dialects",
             "Essence.WellFormed: missing declaration is unknown"),
            ("unrealized-cast-residue", "return %a : i32",
             "%b = builtin.unrealized_conversion_cast %a : i32 to i32\n"
             " return %b : i32",
             "accept", "reject", "remedy",
             "transform.cast-introduction-elimination",
             "Essence.Cast/Legality: cast residue rejects"),
        ],
    },
    "affine": {
        "ledger": "dialect.Affine",
        "valid": "module { func.func @f(%m: memref<4xf32>) {"
                 " affine.for %i = 0 to 4 {"
                 " %v = affine.load %m[%i] : memref<4xf32> }\n"
                 " return } }",
        "mutations": [],
    },
    "arith": {
        "ledger": "dialect.Arith",
        "valid": "module { func.func @f(%a: i32) -> i32 {"
                 " %b = arith.addi %a, %a : i32\n return %b : i32 } }",
        "mutations": [
            ("operand-count", "arith.addi %a, %a", "arith.addi %a",
             "reject", "reject", "none", "ods.slot-arity-segments",
             "unverified generic import; operand count against the "
             "declared slots rejects in kernel conformance",
             '"builtin.module"() ({ "func.func"() <{function_type = '
             '(i32) -> i32, sym_name = "f"}> ({ ^bb0(%arg0: i32): '
             '%0 = "arith.addi"(%arg0) <{overflowFlags = '
             '#arith.overflow<none>}> : (i32) -> i32 '
             '"func.return"(%0) : (i32) -> () }) : () -> () }) '
             ': () -> ()'),
            ("discardable-attribute", "arith.addi %a, %a : i32",
             "arith.addi %a, %a {essence.note = 1 : i64} : i32",
             "accept", "unknown", "remedy",
             "ir.properties-vs-discardable",
             "Essence.Conformance: nonempty discardable channel is "
             "unknown, dialect verification opaque"),
            ("missing-terminator", "\n return %b : i32", "",
             "reject", "unknown", "opaque", "ods.native-traits",
             "unverified generic import; Terminator trait absence "
             "for the final operation is not established by its "
             "non-exact declaration, so terminator discipline is "
             "unknown rather than borrowed from upstream",
             '"builtin.module"() ({ "func.func"() <{function_type = '
             '(i32) -> i32, sym_name = "f"}> ({ ^bb0(%arg0: i32): '
             '%0 = "arith.addi"(%arg0, %arg0) <{overflowFlags = '
             '#arith.overflow<none>}> : (i32, i32) -> i32 }) '
             ': () -> () }) : () -> ()'),
        ],
    },
    "async": {
        "ledger": "dialect.Async",
        "valid": "module { func.func @f() {"
                 " %t = async.execute { async.yield }\n"
                 " async.await %t : !async.token\n return } }",
        "mutations": [
            ("await-non-token", "async.await %t : !async.token",
             "%a = arith.constant 1 : i32\n async.await %a : i32",
             "reject", "unknown", "opaque", "ods.cpred-leaves",
             "operand constraint is an opaque predicate leaf",
             '"builtin.module"() ({ "func.func"() <{function_type = '
             '() -> (), sym_name = "f"}> ({ '
             '%t = "async.execute"() <{operandSegmentSizes = '
             'array<i32: 0, 0>}> ({ "async.yield"() : () -> () }) '
             ': () -> !async.token '
             '%a = "arith.constant"() <{value = 1 : i32}> : () -> i32 '
             '"async.await"(%a) : (i32) -> () '
             '"func.return"() : () -> () }) : () -> () }) '
             ': () -> ()'),
        ],
    },
    "bufferization": {
        "ledger": "dialect.Bufferization",
        "valid": "module { func.func @f(%t: tensor<4xf32>)"
                 " -> memref<4xf32> {"
                 " %m = bufferization.to_buffer %t"
                 " : tensor<4xf32> to memref<4xf32>\n"
                 " return %m : memref<4xf32> } }",
        "mutations": [
            ("shape-mismatch",
             "-> memref<4xf32> {"
             " %m = bufferization.to_buffer %t"
             " : tensor<4xf32> to memref<4xf32>\n"
             " return %m : memref<4xf32>",
             "-> memref<8xf32> {"
             " %m = bufferization.to_buffer %t"
             " : tensor<4xf32> to memref<8xf32>\n"
             " return %m : memref<8xf32>",
             "reject", "unknown", "opaque", "dialect.Bufferization",
             "shape agreement is dialect verifier behavior, opaque",
             '"builtin.module"() ({ "func.func"() <{function_type = '
             '(tensor<4xf32>) -> memref<8xf32>, sym_name = "f"}> ({ '
             '^bb0(%arg0: tensor<4xf32>): '
             '%0 = "bufferization.to_buffer"(%arg0) '
             ': (tensor<4xf32>) -> memref<8xf32> '
             '"func.return"(%0) : (memref<8xf32>) -> () }) '
             ': () -> () }) : () -> ()'),
        ],
    },
    "complex": {
        "ledger": "dialect.Complex",
        "valid": "module { func.func @f(%a: complex<f32>)"
                 " -> complex<f32> {"
                 " %b = complex.add %a, %a : complex<f32>\n"
                 " return %b : complex<f32> } }",
        "mutations": [],
    },
    "cf": {
        "ledger": "dialect.ControlFlow",
        "valid": "module { func.func @f(%a: i32) -> i32 {"
                 " cf.br ^bb1(%a : i32)\n ^bb1(%b: i32):\n"
                 " return %b : i32 } }",
        "mutations": [
            ("successor-arg-count", "cf.br ^bb1(%a : i32)",
             "cf.br ^bb1(%a, %a : i32, i32)",
             "reject", "reject", "none",
             "ir.successor-operand-segmentation",
             "unverified generic import; successor operands are "
             "segmented from the declaration in the kernel, and "
             "the forwarded count disagrees with the target "
             "block arguments",
             '"builtin.module"() ({ "func.func"() <{function_type = '
             '(i32) -> i32, sym_name = "f"}> ({ ^bb0(%arg0: i32): '
             '"cf.br"(%arg0, %arg0)[^bb1] : (i32, i32) -> () '
             '^bb1(%0: i32): "func.return"(%0) : (i32) -> () }) '
             ': () -> () }) : () -> ()'),
            ("condition-type", "cf.br ^bb1(%a : i32)",
             "cf.cond_br %a, ^bb1(%a : i32), ^bb1(%a : i32)",
             "reject", "unknown", "opaque", "ods.cpred-leaves",
             "i1 condition constraint is an opaque predicate leaf",
             '"builtin.module"() ({ "func.func"() <{function_type = '
             '(i32) -> i32, sym_name = "f"}> ({ ^bb0(%arg0: i32): '
             '"cf.cond_br"(%arg0, %arg0, %arg0)[^bb1, ^bb1] '
             '<{operandSegmentSizes = array<i32: 1, 1, 1>}> '
             ': (i32, i32, i32) -> () '
             '^bb1(%0: i32): "func.return"(%0) : (i32) -> () }) '
             ': () -> () }) : () -> ()'),
            ("dominance-use", "cf.br ^bb1(%a : i32)",
             "%c = arith.constant true\n"
             " cf.cond_br %c, ^bb1(%a : i32), ^bb2\n"
             " ^bb2:\n cf.br ^bb1(%b : i32)",
             "reject", "unknown", "opaque",
             "syntax.generic-form-exchange",
             "unverified generic import; dominance/scope is a "
             "kernel judgment (Essence.Dominance) but the region "
             "kind is unknown without declaration evidence, so "
             "dominance is unknown rather than assumed SSACFG",
             '"builtin.module"() ({ "func.func"() <{function_type = '
             '(i32) -> i32, sym_name = "f"}> ({ ^bb0(%arg0: i32): '
             '%c = "arith.constant"() <{value = true}> : () -> i1 '
             '"cf.cond_br"(%c, %arg0)[^bb1, ^bb2] '
             '<{operandSegmentSizes = array<i32: 1, 1, 0>}> '
             ': (i1, i32) -> () '
             '^bb1(%b: i32): "func.return"(%b) : (i32) -> () '
             '^bb2: "cf.br"(%b)[^bb1] : (i32) -> () }) '
             ': () -> () }) : () -> ()'),
            ("unreachable-block", "return %b : i32 } }",
             "return %b : i32\n ^bb2:\n return %b : i32 } }",
             "accept", "unknown", "remedy", "ir.dominance-scope",
             "Essence.Dominance rejects unreachable blocks once region "
             "kind is known; exchange kind unknown keeps the computed "
             "verdict unknown, upstream vacuous relaxation not "
             "inherited"),
        ],
    },
    "dlti": {
        "ledger": "dialect.DLTI",
        "valid": "module attributes {dlti.dl_spec = #dlti.dl_spec<"
                 "#dlti.dl_entry<\"dlti.endianness\", \"little\">>} {"
                 " func.func @f() { return } }",
        "mutations": [],
    },
    "func": {
        "ledger": "dialect.Func",
        "valid": "module { func.func private @g(i32) -> i32\n"
                 " func.func @f(%a: i32) -> i32 {"
                 " %b = func.call @g(%a) : (i32) -> i32\n"
                 " return %b : i32 } }",
        "mutations": [
            ("call-missing-symbol", "func.call @g", "func.call @missing",
             "reject", "reject", "none", "ir.symbol-tables-visibility",
             "unverified generic import; symbol resolution is "
             "composed into the exchange verdict over the module "
             "symbol table, and the callee is missing from a "
             "complete table",
             '"builtin.module"() ({ '
             '"func.func"() <{function_type = (i32) -> i32, '
             'sym_name = "g", sym_visibility = "private"}> ({ }) '
             ': () -> () '
             '"func.func"() <{function_type = (i32) -> i32, '
             'sym_name = "f"}> ({ ^bb0(%arg0: i32): '
             '%0 = "func.call"(%arg0) <{callee = @missing}> '
             ': (i32) -> i32 '
             '"func.return"(%0) : (i32) -> () }) : () -> () }) '
             ': () -> ()'),
        ],
    },
    "index": {
        "ledger": "dialect.Index",
        "valid": "module { func.func @f(%a: i32) -> index {"
                 " %b = index.castu %a : i32 to index\n"
                 " return %b : index } }",
        "mutations": [],
    },
    "linalg": {
        "ledger": "dialect.Linalg",
        "valid": "module { func.func @f(%a: tensor<4xf32>,"
                 " %b: tensor<4xf32>) -> tensor<4xf32> {"
                 " %e = tensor.empty() : tensor<4xf32>\n"
                 " %r = linalg.generic {indexing_maps ="
                 " [affine_map<(d0) -> (d0)>, affine_map<(d0) -> (d0)>,"
                 " affine_map<(d0) -> (d0)>],"
                 " iterator_types = [\"parallel\"]}"
                 " ins(%a, %b : tensor<4xf32>, tensor<4xf32>)"
                 " outs(%e : tensor<4xf32>) {"
                 " ^bb0(%x: f32, %y: f32, %o: f32):"
                 " %s = arith.addf %x, %y : f32\n"
                 " linalg.yield %s : f32 } -> tensor<4xf32>\n"
                 " return %r : tensor<4xf32> } }",
        "mutations": [],
    },
    "math": {
        "ledger": "dialect.Math",
        "valid": "module { func.func @f(%a: f32) -> f32 {"
                 " %b = math.exp %a : f32\n return %b : f32 } }",
        "mutations": [
            ("operand-constraint", "%a: f32) -> f32 {"
             " %b = math.exp %a : f32\n return %b : f32",
             "%a: i32) -> i32 {"
             " %b = math.exp %a : i32\n return %b : i32",
             "reject", "unknown", "opaque", "ods.cpred-leaves",
             "floating-point operand constraint is an opaque leaf",
             '"builtin.module"() ({ "func.func"() <{function_type = '
             '(i32) -> i32, sym_name = "f"}> ({ ^bb0(%arg0: i32): '
             '%0 = "math.exp"(%arg0) <{fastmath = '
             '#arith.fastmath<none>}> : (i32) -> i32 '
             '"func.return"(%0) : (i32) -> () }) : () -> () }) '
             ': () -> ()'),
        ],
    },
    "memref": {
        "ledger": "dialect.MemRef",
        "valid": "module { func.func @f(%m: memref<4xf32>, %i: index)"
                 " -> f32 { %v = memref.load %m[%i] : memref<4xf32>\n"
                 " return %v : f32 } }",
        "mutations": [
            ("index-count", "memref<4xf32>, %i: index",
             "memref<4x4xf32>, %i: index",
             "reject", "unknown", "opaque", "dialect.MemRef",
             "index-count agreement is dialect verifier behavior; the "
             "mutation also leaves the load type stale, so upstream "
             "rejection is not isolated to one mechanism",
             '"builtin.module"() ({ "func.func"() <{function_type = '
             '(memref<4x4xf32>, index) -> f32, sym_name = "f"}> ({ '
             '^bb0(%arg0: memref<4x4xf32>, %arg1: index): '
             '%0 = "memref.load"(%arg0, %arg1) '
             ': (memref<4x4xf32>, index) -> f32 '
             '"func.return"(%0) : (f32) -> () }) : () -> () }) '
             ': () -> ()'),
        ],
    },
    "ml_program": {
        "ledger": "dialect.MLProgram",
        "valid": "module { ml_program.global private @g"
                 "(dense<1> : tensor<i32>) : tensor<i32>\n"
                 " func.func @f() -> tensor<i32> {"
                 " %v = ml_program.global_load @g : tensor<i32>\n"
                 " return %v : tensor<i32> } }",
        "mutations": [],
    },
    "ptr": {
        "ledger": "dialect.Ptr",
        "valid": "module { func.func @f"
                 "(%p: !ptr.ptr<#ptr.generic_space>)"
                 " -> !ptr.ptr<#ptr.generic_space> {"
                 " return %p : !ptr.ptr<#ptr.generic_space> } }",
        "mutations": [],
    },
    "scf": {
        "ledger": "dialect.SCF",
        "valid": "module { func.func @f(%c: i1, %a: i32) -> i32 {"
                 " %r = scf.if %c -> (i32) { scf.yield %a : i32 }"
                 " else { scf.yield %a : i32 }\n"
                 " return %r : i32 } }",
        "mutations": [
            ("yield-type-mismatch", "else { scf.yield %a : i32 }",
             "else { %b = arith.constant 1.0 : f32\n"
             " scf.yield %b : f32 }",
             "reject", "reject", "none",
             "ir.region-yield-result-typing",
             "unverified generic import; yield/result type "
             "agreement rejects in Essence.Yield",
             '"builtin.module"() ({ "func.func"() <{function_type = '
             '(i1, i32) -> i32, sym_name = "f"}> ({ '
             '^bb0(%arg0: i1, %arg1: i32): '
             '%0 = "scf.if"(%arg0) ({ '
             '"scf.yield"(%arg1) : (i32) -> () }, { '
             '%b = "arith.constant"() <{value = 1.000000e+00 : f32}> '
             ': () -> f32 '
             '"scf.yield"(%b) : (f32) -> () }) : (i1) -> i32 '
             '"func.return"(%0) : (i32) -> () }) : () -> () }) '
             ': () -> ()'),
        ],
    },
    "shape": {
        "ledger": "dialect.Shape",
        "valid": "module { func.func @f(%t: tensor<?xf32>) -> index {"
                 " %c = arith.constant 0 : index\n"
                 " %s = \"shape.dim\"(%t, %c)"
                 " : (tensor<?xf32>, index) -> index\n"
                 " return %s : index } }",
        "mutations": [],
    },
    "smt": {
        "ledger": "dialect.SMT",
        "valid": "module { func.func @f() {"
                 " %t = smt.constant true\n smt.assert %t\n"
                 " return } }",
        "mutations": [],
    },
    "tensor": {
        "ledger": "dialect.Tensor",
        "valid": "module { func.func @f(%t: tensor<4xf32>, %i: index)"
                 " -> f32 { %v = tensor.extract %t[%i]"
                 " : tensor<4xf32>\n return %v : f32 } }",
        "mutations": [
            ("result-type-use-mismatch", "-> f32 {", "-> i32 {",
             "reject", "reject", "none", "ir.callable-signature",
             "unverified generic import; function signature "
             "against return operand agreement is composed into "
             "the exchange verdict and rejects",
             '"builtin.module"() ({ "func.func"() <{function_type = '
             '(tensor<4xf32>, index) -> i32, sym_name = "f"}> ({ '
             '^bb0(%arg0: tensor<4xf32>, %arg1: index): '
             '%0 = "tensor.extract"(%arg0, %arg1) '
             ': (tensor<4xf32>, index) -> f32 '
             '"func.return"(%0) : (f32) -> () }) : () -> () }) '
             ': () -> ()'),
        ],
    },
    "ub": {
        "ledger": "dialect.UB",
        "valid": "module { func.func @f() -> i32 {"
                 " %p = ub.poison : i32\n return %p : i32 } }",
        "mutations": [
            ("result-type-use-mismatch", "-> i32 {", "-> f32 {",
             "reject", "reject", "none", "ir.callable-signature",
             "unverified generic import; function signature "
             "against return operand agreement is composed into "
             "the exchange verdict and rejects",
             '"builtin.module"() ({ "func.func"() <{function_type = '
             '() -> f32, sym_name = "f"}> ({ '
             '%0 = "ub.poison"() <{value = #ub.poison}> : () -> i32 '
             '"func.return"(%0) : (i32) -> () }) : () -> () }) '
             ': () -> ()'),
        ],
    },
    "vector": {
        "ledger": "dialect.Vector",
        "valid": "module { func.func @f(%a: vector<4xf32>)"
                 " -> vector<4xf32> {"
                 " %b = arith.addf %a, %a : vector<4xf32>\n"
                 " return %b : vector<4xf32> } }",
        "mutations": [],
    },
}


def in_scope_td_files(td_root: Path) -> tuple[list[str], list[str]]:
    """In-scope files to interpret, plus pass-declaration files.

    Pass management is `decision-needed` in `spec/SCOPE.md`; its
    declaration files are recorded as excluded by that decision, not
    interpreted and not counted as errors."""
    files, pass_files = [], []
    for sub in ("mlir/Dialect", "mlir/IR"):
        for path in sorted((td_root / sub).rglob("*.td")):
            rel = str(path.relative_to(td_root))
            if ingest.scope_of(rel) != "in-scope":
                continue
            if path.name.endswith("Passes.td"):
                pass_files.append(rel)
            else:
                files.append(rel)
    return files, pass_files


def generate_cases() -> list[dict]:
    cases = []
    for dialect, template in sorted(TEMPLATES.items()):
        cases.append({
            "case": f"{dialect}.valid", "dialect": dialect,
            "text": template["valid"], "upstream": "accept",
            "essence": "unknown", "class": "opaque",
            "ledger": template["ledger"],
            "basis": "declarations ingested; dialect C++ mechanisms "
                     "opaque, so Essence does not accept",
        })
        for mutation in template["mutations"]:
            (name, find, replace, upstream, essence, cls, ledger,
             basis) = mutation[:8]
            generic = mutation[8] if len(mutation) > 8 else None
            if find not in template["valid"]:
                raise ValueError(
                    f"{dialect}.{name}: mutation anchor absent from "
                    "template")
            cases.append({
                "case": f"{dialect}.{name}", "dialect": dialect,
                "text": template["valid"].replace(find, replace, 1),
                "upstream": upstream, "essence": essence, "class": cls,
                "ledger": ledger, "basis": basis, "generic": generic,
            })
    return cases


def oracle_verdict(text: str) -> str:
    import mlir.ir as ir

    with ir.Context() as ctx:
        ctx.allow_unregistered_dialects = True
        try:
            module = ir.Module.parse(text)
            return "accept" if module.operation.verify() else "reject"
        except Exception:
            return "reject"


def run_differential(ledger_entries: list[dict],
                     pinned_snapshot: str | None,
                     declarations: list[dict] | None = None) -> dict:
    ledger = {e["id"]: e for e in ledger_entries}
    errors = []

    # Coverage: every in-scope (fallback) dialect directory in the ledger
    # is generated or excluded with a recorded reason.
    in_scope_dirs = {
        e["id"].removeprefix("dialect.")
        for e in ledger_entries
        if e["id"].startswith("dialect.")
        and e["classification"] == "fallback"
    }
    covered = {NAMESPACE[d] for d in in_scope_dirs if d in NAMESPACE}
    uncovered = sorted(
        d for d in in_scope_dirs
        if d not in NAMESPACE and d not in EXCLUDED)
    if uncovered:
        errors.append(f"in-scope dialects without template or recorded "
                      f"exclusion: {uncovered}")
    phantom = sorted(set(TEMPLATES) - covered)
    if phantom:
        errors.append(f"templates for dialects not in scope: {phantom}")

    cases = generate_cases()
    detailed = [exchange.import_module_detailed(
        c.get("generic") or c["text"]) for c in cases]
    raws = [raw for raw, _failure in detailed]
    failures = [failure for _raw, failure in detailed]
    computed = exchange.kernel_verdicts(raws, declarations, failures)
    selection = exchange.select_declarations(declarations, raws)

    results = []
    for case, kernel in zip(cases, computed):
        entry = ledger.get(case["ledger"])
        if entry is None:
            errors.append(f"{case['case']}: ledger entry "
                          f"{case['ledger']} absent")
            continue
        if entry["classification"] not in CLASS_LEDGER[case["class"]]:
            errors.append(
                f"{case['case']}: class {case['class']} recorded "
                f"against {entry['classification']} entry "
                f"{case['ledger']}")
        observed = oracle_verdict(case["text"])
        if case.get("generic") and \
                oracle_verdict(case["generic"]) != case["upstream"]:
            errors.append(
                f"{case['case']}: generic form oracle verdict "
                f"!= recorded upstream {case['upstream']}; the two "
                "representations diverge")
        essence = kernel["essence"]
        if essence != case["essence"]:
            errors.append(
                f"{case['case']}: computed Essence verdict {essence} "
                f"!= recorded {case['essence']}")
        # An upstream verdict other than the recorded one is an
        # unclassified divergence: a defect until reclassified with
        # evidence, never silently re-recorded.
        defect = observed != case["upstream"] or case["class"] == "defect"
        accounted = (not defect and (observed, essence,
                                     case["class"]) in ACCOUNTED)
        if not accounted:
            errors.append(
                f"{case['case']}: unaccounted divergence upstream="
                f"{observed} essence={case['essence']} "
                f"class={case['class']}")
        results.append({
            "case": case["case"], "dialect": case["dialect"],
            "upstream": observed, "essence": essence,
            "exchangeUnknowns": kernel["exchangeUnknowns"],
            "class": "defect" if defect else case["class"],
            "ledger": case["ledger"], "basis": case["basis"],
            "accounted": accounted,
        })

    try:
        wheel = metadata.version("mlir-python-bindings")
    except metadata.PackageNotFoundError:
        wheel = None
    return {
        "oracleSource": "mlir-python-bindings wheel (mlir.ir "
                        "parse/verify)",
        "oracleWheelVersion": wheel,
        "pinnedSnapshot": pinned_snapshot,
        "oracleIsPinnedSnapshot": False,
        "provenance": "oracle agreement is mechanism-behavior evidence "
                      "at the wheel snapshot, not about the pinned "
                      "tree (research/PROVENANCE.md)",
        "declarationContext": {
            "supplied": declarations is not None,
            "source": "interpreted declarations over the pinned tree "
                      "(tools/interpret.py)" if declarations is not None
                      else "none supplied; empty context",
            "suppliedIdentities": selection["suppliedIdentities"],
            "conflictingIdentities":
                selection["conflictingIdentities"],
            "missingIdentities": selection["missingIdentities"],
            "notExactIdentities": selection["notExactIdentities"],
        },
        "dialectsCovered": sorted({r["dialect"] for r in results}),
        "dialectsExcluded": EXCLUDED,
        "byDialect": dict(Counter(r["dialect"] for r in results)),
        "byClass": dict(Counter(r["class"] for r in results)),
        "defects": [r["case"] for r in results
                    if r["class"] == "defect"],
        "unaccounted": [r["case"] for r in results
                        if not r["accounted"]],
        "errors": errors,
        "cases": results,
    }


def main(argv: list[str]) -> int:
    ledger_path = Path(argv[argv.index("--ledger") + 1]) \
        if "--ledger" in argv else \
        Path(__file__).parent.parent / "research/mechanisms.json"
    data = json.loads(ledger_path.read_text())
    declarations = None
    if "--td-root" in argv:
        import subprocess
        import tempfile
        td_root = Path(argv[argv.index("--td-root") + 1])
        files, _pass_files = in_scope_td_files(td_root)
        with tempfile.TemporaryDirectory() as tmp:
            schemas_path = str(Path(tmp) / "schemas.json")
            proc = subprocess.run(
                [sys.executable,
                 str(Path(__file__).parent / "interpret.py"),
                 str(td_root), *files, "--batch",
                 "--out", schemas_path],
                capture_output=True, text=True, timeout=1800)
            # Standalone-aborting files are a recorded ingestion
            # boundary (research/PROVENANCE.md): their declarations
            # are missing by name in the report, not a run failure.
            if not Path(schemas_path).exists():
                print(proc.stdout[-2000:], proc.stderr[-2000:],
                      file=sys.stderr)
                return 1
            declarations = json.loads(
                Path(schemas_path).read_text())["schemas"]
    report = run_differential(data["entries"], data.get("snapshot"),
                              declarations)
    print(json.dumps(report, indent=1, sort_keys=True))
    if "--out" in argv:
        Path(argv[argv.index("--out") + 1]).write_text(
            json.dumps(report, indent=1, sort_keys=True) + "\n")
    return 1 if report["errors"] or report["defects"] else 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
