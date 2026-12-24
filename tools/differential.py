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
and region kinds; missing declarations, declaration-axis inexactness,
and unmodeled bodies are separate named unknowns that block
unqualified acceptance, and conflicting duplicate declarations
are excluded and named rather than chosen between. Judging a
wheel-imported graph against pinned declarations is well-defined —
acceptance would mean conformance to the pinned declarations — and
the report states both snapshots rather than identifying them. The
declaration-scoped verdict is reported beside the unqualified one; it
drops only body-axis unknowns and never counts as upstream agreement.
The recorded Essence verdict is the expected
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
import re
import sys
from collections import Counter
from importlib import metadata
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import exchange  # noqa: E402
import ingest  # noqa: E402
import linalg_yaml  # noqa: E402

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

# Per-dialect templates. `valid` is a module upstream accepts. Essence
# accepts the valid cases in ACCEPTED_VALID, whose operations carry no
# WF-blocking unmodeled body; the rest stay `unknown` at the dialect's
# opaque boundary, an accounted `opaque` divergence, never agreement.
# Each mutation is
# (name, find, replace, upstream, essence, class, ledger id, basis) and
# generates one further case from the valid template; a mutation
# upstream rejects additionally carries the generic form of the same
# module as a ninth element, imported unverified for the Essence
# verdict and oracle-checked against the recorded upstream verdict.
ACCEPTED_VALID = frozenset({
    "arith", "bufferization", "builtin", "cf", "complex", "dlti",
    "index", "math", "ptr", "smt", "ub", "vector",
})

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
             "reject", "reject", "none", "ir.terminator-discipline",
             "unverified generic import; complete trait capture "
             "establishes Terminator absence for the final "
             "operation, so terminator discipline rejects",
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
             "reject", "reject", "none", "ods.term-predicates",
             "operand class constraint compiles to a term predicate",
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
             "reject", "reject", "none", "ods.types-match-with",
             "typesMatchAfterBufferization compiles to a shape and "
             "element agreement obligation over the named slots",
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
             "reject", "reject", "none", "ods.term-predicates",
             "i1 condition constraint compiles to a term predicate",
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
             "reject", "reject", "none",
             "ir.dominance-scope",
             "unverified generic import; region kind is SSACFG by "
             "declaration evidence (complete closed trait list, no "
             "RegionKindInterface), so dominance/scope rejects in "
             "the kernel",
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
             "accept", "reject", "remedy", "ir.dominance-scope",
             "Essence.Dominance rejects unreachable blocks; region "
             "kind is SSACFG by declaration evidence, upstream "
             "vacuous relaxation not inherited"),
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
        # Named structured instance: generated declaration supplied,
        # segment sizes determine the two variadic bindings, and the
        # memoized indexing maps equal the derived maps, so the
        # declaration-scoped verdict accepts while the unqualified
        # verdict stays unknown at body-axis boundaries. The
        # memoized-mismatch variant carries a cache that disagrees
        # with the derivation; both verdicts reject.
        "extra": [
            {"name": "named-conv",
             "text": "module { func.func @f("
                     "%in: tensor<1x5x5x1xf32>, "
                     "%k: tensor<1x3x3x1xf32>, "
                     "%out: tensor<1x3x3x1xf32>) "
                     "-> tensor<1x3x3x1xf32> {"
                     " %r = linalg.conv_2d_nhwc_fhwc "
                     "ins(%in, %k : tensor<1x5x5x1xf32>, "
                     "tensor<1x3x3x1xf32>) "
                     "outs(%out : tensor<1x3x3x1xf32>) "
                     "-> tensor<1x3x3x1xf32>\n"
                     " return %r : tensor<1x3x3x1xf32> } }",
             "upstream": "accept", "essence": "unknown",
             "declarationEssence": "accept", "class": "opaque",
             "ledger": "dialect.Linalg",
             "basis": "generated declaration supplied with template "
                      "DPS init evidence; segment "
                      "sizes bind the variadic slots and memoized "
                      "maps match the derivation, so the "
                      "declaration-scoped verdict accepts; body "
                      "mechanisms remain opaque"},
            {"name": "named-conv-memoized-mismatch",
             "text": "#map = affine_map<(d0, d1, d2, d3, d4, d5, d6)"
                     " -> (d0, d1, d2, d6)>\n"
                     "#map1 = affine_map<(d0, d1, d2, d3, d4, d5, d6)"
                     " -> (d3, d4, d5, d6)>\n"
                     "#map2 = affine_map<(d0, d1, d2, d3, d4, d5, d6)"
                     " -> (d0, d1, d2, d3)>\n"
                     '"builtin.module"() ({\n'
                     '  "func.func"() <{function_type = '
                     "(tensor<1x5x5x1xf32>, tensor<1x3x3x1xf32>, "
                     "tensor<1x3x3x1xf32>) -> tensor<1x3x3x1xf32>, "
                     'sym_name = "f"}> ({\n'
                     "  ^bb0(%arg0: tensor<1x5x5x1xf32>, "
                     "%arg1: tensor<1x3x3x1xf32>, "
                     "%arg2: tensor<1x3x3x1xf32>):\n"
                     '    %0 = "linalg.conv_2d_nhwc_fhwc"'
                     "(%arg0, %arg1, %arg2) "
                     "<{operandSegmentSizes = array<i32: 2, 1>}> ({\n"
                     "    ^bb0(%arg3: f32, %arg4: f32, %arg5: f32):\n"
                     '      %1 = "arith.mulf"(%arg3, %arg4) '
                     "<{fastmath = #arith.fastmath<none>}> "
                     ": (f32, f32) -> f32\n"
                     '      %2 = "arith.addf"(%arg5, %1) '
                     "<{fastmath = #arith.fastmath<none>}> "
                     ": (f32, f32) -> f32\n"
                     '      "linalg.yield"(%2) : (f32) -> ()\n'
                     "    }) {linalg.memoized_indexing_maps = "
                     "[#map, #map1, #map2]} : "
                     "(tensor<1x5x5x1xf32>, tensor<1x3x3x1xf32>, "
                     "tensor<1x3x3x1xf32>) -> tensor<1x3x3x1xf32>\n"
                     '    "func.return"(%0) '
                     ": (tensor<1x3x3x1xf32>) -> ()\n"
                     "  }) : () -> ()\n"
                     "}) : () -> ()\n",
             "upstream": "reject", "essence": "reject",
             "declarationEssence": "reject", "class": "none",
             "ledger": "ir.properties-vs-discardable",
             "basis": "memoized indexing maps disagree with the "
                      "maps derived from the declaration and "
                      "index attributes"},
            {"name": "named-matmul",
             "text": "module { func.func @f(%a: tensor<2x3xf32>,"
                     " %b: tensor<3x4xf32>, %c: tensor<2x4xf32>)"
                     " -> tensor<2x4xf32> {"
                     " %r = linalg.matmul ins(%a, %b :"
                     " tensor<2x3xf32>, tensor<3x4xf32>)"
                     " outs(%c : tensor<2x4xf32>)"
                     " -> tensor<2x4xf32>\n"
                     " return %r : tensor<2x4xf32> } }",
             "upstream": "accept", "essence": "unknown",
             "declarationEssence": "accept", "class": "opaque",
             "ledger": "dialect.Linalg",
             "basis": "handwritten declaration supplied; indexing"
                      " maps without an iterator-types attribute"
                      " are present semantics, so the"
                      " declaration-scoped verdict accepts; body"
                      " mechanisms remain opaque"},
            {"name": "named-batch-matmul",
             "text": "module { func.func @f(%a: tensor<2x2x3xf32>,"
                     " %b: tensor<2x3x4xf32>,"
                     " %c: tensor<2x2x4xf32>)"
                     " -> tensor<2x2x4xf32> {"
                     " %r = linalg.batch_matmul ins(%a, %b :"
                     " tensor<2x2x3xf32>, tensor<2x3x4xf32>)"
                     " outs(%c : tensor<2x2x4xf32>)"
                     " -> tensor<2x2x4xf32>\n"
                     " return %r : tensor<2x2x4xf32> } }",
             "upstream": "accept", "essence": "unknown",
             "declarationEssence": "accept", "class": "opaque",
             "ledger": "dialect.Linalg",
             "basis": "handwritten declaration supplied; the"
                      " declaration-scoped verdict accepts and"
                      " body mechanisms remain opaque"},
            {"name": "named-pooling-nhwc-max",
             "text": "module { func.func @f("
                     "%a: tensor<1x5x5x1xf32>, %k: tensor<3x3xf32>,"
                     " %c: tensor<1x3x3x1xf32>)"
                     " -> tensor<1x3x3x1xf32> {"
                     " %r = linalg.pooling_nhwc_max"
                     " {strides = dense<1> : tensor<2xi64>,"
                     " dilations = dense<1> : tensor<2xi64>}"
                     " ins(%a, %k : tensor<1x5x5x1xf32>,"
                     " tensor<3x3xf32>)"
                     " outs(%c : tensor<1x3x3x1xf32>)"
                     " -> tensor<1x3x3x1xf32>\n"
                     " return %r : tensor<1x3x3x1xf32> } }",
             "upstream": "accept", "essence": "unknown",
             "declarationEssence": "accept", "class": "opaque",
             "ledger": "dialect.Linalg",
             "basis": "generated declaration supplied with template "
                      "DPS init evidence; index"
                      " attributes and segment sizes bind, so the"
                      " declaration-scoped verdict accepts; body"
                      " mechanisms remain opaque"},
            {"name": "named-pooling-nchw-sum",
             "text": "module { func.func @f("
                     "%a: tensor<1x1x5x5xf32>, %k: tensor<3x3xf32>,"
                     " %c: tensor<1x1x3x3xf32>)"
                     " -> tensor<1x1x3x3xf32> {"
                     " %r = linalg.pooling_nchw_sum"
                     " {strides = dense<1> : tensor<2xi64>,"
                     " dilations = dense<1> : tensor<2xi64>}"
                     " ins(%a, %k : tensor<1x1x5x5xf32>,"
                     " tensor<3x3xf32>)"
                     " outs(%c : tensor<1x1x3x3xf32>)"
                     " -> tensor<1x1x3x3xf32>\n"
                     " return %r : tensor<1x1x3x3xf32> } }",
             "upstream": "accept", "essence": "unknown",
             "declarationEssence": "accept", "class": "opaque",
             "ledger": "dialect.Linalg",
             "basis": "generated declaration supplied with template "
                      "DPS init evidence; the"
                      " declaration-scoped verdict accepts and"
                      " body mechanisms remain opaque"},
            {"name": "named-fill",
             "text": "module { func.func @f(%a: f32,"
                     " %c: tensor<4xf32>) -> tensor<4xf32> {"
                     " %r = linalg.fill ins(%a : f32)"
                     " outs(%c : tensor<4xf32>)"
                     " -> tensor<4xf32>\n"
                     " return %r : tensor<4xf32> } }",
             "upstream": "accept", "essence": "unknown",
             "declarationEssence": "accept", "class": "opaque",
             "ledger": "dialect.Linalg",
             "basis": "generated declaration supplied with template "
                      "DPS init evidence; declared"
                      " segment sizes bind the scalar input and"
                      " shaped output runs, so the"
                      " declaration-scoped verdict accepts; body"
                      " mechanisms remain opaque"},
            {"name": "named-softmax",
             "text": "module { func.func @f(%a: tensor<2x4xf32>,"
                     " %c: tensor<2x4xf32>) -> tensor<2x4xf32> {"
                     " %r = linalg.softmax dimension(1)"
                     " ins(%a : tensor<2x4xf32>)"
                     " outs(%c : tensor<2x4xf32>)"
                     " -> tensor<2x4xf32>\n"
                     " return %r : tensor<2x4xf32> } }",
             "upstream": "accept", "essence": "unknown",
             "declarationEssence": "accept", "class": "opaque",
             "ledger": "dialect.Linalg",
             "basis": "handwritten declaration supplied; the"
                      " element-type predicate trait compiles to"
                      " a decided operand obligation, so the"
                      " declaration-scoped verdict accepts; body"
                      " mechanisms remain opaque"},
        ],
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
             "reject", "reject", "none", "ods.term-predicates",
             "floating-point operand constraint compiles to a term "
             "predicate",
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


def in_scope_td_files(td_root: Path) -> tuple[list[str], list[dict]]:
    """In-scope files to interpret, plus recorded exclusions.

    Pass management is `decision-needed` in `spec/SCOPE.md`; its
    declaration files are excluded by that decision. An umbrella
    file that only includes other declaration files declares
    nothing itself; interpreting it would duplicate every included
    declaration, so it is excluded and its includes are interpreted
    directly. Exclusions are named with reasons, never silent."""
    files, excluded = [], []
    for sub in ("mlir/Dialect", "mlir/IR"):
        for path in sorted((td_root / sub).rglob("*.td")):
            rel = str(path.relative_to(td_root))
            if ingest.scope_of(rel) != "in-scope":
                continue
            if path.name.endswith("Passes.td"):
                excluded.append({"source": rel,
                                 "reason": "pass-management-decision-needed"})
                continue
            text = path.read_text(errors="replace")
            if not re.search(r"^\s*(def|class)\s", text, re.MULTILINE) \
                    and re.search(r'^\s*include\s+"', text, re.MULTILINE):
                excluded.append({"source": rel,
                                 "reason": "umbrella-include-only"})
                continue
            files.append(rel)
    return files, excluded


def generate_cases() -> list[dict]:
    cases = []
    for dialect, template in sorted(TEMPLATES.items()):
        accepted = dialect in ACCEPTED_VALID
        cases.append({
            "case": f"{dialect}.valid", "dialect": dialect,
            "text": template["valid"], "upstream": "accept",
            "essence": "accept" if accepted else "unknown",
            "class": "none" if accepted else "opaque",
            "ledger": ("ir.verifier-floor" if accepted
                       else template["ledger"]),
            "basis": ("kernel WF and symbol judgments accept; "
                      "remaining unmodeled bodies are non-WF scope"
                      if accepted else
                      "declarations ingested; dialect C++ mechanisms "
                      "opaque, so Essence does not accept"),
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
        for extra in template.get("extra", []):
            cases.append({
                "case": f"{dialect}.{extra['name']}",
                "dialect": dialect, "text": extra["text"],
                "upstream": extra["upstream"],
                "essence": extra["essence"], "class": extra["class"],
                "ledger": extra["ledger"], "basis": extra["basis"],
                "generic": extra.get("generic"),
                "declarationEssence": extra.get("declarationEssence"),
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
        if case.get("declarationEssence") is not None and \
                kernel["declarationEssence"] != \
                case["declarationEssence"]:
            errors.append(
                f"{case['case']}: computed declaration-scoped "
                f"verdict {kernel['declarationEssence']} != recorded "
                f"{case['declarationEssence']}")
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
            "declarationEssence": kernel["declarationEssence"],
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
            "declarationInexactIdentities":
                selection["declarationInexactIdentities"],
            "bodyNotModeledIdentities":
                selection["bodyNotModeledIdentities"],
            "wfBodyNotModeledIdentities":
                selection["wfBodyNotModeledIdentities"],
            "nonWfBodyNotModeledIdentities":
                selection["nonWfBodyNotModeledIdentities"],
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
            declarations, _overlap = \
                linalg_yaml.merge_generated(declarations, td_root)
    report = run_differential(data["entries"], data.get("snapshot"),
                              declarations)
    print(json.dumps(report, indent=1, sort_keys=True))
    if "--out" in argv:
        Path(argv[argv.index("--out") + 1]).write_text(
            json.dumps(report, indent=1, sort_keys=True) + "\n")
    return 1 if report["errors"] or report["defects"] else 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
