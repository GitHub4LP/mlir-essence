# Research baseline

Date: 2026-12-23. Static research only; no new code was built for this baseline.

## Predecessor repository: what the path established

The predecessor, `GitHub4LP/mlir-visual-frontend`, reached an MLIR Essence metamodel through several distinct phases:

1. per-op equivalence and C++-verify rules, where symbolic/unbounded-rank exactness emerged as the real problem;
2. a unified metamodel with ODS auto-import, initially split between Python and Lean;
3. Lean certification, IRDL experiments, and numeric/tiling specializations;
4. core-mechanism modeling mixed with editing surface, incremental workspace, and “zero opaque” goals;
5. Essence v1: a single Lean semantic authority, thin ODS/IR ingestion, native/composite schema sharing, principal signatures, and refinement;
6. rapid Graph-morphism and executable-driver expansion.

The current reachable history is a rewritten/squashed Essence-stage history (9 commits, HEAD `792d909` at research time); earlier work survives partly in local unreachable objects and research records. The first reachable commit already introduces about 14.6k lines, so reachable history alone is not the full path.

Established and worth inheriting:

- single semantic authority; ingestion/oracle layers do not duplicate solving;
- open compile-time terms instead of hard-coded dialect enumerations;
- term/integer/range constraint variables for symbolic shapes and variadic structure;
- argument-bound three-valued opaque predicates;
- native and graph-composed ops sharing a schema interface;
- principal-signature derivation and certified refinement/connectability;
- affine algebra and explicit guarantee boundaries.

Not established, despite strong documentation language:

- τ as a single first-class object through checker, driver, and materializer;
- source-side inventory reconciliation proving zero silent drops;
- driver progress, completeness, confluence, or cast-freedom;
- complete official-mechanism coverage;
- reproducible upstream/toolchain snapshots;
- import fidelity as a theorem rather than audit plus differential tests.

Historical paths not to repeat: visual/editing surface, dual Python/Lean semantic authorities, per-op certification, numeric specializations, IRDL as core, incremental workspace before core semantics, zero-gap/zero-opaque slogans, and driver/session/CLI expansion before morphism semantics.

Coverage note: predecessor README, requirements, Essence specification, theorem index, and core Term/IR/Morphism/import-audit code were read in depth; Unify/Query/Interface proof bodies and most tests were mechanically inventoried rather than read line by line. The last independently full-checked predecessor state in prior research was `3494108`; HEAD `792d909` was not rebuilt for this baseline.

## Reference system: roles and limits

| Reference | Role for `mlir-essence` | Limit |
|---|---|---|
| Official MLIR | Source inventory and mechanism ground truth: LangRef, ODS, interfaces, PatternRewriter, DialectConversion, IRDL | No complete formal specification; documentation and C++ verifier diverge |
| eudsl | Ingestion candidate through direct TableGen/ODS bindings; oracle supply through MLIR Python bindings | Alpha API, version coupling, and unbound classes including `PropConstraint`, `DialectInterface`, `ConstantProp` |
| xDSL | Second checklist for constraint vocabulary, PyRDL declaration space, traits, and differential corpora | Hand-written dialects, mutable IR, no principal signature/proof layer, no unified conversion framework |
| rattle | Trust-ledger discipline: guarantees, trusted base, known holes, axiom reporting | Single-language/single-target operational-semantics system; not a mechanism source |
| VeIR | Contrast for imperative MLIR mirroring, verifier exceptions, and obligation-bundle shape | Closed registry, mutable pointer IR, operational semantics; not an architecture template and not a current requirement |
| Earlier Lean/MLIR projects | Bookkeeping, fail-closed exchange, signature-as-data history | No ODS generation or symbolic mechanism coverage; historical对照 only |
| modular | Possible parameterization/scale question | Local evidence insufficient; not a requirements source |

Reference notes were tied to older studied HEADs while several clones have since advanced. Their conclusions are therefore starting hypotheses, not current-upstream facts. In particular, dialect/op/transform counts from older notes must be recomputed before use, and any earlier inference that Essence needs an operational-semantics layer is superseded by the current requirements.

## Starting judgment

The predecessor proved that the Essence direction has real content: symbolic constraints, opaque accounting, composite derivation, and refinement are not obtainable from a plain MLIR mirror. It also showed the main failure mode: implementation breadth outrunning concept definitions, especially τ, coverage accounting, and driver semantics.

This repository therefore starts with ledgers and judgments before engines:

1. scope ledger;
2. mechanism inventory;
3. guarantee ledger;
4. morphism ledger.

Success is not another MLIR implementation and not an op count. It is a model whose coverage can be reconciled, whose composition laws can be proved, and whose unknown parts cannot disappear.
