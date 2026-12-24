# Requirements

## 1. Goal

Build a complete, faithful, and principled formal model of the essence of MLIR at the builtin-and-above level, so MLIR ops, functions, and graph transformations can be composed and reasoned about with mathematical confidence.

“Complete” does not mean a dialect or op count. It means:

1. every in-scope official mechanism has a model counterpart or an explicit unknown;
2. every in-scope upstream declaration is classified on two axes — declaration-exact (faithful capture, hook/interface existence as axiomatic input) and body-modeled (bodies behind declared names modeled) — with the derived `exact` / `opaque` / `fallback` / `out_of_scope` classification and source-side reconciliation; neither axis substitutes for the other;
3. native ops, graph-composed custom ops, functions, and modules compose under the same laws;
4. schema derivation from a graph is precise and provable;
5. Graph-to-Graph transformations share one morphism structure with explicit boundary, legality, materialization, and failure semantics;
6. unknown information propagates visibly and can be traced to its source.

“Surpass or remedy official MLIR” must also be checkable. Candidate improvements are principal signatures, certified refinement and connectability, three-valued unknown accounting, open interface registration, unified morphisms, source-side coverage reconciliation, and structured diagnostics. Merely mirroring an official mechanism is not an improvement claim.

## 2. Scope boundaries

Never do:

1. **No UI / visual frontend / HCI.**
2. **No low-level targets.** Stop at MLIR builtin and upstream high/mid-level dialects and above. Do not model the LLVM dialect, machine codegen, JIT execution, or hardware backends.
3. **Do not prove upstream declarations.** ODS constraints, traits, interfaces, memory effects, speculatability, and similar upstream declarations are axiomatic inputs with provenance. Prove composition and transformation laws relative to them.
4. **No per-op execution semantics.** Do not define bitvector/tensor operational semantics op by op, and do not claim runtime value equivalence for rewrite or conversion.
5. **No duplicate semantic authority.** The formal kernel defines semantics once. Ingestion, oracle, CLI, and driver layers must not silently reimplement modeling or solving logic.
6. **Do not start the Mathematical AI Operating Environment here.** It is a future goal and must not pull UI, natural-language, symbolic-computation, or execution-environment requirements into this repository.

Dialect scope is defined by rule, not by an unexamined name list. Core and high/mid-level mechanisms are in scope; low-level and hardware dialects are out. Meta dialects (`transform`, `pdl`, `irdl`) and boundary dialects (GPU, OpenMP/OpenACC, MPI, quantization, sparse tensor, TOSA, and similar) require explicit scope decisions recorded in the scope ledger.

## 3. Core distinctions

The model must not conflate:

```text
Declaration  ≠  Schema  ≠  Definition
Principal formula  ≠  Mechanism summary
Morphism judgment  ≠  Driver behavior
Import audit  ≠  Import-fidelity proof
Unknown  ≠  False, legal, pure, or exact
```

- A **declaration** is an axiomatic input from upstream MLIR or from a user-declared primitive.
- A **definition** is a graph with a boundary, from which a schema is derived.
- A **schema** characterizes boundary ports, constraints, and mechanism requirements/provisions.
- Native and composite ops share a schema interface at use sites, but not provenance or authority: a native schema is trusted from its declaration; a composite schema is justified by derivation.
- A function or module is not merely an ordinary op: symbol environment, callable signature, visibility, and region structure are part of its meaning in the model.

## 4. Graph-to-Graph algebra

All transformations are organized around Graph-to-Graph morphisms, without erasing their differences:

- **Op ↔ Graph**: abstraction and hygienic inlining; schema equivalence is the goal.
- **Graph → Graph**: rewrite, canonicalization, DCE, fusion/fission under the same boundary; the result must refine the source under stated static laws and preserve outer-context validity.
- **Graph →τ Graph**: dialect/type conversion where τ changes boundary ports/types and legality/materialization obligations apply.

τ is a first-class boundary correspondence, not an arity tuple or a side table. It must connect source boundary domains, target boundary domains, 1:1 / 1:N / 0:1 correspondence, property transformation, region/block/successor correspondence, symbol/callable co-conversion, legality, materialization, cast introduction/elimination, and unknown propagation. It must support identity and composition and reduce to ordinary rewrite when τ is identity.

A morphism judgment is defined before any driver. Drivers must separately state soundness, progress, completeness, termination, cast-freedom, and failure/report semantics. A blocked or partially converted result must never be reported as converged or fully converted.

## 5. Unknown and opaque boundary

Unknown is a first-class result. At minimum distinguish:

- unmodeled mechanism;
- opaque upstream predicate or verifier;
- undecided constraint problem;
- missing declaration;
- version drift;
- missing materialization.

An opaque predicate carries its source identity, upstream snapshot, dependency scope, argument binding, and provenance. Locality is a claim to audit, not an assumption to hide. Unknown propagation is defined per judgment: unknown is not well-formed, legal, pure, deletable, or exact by default.

The goal is not zero opaque. ODS contains C++ predicates, trait/interface bodies, and verifier code that declarations alone do not fully specify. The goal is that every unknown is explicit, localized as far as evidence allows, and reconcilable against a source-side inventory.

## 6. Guarantee boundaries

Four evidence kinds must not substitute for one another:

| Evidence | Establishes | Does not establish |
|---|---|---|
| Formal theorem | Model-internal law | Ingestion fidelity or upstream correctness |
| Inventory reconciliation | Coverage accounting | Semantic correctness |
| Differential oracle | Sampled agreement with upstream verifier | Complete equivalence |
| Executable tests | Engine behavior on samples | Progress or completeness |

Required discipline:

- zero `sorryAx` and no custom axioms in the trusted kernel;
- every theorem labeled by guarantee tier;
- every exactness claim, per axis, traceable to source inventory;
- every `unknown` traceable to a source item or a stated undecided problem;
- upstream snapshot, `.td` source, ingestion-tool versions, and formal toolchain pinned and recorded;
- no unqualified “complete”, “faithful”, or “verified” claim in documentation;
- counterexamples and failure cases are specification tests, not afterthoughts.
