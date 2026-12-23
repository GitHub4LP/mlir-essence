# Architecture baseline

This document records the starting architecture to validate. It is a set of design obligations, not a claim that the design is already proved.

## Layers

```text
L0 Source & inventory
L1 Term, sort & constraint semantics
L2 Declaration & schema
L3 Graph, boundary, environment & well-formedness
L4 Composition & schema derivation
L5 Morphism, τ, legality & materialization
L6 Engine / driver
L7 Import, export & oracle
L8 Diagnostics & API
```

- **L0** records upstream snapshot, source inventory, scope decisions, and coverage status. It does no inference.
- **L1** defines compile-time terms, sorts, variables, substitution, constraint formulas, and accept/reject/unknown denotation before any solver.
- **L2** interprets declarations as schemas and defines schema refinement/connectability.
- **L3** defines graphs with explicit boundary, symbol environment, context `C[·]`, and structural well-formedness judgments.
- **L4** derives schemas for graph-composed ops/functions and proves derivation against the unfolded graph.
- **L5** defines morphism judgments, first-class τ, legality, materialization, identity, and composition.
- **L6** executes matching, rewriting, conversion, and DCE under separately stated progress/failure semantics.
- **L7** ingests ODS/IR, exports generic form, reconciles inventory, and runs differential oracles.
- **L8** explains unknown sources, constraint conflicts, refinement failures, and coverage.

## Trusted kernel

The trusted kernel contains definitions and judgments, not the whole implementation:

- term/sort syntax;
- constraint denotation;
- declaration environment interface;
- graph topology, boundary, and context;
- schema and well-formedness judgments;
- morphism judgment and abstract τ relation;
- unknown identity, dependency, and propagation;
- checker soundness interfaces.

Algorithms live in a certified layer and connect through soundness/completeness theorems or certificates. Ingestion heuristics, driver strategy, and diagnostic presentation are untrusted unless separately certified.

In particular:

- a canonicalizer is not the constraint semantics;
- a matcher is not the morphism definition;
- a greedy driver is not rewrite legality;
- an import status report is not an import-fidelity proof.

## Concepts to re-derive, not copy

The predecessor repository established useful concepts — open terms, term/integer/range variables, argument-bound three-valued opaque predicates, native/composite schema sharing, principal signatures, mechanism synthesis, and refinement queries. Their exact forms must be re-derived from the official mechanism inventory:

- Open terms need sorts/categories, typed identities, registry validation, and stable serialization; string names alone are not enough.
- Constraint vocabulary must distinguish core logic, derived predicates, and dialect-specific residuals, with an extension discipline. A “closed vocabulary” that grows ad hoc primitives is not closed.
- Principal derivation must separate the exact residual formula, port projections, and mechanism summary. Only the first may claim exactness without further proof.
- Mechanism families are projection views over an open trait/interface space, not an ontology. Mechanism values need must/may/unknown, declared/derived, and exact/conservative distinctions; booleans alone swallow unknown.
- Structural laws are grouped by judgment, not by inherited numbering.
- Environment is first-class. Schemas record symbol/data-layout/interface requirements and provisions; resolution happens in an environment.

## Design risks and falsification conditions

1. **Constraint language insufficiency.** If official mechanisms repeatedly require ad hoc primitives that break canonicalization or refinement, the language must become explicitly layered rather than nominally closed.
2. **No stable principal form.** If residual formulas have no stable equivalence class under disjunction, nonlinear relations, and opaque residuals, “principal” must be weakened and projections labeled as views.
3. **Mechanism synthesis only conservative.** If effects, symbols, or interfaces cannot be exact at composite boundaries, summaries must say so and not borrow exactness from the constraint formula.
4. **Morphism unification only nominal.** If abstraction, rewrite, and conversion need incompatible judgments, keep a shared outer structure with explicitly parameterized kinds and obligations.
5. **Opaque dependencies not local.** If upstream verifiers depend on whole-op, environment, or data-layout context, dependency scope must widen and locality must be audited per source class.
6. **Inventory not enumerable.** If part of the declaration space cannot be mechanically enumerated, that blindness is itself a coverage unknown; zero silent drops must not be claimed.
7. **Driver debt.** If engine features require kernel special cases before τ and morphism semantics are fixed, driver work stops until the judgment layer catches up.
