# mlir-essence

A verifiable metamodel of MLIR's design and mechanisms at the builtin-and-above level.

`mlir-essence` models MLIR declarations, graph composition, schema derivation, and Graph-to-Graph transformations with mathematical confidence. Upstream MLIR declarations are axiomatic inputs: this project does not prove that upstream declarations are correct, and it does not define per-op execution semantics. What must withstand verification is the modeling itself — composition, derivation, refinement, and transformation laws relative to those declarations.

The aim is not to mirror MLIR's C++ implementation. It is to cover MLIR's official design and mechanisms, make unknown or unmodeled parts explicit and auditable, and remedy gaps in the official design where a unified model can do better: principal signatures for graph-composed ops and functions, certified refinement, open interfaces, and a unified Graph-to-Graph morphism algebra.

## Scope

In scope:

- MLIR builtin and upstream high/mid-level dialects and above;
- ODS declarations, traits, interfaces, properties, regions, symbols, effects, and conversion mechanisms;
- custom ops and functions composed from existing op graphs;
- rewrite, lowering, canonicalization, DCE, and dialect/type conversion as Graph-to-Graph morphisms;
- explicit `exact` / `opaque` / `fallback` / `out_of_scope` accounting for upstream declarations.

Out of scope:

- UI or visual frontend;
- LLVM dialect, machine code, JIT, and hardware backends;
- proving upstream MLIR declarations correct;
- per-op operational semantics and runtime value equivalence;
- the future Mathematical AI Operating Environment.

## Status

This repository starts from a requirements and research baseline, not from copied code. See:

- [`spec/REQUIREMENTS.md`](spec/REQUIREMENTS.md) — goal, guardrails, and guarantee boundaries;
- [`spec/ARCHITECTURE.md`](spec/ARCHITECTURE.md) — concept layers and design decisions to validate;
- [`research/BASELINE.md`](research/BASELINE.md) — what the predecessor repository and reference system established, and what they did not;
- [`spec/ROADMAP.md`](spec/ROADMAP.md) — milestone order and acceptance criteria.
