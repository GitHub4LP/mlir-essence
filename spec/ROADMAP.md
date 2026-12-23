# Roadmap

Milestones are ordered by dependency, not by feature breadth. A later milestone does not compensate for an earlier ledger or judgment that is missing.

## M0 — Charter and ledgers

- Fix scope rules and boundary-dialect decisions.
- Pin upstream snapshot and record `.td`/tool provenance.
- Build the official mechanism inventory from LangRef, ODS, interfaces, transforms/conversion headers, and verifier sources.
- Define `exact` / `opaque` / `fallback` / `out_of_scope` and the guarantee ledger format.

Acceptance: every coverage claim points to inventory entries; no completeness claim rests on dialect/op counts.

## M1 — Minimal semantic kernel

- Term/sort syntax and constraint denotation.
- Declaration environment, graph/boundary/context, schema and WF judgments.
- Unknown identity, dependency scope, and per-judgment propagation.

Acceptance: native declarations, composite boundaries, symbol requirements, and opaque residuals are expressible without solver or driver concepts.

## M2 — Declaration ingestion and reconciliation

- Mechanical source inventory for ops, types, attrs, traits, interfaces, properties, and verifier hooks.
- Declaration-to-schema interpretation.
- Bidirectional reconciliation between source inventory and model/opaque/fallback ledgers.
- Differential oracle sampling against upstream verifier.

Acceptance: silent drops are computed as an inventory difference, never hard-coded or self-reported.

## M3 — Composition and principal derivation

- Graph-composed ops/functions, abstraction/inlining, capture and symbol/effect boundary accounting.
- Exact residual formula, port projections, and mechanism summary as separate results.
- Refinement and connectability judgments.

Acceptance: composite and unfolded graph agree on accept/reject/unknown by theorem; mechanism summaries do not claim exactness they have not proved.

## M4 — τ and morphism judgment

- First-class boundary correspondence τ with identity and composition.
- Legality, materialization, cast introduction/elimination, and unknown propagation.
- Refinement square relating source/target derivation under τ.
- Explicit distinction among abstraction, rewrite/lowering, and conversion.

Acceptance: conversion legality is defined without driver special cases, and τ flows through schema, checker, and materialization obligations.

## M5 — Engines and drivers

- Matcher, greedy rewrite, conversion driver, DCE/canonicalization.
- Candidate enumeration, backtracking, fuel, blocked/partial/converged, rollback, and cast-residue reporting.

Acceptance: each engine states which of soundness, progress, completeness, termination, and cast-freedom it proves; blocked work is never reported as converged.

## M6 — Breadth and remedy

- Wider dialect/interface coverage through inventory-driven additions.
- Open interface/external-model registration with non-interference laws.
- Structured diagnostics for unknown source, constraint conflict, and transformation failure.
- Systematic differential testing against upstream.

Acceptance: adding a dialect does not change kernel concepts; adding a mechanism updates inventory, unknown ledger, and guarantee ledger together.
