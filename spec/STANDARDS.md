# Standards

These standards govern every modeling and implementation step. A step that
cannot meet its standard does not proceed; the gap is recorded instead.

## 1. Evidence standard

- Official MLIR is the ground truth for mechanisms, at a pinned snapshot.
  Documentation, ODS declarations, and C++ verifier behavior are three
  different evidence sources; where they diverge, the divergence is recorded
  as unknown or as an explicit remedy decision, never silently aligned.
- Sampling is not research. Every study states coverage and unread scope.
- Counts (dialects, ops, theorems, tests) are never completeness evidence.

## 2. Modeling standard

A mechanism is modeled only when all of the following exist:

1. an inventory entry with official source and snapshot;
2. a definition in the kernel (data or judgment), not only a name or flag;
3. its interaction with composition, derivation, and morphism laws stated;
4. its unknown/opaque boundary stated;
5. a guarantee tier: theorem, reconciliation, differential test, manual
   record, or unverified.

Exactness is two-axis, and the axes do not borrow from each other.
Declaration-exact means the declaration was captured faithfully:
identity, slot structure, trait and interface membership, and hook
existence are recorded, with upstream declarations as axiomatic inputs
whose own correctness is not under judgment. Body-modeled means the
bodies behind declared names — verifier, folder, canonicalizer,
interface, native-trait, and C++ predicate bodies — are modeled or
their contracts registered. Unqualified `exact` requires both axes.
A downgrade reason belongs to exactly one axis: a reason recording a
declared name whose body is unmodeled is body-axis; a reason recording
declaration structure ingestion lost or could not determine is
declaration-axis, and an unrecognized reason fails closed onto the
declaration axis. A declaration-scoped judgment may accept on the
declaration axis only when it names the body unknowns it does not
decide; it never claims upstream well-formedness. Anything less than
both axes is `opaque` or `fallback` in the derived classification,
with the downgrade reasons recorded per axis.

## 3. Unknown standard

Unknown is multi-valued and never collapses to a boolean:

- unregistered op/dialect, unloaded dialect, unknown region kind, possible
  trait — structural unknowns;
- opaque C++ predicate, verifier, interface body, native-trait contract —
  declaration unknowns;
- unknown effect ≠ no effect; unproven ≠ false; missing ≠ default;
  concept absent ≠ instance empty; declared interface ≠ capability ≠ checked.

Every unknown carries source identity and dependency scope. Locality of an
opaque predicate is an audited claim, not a default.

## 4. Judgment-before-engine standard

Definitions and judgments precede algorithms and drivers:

- constraint denotation before solver;
- schema/WF judgments before checker optimization;
- morphism judgment and τ before matcher/driver;
- failure taxonomy before engine reports.

Engine reports distinguish `converged`, `fuel-exhausted`, `blocked`,
`skipped`, `partial`, and `cast-residue`. Success never implies convergence,
completeness, or cast-freedom unless proved.

## 5. Environment standard

Symbol tables, visibility, data layout, dialect loading state, interface
registration (attach/fallback/promised), and upstream snapshot are
environment facts. Schema records requirements and provisions; resolution,
uniqueness, and membership are environment judgments. "Entity implements
interface" is a function of entity, environment, and instance.

## 6. Reference and remedy standard

- Mirror official mechanisms where they are sound; record each remedy where
  Essence is deliberately stricter or more explicit (e.g. WF stricter than
  the official verifier's unreachable/unregistered relaxations; legality as
  registered predicates instead of C++ callbacks; τ as a relation instead of
  a callback chain; transactional rollback instead of delayed-mutation
  tables; structured failure reports instead of debug logs).
- A remedy claim requires a checkable difference, not a slogan.

## 7. Implementation standard

- One semantic authority: the formal kernel. Ingestion compiles declarations
  to data; it does not solve. Ingestion patch logic (trait/Pred
  classification, unbound ODS classes) is trusted-base and ledgered.
- Toolchain, upstream snapshot, `.td` source, and ingestion-tool versions are
  pinned in the repository before ingestion results are claimed.
- Zero `sorryAx`, no custom axioms in the trusted kernel; axiom ledger is
  build output.
- No driver, session, or CLI breadth before the judgment layer it executes
  is defined and tested against counterexamples.

## 8. Citation and language standard

- Repository content is American English; a Simplified Chinese version may
  accompany it.
- Common knowledge from other fields is cited, not restated. Repository
  documents record only what is specific to this project: decisions,
  obligations, gaps, and evidence. Background that a reference already
  states well is linked, with the exact source and snapshot.

## 9. Durability standard for documents and comments

Documents and comments state durable content: definitions, decisions,
obligations, invariants, and evidence boundaries. They do not record
process narration or volatile statistics — test counts, op/dialect/file
totals, coverage percentages, or progress snapshots. Such numbers change
constantly, prove nothing about correctness, and rot into false claims.
Where a quantity matters, it is computed by a tool at check time and
reported in that run's output, not frozen into prose.
