# Upstream snapshot and tool provenance

Ingestion claims are valid only relative to the pins recorded here.
Changing a pin is a deliberate act: update this file, rerun the inventory
tool, and reconcile the difference before claiming coverage against the
new snapshot.

## Pins

| Input | Pin |
|---|---|
| Official MLIR source (mechanism ground truth) | llvm-project `b4b0ff22fcacb40a436d3e7c3c71e9fb52c19756` |
| eudsl (ingestion binding source) | `2ba0ec9b1dc14ed6d4bed95d64bd9dc490603147` |
| Lean toolchain | `leanprover/lean4:v4.37.1` (`lean-toolchain`) |
| Mathlib | `v4.37.1` (`lakefile.toml`, `lake-manifest.json`) |

The llvm-project checkout is sparse (`mlir/docs`, parts of
`mlir/include/mlir`, `mlir/lib/IR`, `mlir/lib/Transforms`). Inventory
results are relative to the checked-out tree; paths outside the sparse
checkout are unenumerated, not absent upstream.

## `.td` source divergence

The `.td` files shipped in the `mlir-python-bindings` wheel
(`20261222+c06992506`, with `eudsl-tblgen 0.0.1`) are not identical to the
pinned llvm-project tree: the wheel carries additional paths outside the
sparse checkout, and some shared paths differ in content. The wheel
version string names its own upstream commit, which is not the pinned
snapshot.

Consequences, until reconciled:

- Mechanism research cites the pinned llvm-project snapshot.
- Any ingestion run over wheel `.td` files is evidence about the wheel
  snapshot, not about the pinned snapshot, and must say so.
- `tools/inventory.py compare` computes the exact path-level difference
  between two `.td` trees at run time; the difference is not frozen into
  this document.

Reconciliation options are to ingest from the pinned tree directly, or to
re-pin the project baseline to the wheel's upstream commit and redo the
mechanism ledger citations against it. Silently treating the two as one
snapshot is not an option.

## Inventory tool

`tools/inventory.py` mechanically enumerates TableGen `def` records and
hook assignments from a `.td` tree and computes silent drops and phantom
entries against a model ledger, mirroring `Essence.Inventory.reconcile`.
Enumeration is syntactic: records whose base class is not a known ODS
category are inventoried as `unclassified` with the base class recorded
verbatim. Resolving dialect-specific base classes through the TableGen
class hierarchy, and assigning dialect-qualified identity, is ingestion
work that this scan deliberately does not guess.

## Ingestion prototype

`tools/ingest.py` resolves the syntactic inventory against the pinned
tree through eudsl-tblgen: category from the TableGen superclass
hierarchy, dialect-qualified identity from declaration fields, and
classification (`exact` / `opaque-boundary` / `fallback` /
`out-of-scope`) with named downgrade reasons. Reconciliation is computed
against the inventory, so silent drops are a difference, never a claim.

Known ingestion boundaries, recorded rather than worked around silently:

- eudsl-tblgen can abort on individual files or field accesses instead of
  raising; ingestion isolates each file in a subprocess and retries per
  def, so only offending entries degrade to `fallback`.
- Pass-declaration `.td` files do not resolve in the sparse checkout and
  remain `fallback`; pass management scope is `decision-needed` in
  `spec/SCOPE.md`, so this is a recorded unknown, not a silent exclusion.
- `exact` requires registered native-trait contracts and no hooks, extra
  class code, custom assembly, or anonymous trait/constraint leaves;
  most declarations are therefore `opaque-boundary` until those contracts
  are registered. That is the standard working, not a defect to relax.

## Declaration-to-schema interpretation

`tools/interpret.py` compiles op declarations to the raw data consumed by
`Essence.Interpret.interpret`: slot arities and predicate combinators are
exact structure; C++ predicate leaves, `SubstLeaves`/`Concat` rewrites,
anonymous constraints, native traits, hooks, unclassified attribute
storage, attribute defaults, and unregistered region kinds each record
a named downgrade reason. The kernel interpretation is the semantic authority; the tool
mirrors its reason rules for audit, and divergence is a tool bug.

Known boundaries, recorded rather than worked around silently:

- Predicate trees are read at the record layer because the
  `CombinedPred` binding is not safely reachable, and repeated traversal
  of shared predicate records can abort; compilation caches by record
  identity and isolates each op in a subprocess, so an aborting op
  degrades to a recorded `fallback` entry.
- Declared attribute slots are classified by storage (inherent property
  versus inherent attribute) and carry presence semantics: the ODS
  `isOptional` and `defaultValue` fields are independent axes
  (`OptionalAttr`, `DefaultValuedAttr`, `DefaultValuedOptionalAttr`,
  and unit attributes, whose presence is the value), preserved in the
  schema rather than collapsed to required. A default is an
  unvalidated C++ expression in ODS; it is recorded verbatim and
  downgrades classification until compiled. Discardable attributes are
  undeclared and are not schema slots. Region slots downgrade until a registered
  trait contract supplies region kind; no core contract does, because the
  structural region traits do not determine kind by themselves.
- Region and successor constraints compile through the same predicate
  path as operand, result, and attribute constraints, and their compiled
  formulas are schema fields. A sized-region predicate
  (`SizedRegion` / `MinSizedRegion` / `MaxSizedRegion`, the
  `::llvm::hasNItems` family over the region's blocks) compiles instead
  to the structured block count on the region slot, distinct from
  region kind; the bound is the constraint's identity, so the anonymous
  instantiated name does not downgrade. Only the exact emitted leaf
  with a natural-literal bound matches — a computed bound or look-alike
  predicate stays opaque. Conformance and region-kind agreement
  quantify over every feasible slot binding — a variadic slot's bound
  and kind apply to each region it expands to, an absent optional
  slot checks nothing, and bindings that split leave the judgment
  `unknown` rather than pairing slots and regions positionally.
  An unset ODS predicate (`?`, as in `AnySuccessor`) is the
  unconstrained marker and compiles to the constant-true leaf;
  ODS emits `CPred` leaves parenthesized, and both spellings of the
  constant leaves compile.
- Trait classification follows the official trait classes: predicate
  traits compile their predicate, trait lists recurse memberwise, and
  native, parameterized, and generator-internal traits downgrade unless
  a contract is registered in `Essence.coreTraitRegistry`. Promise
  contracts are trusted axioms recorded as mechanism-summary claims,
  not principal-formula content.
- Effect and speculatability declarations compile into the mechanism
  summary, not the schema: a static effect list contributes known
  effects, the always-speculatable impl trait contributes accepted
  speculatability, and recursive variants are opaque contracts whose
  explicit unknown contribution downgrades classification. Packages
  such as `Pure` inherit exactly their members' contributions.
- Declared interfaces in trait position ingest as interface claims with
  membership, capability, and checking separated. An interface without
  a registered contract in `Essence.coreInterfaceRegistry`, an opaque
  verifier body, and instance-conditional membership each downgrade by
  name. Attached, promised, and dialect-fallback registrations are
  environment facts; normalization weakens their claims and never
  strengthens them.
- Reason-kind distribution is computed at run time and reported in the
  tool output; it is not frozen into this document. The dominant
  downgrade families are trait contracts and hooks, which is the exact
  standard working, not a reason to relax it.
- Opaque predicate leaves carry a structured dependency scope: the
  declared slot by kind and position (operand, result, attribute,
  region, successor), widened to the whole operation because ODS
  `CPred` text may mention `$_op` besides the `$_self` it is attached
  to (`Constraints.td`). Predicate traits, which attach to no single
  slot, record the whole operation only. A bare position would
  identify the first operand with the first result, and slot-only
  scope would claim a locality the declaration does not establish.
- Several channels can claim the same trait or interface in one summary
  (a trait directly and through a trait list; a static effect list and
  an interface trait). Summary queries combine such claims by
  consensus in the kernel: an undecided claim does not erase a decided
  one, and conflicting decided claims are `unknown`, never resolved by
  claim order.
