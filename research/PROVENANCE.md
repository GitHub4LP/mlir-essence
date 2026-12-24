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
- Per-value argument/result decorators are likewise read at the record
  layer (the `Operator` decorator binding returns an unbound iterator
  type): the `arguments`/`results` dag records carry the `decorators`
  field, aligned to declared slots by name. A decorator outside the
  kernel effect vocabulary, with opaque parameters, or unalignable to
  a declared slot records `decorator-unresolved` and downgrades.
- Declared attribute slots are classified by storage (inherent property
  versus inherent attribute) and carry presence semantics: the ODS
  `isOptional` and `defaultValue` fields are independent axes
  (`OptionalAttr`, `DefaultValuedAttr`, `DefaultValuedOptionalAttr`,
  and unit attributes, whose presence is the value), preserved in the
  schema rather than collapsed to required. A default is an
  unvalidated C++ expression in ODS; it is recorded verbatim and
  downgrades classification until compiled. Discardable attributes are
  undeclared and are not schema slots. Region slots downgrade until a registered
  trait contract supplies region kind; `HasOnlyGraphRegion` does, for
  graph regions. No contract supplies SSACFG by absence: an operation
  may implement `RegionKindInterface` in C++ without declaring it, so
  absence of the trait is not evidence of kind.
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
- The named-slot predicate traits `AllRanksMatch`,
  `AllElementTypesMatch`, `AllShapesMatch`, and `AllTypesMatch`,
  and the variadic forms `VariadicAllRanksMatch`,
  `VariadicAllElementTypesMatch`, `VariadicAllShapesMatch`, and
  `VariadicAllTypesMatch` over one named variadic slot, compile by
  exact reconstruction of the `CPred` text ODS emits for them
  (`Essence.parseAllMatch`, `Essence.parseVariadicAllMatch`): slot
  names are read from operator occurrences and the whole leaf must
  equal the emitted chain or `all_equal`/`map_range` form, so a
  look-alike predicate stays opaque. The obligation is recorded as
  a claim identity carrying the slot name or names and enforced by
  well-formedness over the slots' carried types; a name resolving
  to no slot of the required arity, or to several, is unknown.
  Shape agreement in this family is `getShape()` equality, not
  shape compatibility: a dynamic dimension equals only a dynamic
  dimension. A variadic obligation quantifies over every feasible
  binding of actual values to declared slots, since counts alone
  do not always determine which values the named slot expands to;
  an empty run is vacuously satisfied, and a single element still
  evaluates the operator, so a scalar element rejects the rank and
  shape forms. There is no native same-operands-and-result rank
  trait upstream to register; rank agreement exists only in these
  predicate-trait forms. `AllTypeIDsMatch` is not recognized:
  distinct carried constructors do not decide type-ID distinctness
  in the kernel, so it stays an opaque leaf.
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
- `CallOpInterface` and `CallableOpInterface` (`CallInterfaces.td`,
  pinned snapshot) are registered contracts with unknown capability:
  callee identity, resolution, and forwarded-range selection are
  per-operation behavior, and neither interface carries an automatic
  verifier. Declared membership is exact structure and derives the
  call-declaration supply (`Essence.Call.supplyOf`, mirrored by the
  breadth run's `callSupply`): unconditional membership supplies the
  declaration to enumerators such as the inliner — including
  indirect calls, which carry no callee attribute to enumerate by —
  conditional (`extraClassOf`) or conflicting membership is named
  unknown and its instances are enumerated as undecided candidates,
  and `CallableOpInterface` supplies nothing. The supply is a lower
  bound with unknown completeness: membership may be provided in
  C++ without an ODS trait (`func.func` provides
  `CallableOpInterface` undeclared), so absence of a claim is
  unknown membership, never non-membership, and convergence under a
  derived supply is relative to that supply.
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

## Breadth run and differential oracle

`tools/breadth.py` is the breadth-evidence entry point. It runs
ingestion over the whole pinned tree, interpretation over every
in-scope dialect/IR `.td` file, identity reconciliation between the
ledger and the interpreted schemas, and a differential oracle corpus
through `mlir.ir` parse/verify. Pass-declaration files are recorded as
excluded under the pass-management scope decision, not interpreted and
not counted as errors. An interpreted identity absent from the ledger
is reported as a phantom; it counts as explained only when the ledger
holds fallback entries for that dialect (files that abort standalone
but resolve through an umbrella include), and the explanation is
computed, not asserted.

Fold/canonicalize hook bits (`hasFolder`, `hasCanonicalizer`,
`hasCanonicalizeMethod` in the pinned `OpBase.td`) compile to the
kernel hook registry through `Essence.Canonicalize.interpretHookBits`:
either canonicalize bit registers the hook, a resolved absent bit is a
definite rejection for that bit, and an unresolved or non-fold/
canonicalize bit is `unknown` or a named downgrade, never silently
absent. The breadth run reconciles registry entries against syntactic
hook assignments as computed categories: assignment-backed entries,
assignments whose owner is a base class or an unresolved record
(inherited or unknown, reported as such), registry entries inherited
with no assignment on the operation itself, and any assignment whose
bit is missing from resolved evidence, which fails the run.
Interpreted and ingested hook evidence must agree per identity.

The oracle binary is the `mlir-python-bindings` wheel, so oracle
agreement is evidence about mechanism behavior at the wheel snapshot,
not about the pinned tree; the differential report states the wheel
version and the pinned snapshot side by side and never identifies them.

`tools/differential.py` generates the corpus per in-scope dialect: a
valid module per dialect, with mechanism mutations generating the
invalid variants. Each case records the Essence judgment for the
mechanism it isolates and classifies the divergence under
`Essence.accountedVerdict` as `none` (agreement; Essence `unknown`
never agrees), `remedy` (deliberate Essence strictness, recorded
against a modeled ledger entry), `opaque` (Essence `unknown` at an
opaque boundary where upstream decides, recorded against an
opaque-boundary or fallback entry), or `defect` (unexplained; fails
the run). An upstream verdict other than the recorded one is a defect
until reclassified with evidence, never silently re-recorded, and a
stale remedy/opaque classification where the verdicts agree is
unaccounted. Coverage is computed against the mechanism ledger: an
in-scope dialect without a template or a recorded exclusion fails the
run, and decision-needed or out-of-scope dialects generate no cases.
The Essence verdict is computed by the kernel over the elaborated
graph, not recorded: `tools/exchange.py` imports each module through
generic-form exchange into `Essence.Exchange` raw data, and
`Essence.Exchange.verdict` judges it under a declaration context
assembled by `Essence.declarationContextOf` from the interpreted
declarations over the pinned tree, with an undecided oracle.
Declarations supply schema structure, attribute-channel separation,
and region kinds. A missing declaration (an unregistered operation,
or a declaration whose file aborts standalone) and a non-`exact`
declaration are named unknowns that block acceptance; conflicting
duplicate declarations are excluded and named rather than chosen
between, while duplicates differing only in provenance are one
declaration. Judging a wheel-imported graph against pinned
declarations is well-defined — acceptance would mean conformance to
the pinned declarations — and the report states both snapshots.
Exact interpretation over closed trait channels also records
obligation-trait absence, since the ODS trait list is exhaustive for
the operation definition; an opaque declaration records no absence.
The recorded verdict is the expected computed verdict, and a mismatch
fails the run. Exchange unknowns are named in the kernel and reported
by name. Type and attribute texts parse into structured
terms under a deliberately partial grammar (`Essence.Exchange.parseType`
/ `parseAttrValue`); text outside it — affine objects, dense
elements, dictionaries, locations, uncovered dialect parameter
forms — keeps its structure unknown under text identity. The
property channel is separated from the binding's merged attribute
dictionary through the generic form's `<{...}>` segment, and the
declaration separates the remaining inherent and discardable storage
by declared name; without a declaration, or for a name declared in
both channels, the channel stays unknown. Region kind is supplied
only by declaration evidence: the declaration's region slots carry
the kind the `HasOnlyGraphRegion` trait contract determined at
interpretation, and absence of such evidence determines nothing,
since `RegionKindInterface` may be implemented in C++ without an ODS
declaration; recorded and declared kinds that disagree are unknown.
Successor operand pairing is segmented in the kernel from the
declaration, in both importers: a registered successor-operand
contract states which declared operand slots forward to which
successor slots (which operands forward is `BranchOpInterface`
behavior, `ControlFlowInterfaces.td`, not a consequence of the
slot lists), and the operand runs are determined by segment-size
attributes under an accepted `AttrSizedOperandSegments` claim or
by the unique count binding. The dense i32 array spelling of
segment sizes parses into the kernel encoding; other element
types stay unparsed. An operation without a registered contract,
or whose declaration shapes do not match it, keeps its pairing a
named unknown — in particular a successor-bearing operation
declaring no `BranchOpInterface` forwarding shape is not
registered with an empty pairing, which would manufacture a
rejection the declaration does not state; the breadth run
reconciles the registry against every successor-bearing
in-scope declaration and names the unregistered — and neither
importer segments by target argument
counts, which would manufacture a pairing and mask count
violations. Symbol resolution and callable signature agreement
are composed into the exchange verdict: the module body is a
symbol table, a definition is an operation whose declaration
declares `sym_name` carried as a string, a table is complete
only when every operation in it has a declaration, and the
registered callable contract is `func.func` / `func.call`
signature agreement with entry arguments, `func.return`
operands, and call operand/result types. A symbol-defining
operation with a nonempty region other than `func.func` may open
a nested table this judgment does not model, so references
inside it are unknown.
Incomplete elaboration never accepts. A definite graph violation
rejects beside declaration-boundary and region-kind unknowns —
kind-dependent judgment components yield `unknown`, never `reject`,
under an unknown kind, so such a rejection is kind-independent —
while an unknown that could change what the graph is (unparsed
structure, unseparated channel, unpaired successor operands,
malformed name) blocks rejection as well as acceptance.
Identity-level violations and cast residue reject regardless.
Upstream parse and verify are conflated in the binding and it
exposes no parse-without-verify configuration, so a module upstream
rejects enters through a syntactic generic-form parser
(`tools/exchange.py` `import_generic_asm`) covering a stated subset
of the generic form: generic operations, regions, labeled and
unlabeled blocks, dictionary properties and attributes, attribute
aliases, and function types, with value names module-unique as the
printer emits them. It verifies nothing — violations are recorded
as written for the kernel to judge — and text outside the subset is
a named import failure (`unimportable:generic-parse:<reason>`), an
exchange unknown by name, never a guessed graph. Each differential
mutation upstream rejects carries the generic form of the same
module, and the oracle verdict on the generic text is checked
against the recorded upstream verdict so the two representations
cannot silently diverge.
Counts and class distributions are computed in the run output and are
not frozen here.

## Type, attribute, and enum declaration interpretation

`tools/interpret.py --terms` compiles `TypeDef` / `AttrDef` declarations
to the raw data consumed by `Essence.interpretTermDecl`: dialect-qualified
identity from the `typeName` / `attrName` field (the mnemonic field alone
is unset for definitions that override the computed name), declared
parameters with their ODS C++ type strings, traits, and hook existence.
The kernel classifies parameter C++ types into an explicit sort
vocabulary; every other C++ type, parameter default, parameter
allocator/comparator/parser/printer hook, unregistered trait or
interface contract, non-`Type`/`Attribute` C++ base class, and
declaration hook records a named downgrade reason. Constructor identity
is sort-qualified, since a type and an attribute may share a dialect
mnemonic. The parameters dag binding exposes only its printed form, so
parameter extraction parses that form; a parameter element that resolves
to no record downgrades by name rather than being dropped.

`EnumInfo` declarations compile to `Essence.interpretEnumDecl` data:
symbol, value, string form, and width per case. Parser/printer code on
the `EnumAttrInfo` form is a hook and downgrades; the structured cases
themselves are exact. An enum is not a term constructor — the attribute
constructor carrying it is a separate `AttrDef` entry.

`tools/breadth.py` reconciles interpreted term and enum identities
against the ingestion ledger's resolved identities as computed set
differences, reported in the run output.
