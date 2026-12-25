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
checkout are unenumerated, not absent upstream. Declarative-rule
ingestion additionally enumerates the `.td` declaration files under
`mlir/lib` at the same pin through a sparse worktree
(`mlir/include/**`, `mlir/lib/**/*.td`): declaration files only, no
C++ body is read, and the pin does not move.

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
- A declaration file may include a build-generated `.td` file absent
  from the source tree (the linalg named structured operations are
  generated from YAML). Ingestion and interpretation parse the
  handwritten declarations through an empty overlay stub for the
  missing generated include (`tools/tdparse.py`). The YAML source
  itself compiles to declaration data (`tools/linalg_yaml.py`)
  through the generator's fixed ODS template, entering the same
  schema set and reconciliation; indexing maps, iterator types,
  scalar assignments, and per-argument shape and index-attribute
  maps are structured-op semantics the slot schema does not
  capture, compiled into kernel declaration data and carried into
  the declaration through exchange serialization, dissolving the
  uncaptured-semantics declaration-axis reason. The template's
  `extraClassDeclaration` defines `getDpsInitsMutable` returning
  the outputs slot's mutable range exactly; that designated slot
  is captured as destination-style evidence, while the hook body
  remains a body-axis reason and the slot name alone would supply
  nothing. An
  index-attribute argument's generated slot
  (`DefaultValuedOptionalAttr<RankedI64ElementsAttr<[size]>,
  "{defaults}">`, inherent storage) is captured in the schema with
  its predicate tree, whose leaves compile to structured dense
  element-type and shape checks; the default text, hook bodies,
  and interface bodies are body-axis reasons. The generated trait list is captured
  completely — base traits with dependent traits, the template's
  segment trait, and the YAML `implements` interfaces — so
  `traitsComplete` holds and region kind carries the same SSACFG
  declaration evidence as handwritten declarations; an
  `implements` name outside the known interface table leaves the
  list incomplete and the kind unknown. Every entry point that
  supplies a declaration context merges the generated declarations
  through one helper (`tools/linalg_yaml.py`), so a named instance
  is not supplied in one tool and missing in another. At instance
  level the declared segment sizes determine the variadic bindings
  in conformance and in constraint satisfaction, so a scalar input
  beside a shaped output is decided by its declared run rather than
  split by every feasible rebinding; arguments sharing a declared
  type variable must carry the same type (a scalar its own, a tensor
  its element type); and the `linalg.memoized_indexing_maps` cache is
  checked against the maps derived from the declaration under the
  instance's index attributes (`Essence.Linalg`); a cache that
  disagrees rejects, and an undecidable derivation stays unknown.
  Handwritten structured operations carry `indexing_maps` without
  an `iterator_types` attribute; iterator kinds are derived
  interface behavior, so their absence is present semantics with
  the iterator count fixed by the map domain, never malformed and
  never guessed kinds.
  A missing include that is
  not recognizably generated is not stubbed. Umbrella files that
  only include other declaration files are excluded by name and
  their includes interpreted directly, so declarations are not
  duplicated.
- Unqualified `exact` requires both exactness axes: declaration-exact
  (faithful capture; hook and interface existence recorded as axiomatic
  inputs) and body-modeled (registered native-trait/interface contracts
  and no unmodeled hook, extra class code, custom assembly directive,
  or C++ predicate body). A declarative assembly format is captured
  declaration text and records no body reason; only a `custom<...>`
  directive names a C++ parser/printer body. A declaration can be declaration-exact while its
  body is unmodeled, and the derived classification stays
  `opaque-boundary` until both axes are at their top. That is the
  standard working, not a defect to relax.

## Declaration-to-schema interpretation

`tools/interpret.py` compiles op declarations to the raw data consumed by
`Essence.Interpret.interpret`: slot arities and predicate combinators are
exact structure; C++ predicate leaves, uncaptured `SubstLeaves`/`Concat`
rewrites, native traits, hooks, unclassified attribute storage,
attribute defaults, and region kinds without declaration evidence each
record a named downgrade reason. A captured rewrite compiles the
rewritten leaf on its own body, and an anonymous constraint's generated
name is not identity — the slot name and predicate structure are. The kernel interpretation is the semantic authority; the tool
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
  undeclared and are not schema slots. Region kind comes from
  declaration evidence: `HasOnlyGraphRegion` determines graph, and a
  complete trait list captured over closed channels claiming no
  `RegionKindInterface` determines SSACFG by the upstream registered-op
  rule (`RegionKindInterface.h`), recorded as an absence claim.
  Incomplete or unclassified trait capture, or a claimed interface
  whose `getRegionKind` body is unmodeled, leaves the kind unknown;
  external attachment is an environment fact, not declaration data.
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
  predicate-trait forms. The operand-position form
  `TCopVTEtIsSameAs<i, j>` compiles by exact reconstruction of its
  whole `And` tree — count guard, both shaped-type conjuncts, and
  the element-type equality leaf — into a claim identity carrying
  the indices, enforced over those operands' carried types; a
  missing position or a known scalar rejects, undecided shapedness
  stays unknown. `AllTypeIDsMatch` is not recognized:
  distinct carried constructors do not decide type-ID distinctness
  in the kernel, so it stays an opaque leaf.
- Compilable `CPred` leaf families compile to structured term
  predicates (`Essence.TermPred`, recognized by
  `Essence.parseTermPred` exact text reconstruction): concrete
  class membership (`::llvm::isa<...>` over registered builtin and
  dialect classes), integer-kind queries, the shaped-element
  lambda of `ShapedContainerType`, array-element quantification of
  `ArrayAttrOf`, complex/type-attribute/integer-attribute
  projections, rank and static-shape queries, and leaf-text
  negation. Denotation is three-valued over the bound term: a
  concrete class is decided by constructor identity, abstract
  shaped membership and encoding-opaque attribute classes are
  `unknown` where the exchange encoding does not carry the
  structure, and an undefined projection (element of a scalar,
  rank of an unranked type) is `unknown`, never a manufactured
  rejection, because upstream guards it with a container predicate
  under short-circuit conjunction. Interface-class membership
  (`isa` of a `*Interface` class) is registration, not identity,
  and stays an opaque leaf, as does every unrecognized family.
  `SubstLeaves` inside `Concat` rewrites the leaf before the
  concat wraps it, so concat text itself is not substituted.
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
Body-reason obligation scope is recorded per reason
(`Essence.bodyReasonBlocksWf`, mirrored in the tools). Every
non-WF entry is an evidence record (`Essence.nonWfEvidence`)
citing its pinned upstream source and the claim it supports;
`tools/nonwf.py` audits each citation against the pinned tree
and fails on a missing path, an absent symbol, or a duplicate
reason, so re-pinning upstream forces re-audit: folder,
canonicalizer, and custom assembly bodies are not WF obligations
and do not block WF acceptance, while verifier and region
verifier bodies do. The audited non-WF scope extends past hooks
by enumerated name: attribute defaults, recursive effect and
speculatability summaries, and analysis or transformation
interfaces whose pinned definitions declare no `verify` body and
whose trait classes define no `verifyTrait`. Marker and
semantic-promise native traits are not non-WF scope entries:
each is a registered contract recording no downgrade reason,
with any verifier obligation enforced by well-formedness (the
scope traits' compile-time region assertion included), or it
keeps blocking by name. Interfaces with a
declared or C++ verifier, C++ predicate leaves, and structural
parameterized traits keep blocking. `SymbolOpInterface`
instance-conditional membership is enumerated non-WF scope: the
condition is name-attribute presence in the pinned declaration and
the verifier body is modeled (`Essence.symbolCheckingVerdict`), so
conditional membership alone is not a WF obligation, while
capability hooks stay unknown on the body axis. Any other
conditional membership keeps blocking. `extraClassDeclaration` /
`extraClassDefinition` text is captured and audited
(`Essence.extraClassAuditReason`, mirrored in the tools): text
declaring or defining no WF-relevant member — no `verify`-prefixed
name and none of the listed interface methods WF judgments
consume — is a non-WF body unknown, while a WF-relevant member,
an unauditable construct (preprocessor directive, `typedef`,
`template`, `friend`, `operator`, macro-like identifier), or
uncaptured text blocks WF acceptance by name. The audit is
syntactic and conservative: comments and string literals are
stripped before auditing, character literals are not, and a
`using` declaration does not block because it brings no member
into scope that the audit does not see named. Non-WF body
unknowns still block unqualified `exact`.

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
or a declaration whose file aborts standalone), a declaration-axis
inexact declaration, and an unmodeled body are separate named unknowns
that block unqualified acceptance; the declaration-scoped verdict
drops only the body-axis unknown and never counts as upstream
agreement. Conflicting
duplicate declarations are excluded and named rather than chosen
between, while duplicates differing only in provenance are one
declaration. Judging a wheel-imported graph against pinned
declarations is well-defined — acceptance would mean conformance to
the pinned declarations — and the report states both snapshots.
Ingestion captures dependent traits (`dependentTraits`) recursively
with each trait, and records whether the trait list was captured
completely with every trait classified. Only then does interpretation
record obligation-trait absence: trait presence is fixed by the
generated operation definition, so hooks and external interface
registration do not supply trait markings, and body-axis reasons do
not block absence. Incomplete capture or an unclassified trait
records no absence.
The recorded verdict is the expected computed verdict, and a mismatch
fails the run. Exchange unknowns are named in the kernel and reported
by name. Type and attribute texts parse into structured
terms under a deliberately partial grammar (`Essence.Exchange.parseType`
/ `parseAttrValue`) covering affine maps and sets, dense elements,
and dictionary attributes as structured terms; text outside it —
locations, uncovered dialect parameter forms — keeps its structure
unknown under text identity. The
property channel is separated from the binding's merged attribute
dictionary through the generic form's `<{...}>` segment, and the
declaration separates the remaining inherent and discardable storage
by declared name; without a declaration, or for a name declared in
both channels, the channel stays unknown. Region kind is supplied
only by declaration evidence: the declaration's region slots carry
the kind interpretation determined — graph by trait, SSACFG by a
complete closed trait list claiming no `RegionKindInterface` — and
absence of such evidence determines nothing; recorded and declared
kinds that disagree are unknown.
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

Conversion declarations are ingested by `tools/conversion.py` from
conversion headers at the pinned snapshot and reconciled against the
mechanism ledger; rule bodies, legality callbacks, and type-converter
chains remain unmodeled on the body axis. `tools/essence.py` is the
end-to-end entry: generic-form input, kernel-computed verdict output.

Declarative rewrite rules are ingested in batch by `tools/drr.py
--lib-root` over every `.td` declaration file under `mlir/lib` at the
pinned snapshot, as `Essence.DeclarativeRule` records. Files for
low-level/hardware dialects are enumerated and classified
out of scope (`spec/SCOPE.md`), not omitted. Reconciliation is
computed against a syntactic inventory of named `Pat`/`Pattern`
definitions in the same files: a named definition with no extracted
record is a silent drop and fails the run; an extracted identity
with no syntactic definition is reported as expanded (TableGen class
instantiation), and duplicate identities across files fail the run.
A native leaf or constraint DAG keeps the rule body-axis unmodeled
and its applicability `unknown`; ingestion supplies candidates for
the morphism judgment and accepts no rewrite by itself.

Placement traits (`HasParent` / `HasAncestor`, `OpBase.td`) name
parent operations by generated C++ class name; ingestion captures
each declaration's class name alongside its identity, and
well-formedness resolves placement against captured names only.
`ReturnLike` (`ControlFlowInterfaces.td`) is a trait list whose
anonymous native member carries the list name as identity.
`DLTIQueryOpInterface` (`DLTIOpInterfaces.td`) declares no verifier;
its default query/update implementations over the inherent `dlti`
attribute are scoped environment data, not a well-formedness
obligation. The inherent attribute's constraint, `DLTIQueryAttr`
(`DataLayoutInterfaces.td`), is an `isa<DLTIQueryInterface>` leaf
compiled as a definite-instance fragment: the DLTI spec and map
attributes accept, every other attribute is unknown because
registration may supply further implementers. Placement traits name
parents by generated C++ class; ingestion captures the qualified
generated class name and qualifies placement classes against the
owning operation's namespace, since the TableGen def name is not
the generated class name.
