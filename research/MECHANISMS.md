# Official MLIR mechanism ledger — research synthesis

Date: 2026-12-23. Snapshot: llvm-project `b4b0ff22`, eudsl `2ba0ec9`.
Static reading only. Coverage and unread scope are stated per section;
dialect C++ verifiers/folds, `lib/Dialect`, `lib/Conversion`, tests, and
tblgen generator internals were not read.

## 1. IR core (LangRef, Symbols, Verifier.cpp read in full)

MLIR core is a layered graph, not SSA-plus-functions: Operation/Value are
nodes/edges, Block/Region give hierarchy and control flow, and semantics are
delegated to declarations. Kernel obligations:

- Operation has six slot kinds: operands, results, properties, discardable
  attributes, successors, regions. Generic form exposes all six and is the
  exchange standard; custom assembly form never enters the kernel.
- Value identity is its definition point (OpResult or BlockArgument);
  block arguments replace phi with parallel-copy binding on successor edges.
- Terminator is a trait, not a position inference. `NoTerminator` +
  single-block regions, empty blocks, and unregistered ops are exceptions.
  No successor does not mean return.
- Region kind (SSACFG vs Graph) is a semantic switch for order, dominance,
  and terminators; unregistered ops have unknown kind. Module is a Graph
  region with `NoTerminator`.
- Scoping is three composed layers: hierarchy, region kind, CFG dominance.
  The official verifier checks dominance only in reachable blocks and only
  for SSA operands.
- `IsolatedFromAbove` is a structural law deciding capture, verification,
  and parallelism boundaries; composite derivation must synthesize it.
- Two reference channels: SSA uses and SymbolRef uses. Symbol tables,
  visibility (public/private/nested), declaration vs definition, nested
  paths, and forward references are environment mechanisms.
- Properties vs discardable attributes is a semantic classification
  (inherent vs dialect-verified), independent of storage form.
- Token values: identity is semantics; forwarding and constant folding are
  forbidden; producer/consumer traits are opt-in.
- Unregistered ops/dialects and dialect loading state make trait, region
  kind, and isolation unknown; `mightHaveTrait` semantics, not booleans.
- MLIRContext identity (dialect registry, uniquing, diagnostics) is a
  structural consistency law.
- The official verifier is a floor, not a specification: it relaxes
  unreachable blocks and unregistered ops, and delegates successor-argument
  matching, symbol resolution, and inherent-attribute semantics to the
  declaration layer.

## 2. ODS declaration space (OpBase/Constraints/Traits/DialectBase/AttrTypeBase read in full)

ODS is a code-generation input with systematic C++ escape, not a formal
specification. Standard: structure exact, escape explicit.

- Op declaration fields split into identity, documentation, slot dags
  (arguments mix operands/attributes/properties and must be split),
  traits, assembly format, and hook existence bits (verifier, region
  verifier, folder, canonicalizer, builders, extra class code). Every hook
  bit is an inventory entry; `hasVerifier` existence is a declaration
  fact, its body downgrades the body axis, not declaration capture.
- Argument decorators are first-class declarations (per-variable memory
  effects travel this channel).
- Slot layer vs value layer: optional (0..1), variadic (0..n),
  same-variadic-size, segment-sized, variadic-of-variadic, variadic
  region/successor only last. Range modeling must express all five.
- All constraints bottom out in `CPred` C++ strings; And/Or/Neg/SubstLeaves
  structure is exact, leaves are pattern-compilable or opaque. `$_op` means
  whole-operation dependency is possible.
- Common constraint vocabulary is combinatorial naming, not orthogonal combinators. Decompose
  each def into dimensions and reconcile; do not mirror names.
- Traits: Native (C++ contract invisible to ODS), ParamNative (string
  parameters), GenInternal (generator-only), Pred (predicate), TraitList
  (no identity). Core op traits plus cross-entity PredOpTrait
  vocabulary. Each native trait needs its own registered contract or an
  opaque downgrade; pure-promise traits (algebraic laws) are trusted axioms.
- Dialect definition is a registry entry plus hook set; `isExtensible`
  changes openness semantics. TypeDef/AttrDef parameters carry C++ type
  strings, not semantic types. Enum declarations are fully structured and
  are the `exact` benchmark. Derived attributes are opaque computed views.
- Properties: primitive kinds and optional/default/confined structure are
  modelable; storage semantics are C++ strings.
- assemblyFormat is a syntax mechanism interacting with inherent/discardable
  binding; exclusion must be explicit and its binding effects retained.
- eudsl-tblgen reaches the record layer and most ODS semantic classes, but
  `ConstantProp`, `PropConstraint`, `NativeTrait`, `CombinedPred`,
  `AttrDef`/`TypeDef` subclasses, and `Successor` need ingestion-side
  classification patches; hook contents are unreachable everywhere.

## 3. Interfaces and traits (Interfaces.md, the interface .td families, IR interfaces)

- Four kinds: Op/Type/Attr interfaces (Concept/Model, also traits or
  constraints) and DialectInterface (virtual dispatch). Method signatures
  and bodies are strings/code; structure is declarable, bodies are opaque.
- No optional-method kind: optionality splits into interface existence,
  default implementation, and instance-conditional membership
  (`extraClassOf`).
- Promised interfaces are per-context runtime registrations, checked only
  in debug builds; constraint side has only attr/type promised predicates.
- ExternalModel/attachInterface are per-context; dialect fallback exists
  only for op interfaces and is invisible to `hasInterface`. External or
  fallback implementations do not bring interface verify.
- Inheritance is flattened set inclusion; verify hooks exist only on op
  interfaces.
- Trait vs interface criterion: static, instance-independent marking/local
  verification → trait; per-instance, cross-op, opaque query → interface.
  Many named "traits" (e.g. `Pure`) are TraitList packages over interfaces.
- Three accounting tiers: role/index interfaces (DestinationStyle,
  RegionKind, QuantStorage, static effects) enter the declaration layer;
  relation/predicate interfaces (cast compatibility, indexing maps, subset,
  analysis transfer, data-layout query, type inference) need the constraint
  language; generative interfaces (tiling, reify, runtime verification,
  memory-slot transform phase) are morphism generators with capability
  levels and obligation specs.
- Membership, capability, and checking are separate: tiling defaults to
  failure, value-bounds defaults to unreachable, indexing-map verification
  is manual, parallel-combining does not self-verify.
- Effects: four kinds, resource hierarchy, target/parameters/stage;
  `NoMemoryEffect` still allows UB; unknown effects are distinct from
  empty; speculatability is orthogonal; `Pure` is a conjunction.
- Data layout is a scoped open key-value environment with owner-dispatched
  interpretation, not an op attribute. Symbol and data layout both force
  environment-first modeling.
- Dialect-specific interfaces exist beyond the core families and their
  names collide across dialects, so identity must be dialect-qualified.

## 4. Transformation mechanisms (DialectConversion/PatternRewriter docs read in full)

Official MLIR has no single Graph-to-Graph abstraction: pattern definition,
rewriter contract, drivers, legality, type conversion, and orchestration are
five mechanisms joined by C++ convention.

- RewritePattern contract (no mutation before match, success ⟺ modified,
  root disposition, all mutation through the rewriter, bounded-recursion
  declaration) is convention; Essence must make it a judgment. Benefit is
  engine strategy, never legality.
- DRR and PDL/PDLL are pattern syntaxes with native escape, not
  transformation semantics; they are declaration surfaces over morphisms.
- Greedy driver success means "ran", not converged: iteration/rewrite caps,
  strictness, scope, traversal order, and unreachable-block skipping all
  leave residue. Canonicalization is best-effort with no formal canonical
  form. Engine reports must separate converged / fuel-exhausted / blocked /
  skipped / partial.
- DialectConversion: Partial/Full/Analysis modes; Legal/Dynamic/Illegal/
  Unknown plus recursive legality; automatic pattern chaining; adaptor
  operands with transitory unrealized casts; TypeConverter 1:1/1:N/0:1 as
  an ordered callback chain; source/target materialization; signature and
  region conversion with remap; rollback as delayed-mutation tables.
  Remedies: τ as a composable relation, legality as registered predicates,
  transactional semantics, structured residue/failure reports.
- IRDL proves declaration-as-data is an official direction but its
  constraint vocabulary is far smaller than ODS. Transform dialect shows
  orchestration needs handles, effects, invalidation, and three-state
  failure; invalidation as UB is a remedy target.
- DCE/CSE/canonicalize rest on implicit effect/equivalence conventions;
  in Essence they are morphism special cases with explicit legality.
