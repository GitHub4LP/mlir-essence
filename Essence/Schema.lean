import Essence.Formula
import Essence.Structured

/-!
# Declarations and schemas

A declaration is an axiomatic input (upstream ODS or user primitive) with
provenance. A schema characterizes boundary slots and constraints. The two
are distinct: a native schema is trusted from its declaration, a composite
schema is justified by derivation from a graph. This module defines the
declaration side only; graph derivation comes later.

Slot structure follows the ODS declaration space: declared slots are
distinct from actual values, and variadic/optional/segment forms are
explicit rather than encoded in counts.
-/

namespace Essence

/-- How a declared slot binds to actual values. -/
inductive SlotArity where
  | single
  | optional
  | variadic
  | variadicOfVariadic (segmentAttr : String)
deriving DecidableEq, Repr

/-- A declared operand/result slot with its constraint. The constraint
is a predicate over the bound term: variable `Satisfaction.selfVar`
denotes that term (the ODS `$_self` counterpart), and satisfaction is
judged in `Essence/Satisfaction.lean`. -/
structure PortSlot where
  name : String
  arity : SlotArity
  constraint : Formula
deriving Repr

/-- Presence semantics of a declared attribute slot, mirroring the two
independent ODS `Attr` fields (`CommonAttrConstraints.td`):
`isOptional` (`OptionalAttr`, and unit attributes, whose presence is
the value) and `defaultValue` (`DefaultValuedAttr` /
`DefaultValuedOptionalAttr`). The two axes are distinct: an attribute
may be absent with no default, absent with an accessor default, or
required. A default is an unvalidated C++ expression in ODS, so its
text is recorded verbatim and its meaning stays opaque until compiled;
presence structure itself is exact. -/
structure AttrPresence where
  mayBeAbsent : Bool
  defaultValue : Option String
deriving DecidableEq, Repr

/-- A declared attribute/property slot. Unlike operand/result slots it
has no arity; it has presence semantics instead. Its constraint is a
predicate over the bound attribute value term, under the same
self-variable convention as port slots. -/
structure AttrSlot where
  name : String
  presence : AttrPresence
  constraint : Formula
deriving Repr

/-- Region slot with its kind obligation. `unknown` kind is a real state
(unregistered op), not a default. -/
inductive RegionKind where
  | ssacfg
  | graph
  | unknown
deriving DecidableEq, Repr

/-- Block-count constraint on a region, the structure behind the ODS
`SizedRegion` / `MinSizedRegion` / `MaxSizedRegion` declarations
(`OpBase.td`), whose predicates are `::llvm::hasNItems` and its
`OrMore` / `OrLess` variants over the region's blocks. It is distinct
from region kind: a sized region may still have unknown kind, and a
known kind imposes no block count. `unconstrained` is the absence of a
declared bound, not a bound of any particular size. -/
inductive BlockCount where
  | unconstrained
  | exactly (blocks : Nat)
  | atLeast (blocks : Nat)
  | atMost (blocks : Nat)
deriving DecidableEq, Repr

/-- A declared region slot. No term denotes a bound region, so its
constraint evaluates with no variable bound (see
`Satisfaction.objectVerdict`). The constraint is the ODS region predicate
(`RegionConstraint` in `Constraints.td`) after compilation: a
sized-region predicate becomes the structured `blockCount` and leaves
`constraint` as the constant-true formula, while any other predicate
is carried in `constraint`, opaque leaf included, rather than dropped. -/
structure RegionSlot where
  name : String
  arity : SlotArity
  kind : RegionKind
  blockCount : BlockCount
  constraint : Formula
deriving Repr

/-- A declared successor slot, under the same no-bound-term discipline
as region slots, with its ODS successor predicate
(`SuccessorConstraint` in `Constraints.td`). An unconstrained successor
carries `Formula.top`; a predicate that cannot be compiled carries an
explicit opaque leaf. -/
structure SuccessorSlot where
  name : String
  arity : SlotArity
  constraint : Formula
deriving Repr

/-- Classification of an ingested declaration. `exact` is the
conjunction of the two exactness axes below; anything less must
downgrade with a recorded reason on the axis that failed. -/
inductive ImportClass where
  | exact
  | opaqueBoundary (reasons : List String)
  | fallback (reason : String)
  | outOfScope (reason : String)
deriving DecidableEq, Repr

/-- Declaration axis: whether the declaration itself was captured
faithfully — identity, slot structure, storage, presence, trait and
interface existence, and hook existence, as axiomatic inputs with
provenance. A reason here means ingestion lost or could not determine
part of what was declared. -/
inductive DeclarationAxis where
  | exact
  | inexact (reasons : List String)
deriving DecidableEq, Repr

/-- Body axis: whether the bodies behind declared names are modeled —
hook, verifier, interface, native-trait, and C++ predicate bodies.
Existence on the declaration axis never implies a modeled body, and a
modeled body never repairs an inexact declaration. -/
inductive BodyAxis where
  | modeled
  | unmodeled (reasons : List String)
deriving DecidableEq, Repr

/-- Two-axis exactness. The axes do not borrow from each other:
declaration-exact with an unmodeled body is a faithful record of an
opaque boundary, not exactness; body-modeled with an inexact
declaration is a model of something not faithfully captured. -/
structure Exactness where
  declaration : DeclarationAxis
  body : BodyAxis
deriving DecidableEq, Repr

namespace Exactness

/-- Both axes at their top: the only state the unqualified word
`exact` may name. -/
def isExact (e : Exactness) : Bool :=
  e.declaration = .exact && e.body = .modeled

/-- Reasons recorded on either axis, declaration axis first. -/
def reasons (e : Exactness) : List String :=
  (match e.declaration with
   | .exact => []
   | .inexact rs => rs) ++
  (match e.body with
   | .modeled => []
   | .unmodeled rs => rs)

/-- The single-axis import classification derived from the two axes:
`exact` only when both axes are at their top, otherwise an opaque
boundary carrying every recorded reason. -/
def importClass (e : Exactness) : ImportClass :=
  if e.isExact then .exact else .opaqueBoundary e.reasons

theorem isExact_iff {e : Exactness} :
    e.isExact = true ↔
      e.declaration = .exact ∧ e.body = .modeled := by
  simp [isExact]

/-- Declaration-exact alone never yields the unqualified `exact`
classification while a body is unmodeled. -/
theorem importClass_ne_exact_of_body_unmodeled {e : Exactness}
    {rs : List String} (h : e.body = .unmodeled rs) :
    e.importClass ≠ .exact := by
  simp [importClass, isExact, h]

/-- A modeled body alone never yields `exact` while the declaration
is inexact. -/
theorem importClass_ne_exact_of_declaration_inexact {e : Exactness}
    {rs : List String} (h : e.declaration = .inexact rs) :
    e.importClass ≠ .exact := by
  simp [importClass, isExact, h]

end Exactness

/-- Whether an unmodeled body reason blocks a well-formedness
acceptance. Exactness and WF obligation scope are different
questions: a folder or canonicalizer body is unmodeled on the body
axis, but upstream verification never invokes fold or
canonicalization (`Verifier.cpp` calls `verifyInvariants`), so its
absence is a transformation-completeness unknown, not a WF
obligation. Custom assembly format is likewise syntax, not WF.
Every other body reason blocks WF acceptance, fail-closed: a
verifier or region verifier is the WF obligation itself, a C++
predicate leaf decides constraint satisfaction, and uncaptured
`extraClassDeclaration` / `extraClassDefinition` text is arbitrary
C++ copied into the generated class and source respectively
(`OpBase.td`) that may declare or define WF-relevant methods.
Captured extra-class text is audited (`extraClassAuditReason`):
text declaring or defining no WF-relevant member is a non-WF body
unknown, while a WF-relevant member or unauditable construct
blocks by name. The same scope audit extends past hooks, by
enumerated name only: an attribute default is builder/accessor
data whose presence and constraint are declaration-exact, and a
verifier reading it blocks under its own hook reason; recursive
effects and speculatability are effect summaries, not WF (their
trait classes in `SideEffectInterfaces.h` define no
`verifyTrait`); marker and promise traits are not listed at all:
each is either a registered contract recording no downgrade
reason — `Elementwise` with its verifier body modeled by
`Essence.Elementwise`, the scope traits with their region-slot
obligation enforced by well-formedness, `MemRefsNormalizable`
and the mappable family as summary promises — or it keeps
blocking by name; the listed interfaces are
analysis or transformation interfaces whose pinned definitions
declare no `verify` body and whose trait classes define no
`verifyTrait`. Interfaces with a declared or C++ verifier
(`InferTypeOpInterface`, `IndexedAccessOpInterface`,
`MemorySpaceCastConsumerOpInterface`, `LoopLikeOpInterface`) are
not listed and keep blocking, as do
C++ predicate leaves, structural parameterized traits such as
`HasParent`, and every unrecognized reason. -/
/- Pinned upstream snapshot every non-WF evidence entry cites.
Re-pinning upstream invalidates every entry until re-audited:
`tools/nonwf.py` fails when an entry cites another snapshot or
a path absent at the pin. -/
def nonWfEvidenceSnapshot : String :=
  "b4b0ff22fcacb40a436d3e7c3c71e9fb52c19756"

/-- One audited non-WF scope entry: the downgrade reason, the
pinned upstream source the audit rests on, and the claim that
source supports. The enumeration is this registry, not a bare
name list: an entry without evidence cannot be added, because
`nonWfBodyReasons` is derived from it and
`nonWfEvidence_complete` requires every field present at the
pinned snapshot. -/
structure NonWfEvidence where
  reason : String
  source : String
  claim : String
deriving Repr, DecidableEq

def nonWfEvidence : List NonWfEvidence :=
[
  ⟨"hook:hasFolder", "mlir/lib/IR/Verifier.cpp", "verification invokes verifyInvariants, never fold"⟩,
  ⟨"hook:hasFoldMethod", "mlir/lib/IR/Verifier.cpp", "verification invokes verifyInvariants, never fold"⟩,
  ⟨"hook:hasCanonicalizer", "mlir/lib/IR/Verifier.cpp", "verification never canonicalizes"⟩,
  ⟨"hook:hasCanonicalizeMethod", "mlir/lib/IR/Verifier.cpp", "verification never canonicalizes"⟩,
  ⟨"hook:hasCustomAssemblyFormat", "mlir/include/mlir/IR/OpBase.td", "assembly format is syntax, not verification"⟩,
  ⟨"hook:assemblyFormat-custom", "mlir/include/mlir/IR/OpBase.td", "custom assembly parser/printer is syntax, not verification"⟩,
  ⟨"hook:extraClassDeclaration:audited-nonwf", "mlir/include/mlir/IR/OpBase.td", "captured text audited free of WF-relevant members"⟩,
  ⟨"hook:extraClassDefinition:audited-nonwf", "mlir/include/mlir/IR/OpBase.td", "captured text audited free of WF-relevant members"⟩,
  ⟨"trait-contract-opaque:RecursiveMemoryEffects", "mlir/include/mlir/Interfaces/SideEffectInterfaces.h", "effect summary trait defines no verifyTrait"⟩,
  ⟨"trait-contract-opaque:RecursivelySpeculatableImplTrait", "mlir/include/mlir/Interfaces/SideEffectInterfaces.h", "speculatability summary trait defines no verifyTrait"⟩,
  ⟨"interface-contract-unregistered:PromotableRegionOpInterface", "mlir/include/mlir/Interfaces/MemorySlotInterfaces.td", "analysis interface declares no verify body"⟩,
  ⟨"interface-contract-unregistered:PromotableMemOpInterface", "mlir/include/mlir/Interfaces/MemorySlotInterfaces.td", "analysis interface declares no verify body"⟩,
  ⟨"interface-contract-unregistered:DestructurableAccessorOpInterface", "mlir/include/mlir/Interfaces/MemorySlotInterfaces.td", "analysis interface declares no verify body"⟩,
  ⟨"interface-contract-unregistered:AffineMapAccessInterface", "mlir/include/mlir/Dialect/Affine/IR/AffineMemoryOpInterfaces.td", "analysis interface declares no verify body"⟩,
  ⟨"interface-contract-unregistered:AffineReadOpInterface", "mlir/include/mlir/Dialect/Affine/IR/AffineMemoryOpInterfaces.td", "analysis interface declares no verify body"⟩,
  ⟨"interface-contract-unregistered:VectorUnrollOpInterface", "mlir/include/mlir/Interfaces/VectorInterfaces.td", "transformation interface declares no verify body"⟩,
  ⟨"interface-contract-unregistered:InferIntDivisibilityOpInterface", "mlir/include/mlir/Interfaces/InferIntDivisibilityOpInterface.td", "analysis interface declares no verify body"⟩,
  ⟨"interface-contract-unregistered:InferIntRangeInterface", "mlir/include/mlir/Interfaces/InferIntRangeInterface.td", "analysis interface declares no verify body"⟩,
  ⟨"interface-contract-unregistered:ReifyRankedShapedTypeOpInterface", "mlir/include/mlir/Interfaces/InferTypeOpInterface.td", "analysis interface declares no verify body"⟩,
  ⟨"interface-membership-conditional:SymbolOpInterface", "mlir/include/mlir/IR/SymbolInterfaces.td", "membership condition is name-attribute presence; verifier body modeled"⟩
]

/-- Attribute defaults are a reason family, not enumerated
names: presence and constraint are declaration-exact and a
verifier reading the default blocks under its own hook reason.
The family carries the same evidence obligation. -/
def nonWfDefaultEvidence : NonWfEvidence :=
  ⟨"attribute-default-opaque:", "mlir/include/mlir/IR/OpBase.td",
    "default is builder/accessor data; verifier blocks by hook"⟩

def nonWfBodyReasons : List String :=
  nonWfEvidence.map NonWfEvidence.reason

/-- Every non-WF entry carries evidence at the pinned snapshot:
no empty source or claim, and no duplicate reason. Adding a
name without its audit record breaks this theorem. -/
theorem nonWfEvidence_complete :
    (nonWfEvidence.all fun e =>
      !e.reason.isEmpty && !e.source.isEmpty &&
        !e.claim.isEmpty) = true ∧
    nonWfBodyReasons.Nodup ∧
    !nonWfDefaultEvidence.source.isEmpty ∧
    !nonWfDefaultEvidence.claim.isEmpty := by
  decide

def bodyReasonBlocksWf (reason : String) : Bool :=
  !(nonWfBodyReasons.contains reason ||
    reason.toList.take 25 == "attribute-default-opaque:".toList)

/-- Member names whose declaration or definition in extra-class text
is a WF obligation: the verifier entry points upstream verification
invokes, and interface methods whose answers WF judgments consume
(successor forwarding and compatibility, callable resolution).
Any `verify`-prefixed name is likewise WF-relevant. -/
def extraClassWfNames : List String :=
  ["areTypesCompatible", "isCompatibleReturnTypes",
   "getSuccessorOperands", "getSuccessorRegions",
   "getEntrySuccessorOperands", "getRegionInvocationBounds",
   "getCallableForCallee"]

/-- Strip C++ comments and string literals, replacing them with
spaces: a WF name mentioned in a comment or literal is not a
member declaration. Character literals are not stripped, so a
name inside one blocks conservatively. -/
def stripCppCommentsAndStrings (text : String) : String :=
  let step : Nat × List Char → Char → Nat × List Char :=
    fun (state, out) c =>
      -- States: 0 normal, 1 slash, 2 line comment, 3 block comment,
      -- 4 block-comment star, 5 string, 6 string escape.
      match state with
      | 0 =>
          if c == '/' then (1, ' ' :: out)
          else if c == '"' then (5, ' ' :: out)
          else (0, c :: out)
      | 1 =>
          if c == '/' then (2, ' ' :: out)
          else if c == '*' then (3, ' ' :: out)
          else if c == '"' then (5, ' ' :: '/' :: out)
          else (0, c :: '/' :: out)
      | 2 => if c == '\n' then (0, c :: out) else (2, ' ' :: out)
      | 3 => if c == '*' then (4, ' ' :: out) else (3, ' ' :: out)
      | 4 =>
          if c == '/' then (0, ' ' :: out)
          else if c == '*' then (4, ' ' :: out)
          else (3, ' ' :: out)
      | 5 =>
          if c == '\\' then (6, ' ' :: out)
          else if c == '"' then (0, ' ' :: out)
          else (5, ' ' :: out)
      | _ => (5, ' ' :: out)
  String.ofList (text.toList.foldl step (0, [])).2.reverse

/-- Identifiers occurring in C++ text outside comments and string
literals, split on every character that cannot occur in an
identifier. -/
def cppIdentifiers (text : String) : List String :=
  let step : List String × List Char → Char → List String × List Char :=
    fun (done, current) c =>
      if c.isAlphanum || c == '_' then (done, c :: current)
      else if current.isEmpty then (done, [])
      else (String.ofList current.reverse :: done, [])
  let (done, current) :=
    (stripCppCommentsAndStrings text).toList.foldl step ([], [])
  (if current.isEmpty then done
   else String.ofList current.reverse :: done).reverse

/-- Whether an identifier is macro-like: all capitals, digits, and
underscores, with at least one capital and length above two. A
macro invocation can expand to a declaration the audit cannot see,
so its presence makes the text unauditable. -/
def macroLike (ident : String) : Bool :=
  ident.length > 2 &&
    ident.toList.all (fun c => c.isUpper || c.isDigit || c == '_') &&
    ident.toList.any Char.isUpper

/-- Audit captured `extraClassDeclaration` / `extraClassDefinition`
text for WF-relevant members, returning the body-axis downgrade
reason. The audit is conservative and syntactic: any
`verify`-prefixed or listed WF member name blocks by name, and
preprocessor directives, `typedef`, `template`, `friend`,
`operator`, and macro-like identifiers are unauditable and block
by name. A `using` declaration brings no member into scope that
the audit does not see named, so it does not block. Text passing
the audit declares or defines no WF-relevant member the audit can
see; it remains an unmodeled body blocking unqualified `exact`,
but not WF acceptance. Uncaptured text never reaches the audit and
keeps the generic WF-blocking hook reason. -/
def extraClassAuditReason (field text : String) : String :=
  let idents := cppIdentifiers text
  match idents.find? (fun i =>
      i.startsWith "verify" || extraClassWfNames.contains i) with
  | some name => s!"hook:{field}:wf:{name}"
  | none =>
      if (stripCppCommentsAndStrings text).contains '#' ||
          idents.any (fun i => ["typedef", "template", "friend",
            "operator"].contains i) ||
          idents.any macroLike then
        s!"hook:{field}:unaudited"
      else s!"hook:{field}:audited-nonwf"

example :
    extraClassAuditReason "extraClassDeclaration"
      "MemRefType getType() { return getResult().getType(); }" =
      "hook:extraClassDeclaration:audited-nonwf" := by
  native_decide

example :
    extraClassAuditReason "extraClassDeclaration"
      "LogicalResult verify();" =
      "hook:extraClassDeclaration:wf:verify" := by
  native_decide

example :
    extraClassAuditReason "extraClassDefinition"
      "LogicalResult FooOp::verifyRegions() { return success(); }" =
      "hook:extraClassDefinition:wf:verifyRegions" := by
  native_decide

example :
    extraClassAuditReason "extraClassDeclaration"
      "DECLARE_FOO_METHODS" =
      "hook:extraClassDeclaration:unaudited" := by
  native_decide

example :
    extraClassAuditReason "extraClassDeclaration"
      "// TODO: verify once migrated\nValue operands();" =
      "hook:extraClassDeclaration:audited-nonwf" := by
  native_decide

/-- Whether a declaration's unmodeled bodies include a WF
obligation. A body axis unmodeled only by non-WF hooks does not
block WF acceptance, and still blocks unqualified `exact`. -/
def Exactness.bodyBlocksWf (e : Exactness) : Bool :=
  match e.body with
  | .modeled => false
  | .unmodeled rs => rs.any bodyReasonBlocksWf

theorem bodyReasonBlocksWf_folder_canonicalizer :
    bodyReasonBlocksWf "hook:hasFolder" = false ∧
    bodyReasonBlocksWf "hook:hasCanonicalizer" = false ∧
    bodyReasonBlocksWf "hook:hasCanonicalizeMethod" = false := by
  decide

theorem bodyReasonBlocksWf_verifier_extraClass :
    bodyReasonBlocksWf "hook:hasVerifier" = true ∧
    bodyReasonBlocksWf "hook:hasRegionVerifier" = true ∧
    bodyReasonBlocksWf "hook:extraClassDeclaration" = true ∧
    bodyReasonBlocksWf "hook:extraClassDefinition" = true := by
  decide

/-- An unrecognized body reason blocks WF acceptance: the non-WF
scope is an enumerated list, not a default. -/
theorem bodyReasonBlocksWf_unrecognized {reason : String}
    (h : reason ∉ nonWfBodyReasons)
    (hd : ¬ reason.toList.take 25 =
      "attribute-default-opaque:".toList) :
    bodyReasonBlocksWf reason = true := by
  simpa [bodyReasonBlocksWf, List.contains_eq_mem, h] using hd

/-- Audited non-WF scope past hooks: defaults, effect summaries,
marker traits, and analysis interfaces do not block WF
acceptance, and still block unqualified `exact` on the body
axis. -/
theorem bodyReasonBlocksWf_symbol_conditional :
    bodyReasonBlocksWf
        "interface-membership-conditional:SymbolOpInterface" =
        false ∧
      bodyReasonBlocksWf
        "interface-membership-conditional:OtherInterface" =
        true := by
  decide

theorem bodyReasonBlocksWf_audited_nonwf :
    bodyReasonBlocksWf "attribute-default-opaque:fastmath" = false ∧
      bodyReasonBlocksWf
        "trait-contract-opaque:RecursiveMemoryEffects" = false ∧
      bodyReasonBlocksWf "native-trait-contract:Elementwise" = true ∧
      bodyReasonBlocksWf "native-trait-contract:AffineScope" =
        true ∧
      bodyReasonBlocksWf
        "interface-contract-unregistered:InferIntRangeInterface" =
        false := by
  decide

/-- Interfaces with a declared or C++ verifier, predicate leaves,
and structural parameterized traits keep blocking: the non-WF
list is an audit result, not a category default. -/
theorem bodyReasonBlocksWf_verifying_interfaces :
    bodyReasonBlocksWf
        "interface-contract-unregistered:InferTypeOpInterface" =
        true ∧
      bodyReasonBlocksWf
        "interface-contract-unregistered:LoopLikeOpInterface" =
        true ∧
      bodyReasonBlocksWf "cpred-leaf:AnyType" = true ∧
      bodyReasonBlocksWf "param-native-trait-contract:anonymous_1" =
        true := by
  decide

/-- Audited extra-class text with no WF-relevant member does not
block WF acceptance; a WF member or unauditable construct does. -/
theorem bodyReasonBlocksWf_extraClassAudit :
    bodyReasonBlocksWf
        "hook:extraClassDeclaration:audited-nonwf" = false ∧
      bodyReasonBlocksWf
        "hook:extraClassDefinition:audited-nonwf" = false ∧
      bodyReasonBlocksWf
        "hook:extraClassDeclaration:wf:verify" = true ∧
      bodyReasonBlocksWf
        "hook:extraClassDeclaration:unaudited" = true := by
  decide

/-- The schema of an operation: all six slot kinds plus the constraint
formula relating them. Inherent property slots and inherent attribute
slots are distinct storage semantics; discardable attributes are
undeclared and therefore not schema slots. Mechanism summaries are
separate results and are not fields here, so exactness cannot be
borrowed. -/
structure OpSchema where
  operands : List PortSlot
  results : List PortSlot
  properties : List AttrSlot
  inherentAttrs : List AttrSlot
  regions : List RegionSlot
  successors : List SuccessorSlot
  formula : Formula
deriving Repr

/-- An axiomatic declaration with provenance and two-axis exactness.
A structured operation's semantics beyond its slot schema is
declaration data and is carried here; `none` records that no such
semantics was captured, never that none exists. -/
structure Declaration where
  id : CtorId
  schema : OpSchema
  provenance : String
  exactness : Exactness
  structured : Option Linalg.DeclSemantics := none
  /-- Operand slot designated as the destination-style init range by
  declaration evidence: an exact `getDpsInitsMutable` definition in
  `extraClassDeclaration` returning that slot's mutable range
  (`DestinationStyleOpInterface.td`). `none` records that no such
  evidence was captured; the range is never guessed from a slot
  name or position. -/
  dpsInitSlot : Option String := none
  /-- C++ class name of the generated operation class, when ingestion
  captured it. Placement traits (`HasParent` / `HasAncestor`) name
  parent operations by this class name, not by operation identity;
  `none` records uncaptured evidence and placement stays unknown. -/
  cppClassName : Option String := none
deriving Repr

namespace Declaration

/-- Derived single-axis classification; see `Exactness.importClass`. -/
def importClass (d : Declaration) : ImportClass :=
  d.exactness.importClass

end Declaration

/-- Declaration environment: the registry against which op identity is
resolved. Membership is an environment fact, not a property of a name. -/
structure Environment where
  declarations : List Declaration
deriving Repr

namespace Environment

def lookup (env : Environment) (id : CtorId) : Option Declaration :=
  env.declarations.find? (fun d => d.id == id)

/-- Lookup soundness: a found declaration has the requested identity and
is a member of the environment. -/
theorem lookup_sound {env : Environment} {id : CtorId} {d : Declaration}
    (h : env.lookup id = some d) : d.id = id ∧ d ∈ env.declarations := by
  unfold lookup at h
  exact ⟨by simpa using List.find?_some h, List.mem_of_find?_eq_some h⟩

/-- An unregistered op has no declaration: checker conclusions about it
can only be structural or unknown. -/
theorem lookup_none_not_mem {env : Environment} {id : CtorId}
    (h : env.lookup id = none) :
    ∀ d ∈ env.declarations, d.id ≠ id := by
  intro d hd hid
  unfold lookup at h
  rw [List.find?_eq_none] at h
  exact h d hd (by simp [hid])

end Environment

#print axioms Environment.lookup_sound
#print axioms Environment.lookup_none_not_mem

end Essence
