import Essence.Formula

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

/-- Classification of an ingested declaration. `exact` requires full
structure, no unregistered hook, and every opaque leaf accounted for;
anything less must downgrade with a recorded reason. -/
inductive ImportClass where
  | exact
  | opaqueBoundary (reasons : List String)
  | fallback (reason : String)
  | outOfScope (reason : String)
deriving DecidableEq, Repr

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

/-- An axiomatic declaration with provenance and import classification. -/
structure Declaration where
  id : CtorId
  schema : OpSchema
  provenance : String
  importClass : ImportClass
deriving Repr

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
