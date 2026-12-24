import Essence.Graph
import Essence.Mechanism

/-!
# Alignment attribute interface judgment

`AlignmentAttrOpInterface` (`AlignmentAttrInterface.td`, pinned
snapshot) exposes an optional alignment attribute as an
`llvm::MaybeAlign` through `getMaybeAlign`. Its default implementation
is declaration data in the `.td` file: an absent, non-positive, or
non-power-of-two alignment yields no alignment, and a positive
power of two yields itself. Operations may override the accessor for a
differently named attribute, so a schema without an `alignment` slot
decides nothing here.

Capability and checking are separate judgments. Capability computes
the `MaybeAlign` the default implementation returns, defensive
masking included. Checking is the validation obligation the interface
expects of trait implementations — a present alignment is a positive
power of two — so a masked value is capable of answering and still
rejected by checking. Neither verdict borrows the other, and the
interface declares no verifier of its own: checking here is the
recorded obligation, not an upstream verify body.
-/

namespace Essence

namespace Alignment

/-- Interface identity of the alignment attribute interface. -/
def interfaceId : InterfaceId :=
  ⟨.op, ⟨"mlir", "AlignmentAttrOpInterface"⟩⟩

/-- Whether the schema declares the `alignment` slot the default
accessor reads, in either inherent channel. -/
def declaresSlot (schema : OpSchema) : Bool :=
  (schema.properties ++ schema.inherentAttrs).any
    (fun slot => slot.name == "alignment")

/-- Alignment values carried by an instance, from the inherent
channels only: a discardable attribute of the same name is not the
declared alignment. -/
def values (op : Operation) : List Term :=
  ((op.properties ++ op.inherentAttrs).filter
    (fun entry => entry.1 == "alignment")).map Prod.snd

/-- Positive power of two, the validity condition on a present
alignment. -/
def isValidAlignment (value : Int) : Bool :=
  0 < value && Nat.isPowerOfTwo value.toNat

/-- The `MaybeAlign` the default implementation returns for a carried
value: itself when valid, none otherwise. -/
def maybeAlignOfValue (value : Int) : Option Nat :=
  if isValidAlignment value then some value.toNat else none

/-- Capability verdict for one instance against its schema. Accept
means the default `getMaybeAlign` answer is determined: no alignment
carried, or an integer alignment whose masked result is computed.
A schema without the slot is `unknown` (an override accessor may
exist), a non-integer carried term is `unknown` (its integer meaning
is not kernel data), and duplicate carried values reject. -/
def capabilityVerdict (schema : OpSchema) (op : Operation) : Verdict :=
  if !declaresSlot schema then .unknown
  else match values op with
    | [] => .accept
    | [.int _] => .accept
    | [_] => .unknown
    | _ :: _ :: _ => .reject

/-- The computed `MaybeAlign`, present exactly when capability
accepts: outer `none` is undetermined, inner `none` is determined
absence of alignment. -/
def maybeAlign (schema : OpSchema) (op : Operation) :
    Option (Option Nat) :=
  if !declaresSlot schema then none
  else match values op with
    | [] => some none
    | [.int value] => some (maybeAlignOfValue value)
    | _ => none

/-- Checking verdict: a present alignment must be a positive power
of two. Absence accepts; an undetermined accessor or value form is
`unknown`; duplicates reject. This is stricter than the defensive
masking in capability, by design. -/
def checkingVerdict (schema : OpSchema) (op : Operation) : Verdict :=
  if !declaresSlot schema then .unknown
  else match values op with
    | [] => .accept
    | [.int value] =>
        if isValidAlignment value then .accept else .reject
    | [_] => .unknown
    | _ :: _ :: _ => .reject

theorem capability_unknown_of_no_slot {schema : OpSchema}
    {op : Operation} (h : declaresSlot schema = false) :
    capabilityVerdict schema op = .unknown := by
  unfold capabilityVerdict
  simp [h]

theorem checking_unknown_of_no_slot {schema : OpSchema}
    {op : Operation} (h : declaresSlot schema = false) :
    checkingVerdict schema op = .unknown := by
  unfold checkingVerdict
  simp [h]

/-- Accepted capability determines the `MaybeAlign` answer. -/
theorem maybeAlign_isSome_of_capability_accept {schema : OpSchema}
    {op : Operation} (h : capabilityVerdict schema op = .accept) :
    (maybeAlign schema op).isSome = true := by
  unfold capabilityVerdict maybeAlign at *
  by_cases hs : declaresSlot schema
  · simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at *
    match hv : values op with
    | [] => simp
    | [.int _] => simp
    | [.ctor _ _ _] => simp [hv] at h
    | [.var _] => simp [hv] at h
    | [.str _] => simp [hv] at h
    | _ :: _ :: _ => simp [hv] at h
  · simp at hs
    simp [hs] at h

/-- A valid carried alignment is both capable and checked, and the
computed alignment is the value itself. -/
theorem valid_alignment_accepts {schema : OpSchema} {op : Operation}
    {value : Int} (hs : declaresSlot schema = true)
    (hv : values op = [.int value]) (hvalid : isValidAlignment value) :
    capabilityVerdict schema op = .accept ∧
    checkingVerdict schema op = .accept ∧
    maybeAlign schema op = some (some value.toNat) := by
  unfold capabilityVerdict checkingVerdict maybeAlign maybeAlignOfValue
  simp [hs, hv, hvalid]

/-- Masking is not validity: an invalid carried alignment still
answers capability with no alignment, and checking rejects it. -/
theorem invalid_alignment_masked_but_rejected {schema : OpSchema}
    {op : Operation} {value : Int} (hs : declaresSlot schema = true)
    (hv : values op = [.int value])
    (hvalid : isValidAlignment value = false) :
    capabilityVerdict schema op = .accept ∧
    checkingVerdict schema op = .reject ∧
    maybeAlign schema op = some none := by
  unfold capabilityVerdict checkingVerdict maybeAlign maybeAlignOfValue
  simp [hs, hv, hvalid]

/-- Absent alignment under a declared slot accepts both questions
with determined absence. -/
theorem absent_alignment_accepts {schema : OpSchema} {op : Operation}
    (hs : declaresSlot schema = true) (hv : values op = []) :
    capabilityVerdict schema op = .accept ∧
    checkingVerdict schema op = .accept ∧
    maybeAlign schema op = some none := by
  unfold capabilityVerdict checkingVerdict maybeAlign
  simp [hs, hv]

/-- Checking accept implies capability accept: a checked instance
always has a determined `MaybeAlign`. The converse fails by
`invalid_alignment_masked_but_rejected`. -/
theorem capability_accept_of_checking_accept {schema : OpSchema}
    {op : Operation} (h : checkingVerdict schema op = .accept) :
    capabilityVerdict schema op = .accept := by
  unfold checkingVerdict capabilityVerdict at *
  by_cases hs : declaresSlot schema
  · simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at *
    match hv : values op with
    | [] => rfl
    | [.int value] =>
        by_cases hvalid : isValidAlignment value <;>
          simp [hv, hvalid] at h ⊢
    | [.ctor _ _ _] => simp [hv] at h
    | [.var _] => simp [hv] at h
    | [.str _] => simp [hv] at h
    | _ :: _ :: _ => simp [hv] at h
  · simp [Bool.not_eq_true] at hs
    simp [hs] at h

#print axioms Alignment.maybeAlign_isSome_of_capability_accept
#print axioms Alignment.valid_alignment_accepts
#print axioms Alignment.invalid_alignment_masked_but_rejected
#print axioms Alignment.capability_accept_of_checking_accept

end Alignment

end Essence
