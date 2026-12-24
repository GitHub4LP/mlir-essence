import Essence.Typing
import Essence.Mechanism

/-!
# Branch and cast interface judgments

`BranchOpInterface` (`ControlFlowInterfaces.td`, pinned snapshot)
forwards operands to successor block arguments. Which operands are
produced and which forwarded is per-operation C++ behavior
(`getSuccessorOperands`), so capability is determined only when
there is nothing to forward. Checking is the interface verifier's
obligation, already judged edge by edge as
`Typing.successorVerdict`: operand count against argument count,
and carried types against argument types under the default
`areTypesCompatible` (type equality). An overriding compatibility
predicate is opaque; requiring equality absent a registered
override is the recorded remedy of `Essence.Typing`, not a claim
about the override.

`CastOpInterface` (`CastInterfaces.td`, pinned snapshot) converts
input types to output types. Its compatibility predicate
`areCastCompatible` is a static C++ method with no default, so it
is opaque by name. What is determined without it: the verifier
rejects a cast with no results before consulting the predicate,
and the fold trait removes a cast whose input and output types
match one-to-one. Capability therefore accepts exactly the
identity-typed cast (determined removable), checking rejects
exactly the result-less cast, and every other instance is
`unknown` on both questions. Neither verdict borrows the other:
an identity cast is capable and still unchecked, because the
verifier consults the opaque predicate regardless.
-/

namespace Essence

namespace Branch

/-- Interface identity of the branch interface. -/
def interfaceId : InterfaceId :=
  ⟨.op, ⟨"mlir", "BranchOpInterface"⟩⟩

/-- Capability verdict: the produced/forwarded split of successor
operands is determined only when the operation forwards nothing.
With successors present the split is per-operation behavior and
capability is `unknown`, never guessed from operand position. -/
def capabilityVerdict (op : Operation) : Verdict :=
  if op.successors.isEmpty then .accept else .unknown

/-- Checking verdict: every successor edge against its target
block, the interface verifier's obligation under default type
compatibility. -/
def checkingVerdict (types : List (ValueId × Term))
    (blocks : List Block) (op : Operation) : Verdict :=
  allVerdict (op.successors.map (Typing.successorVerdict types blocks))

theorem capability_unknown_of_successors {op : Operation}
    (h : op.successors.isEmpty = false) :
    capabilityVerdict op = .unknown := by
  simp [capabilityVerdict, h]

theorem capability_accept_of_no_successors {op : Operation}
    (h : op.successors.isEmpty = true) :
    capabilityVerdict op = .accept := by
  simp [capabilityVerdict, h]

/-- Checking accepts exactly when every edge accepts; an operation
with no successors checks vacuously. -/
theorem checking_accept_iff {types : List (ValueId × Term)}
    {blocks : List Block} {op : Operation} :
    checkingVerdict types blocks op = .accept ↔
      ∀ succ ∈ op.successors,
        Typing.successorVerdict types blocks succ = .accept := by
  unfold checkingVerdict
  rw [allVerdict_accept_iff]
  constructor
  · intro h succ hs
    exact h _ (List.mem_map_of_mem hs)
  · intro h v hv
    obtain ⟨succ, hs, rfl⟩ := List.mem_map.mp hv
    exact h succ hs

/-- A count-mismatched edge rejects checking outright: arity is
not overridable by a compatibility predicate. -/
theorem checking_reject_of_count_mismatch
    {types : List (ValueId × Term)} {blocks : List Block}
    {op : Operation} {succ : BlockId × List ValueId}
    {target : Block} (hs : succ ∈ op.successors)
    (ht : blocks.find? (fun b => b.id == succ.1) = some target)
    (hlen : succ.2.length ≠ target.args.length) :
    checkingVerdict types blocks op = .reject := by
  unfold checkingVerdict
  exact allVerdict_reject_of_mem (List.mem_map_of_mem hs)
    (Typing.successorVerdict_count_mismatch ht hlen)

end Branch

namespace CastInterface

/-- Interface identity of the cast interface. -/
def interfaceId : InterfaceId :=
  ⟨.op, ⟨"mlir", "CastOpInterface"⟩⟩

/-- Operand types carried by the typing environment, present only
when every operand's type is determined. -/
def operandTypes (types : List (ValueId × Term)) (op : Operation) :
    Option (List Term) :=
  op.operands.mapM (Typing.typeOf? types)

/-- Identity-typed: operand types determined, ground, and equal
one-to-one to result types — the fold trait's removal case. -/
def isIdentityTyped (types : List (ValueId × Term))
    (op : Operation) : Bool :=
  match operandTypes types op with
  | none => false
  | some inputs =>
      !inputs.isEmpty &&
        (inputs.zip (op.results.map Prod.snd)).all
          (fun p => p.1.beq p.2 && p.1.isGround) &&
        inputs.length == op.results.length

/-- Capability verdict: determined exactly for the identity-typed
cast, whose fold removal needs no compatibility predicate. Every
other cast's capability is the opaque `areCastCompatible`. -/
def capabilityVerdict (types : List (ValueId × Term))
    (op : Operation) : Verdict :=
  if isIdentityTyped types op then .accept else .unknown

/-- Checking verdict: the verifier rejects a result-less cast
before consulting the predicate; with results present, checking
is the opaque predicate and stays `unknown`. -/
def checkingVerdict (op : Operation) : Verdict :=
  if op.results.isEmpty then .reject else .unknown

theorem checking_reject_of_no_results {op : Operation}
    (h : op.results.isEmpty = true) :
    checkingVerdict op = .reject := by
  simp [checkingVerdict, h]

/-- Checking never accepts: no instance is verified without the
opaque predicate. -/
theorem checking_ne_accept (op : Operation) :
    checkingVerdict op ≠ .accept := by
  unfold checkingVerdict
  split <;> simp

/-- Capability accept is exactly the identity-typed case. -/
theorem capability_accept_iff {types : List (ValueId × Term)}
    {op : Operation} :
    capabilityVerdict types op = .accept ↔
      isIdentityTyped types op = true := by
  unfold capabilityVerdict
  split
  · simp_all
  · simp_all

/-- An identity-typed cast is capable and still unchecked:
capability does not borrow checking. -/
theorem identity_capable_unchecked {types : List (ValueId × Term)}
    {op : Operation} (h : isIdentityTyped types op = true) :
    capabilityVerdict types op = .accept ∧
      checkingVerdict op = .unknown := by
  constructor
  · exact capability_accept_iff.mpr h
  · unfold checkingVerdict isIdentityTyped at *
    match hop : operandTypes types op with
    | none => simp [hop] at h
    | some inputs =>
      simp only [hop] at h
      have hlen : inputs.length = op.results.length := by
        have := Bool.and_eq_true_iff.mp h |>.2
        simpa using this
      have hne : inputs.isEmpty = false := by
        have := Bool.and_eq_true_iff.mp h |>.1
        have := Bool.and_eq_true_iff.mp this |>.1
        simpa using this
      have : op.results.isEmpty = false := by
        cases hr : op.results with
        | nil =>
          simp [hr] at hlen
          simp [hlen] at hne
        | cons r rs => simp
      simp [this]

end CastInterface

#print axioms Branch.checking_accept_iff
#print axioms Branch.checking_reject_of_count_mismatch
#print axioms CastInterface.checking_ne_accept
#print axioms CastInterface.identity_capable_unchecked

end Essence
