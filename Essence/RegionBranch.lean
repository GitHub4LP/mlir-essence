import Essence.Yield
import Essence.Mechanism

/-!
# Region branch interface judgments

`RegionBranchOpInterface` (`ControlFlowInterfaces.td`, pinned
snapshot) describes control-flow edges between an operation, its
regions, and the terminators of those regions, with value forwarding
along each edge. The edge structure itself is per-operation C++
behavior: `getSuccessorRegions` has no default implementation, and
`getSuccessorInputs` / `getEntrySuccessorOperands` defaults (empty)
may be overridden. Capability is therefore determined only when
there is nothing any edge could forward to: the operation has
regions, no results, and no region entry block arguments, so every
successor input list is empty under any override.

Checking is the interface verifier's obligation
(`verifyRegionBranchOpInterface`): along every edge, successor
operand count equals successor input count and types are compatible,
by default equal. Declared forwarding edges are judged where they
are declared: a registered yield terminator forwarding to the parent
results is `Essence.Yield`'s verdict, reused here rather than
re-derived. Undeclared edge structure stays `unknown`; checking
accepts only in the determined corner where every possible edge
forwards no operands to no inputs, and a definite yield violation
rejects regardless of the undeclared remainder. Requiring type
equality absent a registered `areTypesCompatible` override is the
recorded remedy of `Essence.Yield`.

`RegionBranchTerminatorOpInterface` marks valid branch points. Its
verifier requires a terminator with zero results and zero
successors; the terminator trait is declaration-level, so checking
rejects a result- or successor-bearing instance and is otherwise
`unknown`, never borrowing the trait. Its successor operands
default to all operands and may be overridden per successor, so
capability is determined only for an operand-less terminator.
-/

namespace Essence

namespace RegionBranch

/-- Interface identity of the region branch interface. -/
def interfaceId : InterfaceId :=
  ⟨.op, ⟨"mlir", "RegionBranchOpInterface"⟩⟩

/-- Entry block arguments of a region, empty for a block-less
region. Successor inputs of a region are drawn from these. -/
def entryArgs : Region → List (ValueId × Term)
  | ⟨_, []⟩ => []
  | ⟨_, block :: _⟩ => block.args

/-- Nothing any region edge could forward to: regions present, no
results, and no region entry arguments. -/
def inputsDeterminedEmpty (op : Operation) : Bool :=
  !op.regions.isEmpty && op.results.isEmpty &&
    op.regions.all (fun r => (entryArgs r).isEmpty)

/-- Capability verdict: successor structure is per-operation
behavior, determined only when every successor input list is
necessarily empty. -/
def capabilityVerdict (op : Operation) : Verdict :=
  if inputsDeterminedEmpty op then .accept else .unknown

theorem capability_unknown_of_results {op : Operation}
    (h : op.results.isEmpty = false) :
    capabilityVerdict op = .unknown := by
  simp [capabilityVerdict, inputsDeterminedEmpty, h]

theorem capability_accept_iff {op : Operation} :
    capabilityVerdict op = .accept ↔
      inputsDeterminedEmpty op = true := by
  unfold capabilityVerdict
  split <;> simp_all

/-- Immediate terminators of the operation's regions: the last
operation of each block. Only these are region branch points;
deeper terminators belong to nested holders. -/
def immediateTerminators (op : Operation) : List Operation :=
  op.regions.flatMap (fun r => r.blocks.filterMap
    (fun b => b.ops.getLast?))

/-- Every possible edge forwards no operands to no inputs: inputs
determined empty, the operation itself has no operands to forward
on entry, and every immediate terminator is operand-less. -/
def edgesDeterminedEmpty (op : Operation) : Bool :=
  inputsDeterminedEmpty op && op.operands.isEmpty &&
    (immediateTerminators op).all (fun t => t.operands.isEmpty)

/-- Checking verdict: a region-less operation cannot implement the
interface. Otherwise declared yield edges are judged by
`Essence.Yield`, and the undeclared edge remainder is `unknown`
unless every possible edge is determined empty. -/
def checkingVerdict (registry : List Yield.Edge)
    (types : List (ValueId × Term)) (op : Operation) : Verdict :=
  if op.regions.isEmpty then .reject
  else Verdict.and
    (allVerdict (Yield.regionsVerdicts registry types op 0 op.regions))
    (if edgesDeterminedEmpty op then .accept else .unknown)

theorem checking_reject_of_no_regions
    {registry : List Yield.Edge} {types : List (ValueId × Term)}
    {op : Operation} (h : op.regions.isEmpty = true) :
    checkingVerdict registry types op = .reject := by
  simp [checkingVerdict, h]

/-- A definite yield violation rejects checking even though the
remaining edge structure is undeclared: `unknown` does not absorb
a determined reject. -/
theorem checking_reject_of_yield_reject
    {registry : List Yield.Edge} {types : List (ValueId × Term)}
    {op : Operation} {v : Verdict}
    (hv : v ∈ Yield.regionsVerdicts registry types op 0 op.regions)
    (hrej : v = .reject) :
    checkingVerdict registry types op = .reject := by
  unfold checkingVerdict
  have hne : op.regions.isEmpty = false := by
    cases hreg : op.regions with
    | nil => simp [hreg, Yield.regionsVerdicts] at hv
    | cons _ _ => simp
  rw [if_neg (by simp [hne])]
  have : allVerdict (Yield.regionsVerdicts registry types op 0
      op.regions) = .reject :=
    allVerdict_reject_of_mem hv hrej
  rw [this]
  cases edgesDeterminedEmpty op <;> rfl

/-- Checking accept implies the determined-empty corner: no
undeclared edge is silently accepted. -/
theorem checking_accept_determined
    {registry : List Yield.Edge} {types : List (ValueId × Term)}
    {op : Operation}
    (h : checkingVerdict registry types op = .accept) :
    edgesDeterminedEmpty op = true := by
  unfold checkingVerdict at h
  split at h
  · simp at h
  · cases he : edgesDeterminedEmpty op with
    | true => rfl
    | false =>
      simp only [he, Bool.false_eq_true, if_false] at h
      cases hv : allVerdict (Yield.regionsVerdicts registry types
          op 0 op.regions) <;>
        rw [hv] at h <;> exact absurd h (by decide)

end RegionBranch

namespace RegionBranchTerminator

/-- Interface identity of the region branch terminator
interface. -/
def interfaceId : InterfaceId :=
  ⟨.op, ⟨"mlir", "RegionBranchTerminatorOpInterface"⟩⟩

/-- Capability verdict: successor operands default to all operands
and may be overridden per successor, determined only when there
are no operands to forward. -/
def capabilityVerdict (op : Operation) : Verdict :=
  if op.operands.isEmpty then .accept else .unknown

theorem capability_unknown_of_operands {op : Operation}
    (h : op.operands.isEmpty = false) :
    capabilityVerdict op = .unknown := by
  simp [capabilityVerdict, h]

/-- Checking verdict: the interface verifier requires zero results
and zero successors, both definite from the instance; the
terminator trait itself is declaration-level and is not borrowed,
so a conforming instance remains `unknown`, not accepted. -/
def checkingVerdict (op : Operation) : Verdict :=
  if op.results.isEmpty && op.successors.isEmpty then .unknown
  else .reject

theorem checking_ne_accept (op : Operation) :
    checkingVerdict op ≠ .accept := by
  unfold checkingVerdict
  split <;> simp

theorem checking_reject_of_results {op : Operation}
    (h : op.results.isEmpty = false) :
    checkingVerdict op = .reject := by
  simp [checkingVerdict, h]

end RegionBranchTerminator

#print axioms RegionBranch.capability_accept_iff
#print axioms RegionBranch.checking_reject_of_yield_reject
#print axioms RegionBranch.checking_accept_determined
#print axioms RegionBranchTerminator.checking_ne_accept

end Essence
