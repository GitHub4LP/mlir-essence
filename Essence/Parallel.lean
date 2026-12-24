import Essence.Graph
import Essence.Mechanism

/-!
# In-parallel interface judgment

`InParallelOpInterface` (`ParallelCombiningOpInterface.td`, pinned
snapshot) marks an operation holding the region in which parallel
combining operations contribute to its results. Its verifier
(`verifyInParallelOpInterface`) is fully structural: exactly one
region, and that region has exactly one block. Checking is
therefore determined in both directions, unlike interfaces whose
verifier consults a per-operation predicate.

Capability is the other question and stays separate:
`getYieldingOps` and `getParentResult` delegate to per-operation
methods with no default, so which operations in the region yield
contributions, and to which parent result, is opaque behavior.
Capability is `unknown` even for an instance checking accepts;
neither verdict borrows the other. The companion
`ParallelCombiningOpInterface` itself has no verifier and only
per-operation methods, so it remains an opaque boundary.
-/

namespace Essence

namespace InParallel

/-- Interface identity of the in-parallel interface. -/
def interfaceId : InterfaceId :=
  ⟨.op, ⟨"mlir", "InParallelOpInterface"⟩⟩

/-- Checking verdict: exactly one region with exactly one block,
the interface verifier's whole obligation. -/
def checkingVerdict (op : Operation) : Verdict :=
  match op.regions with
  | [⟨_, [_]⟩] => .accept
  | _ => .reject

theorem checking_accept_iff {op : Operation} :
    checkingVerdict op = .accept ↔
      ∃ kind block, op.regions = [⟨kind, [block]⟩] := by
  unfold checkingVerdict
  match h : op.regions with
  | [⟨kind, [block]⟩] => simp [h]
  | [] => simp [h]
  | [⟨_, []⟩] => simp [h]
  | [⟨_, _ :: _ :: _⟩] => simp [h]
  | _ :: _ :: _ => simp [h]

theorem checking_reject_of_no_regions {op : Operation}
    (h : op.regions = []) :
    checkingVerdict op = .reject := by
  simp [checkingVerdict, h]

/-- Capability verdict: yielding operations and parent-result
mapping are per-operation methods, determined by no instance
shape. -/
def capabilityVerdict (_op : Operation) : Verdict := .unknown

theorem capability_ne_accept (op : Operation) :
    capabilityVerdict op ≠ .accept := by
  simp [capabilityVerdict]

/-- A structurally conforming instance checks and is still
capability-unknown: checking does not borrow capability. -/
theorem checking_accept_capability_unknown {op : Operation}
    (h : checkingVerdict op = .accept) :
    capabilityVerdict op = .unknown := rfl

#print axioms checking_accept_iff
#print axioms capability_ne_accept

end InParallel

end Essence
