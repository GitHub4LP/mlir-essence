import Essence.Formula

/-!
# Differential-oracle divergence accounting

A differential case compares an upstream parse/verify verdict (two-valued:
the oracle either accepts or rejects) with the Essence judgment on the same
mechanism (three-valued). The comparison itself is a judgment, stated here
so the corpus tool mirrors it rather than inventing its own taxonomy.

Divergence classes:

- `none`: the verdicts agree. An Essence `unknown` never agrees with
  either upstream verdict; unknown is not a weaker accept or reject.
- `remedy`: the verdicts diverge because Essence is deliberately stricter
  or more explicit than upstream, with a recorded counterpart judgment.
- `opaque`: the verdicts diverge because the deciding mechanism is an
  opaque boundary (an unregistered hook, a C++ predicate leaf, a dialect
  verifier body), so Essence judges `unknown` where upstream decides.
- `defect`: the divergence is unexplained. A defect is never accounted;
  it fails the differential run until it is fixed or reclassified with
  evidence.

`accountedVerdict` accepts exactly the accounted combinations. A stale
classification — `remedy` or `opaque` recorded where the verdicts in fact
agree — rejects, so the ledger cannot keep claiming a divergence that no
longer exists.
-/

namespace Essence

/-- Upstream oracle verdict: parse and verify either succeed or fail.
There is no upstream `unknown`; that asymmetry is the point of the
comparison. -/
inductive UpstreamVerdict where
  | accept
  | reject
deriving DecidableEq, Repr

/-- Why an upstream/Essence divergence is, or is not, accounted for. -/
inductive DivergenceClass where
  | none
  | remedy
  | opaque
  | defect
deriving DecidableEq, Repr

/-- Whether a differential case is accounted for. Acceptance here means
the divergence (or agreement) is classified with evidence; it never means
the two verdicts agree unless the class is `none`. -/
def accountedVerdict (upstream : UpstreamVerdict) (essence : Verdict)
    (cls : DivergenceClass) : Verdict :=
  match upstream, essence, cls with
  | _, _, .defect => .reject
  | .accept, .accept, .none => .accept
  | .reject, .reject, .none => .accept
  | .accept, .unknown, .remedy => .accept
  | .accept, .reject, .remedy => .accept
  | .reject, .accept, .remedy => .accept
  | .accept, .unknown, .opaque => .accept
  | .reject, .unknown, .opaque => .accept
  | _, _, _ => .reject

/-- A defect is never accounted, whatever the verdicts. -/
theorem accountedVerdict_defect (upstream : UpstreamVerdict)
    (essence : Verdict) :
    accountedVerdict upstream essence .defect = .reject := by
  cases upstream <;> cases essence <;> rfl

/-- Essence `unknown` with no divergence class is unaccounted: unknown
does not collapse into agreement with either upstream verdict. -/
theorem accountedVerdict_unknown_none (upstream : UpstreamVerdict) :
    accountedVerdict upstream .unknown .none = .reject := by
  cases upstream <;> rfl

/-- Accounted agreement requires class `none`: if both accept (or both
reject) and the case is accounted, no divergence is being claimed. -/
theorem accountedVerdict_agree_class_none {cls : DivergenceClass}
    (h : accountedVerdict .accept .accept cls = .accept) : cls = .none := by
  cases cls <;> simp_all [accountedVerdict]

theorem accountedVerdict_agree_reject_class_none {cls : DivergenceClass}
    (h : accountedVerdict .reject .reject cls = .accept) : cls = .none := by
  cases cls <;> simp_all [accountedVerdict]

/-- An accounted `opaque` case has Essence `unknown`: opacity explains
undecidedness, never a decided verdict that happens to differ. A decided
divergence must be a remedy or a defect. -/
theorem accountedVerdict_opaque_unknown {upstream : UpstreamVerdict}
    {essence : Verdict}
    (h : accountedVerdict upstream essence .opaque = .accept) :
    essence = .unknown := by
  cases upstream <;> cases essence <;> simp_all [accountedVerdict]

/-- An accounted `remedy` case genuinely diverges: the Essence verdict is
not the upstream verdict restated. -/
theorem accountedVerdict_remedy_diverges {upstream : UpstreamVerdict}
    {essence : Verdict}
    (h : accountedVerdict upstream essence .remedy = .accept) :
    ¬ (upstream = .accept ∧ essence = .accept) ∧
    ¬ (upstream = .reject ∧ essence = .reject) := by
  cases upstream <;> cases essence <;> simp_all [accountedVerdict]

/-! Specification examples: the recorded remedy and opaque shapes. -/

/-- Unregistered op: upstream accepts, Essence judges unknown, recorded
as a remedy. Accounted, not agreement. -/
example : accountedVerdict .accept .unknown .remedy = .accept := rfl

/-- Residual unrealized conversion cast: upstream accepts, Essence
rejects, recorded as a remedy. -/
example : accountedVerdict .accept .reject .remedy = .accept := rfl

/-- A valid registered operation whose declaration carries unregistered
hooks: upstream accepts, Essence is unknown at the opaque boundary. -/
example : accountedVerdict .accept .unknown .opaque = .accept := rfl

/-- The same case with no class recorded is unaccounted. -/
example : accountedVerdict .accept .unknown .none = .reject := rfl

#print axioms accountedVerdict_defect
#print axioms accountedVerdict_unknown_none
#print axioms accountedVerdict_opaque_unknown
#print axioms accountedVerdict_remedy_diverges

end Essence
