import Essence.Morphism

/-!
# Minimal rewrite engine

The engine is in the certified layer: it searches, it does not judge.
A rule only proposes candidate target graphs; a candidate is applied
exactly when the morphism judgment accepts it as a same-boundary
rewrite. The engine therefore cannot apply a target that is ill-formed,
unknown, or cast-bearing, because acceptance is not its to redefine.

Candidate enumeration is exhaustive over the supplied rules for the
current graph, and classification examines every candidate: a rejected
or unknown candidate never stops the search for an accepted one.
Greedy choice is the first accepted candidate in enumeration order.
Pattern benefit is a selection judgment layered on top of
applicability, never legality: a higher-benefit applicable pattern
preempts a lower one, an equal-benefit applicable rival leaves the
choice to driver order and is therefore `unknown` here, and no
benefit value makes an inapplicable pattern applicable or an
accepted morphism rejected.

Report semantics are part of the judgment surface, stated before any
driver breadth:

- `converged`: enumeration completed, no candidate accepts, none is
  unknown, and none carries cast residue — a certified fixpoint
  relative to the supplied rules, not a completeness claim about
  rewrites the rules do not propose.
- `blocked`: no candidate accepts and at least one is `unknown`
  (for example a target whose well-formedness is undecided).
  Blocked work is never reported as converged: unknown is not
  evidence that no rewrite applies.
- `castResidue`: no candidate accepts and at least one proposed
  target definitely carries an unrealized conversion cast.
- `partialProgress`: fuel ran out after at least one applied step while an
  accepted candidate remained.
- `fuelExhausted`: fuel ran out before any step while an accepted
  candidate remained.
- `skipped`: no rules were supplied, so nothing was examined;
  vacuous enumeration is not convergence.

What this engine proves: every applied step is an accepted morphism,
enumeration does not stop at the first failure, `converged` implies no
accepted candidate in the final enumeration, and applied steps are
bounded by fuel. What it does not prove: progress toward any normal
form, completeness over unproposed rewrites, or termination of the
rewrite relation itself — fuel bounds the driver, not the relation.
-/

namespace Essence

namespace Engine

/-- A rewrite rule as an untrusted proposer of candidate targets.
Proposing is not judging: every proposal still faces the morphism
judgment. -/
structure Rule where
  name : String
  propose : Graph → List Graph

/-- The judgment context an engine run is certified against. -/
structure Context where
  declarations : DeclarationContext
  oracle : Oracle
  wfFuel : Nat
  noTerminator : Verdict
  legality : LegalityRegistry
  materialization : MaterializationRegistry

/-- Diagonal correspondence between two boundaries, stated by port
position. If the target boundary differs, the τ judgment — not the
engine — rejects or leaves the candidate unknown. -/
def diagonalTau (src tgt : Graph) : Tau src.boundary tgt.boundary where
  links := src.boundary.ports.map (fun p => (p, p))
  dropped := []
  created := []
  provenance := "engine-diagonal"

/-- The morphism a candidate is judged as: a same-boundary rewrite. -/
def candidateMorphism (rule : Rule) (src tgt : Graph) :
    Morphism src tgt where
  kind := .rewrite
  tau := diagonalTau src tgt
  provenance := rule.name

/-- Candidate acceptance is morphism acceptance, verbatim. -/
def candidateVerdict (ec : Context) (rule : Rule)
    (src tgt : Graph) : Verdict :=
  (candidateMorphism rule src tgt).verdict ec.declarations ec.oracle
    ec.wfFuel ec.noTerminator ec.legality ec.materialization

/-- One enumerated candidate with its judgment. -/
structure Candidate where
  rule : Rule
  target : Graph
  verdict : Verdict

/-- Exhaustive enumeration over the supplied rules. Every proposal
appears, with its verdict; nothing is pruned before judgment. -/
def enumerate (ec : Context) (rules : List Rule) (g : Graph) :
    List Candidate :=
  rules.flatMap (fun rule =>
    (rule.propose g).map (fun tgt =>
      ⟨rule, tgt, candidateVerdict ec rule g tgt⟩))

/-- Every proposal of every supplied rule is enumerated, judged by
the morphism judgment. -/
theorem mem_enumerate {ec : Context} {rules : List Rule} {g : Graph}
    {rule : Rule} {tgt : Graph}
    (hrule : rule ∈ rules) (hprop : tgt ∈ rule.propose g) :
    ⟨rule, tgt, candidateVerdict ec rule g tgt⟩ ∈
      enumerate ec rules g := by
  unfold enumerate
  rw [List.mem_flatMap]
  exact ⟨rule, hrule, List.mem_map.mpr ⟨tgt, hprop, rfl⟩⟩

/-- First accepted entry of a classified list. Rejected and unknown
entries are skipped, not terminal. -/
def firstAcceptedBy {α : Type} (verdictOf : α → Verdict) :
    List α → Option α
  | [] => none
  | a :: rest =>
      if verdictOf a = .accept then some a
      else firstAcceptedBy verdictOf rest

theorem firstAcceptedBy_sound {α : Type} {verdictOf : α → Verdict}
    {cs : List α} {a : α}
    (h : firstAcceptedBy verdictOf cs = some a) :
    a ∈ cs ∧ verdictOf a = .accept := by
  induction cs with
  | nil => simp [firstAcceptedBy] at h
  | cons c rest ih =>
      unfold firstAcceptedBy at h
      split at h
      · rename_i hacc
        injection h with h
        subst h
        exact ⟨by simp, hacc⟩
      · have := ih h
        exact ⟨by simp [this.1], this.2⟩

/-- Enumeration does not stop at the first failure: if any candidate
accepts, one is found, however many rejected or unknown candidates
precede it. -/
theorem firstAcceptedBy_complete {α : Type} {verdictOf : α → Verdict}
    {cs : List α} {a : α}
    (hmem : a ∈ cs) (hacc : verdictOf a = .accept) :
    ∃ b, firstAcceptedBy verdictOf cs = some b := by
  induction cs with
  | nil => simp at hmem
  | cons c rest ih =>
      unfold firstAcceptedBy
      split
      · exact ⟨c, rfl⟩
      · rw [List.mem_cons] at hmem
        cases hmem with
        | inl h => subst h; contradiction
        | inr h => exact ih h

/-- A pattern competing for one site: its static benefit and the
three-valued applicability of its match at that site. Benefit is
declared at pattern construction upstream (`PatternBenefit`,
pinned snapshot); applicability is the match outcome, where a
definite match failure is `reject` and an undecided match is
`unknown`, not a silent non-match. -/
structure PatternCandidate where
  name : String
  benefit : Nat
  applicability : Verdict
deriving DecidableEq, Repr

/-- Benefit selection judgment: is `chosen` the pattern a
benefit-ordered applicator selects from `candidates` at this
site? Selection accepts exactly when the chosen pattern is
applicable and every rival is either inapplicable or of strictly
lower benefit. A definitely applicable higher-benefit rival
preempts, so selection rejects; an equal-benefit applicable
rival, or a rival of at least equal benefit whose applicability
is undecided, leaves the outcome to driver order or to the
undecided match, so selection is `unknown`. An inapplicable
chosen pattern rejects whatever its benefit, and a chosen
pattern absent from the candidate list is `unknown`, not
selected by default. -/
def selectionVerdict (candidates : List PatternCandidate)
    (chosen : PatternCandidate) : Verdict :=
  if chosen ∉ candidates then .unknown
  else match chosen.applicability with
    | .reject => .reject
    | .unknown => .unknown
    | .accept =>
      if candidates.any (fun o => o.name ≠ chosen.name ∧
          o.applicability = .accept ∧
          chosen.benefit < o.benefit) then .reject
      else if candidates.any (fun o => o.name ≠ chosen.name ∧
          chosen.benefit ≤ o.benefit ∧
          o.applicability ≠ .reject) then .unknown
      else .accept

/-- Selection acceptance decomposes: the chosen pattern is a
candidate, is applicable, and no rival of at least equal benefit
is applicable or undecided. -/
theorem selectionVerdict_accept {candidates : List PatternCandidate}
    {chosen : PatternCandidate}
    (h : selectionVerdict candidates chosen = .accept) :
    chosen ∈ candidates ∧ chosen.applicability = .accept ∧
      ∀ o ∈ candidates, o.name ≠ chosen.name →
        chosen.benefit ≤ o.benefit →
        o.applicability = .reject := by
  unfold selectionVerdict at h
  split at h
  · cases h
  · rename_i hmem
    have hmem : chosen ∈ candidates := of_not_not hmem
    split at h
    · cases h
    · cases h
    · rename_i happ
      split at h
      · cases h
      · rename_i hpreempt
        split at h
        · cases h
        · rename_i htie
          refine ⟨hmem, happ, ?_⟩
          intro o ho hname hbenefit
          by_contra hrej
          exact htie (List.any_eq_true.mpr
            ⟨o, ho, by simp [hname, hbenefit, hrej]⟩)

/-- A definitely applicable higher-benefit rival preempts:
selection of the lower-benefit pattern rejects, whatever the
lower pattern's own applicability. -/
theorem selectionVerdict_reject_of_higher
    {candidates : List PatternCandidate}
    {chosen rival : PatternCandidate}
    (hmem : chosen ∈ candidates)
    (happ : chosen.applicability = .accept)
    (hrival : rival ∈ candidates)
    (hname : rival.name ≠ chosen.name)
    (hrapp : rival.applicability = .accept)
    (hbenefit : chosen.benefit < rival.benefit) :
    selectionVerdict candidates chosen = .reject := by
  unfold selectionVerdict
  rw [if_neg (by simpa using hmem), happ]
  rw [if_pos]
  exact List.any_eq_true.mpr
    ⟨rival, hrival, by simp [hname, hrapp, hbenefit]⟩

/-- An inapplicable chosen pattern is never selected, whatever
its benefit: benefit does not manufacture applicability. -/
theorem selectionVerdict_reject_of_inapplicable
    {candidates : List PatternCandidate}
    {chosen : PatternCandidate}
    (hmem : chosen ∈ candidates)
    (happ : chosen.applicability = .reject) :
    selectionVerdict candidates chosen = .reject := by
  unfold selectionVerdict
  rw [if_neg (by simpa using hmem), happ]

/-- An undecided chosen match leaves selection undecided:
unknown applicability is not a non-match. -/
theorem selectionVerdict_unknown_of_undecided
    {candidates : List PatternCandidate}
    {chosen : PatternCandidate}
    (hmem : chosen ∈ candidates)
    (happ : chosen.applicability = .unknown) :
    selectionVerdict candidates chosen = .unknown := by
  unfold selectionVerdict
  rw [if_neg (by simpa using hmem), happ]

/- Selection examples: preemption, tie, undecided rival, and a
lower-benefit undecided rival that cannot preempt. -/
#guard selectionVerdict [⟨"low", 1, .accept⟩, ⟨"high", 2, .accept⟩]
    ⟨"low", 1, .accept⟩ == .reject
#guard selectionVerdict [⟨"low", 1, .accept⟩, ⟨"high", 2, .accept⟩]
    ⟨"high", 2, .accept⟩ == .accept
#guard selectionVerdict [⟨"a", 1, .accept⟩, ⟨"b", 1, .accept⟩]
    ⟨"a", 1, .accept⟩ == .unknown
#guard selectionVerdict [⟨"a", 1, .accept⟩, ⟨"b", 2, .unknown⟩]
    ⟨"a", 1, .accept⟩ == .unknown
#guard selectionVerdict [⟨"a", 2, .accept⟩, ⟨"b", 1, .unknown⟩]
    ⟨"a", 2, .accept⟩ == .accept
#guard selectionVerdict [⟨"a", 1, .accept⟩]
    ⟨"absent", 9, .accept⟩ == .unknown

/-- Engine report taxonomy. Distinct constructors, never merged:
success of some steps implies none of convergence, completeness,
or cast-freedom. -/
inductive Report where
  | converged
  | blocked
  | castResidue
  | partialProgress
  | fuelExhausted
  | skipped
deriving DecidableEq, Repr

/-- The outcome of a run: final graph, report, and applied steps. -/
structure Outcome where
  graph : Graph
  report : Report
  applied : Nat

/-- Classification of a completed enumeration with no accepted
candidate. Cast residue is definite; unknown blocks convergence;
only an all-rejected, cast-free enumeration converges. -/
def classify (cs : List Candidate) : Report :=
  if cs.any (fun c =>
      castResidueVerdict (Definition.regionOps c.target.body) =
        .reject) then
    .castResidue
  else if cs.any (fun c => c.verdict = .unknown) then
    .blocked
  else
    .converged

/-- Greedy run bounded by fuel. Each step re-enumerates from the new
graph and applies the first accepted candidate. -/
def runAux (ec : Context) (rules : List Rule) :
    Nat → Nat → Graph → Outcome
  | 0, applied, g =>
      let cs := enumerate ec rules g
      if rules.isEmpty then ⟨g, .skipped, applied⟩
      else if cs.any (fun c => c.verdict = .accept) then
        ⟨g, if applied = 0 then .fuelExhausted
          else .partialProgress, applied⟩
      else ⟨g, classify cs, applied⟩
  | fuel + 1, applied, g =>
      if rules.isEmpty then ⟨g, .skipped, applied⟩
      else
        match firstAcceptedBy Candidate.verdict
            (enumerate ec rules g) with
        | some c => runAux ec rules fuel (applied + 1) c.target
        | none => ⟨g, classify (enumerate ec rules g), applied⟩

theorem runAux_zero (ec : Context) (rules : List Rule)
    (applied : Nat) (g : Graph) :
    runAux ec rules 0 applied g =
      (let cs := enumerate ec rules g
       if rules.isEmpty then ⟨g, .skipped, applied⟩
       else if cs.any (fun c => c.verdict = .accept) then
         ⟨g, if applied = 0 then .fuelExhausted
           else .partialProgress, applied⟩
       else ⟨g, classify cs, applied⟩) := rfl

theorem runAux_succ (ec : Context) (rules : List Rule)
    (fuel applied : Nat) (g : Graph) :
    runAux ec rules (fuel + 1) applied g =
      (if rules.isEmpty then ⟨g, .skipped, applied⟩
       else
         match firstAcceptedBy Candidate.verdict
             (enumerate ec rules g) with
         | some c => runAux ec rules fuel (applied + 1) c.target
         | none => ⟨g, classify (enumerate ec rules g), applied⟩) :=
  rfl

/-- Run the engine with a fuel bound. -/
def run (ec : Context) (rules : List Rule) (fuel : Nat)
    (g : Graph) : Outcome :=
  runAux ec rules fuel 0 g

/-- An applied candidate was judged accept by the morphism judgment,
so its target is well-formed and cast-free: the engine never applies
an ill-formed, unknown, or cast-bearing target. -/
theorem applied_target_wellFormed {ec : Context} {rule : Rule}
    {src tgt : Graph}
    (h : candidateVerdict ec rule src tgt = .accept) :
    WellFormed.graphVerdict ec.declarations ec.oracle ec.wfFuel
        ec.noTerminator tgt = .accept ∧
      castResidueVerdict (Definition.regionOps tgt.body) = .accept := by
  have hd := Morphism.verdict_accept h
  exact ⟨hd.2.1, hd.2.2.2.2⟩

/-- Applied steps are bounded by the fuel supplied. -/
theorem runAux_applied_le (ec : Context) (rules : List Rule) :
    ∀ (fuel applied : Nat) (g : Graph),
      (runAux ec rules fuel applied g).applied ≤ applied + fuel := by
  intro fuel
  induction fuel with
  | zero =>
      intro applied g
      rw [runAux_zero]
      dsimp only
      split <;> simp
      split <;> simp
  | succ fuel ih =>
      intro applied g
      rw [runAux_succ]
      split
      · simp
      · split
        · rename_i c _
          have := ih (applied + 1) c.target
          omega
        · simp

/-- Classification alone certifies absence of unknown and cast
residue; absence of acceptance is a property of the run that calls
it, proved below. -/
theorem classify_converged {cs : List Candidate}
    (h : classify cs = .converged) :
    (∀ c ∈ cs, c.verdict ≠ .unknown) ∧
      ∀ c ∈ cs, castResidueVerdict
        (Definition.regionOps c.target.body) ≠ .reject := by
  unfold classify at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · rename_i hcast hunknown
      constructor
      · intro c hc hunk
        apply hunknown
        rw [List.any_eq_true]
        exact ⟨c, hc, by rw [hunk]; decide⟩
      · intro c hc hcastc
        apply hcast
        rw [List.any_eq_true]
        exact ⟨c, hc, by rw [hcastc]; decide⟩

/-- An unknown candidate with no accepted candidate and no cast
residue classifies as blocked, never converged. This is the
WF-blocked case: a target whose judgment is undecided blocks the
fixpoint claim. -/
theorem classify_blocked_of_unknown {cs : List Candidate} {c : Candidate}
    (hmem : c ∈ cs) (hunk : c.verdict = .unknown)
    (hcast : ∀ d ∈ cs, castResidueVerdict
      (Definition.regionOps d.target.body) ≠ .reject) :
    classify cs = .blocked := by
  unfold classify
  rw [if_neg, if_pos]
  · rw [List.any_eq_true]
    exact ⟨c, hmem, by simp [hunk]⟩
  · intro h
    rw [List.any_eq_true] at h
    obtain ⟨d, hd, hcastd⟩ := h
    exact hcast d hd (by simpa using hcastd)

/-- A converged run certifies its final graph: enumerating the rules
there yields no accepted candidate, no unknown candidate, and no
cast residue. Convergence is a fixpoint certificate relative to the
supplied rules. -/
theorem runAux_converged (ec : Context) (rules : List Rule) :
    ∀ (fuel applied : Nat) (g : Graph),
      (runAux ec rules fuel applied g).report = .converged →
      ∀ c ∈ enumerate ec rules
          (runAux ec rules fuel applied g).graph,
        c.verdict ≠ .accept ∧ c.verdict ≠ .unknown ∧
          castResidueVerdict
            (Definition.regionOps c.target.body) ≠ .reject := by
  intro fuel
  induction fuel with
  | zero =>
      intro applied g h c hc
      rw [runAux_zero] at h hc
      dsimp only at h hc
      by_cases hempty : rules.isEmpty = true
      · rw [if_pos hempty] at h; simp at h
      · rw [if_neg hempty] at h hc
        by_cases hacc : (enumerate ec rules g).any
            (fun c => c.verdict = .accept) = true
        · rw [if_pos hacc] at h
          split at h <;> simp at h
        · rw [if_neg hacc] at h hc
          have hclass := classify_converged h
          refine ⟨?_, hclass.1 c hc, hclass.2 c hc⟩
          intro hcacc
          apply hacc
          rw [List.any_eq_true]
          exact ⟨c, hc, by simp [hcacc]⟩
  | succ fuel ih =>
      intro applied g h c hc
      rw [runAux_succ] at h hc
      by_cases hempty : rules.isEmpty = true
      · rw [if_pos hempty] at h; simp at h
      · rw [if_neg hempty] at h hc
        cases hmatch : firstAcceptedBy Candidate.verdict
            (enumerate ec rules g) with
        | some cand =>
            rw [hmatch] at h hc
            exact ih (applied + 1) cand.target h c hc
        | none =>
            rw [hmatch] at h hc
            have hclass := classify_converged h
            refine ⟨?_, hclass.1 c hc, hclass.2 c hc⟩
            intro hcacc
            obtain ⟨b, hb⟩ := firstAcceptedBy_complete hc hcacc
            rw [hmatch] at hb
            simp at hb

/-- Blocked is not converged, at the report level: the constructors
are distinct and a blocked classification cannot be read as a
fixpoint. -/
theorem blocked_ne_converged :
    Report.blocked ≠ Report.converged := by decide

/-! Specification examples: enumeration order does not let an early
failure hide a later acceptance, and empty rules skip rather than
converge. -/

example :
    firstAcceptedBy id [Verdict.reject, .unknown, .accept] =
      some Verdict.accept := rfl

example (ec : Context) (g : Graph) :
    (run ec [] 3 g).report = .skipped := rfl

#print axioms selectionVerdict_accept
#print axioms selectionVerdict_reject_of_higher
#print axioms selectionVerdict_reject_of_inapplicable
#print axioms selectionVerdict_unknown_of_undecided
#print axioms firstAcceptedBy_sound
#print axioms firstAcceptedBy_complete
#print axioms applied_target_wellFormed
#print axioms runAux_applied_le
#print axioms classify_blocked_of_unknown
#print axioms runAux_converged

end Engine

end Essence
