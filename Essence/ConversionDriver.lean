import Essence.Splice

/-!
# Partial and full conversion driver failure semantics

Upstream dialect conversion (`applyPartialConversion` /
`applyFullConversion` in `DialectConversion.h`, pinned snapshot)
has two distinct failure contracts. Partial conversion legalizes
as much as possible, lets operations that are not illegal
remain unconverted — unknown operations and unreconciled casts
included — and fails only when an illegal operation instance
remains, explicit marking and a dynamic check deciding against
the instance alike (`OperationConverter::convert` partial case,
`DialectConversion.cpp`, pinned snapshot). Full conversion succeeds only when every
operation is legal and no unrealized cast remains; an operation
whose legality is unknown blocks success without being illegal.

Pattern application upstream is exploration, not final judgment:
a pattern may produce operations that are themselves illegal or
unknown and legalized by later patterns, and when the path gets
stuck the driver rolls the modifications back
(`ConversionConfig::allowPatternRollback`, default true). With
rollback disabled a failed conversion leaves a mix of original
and rewritten IR. The existing conversion driver in
`Essence.Matcher` cannot express any of this: it applies a
candidate only when the whole morphism judgment accepts, which
already requires every target operation legal and cast-free, so
no partial result with unknown residue can ever arise and
rollback is vacuous.

This module separates the three judgments upstream conflates:

- the exploration step verdict: source and target well-formed,
  τ boundary accepted, legality registry well-formed. Legality
  of the intermediate graph and cast residue are not step
  obligations, because an intermediate graph is not a result.
- the mode verdict over a final graph: partial rejects exactly
  when an illegal operation instance remains and otherwise
  accepts, with every non-legal operation recorded as remaining;
  full accepts exactly when every operation is legal and no
  cast remains, rejects on a definite illegality or cast, and
  is `unknown` when legality is undecided. Partial acceptance
  therefore never implies full acceptance, and unknown legality
  is recorded, never collapsed to legal or illegal.
- the transactional outcome: the converted graph is committed
  only on mode acceptance. On failure or undecided legality,
  rollback restores the original graph whole — the remedy
  recorded in the standards, transactional rollback instead of
  delayed-mutation tables — while no-rollback keeps the mixed
  graph under a failure report, as upstream. Which graph is
  visible is part of the outcome, never implicit.

Not modeled: analysis conversion, folding modes, listener
notification, materialization construction during exploration,
and the legalization-graph search order upstream uses to choose
among patterns. Exploration here is the engine's exhaustive
enumeration with first-accepted choice; benefit is strategy,
never legality.
-/

namespace Essence

namespace ConversionDriver

/-- Conversion mode: which final-graph contract decides success. -/
inductive Mode where
  | partialConversion
  | fullConversion
deriving DecidableEq, Repr

/-- An operation is explicitly illegal when the entries deciding
its legality exist and every one is an illegal action. A dynamic
entry deciding against an instance, a conflicting registration,
and an unregistered operation are all not explicit illegality:
partial conversion fails only on the explicit marking. -/
def explicitIllegal (reg : LegalityRegistry) (id : CtorId) :
    Bool :=
  !(reg.chosenEntries id).isEmpty &&
    (reg.chosenEntries id).all (fun e =>
      match e.action with
      | .illegal => true
      | _ => false)

/-- Explicit illegality rejects legality: every deciding entry
rejects, so consensus rejects. -/
theorem legalityVerdict_reject_of_explicitIllegal
    {reg : LegalityRegistry} {oracle : Oracle} {id : CtorId}
    (h : explicitIllegal reg id = true) :
    reg.legalityVerdict oracle id = .reject := by
  unfold explicitIllegal at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hnonempty, hall⟩ := h
  rw [List.all_eq_true] at hall
  unfold LegalityRegistry.legalityVerdict
  rw [Verdict.consensus_reject_iff]
  constructor
  · obtain ⟨e, es, hc⟩ := List.exists_cons_of_ne_nil
      (l := reg.chosenEntries id)
      (by intro hnil; simp [hnil] at hnonempty)
    have he : e ∈ reg.chosenEntries id := by rw [hc]; simp
    apply List.mem_map.mpr
    refine ⟨e, he, ?_⟩
    have he' := hall e he
    cases haction : e.action with
    | legal => simp [haction] at he'
    | illegal => rfl
    | dynamic check => simp [haction] at he'
  · intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨e, he, hv⟩ := hmem
    have he' := hall e he
    cases haction : e.action with
    | legal => simp [haction] at he'
    | illegal => simp [haction, LegalityAction.verdict] at hv
    | dynamic check => simp [haction] at he'

/-- Typed definitions of a graph: boundary inputs and every
definition at every depth, the operand-type supply instance
legality reads. -/
def graphTyped (g : Graph) : List (ValueId × Term) :=
  g.boundary.inputs ++ Typing.regionTypedDefs g.body

/-- Instance legality of one operation of a graph. -/
def graphInstanceVerdict (reg : LegalityRegistry)
    (oracle : Oracle) (g : Graph) (op : Operation) : Verdict :=
  reg.instanceVerdict oracle (graphTyped g) op

/-- Operations of a graph whose instance legality is not
accepted, with their verdicts: the remaining work a partial
conversion leaves behind, recorded rather than dropped. -/
def remainingOps (reg : LegalityRegistry) (oracle : Oracle)
    (g : Graph) : List (CtorId × Verdict) :=
  (Definition.regionOps g.body).filterMap (fun op =>
    let v := graphInstanceVerdict reg oracle g op
    if v = .accept then none else some (op.decl, v))

/-- Identities of explicitly illegal operations remaining in a
graph. -/
def explicitIllegalOps (reg : LegalityRegistry) (g : Graph) :
    List CtorId :=
  ((Definition.regionOps g.body).filter
    (fun op => explicitIllegal reg op.decl)).map Operation.decl

/-- Identities of illegal operation instances remaining in a
graph: explicit illegality and a dynamic check deciding against
the instance alike, which is upstream `isIllegal`. A conflicting
registration deciding neither way is not illegal here; consensus
`unknown` is recorded as remaining, a remedy divergence from
upstream callback chaining. -/
def illegalOps (reg : LegalityRegistry) (oracle : Oracle)
    (g : Graph) : List CtorId :=
  ((Definition.regionOps g.body).filter (fun op =>
    decide (graphInstanceVerdict reg oracle g op =
      .reject))).map
    Operation.decl

/-- Explicit illegality is instance illegality on every
instance. -/
theorem instanceVerdict_reject_of_explicitIllegal
    {reg : LegalityRegistry} {oracle : Oracle}
    {typed : List (ValueId × Term)} {op : Operation}
    (h : explicitIllegal reg op.decl = true) :
    reg.instanceVerdict oracle typed op = .reject := by
  unfold explicitIllegal at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hnonempty, hall⟩ := h
  rw [List.all_eq_true] at hall
  unfold LegalityRegistry.instanceVerdict
  rw [Verdict.consensus_reject_iff]
  constructor
  · obtain ⟨e, es, hc⟩ := List.exists_cons_of_ne_nil
      (l := reg.chosenEntries op.decl)
      (by intro hnil; simp [hnil] at hnonempty)
    have he : e ∈ reg.chosenEntries op.decl := by rw [hc]; simp
    apply List.mem_map.mpr
    refine ⟨e, he, ?_⟩
    have he' := hall e he
    cases haction : e.action with
    | legal => simp [haction] at he'
    | illegal => rfl
    | dynamic check => simp [haction] at he'
  · intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨e, he, hv⟩ := hmem
    have he' := hall e he
    cases haction : e.action with
    | legal => simp [haction] at he'
    | illegal =>
        simp [haction, LegalityAction.instanceVerdict] at hv
    | dynamic check => simp [haction] at he'

/-- The mode verdict over a final graph. Partial rejects exactly
on an illegal instance remaining; unknown legality and cast
residue remain, recorded in `remainingOps` and the residue
verdict, and do not fail the partial contract. Full is the
conjunction of every operation's legality and cast freedom, so
undecided legality is `unknown`, neither success nor failure. -/
def modeVerdict (mode : Mode) (reg : LegalityRegistry)
    (oracle : Oracle) (g : Graph) : Verdict :=
  match mode with
  | .partialConversion =>
      if (illegalOps reg oracle g).isEmpty then .accept
      else .reject
  | .fullConversion =>
      allVerdict
        [allVerdict ((Definition.regionOps g.body).map
            (graphInstanceVerdict reg oracle g)),
         castResidueVerdict (Definition.regionOps g.body)]

/-- Partial verdicts are decided: the partial contract asks only
whether an illegal instance remains, a decidable judgment.
Undecided legality is remaining work, not an undecided partial
verdict. -/
theorem partial_ne_unknown (reg : LegalityRegistry)
    (oracle : Oracle) (g : Graph) :
    modeVerdict .partialConversion reg oracle g ≠ .unknown := by
  unfold modeVerdict
  by_cases h : illegalOps reg oracle g = [] <;> simp [h]

/-- Partial rejection is exactly an illegal instance
remaining, dynamic illegality included. -/
theorem partial_reject_iff (reg : LegalityRegistry)
    (oracle : Oracle) (g : Graph) :
    modeVerdict .partialConversion reg oracle g = .reject ↔
      ∃ op ∈ Definition.regionOps g.body,
        graphInstanceVerdict reg oracle g op = .reject := by
  by_cases h : illegalOps reg oracle g = []
  · constructor
    · intro hv
      simp [modeVerdict, h] at hv
    · rintro ⟨op, hop, hillegal⟩
      exfalso
      have hmem : op.decl ∈ illegalOps reg oracle g :=
        List.mem_map.mpr
          ⟨op, List.mem_filter.mpr
            ⟨hop, decide_eq_true hillegal⟩, rfl⟩
      rw [h] at hmem
      simp at hmem
  · constructor
    · intro _
      obtain ⟨id, ids, hid⟩ := List.exists_cons_of_ne_nil
        (l := illegalOps reg oracle g) h
      have hidmem : id ∈ illegalOps reg oracle g := by
        rw [hid]; simp
      unfold illegalOps at hidmem
      rw [List.mem_map] at hidmem
      obtain ⟨op, hop, -⟩ := hidmem
      rw [List.mem_filter] at hop
      exact ⟨op, hop.1, of_decide_eq_true hop.2⟩
    · intro _
      simp [modeVerdict, h]

/-- Full acceptance is exactly every operation legal and no cast
residue. Nothing weaker — partial acceptance included — is full
success. -/
theorem full_accept_iff (reg : LegalityRegistry)
    (oracle : Oracle) (g : Graph) :
    modeVerdict .fullConversion reg oracle g = .accept ↔
      (∀ op ∈ Definition.regionOps g.body,
        graphInstanceVerdict reg oracle g op = .accept) ∧
      castResidueVerdict (Definition.regionOps g.body) =
        .accept := by
  unfold modeVerdict
  rw [allVerdict_accept_iff]
  constructor
  · intro h
    have hlegal := h (allVerdict ((Definition.regionOps g.body).map
        (graphInstanceVerdict reg oracle g))) (by simp)
    have hcast := h (castResidueVerdict
        (Definition.regionOps g.body)) (by simp)
    rw [allVerdict_accept_iff] at hlegal
    exact ⟨fun op hop =>
      hlegal _ (List.mem_map.mpr ⟨op, hop, rfl⟩), hcast⟩
  · rintro ⟨hlegal, hcast⟩ v hv
    simp at hv
    rcases hv with rfl | rfl
    · rw [allVerdict_accept_iff]
      intro v hv
      rw [List.mem_map] at hv
      obtain ⟨op, hop, rfl⟩ := hv
      exact hlegal op hop
    · exact hcast

/-- A definitely illegal operation rejects full conversion. -/
theorem full_reject_of_illegal {reg : LegalityRegistry}
    {oracle : Oracle} {g : Graph} {op : Operation}
    (hmem : op ∈ Definition.regionOps g.body)
    (h : graphInstanceVerdict reg oracle g op = .reject) :
    modeVerdict .fullConversion reg oracle g = .reject := by
  unfold modeVerdict
  apply allVerdict_reject_of_mem
    (v := allVerdict ((Definition.regionOps g.body).map
      (graphInstanceVerdict reg oracle g))) (by simp)
  apply allVerdict_reject_of_mem
    (List.mem_map.mpr ⟨op, hmem, rfl⟩) h

/-- Cast residue rejects full conversion even when every
operation is legal: full success is cast-free. -/
theorem full_reject_of_cast {reg : LegalityRegistry}
    {oracle : Oracle} {g : Graph} {op : Operation}
    (hmem : op ∈ Definition.regionOps g.body)
    (hdecl : op.decl = unrealizedCastId) :
    modeVerdict .fullConversion reg oracle g = .reject := by
  unfold modeVerdict
  apply allVerdict_reject_of_mem
    (v := castResidueVerdict (Definition.regionOps g.body))
    (by simp)
  exact castResidueVerdict_reject hmem hdecl

/-- Undecided legality with nothing definitely illegal and no
cast residue leaves full conversion `unknown`: blocked, not
failed, and not succeeded by collapsing unknown to legal. -/
theorem full_unknown_of_unknown {reg : LegalityRegistry}
    {oracle : Oracle} {g : Graph} {op : Operation}
    (hmem : op ∈ Definition.regionOps g.body)
    (hunk : graphInstanceVerdict reg oracle g op = .unknown)
    (hnoreject : ∀ op ∈ Definition.regionOps g.body,
      graphInstanceVerdict reg oracle g op ≠ .reject)
    (hcast : castResidueVerdict
      (Definition.regionOps g.body) = .accept) :
    modeVerdict .fullConversion reg oracle g = .unknown := by
  cases hv : modeVerdict .fullConversion reg oracle g with
  | accept =>
      rw [full_accept_iff] at hv
      rw [hv.1 op hmem] at hunk
      simp at hunk
  | reject =>
      unfold modeVerdict at hv
      rw [allVerdict_reject_iff] at hv
      simp at hv
      rcases hv with h | h
      · have h := h.symm
        rw [allVerdict_reject_iff] at h
        rw [List.mem_map] at h
        obtain ⟨op', hop', hv'⟩ := h
        exact absurd hv' (hnoreject op' hop')
      · simp [hcast] at h
  | unknown => rfl

/-- Full acceptance implies partial acceptance: a fully legal,
cast-free graph has no illegal instance. -/
theorem partial_accept_of_full_accept {reg : LegalityRegistry}
    {oracle : Oracle} {g : Graph}
    (h : modeVerdict .fullConversion reg oracle g = .accept) :
    modeVerdict .partialConversion reg oracle g = .accept := by
  rw [full_accept_iff] at h
  unfold modeVerdict
  rw [ite_eq_left]
  rw [List.isEmpty_iff]
  simp only [illegalOps, List.map_eq_nil_iff,
    List.filter_eq_nil_iff]
  intro op hop hillegal
  rw [h.1 op hop] at hillegal
  simp at hillegal

/-- Partial rejection implies full rejection: an illegal
instance is definite illegality. -/
theorem full_reject_of_partial_reject {reg : LegalityRegistry}
    {oracle : Oracle} {g : Graph}
    (h : modeVerdict .partialConversion reg oracle g = .reject) :
    modeVerdict .fullConversion reg oracle g = .reject := by
  rw [partial_reject_iff] at h
  obtain ⟨op, hop, hillegal⟩ := h
  exact full_reject_of_illegal hop hillegal

/-- The exploration step verdict: well-formedness of both
graphs, τ boundary, and registry well-formedness. Intermediate
legality and cast residue are deliberately absent — they are
final-graph mode obligations, and requiring them per step would
make partial results and legalization through illegal
intermediates inexpressible. -/
def stepVerdict (ec : Engine.Context) (tauOf : Matcher.TauOf)
    (src tgt : Graph) : Verdict :=
  allVerdict
    [WellFormed.graphVerdict ec.declarations ec.oracle ec.wfFuel
        ec.noTerminator src,
     WellFormed.graphVerdict ec.declarations ec.oracle ec.wfFuel
        ec.noTerminator tgt,
     (tauOf src tgt).groupedBoundaryVerdict ec.materialization,
     ec.legality.registryVerdict]

/-- A morphism-accepted conversion step is an exploration step:
the morphism judgment is the stronger, final-graph judgment. -/
theorem step_accept_of_morphism_accept
    {ec : Engine.Context} {tauOf : Matcher.TauOf}
    {rule : Engine.Rule} {src tgt : Graph}
    (h : Matcher.conversionVerdict ec tauOf rule src tgt =
      .accept) :
    stepVerdict ec tauOf src tgt = .accept := by
  have hd := Morphism.verdict_accept h
  unfold stepVerdict
  rw [allVerdict_accept_iff]
  intro v hv
  simp at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact hd.1
  · exact hd.2.1
  · exact hd.2.2.1
  · have hk := hd.2.2.2.1
    unfold Morphism.kindVerdict at hk
    rw [Verdict.and_accept_iff] at hk
    exact hk.1

/-- An exploration step whose target satisfies the full contract
is a morphism-accepted conversion: step obligations plus final
legality and cast freedom are exactly the morphism judgment.
The two judgments differ only in when legality is owed. -/
theorem morphism_accept_of_step_accept_full_accept
    {ec : Engine.Context} {tauOf : Matcher.TauOf}
    {rule : Engine.Rule} {src tgt : Graph}
    (hstep : stepVerdict ec tauOf src tgt = .accept)
    (hfull : modeVerdict .fullConversion ec.legality ec.oracle tgt =
      .accept) :
    Matcher.conversionVerdict ec tauOf rule src tgt =
      .accept := by
  unfold stepVerdict at hstep
  rw [allVerdict_accept_iff] at hstep
  rw [full_accept_iff] at hfull
  unfold Matcher.conversionVerdict Morphism.verdict
  rw [allVerdict_accept_iff]
  intro v hv
  simp at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact hstep _ (by simp)
  · exact hstep _ (by simp)
  · exact hstep _ (by simp)
  · unfold Morphism.kindVerdict
    rw [Verdict.and_accept_iff]
    exact ⟨hstep _ (by simp), by
      unfold Morphism.targetLegalityVerdict
      rw [allVerdict_accept_iff]
      intro v hv
      rw [List.mem_map] at hv
      obtain ⟨op, hop, rfl⟩ := hv
      exact hfull.1 op hop⟩
  · exact hfull.2

/-- Driver report: converted only on mode acceptance; definite
failure and undecided legality are distinct outcomes. -/
inductive Report where
  | converted
  | failed
  | blockedUnknown
deriving DecidableEq, Repr

/-- The outcome of a mode conversion run. `graph` is the visible
result after the transactional decision; `convertedGraph` is the
exploration result before it, so a rolled-back run still records
what exploration reached and what remains in it. -/
structure Outcome where
  mode : Mode
  verdict : Verdict
  report : Report
  graph : Graph
  convertedGraph : Graph
  applied : Nat
  remaining : List (CtorId × Verdict)
  castResidue : Verdict

/-- Exhaustive exploration enumeration: every proposal judged by
the step verdict, none pruned before judgment. -/
def enumerateSteps (ec : Engine.Context) (tauOf : Matcher.TauOf)
    (rules : List Engine.Rule) (g : Graph) :
    List Engine.Candidate :=
  rules.flatMap (fun rule =>
    (rule.propose g).map (fun tgt =>
      ⟨rule, tgt, stepVerdict ec tauOf g tgt⟩))

/-- Exploration does not stop at the first failure: a step
acceptance anywhere in the enumeration is found. -/
theorem firstStep_complete {ec : Engine.Context}
    {tauOf : Matcher.TauOf} {rules : List Engine.Rule}
    {g : Graph} {c : Engine.Candidate}
    (hmem : c ∈ enumerateSteps ec tauOf rules g)
    (hacc : c.verdict = .accept) :
    ∃ b, Engine.firstAcceptedBy Engine.Candidate.verdict
      (enumerateSteps ec tauOf rules g) = some b :=
  Engine.firstAcceptedBy_complete hmem hacc

/-- Commit or roll back: mode acceptance commits the converted
graph; any other verdict restores the original under rollback
and keeps the mixed graph without it, under a non-converted
report either way. -/
def settle (mode : Mode) (rollback : Bool)
    (ec : Engine.Context) (original converted : Graph)
    (applied : Nat) : Outcome :=
  let verdict := modeVerdict mode ec.legality ec.oracle converted
  { mode := mode
    verdict := verdict
    report := match verdict with
      | .accept => .converted
      | .reject => .failed
      | .unknown => .blockedUnknown
    graph := if verdict = .accept then converted
      else if rollback then original else converted
    convertedGraph := converted
    applied := applied
    remaining := remainingOps ec.legality ec.oracle converted
    castResidue := castResidueVerdict
      (Definition.regionOps converted.body) }

/-- Mode conversion run: explore step-accepted candidates to the
fuel bound, then settle the reached graph under the mode
contract. Exploration success is not conversion success; the
mode verdict over the reached graph decides. -/
def runModeAux (ec : Engine.Context) (tauOf : Matcher.TauOf)
    (rules : List Engine.Rule) :
    Nat → Nat → Graph → Nat × Graph
  | 0, applied, g => (applied, g)
  | fuel + 1, applied, g =>
      match Engine.firstAcceptedBy Engine.Candidate.verdict
          (enumerateSteps ec tauOf rules g) with
      | some c => runModeAux ec tauOf rules fuel
          (applied + 1) c.target
      | none => (applied, g)

/-- Run a partial or full conversion with a fuel bound and an
explicit rollback decision. -/
def runMode (mode : Mode) (rollback : Bool)
    (ec : Engine.Context) (tauOf : Matcher.TauOf)
    (rules : List Engine.Rule) (fuel : Nat) (g : Graph) :
    Outcome :=
  let (applied, converted) := runModeAux ec tauOf rules fuel 0 g
  settle mode rollback ec g converted applied

/-- Rollback restores the original graph on any non-accepting
mode verdict, however many exploration steps were applied. -/
theorem settle_rollback_restores {mode : Mode}
    {ec : Engine.Context} {original converted : Graph}
    {applied : Nat}
    (h : modeVerdict mode ec.legality ec.oracle converted ≠
      .accept) :
    (settle mode true ec original converted applied).graph =
      original := by
  unfold settle
  simp [h]

/-- Without rollback a non-accepting run keeps the mixed graph,
as upstream no-rollback failure does; the report still refuses
to call it converted. -/
theorem settle_noRollback_keeps {mode : Mode}
    {ec : Engine.Context} {original converted : Graph}
    {applied : Nat}
    (h : modeVerdict mode ec.legality ec.oracle converted ≠
      .accept) :
    (settle mode false ec original converted applied).graph =
        converted ∧
      (settle mode false ec original converted applied).report ≠
        .converted := by
  unfold settle
  cases hv : modeVerdict mode ec.legality ec.oracle converted with
  | accept => exact absurd hv h
  | reject => simp
  | unknown => simp

/-- Mode acceptance commits the converted graph and reports
converted, under either rollback setting. -/
theorem settle_accept_commits {mode : Mode} {rollback : Bool}
    {ec : Engine.Context} {original converted : Graph}
    {applied : Nat}
    (h : modeVerdict mode ec.legality ec.oracle converted =
      .accept) :
    (settle mode rollback ec original converted applied).graph =
        converted ∧
      (settle mode rollback ec original converted applied).report =
        .converted := by
  unfold settle
  simp [h]

/-- Applied exploration steps are bounded by fuel. -/
theorem runModeAux_applied_le (ec : Engine.Context)
    (tauOf : Matcher.TauOf) (rules : List Engine.Rule) :
    ∀ (fuel applied : Nat) (g : Graph),
      (runModeAux ec tauOf rules fuel applied g).1 ≤
        applied + fuel := by
  intro fuel
  induction fuel with
  | zero => intro applied g; simp [runModeAux]
  | succ fuel ih =>
      intro applied g
      unfold runModeAux
      split
      · rename_i c _
        have := ih (applied + 1) c.target
        omega
      · simp

#print axioms legalityVerdict_reject_of_explicitIllegal
#print axioms partial_reject_iff
#print axioms full_accept_iff
#print axioms full_unknown_of_unknown
#print axioms partial_accept_of_full_accept
#print axioms step_accept_of_morphism_accept
#print axioms morphism_accept_of_step_accept_full_accept
#print axioms settle_rollback_restores
#print axioms runModeAux_applied_le

end ConversionDriver

end Essence

