import Essence.Definition
import Essence.Legality

/-!
# Cast introduction and elimination judgments

Upstream dialect conversion (`mlir/docs/DialectConversion.md`,
pinned snapshot in `research/PROVENANCE.md`) inserts
`builtin.unrealized_conversion_cast` where a value's type has been
converted but no materialization rebuilds it, and a separate
reconciliation step eliminates cast pairs that cancel. The residue
verdict (`Essence/Legality.lean`) judges what remains; this module
judges the two moves themselves, before any driver performs them:

- introduction: a cast between equal ground types is never
  justified, since equal types are cast-free by judgment. Between
  different types, introduction is justified exactly when no
  materialization can rebuild the value — a declared-complete
  registry with no covering entry. While coverage is `unknown`,
  introduction is `unknown`: the cast would paper over missing
  information. Where a materialization does cover the link,
  introducing a cast instead of materializing is rejected, so a
  driver cannot defer an obligation it could discharge. A
  justified introduction still leaves residue; it licenses a
  placeholder, not a converted result.
- elimination: an identity cast step (same ground input and output
  types) is eliminable, and a pair of steps that are exact
  inverses composes to the identity step. A step between different
  ground types is definitely not identity-eliminable; unresolved
  types keep elimination `unknown`, since syntactic difference of
  open terms is not evidence of different types.
- chains: consecutive steps must agree on the intermediate types.
  Ground disagreement rejects the chain; disagreement involving
  unresolved types is `unknown`.
- residue composition: eliminability never waives residue. A cast
  present in a graph rejects the residue verdict whether or not
  its step could be eliminated; elimination is a transformation
  that produces a new graph, not a verdict on the old one.
-/

namespace Essence

/-- One unrealized cast step, by its input and output types. The
operation instance carries operands and typed results; the step is
the type-level content the introduction and elimination judgments
act on. -/
structure CastStep where
  inputs : List Term
  outputs : List Term
deriving Repr

namespace CastStep

/-- Step well-formedness: every input and output is a ground type
term. An unresolved type keeps the step `unknown`; a wrong-sort
term rejects. -/
def verdict (s : CastStep) : Verdict :=
  allVerdict ((s.inputs ++ s.outputs).map Typing.typeTermVerdict)

/-- Identity-elimination verdict: equal ground input and output
types eliminate; different ground types definitely do not;
unresolved types are `unknown`. -/
def eliminableVerdict (s : CastStep) : Verdict :=
  match s.verdict with
  | .accept =>
      if Term.beqList s.outputs s.inputs then .accept else .reject
  | v => v

theorem eliminableVerdict_identity {ts : List Term}
    (h : ∀ t ∈ ts, Typing.typeTermVerdict t = .accept) :
    (⟨ts, ts⟩ : CastStep).eliminableVerdict = .accept := by
  have hv : (⟨ts, ts⟩ : CastStep).verdict = .accept := by
    unfold verdict
    rw [allVerdict_accept_iff]
    intro v hv
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
    rw [List.mem_append] at ht
    exact h t (ht.elim id id)
  simp [eliminableVerdict, hv, Term.beqList_refl]

theorem eliminableVerdict_reject_of_ne {s : CastStep}
    (hverdict : s.verdict = .accept)
    (hne : Term.beqList s.outputs s.inputs = false) :
    s.eliminableVerdict = .reject := by
  simp [eliminableVerdict, hverdict, hne]

/-- An unresolved type blocks elimination acceptance: open terms
that differ syntactically may still denote one type. -/
theorem eliminableVerdict_unknown_of_unresolved {s : CastStep}
    (h : s.verdict = .unknown)
    (_hne : Term.beqList s.outputs s.inputs = false) :
    s.eliminableVerdict = .unknown := by
  simp [eliminableVerdict, h]

/-- Composition of two steps: inputs of the first, outputs of the
second. Agreement on intermediate types is judged by
`chainVerdict`, not assumed by construction. -/
def comp (s t : CastStep) : CastStep :=
  ⟨s.inputs, t.outputs⟩

/-- Inverse-pair verdict: the second step exactly undoes the
first, on ground types. -/
def inverseVerdict (s t : CastStep) : Verdict :=
  Verdict.and (Verdict.and s.verdict t.verdict)
    (if Term.beqList s.outputs t.inputs &&
        Term.beqList t.outputs s.inputs
     then .accept else .reject)

theorem inverseVerdict_accept {s t : CastStep}
    (hs : s.verdict = .accept) (ht : t.verdict = .accept)
    (h₁ : Term.beqList s.outputs t.inputs = true)
    (h₂ : Term.beqList t.outputs s.inputs = true) :
    s.inverseVerdict t = .accept := by
  simp [inverseVerdict, hs, ht, h₁, h₂, Verdict.and]

/-- An accepted inverse pair composes to an identity step on the
first step's inputs, which is therefore eliminable: cancellation
is composition to identity, not a pattern a driver recognizes. -/
theorem comp_eliminable_of_inverse {s t : CastStep}
    (h : s.inverseVerdict t = .accept) :
    (s.comp t).eliminableVerdict = .accept := by
  unfold inverseVerdict at h
  rw [Verdict.and_accept_iff] at h
  obtain ⟨h₁, hsteps⟩ := h
  rw [Verdict.and_accept_iff] at h₁
  obtain ⟨hs, ht⟩ := h₁
  by_cases hbeq : (Term.beqList s.outputs t.inputs &&
      Term.beqList t.outputs s.inputs) = true
  · rw [Bool.and_eq_true] at hbeq
    obtain ⟨-, h₂⟩ := hbeq
    have hv : (s.comp t).verdict = .accept := by
      unfold comp verdict
      rw [allVerdict_accept_iff]
      intro v hv
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      rw [List.mem_append] at hx
      unfold verdict at hs ht
      rw [allVerdict_accept_iff] at hs ht
      rcases hx with hx | hx
      · exact hs _ (List.mem_map_of_mem
          (List.mem_append_left _ hx))
      · exact ht _ (List.mem_map_of_mem
          (List.mem_append_right _ hx))
    unfold eliminableVerdict
    rw [hv]
    simp [comp, h₂]
  · have hcond : ¬ ((Term.beqList s.outputs t.inputs &&
        Term.beqList t.outputs s.inputs) = true) := hbeq
    simp only [hcond] at hsteps
    exact Verdict.noConfusion hsteps

end CastStep

/-- Agreement verdict between consecutive steps: the first step's
outputs are the second's inputs. Ground disagreement rejects;
unresolved types keep agreement `unknown`. -/
def castAgreeVerdict (s t : CastStep) : Verdict :=
  if Term.beqList s.outputs t.inputs then .accept
  else if s.verdict = .accept && t.verdict = .accept then .reject
  else .unknown

theorem castAgreeVerdict_reject {s t : CastStep}
    (hs : s.verdict = .accept) (ht : t.verdict = .accept)
    (hne : Term.beqList s.outputs t.inputs = false) :
    castAgreeVerdict s t = .reject := by
  simp [castAgreeVerdict, hs, ht, hne]

theorem castAgreeVerdict_unknown {s t : CastStep}
    (hs : s.verdict = .unknown)
    (hne : Term.beqList s.outputs t.inputs = false) :
    castAgreeVerdict s t = .unknown := by
  simp [castAgreeVerdict, hs, hne]

/-- Chain verdict: every step well-formed and every consecutive
pair in agreement. -/
def castChainVerdict : List CastStep → Verdict
  | [] => .accept
  | [s] => s.verdict
  | s :: t :: rest =>
      Verdict.and (Verdict.and s.verdict (castAgreeVerdict s t))
        (castChainVerdict (t :: rest))

theorem castChainVerdict_nil : castChainVerdict [] = .accept := rfl

theorem castChainVerdict_reject_of_disagree {s t : CastStep}
    {rest : List CastStep}
    (h : castAgreeVerdict s t = .reject) :
    castChainVerdict (s :: t :: rest) = .reject := by
  unfold castChainVerdict
  rw [h]
  cases s.verdict <;> cases castChainVerdict (t :: rest) <;> rfl

/-- Cast introduction verdict for one type-changing link.
Equal types reject: no cast is needed. Different ground types
invert the materialization coverage verdict — covered rejects
(materialize instead), uncovered under a complete registry
accepts the placeholder, uncovered under an incomplete registry
is `unknown`. Unresolved types are `unknown` throughout. -/
def castIntroductionVerdict (reg : MaterializationRegistry)
    (src tgt : Term) : Verdict :=
  Verdict.and (Typing.typeTermVerdict src)
    (Verdict.and (Typing.typeTermVerdict tgt)
      (if Term.beq src tgt then .reject
       else match reg.coverageVerdict .target [src] [tgt] with
            | .accept => .reject
            | .unknown => .unknown
            | .reject => .accept))

theorem castIntroductionVerdict_equal {reg : MaterializationRegistry}
    {t : Term} (h : Typing.typeTermVerdict t = .accept) :
    castIntroductionVerdict reg t t = .reject := by
  simp [castIntroductionVerdict, h, Term.beq_refl, Verdict.and]

theorem castIntroductionVerdict_covered
    {reg : MaterializationRegistry} {src tgt : Term}
    (hsrc : Typing.typeTermVerdict src = .accept)
    (htgt : Typing.typeTermVerdict tgt = .accept)
    (hne : Term.beq src tgt = false)
    (hcover : reg.coverageVerdict .target [src] [tgt] = .accept) :
    castIntroductionVerdict reg src tgt = .reject := by
  simp [castIntroductionVerdict, hsrc, htgt, hne, hcover,
    Verdict.and]

theorem castIntroductionVerdict_uncovered_complete
    {reg : MaterializationRegistry} {src tgt : Term}
    (hsrc : Typing.typeTermVerdict src = .accept)
    (htgt : Typing.typeTermVerdict tgt = .accept)
    (hne : Term.beq src tgt = false)
    (hcover : reg.coverageVerdict .target [src] [tgt] = .reject) :
    castIntroductionVerdict reg src tgt = .accept := by
  simp [castIntroductionVerdict, hsrc, htgt, hne, hcover,
    Verdict.and]

theorem castIntroductionVerdict_uncovered_incomplete
    {reg : MaterializationRegistry} {src tgt : Term}
    (hsrc : Typing.typeTermVerdict src = .accept)
    (htgt : Typing.typeTermVerdict tgt = .accept)
    (hne : Term.beq src tgt = false)
    (hcover : reg.coverageVerdict .target [src] [tgt] =
      .unknown) :
    castIntroductionVerdict reg src tgt = .unknown := by
  simp [castIntroductionVerdict, hsrc, htgt, hne, hcover,
    Verdict.and]

/-- Residue composition: a cast anywhere in a region, nested
regions included, rejects the residue verdict. Eliminability of
its step does not waive this; only a transformation producing a
cast-free graph changes the verdict. -/
theorem castResidueVerdict_region_reject {r : Region}
    {op : Operation} (hmem : op ∈ Definition.regionOps r)
    (hdecl : op.decl = unrealizedCastId) :
    castResidueVerdict (Definition.regionOps r) = .reject :=
  castResidueVerdict_reject hmem hdecl

theorem residue_not_waived_by_elimination {ops : List Operation}
    {op : Operation} {s : CastStep}
    (hmem : op ∈ ops) (hdecl : op.decl = unrealizedCastId)
    (_helim : s.eliminableVerdict = .accept) :
    castResidueVerdict ops = .reject :=
  castResidueVerdict_reject hmem hdecl

/-! Specification examples: identity elimination, inverse
cancellation, and introduction under registry completeness. -/

private def castTypeA : Term := .ctor .type ⟨"example", "a"⟩ []

private def castTypeB : Term := .ctor .type ⟨"example", "b"⟩ []

example :
    (⟨[castTypeA], [castTypeA]⟩ : CastStep).eliminableVerdict =
      .accept := by
  simp [CastStep.eliminableVerdict, CastStep.verdict, castTypeA,
    Typing.typeTermVerdict, Term.isGround, allVerdict, Term.beq,
    Term.beqList, Verdict.and]

example :
    (⟨[castTypeA], [castTypeB]⟩ : CastStep).eliminableVerdict =
      .reject := by
  simp [CastStep.eliminableVerdict, CastStep.verdict, castTypeA,
    castTypeB, Typing.typeTermVerdict, Term.isGround, allVerdict,
    Term.beq, Term.beqList, Verdict.and]

example :
    castIntroductionVerdict ⟨[], true, "example"⟩
      castTypeA castTypeB = .accept := by
  simp [castIntroductionVerdict, castTypeA, castTypeB,
    Typing.typeTermVerdict, Term.isGround, Term.beq, Verdict.and,
    MaterializationRegistry.coverageVerdict,
    MaterializationRegistry.covers]

example :
    castIntroductionVerdict ⟨[], false, "example"⟩
      castTypeA castTypeB = .unknown := by
  simp [castIntroductionVerdict, castTypeA, castTypeB,
    Typing.typeTermVerdict, Term.isGround, Term.beq, Verdict.and,
    MaterializationRegistry.coverageVerdict,
    MaterializationRegistry.covers]

#print axioms CastStep.eliminableVerdict_identity
#print axioms CastStep.comp_eliminable_of_inverse
#print axioms castChainVerdict_reject_of_disagree
#print axioms castIntroductionVerdict_covered
#print axioms residue_not_waived_by_elimination

end Essence
