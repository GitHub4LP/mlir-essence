import Essence.Canonicalize

/-!
# Common subexpression elimination as a morphism special case

CSE rests on an equivalence judgment stated before any
construction: two operations are definitely equivalent for
elimination only when declaration, operands, attribute channels,
and result types definitely agree and the declaration is
definitely pure. Anything undecided — unknown effects,
undecided speculatability, unresolved attribute or result-type
terms, regions or successors whose equivalence this judgment
does not model — is `unknown`, and `unknown` never proposes
elimination. Definite disagreement rejects.

Requiring accepted purity (known empty effects and
speculatable) is stricter than upstream CSE, which needs only
absence of side effects for an operation that has already
executed; the stricter gate is recorded here rather than
silently inherited, and relaxing it requires an effect-only
query in the mechanism summary, not a local exception.

The construction eliminates the later of two equivalent
operations in one `ssacfg` block, where block order makes the
earlier operation dominate the later one, rewiring later uses
and boundary outputs to the earlier results. It proposes
through the same engine as rewrite, DCE, and canonicalization;
acceptance is still the morphism judgment, and CSE claims no
acceptance, completeness, or normal form of its own.
-/

namespace Essence

namespace Cse

/-- Attribute channel agreement: same names in the same order,
values definitely equal. A definite mismatch of ground terms
rejects; an unresolved term that does not match is `unknown`. -/
def attrsVerdict : List (String × Term) →
    List (String × Term) → Verdict
  | [], [] => .accept
  | [], _ :: _ => .reject
  | _ :: _, [] => .reject
  | (n, t) :: rest, (m, u) :: rest' =>
      Verdict.and
        (if n ≠ m then .reject
         else if Term.beq t u then .accept
         else if t.isGround && u.isGround then .reject
         else .unknown)
        (attrsVerdict rest rest')

/-- Equivalence judgment for elimination. Definite disagreement
in declaration, operands, attributes, or result types rejects;
regions and successors are outside this judgment and give
`unknown` when present, even if identically shaped; purity is
the mechanism summary's verdict, unmodified. -/
def equivVerdict (ctx : DeclarationContext)
    (a b : Operation) : Verdict :=
  Verdict.and
    (if a.decl = b.decl then .accept else .reject)
    (Verdict.and
      (if a.operands = b.operands then .accept else .reject)
      (Verdict.and
        (attrsVerdict a.properties b.properties)
        (Verdict.and
          (attrsVerdict a.inherentAttrs b.inherentAttrs)
          (Verdict.and
            (attrsVerdict a.discardableAttrs b.discardableAttrs)
            (Verdict.and
              (Splice.portTypesVerdict
                (a.results.map Prod.snd) (b.results.map Prod.snd))
              (Verdict.and
                (if a.regions.isEmpty && b.regions.isEmpty &&
                    a.successors.isEmpty && b.successors.isEmpty
                 then .accept else .unknown)
                (ctx.pureVerdict a.decl)))))))

/-- Accepted equivalence is definite on every component:
same declaration, same operands, definitely pure. -/
theorem equivVerdict_accept {ctx : DeclarationContext}
    {a b : Operation} (h : equivVerdict ctx a b = .accept) :
    a.decl = b.decl ∧ a.operands = b.operands ∧
      ctx.pureVerdict a.decl = .accept := by
  unfold equivVerdict at h
  rw [Verdict.and_accept_iff] at h
  obtain ⟨hdecl, h⟩ := h
  rw [Verdict.and_accept_iff] at h
  obtain ⟨hops, h⟩ := h
  repeat rw [Verdict.and_accept_iff] at h
  obtain ⟨-, -, -, -, -, hpure⟩ := h
  refine ⟨?_, ?_, hpure⟩
  · by_contra hne
    rw [if_neg hne] at hdecl
    simp at hdecl
  · by_contra hne
    rw [if_neg hne] at hops
    simp at hops

/-- Purity not definitely accepted never yields accepted
equivalence: unknown effect does not propose elimination. -/
theorem equivVerdict_ne_accept_of_pure
    {ctx : DeclarationContext} {a b : Operation}
    (h : ctx.pureVerdict a.decl ≠ .accept) :
    equivVerdict ctx a b ≠ .accept :=
  fun hacc => h (equivVerdict_accept hacc).2.2

/-- Regions present: equivalence is undecided here, however
identical the operations look. -/
theorem equivVerdict_ne_accept_of_regions
    {ctx : DeclarationContext} {a b : Operation}
    (h : ¬ a.regions.isEmpty) :
    equivVerdict ctx a b ≠ .accept := by
  intro hacc
  unfold equivVerdict at hacc
  repeat rw [Verdict.and_accept_iff] at hacc
  obtain ⟨-, -, -, -, -, -, hshape, -⟩ := hacc
  rw [if_neg] at hshape
  · exact absurd hshape (by decide)
  · simp [h]

/-- Different declarations definitely reject. -/
theorem equivVerdict_reject_of_decl_ne
    {ctx : DeclarationContext} {a b : Operation}
    (h : a.decl ≠ b.decl) :
    equivVerdict ctx a b = .reject := by
  unfold equivVerdict
  rw [if_neg h]
  rfl

/-- Eliminate the operation at index `j` in favor of the
equivalent operation at index `i` in the body's first block:
later uses and boundary outputs rewire to the earlier results.
Construction only proposes; outside the shape the host is
returned unchanged and the morphism judgment still decides. -/
def eliminateAt (fuel i j : Nat) (g : Graph) : Graph :=
  match g.body with
  | ⟨kind, block :: rest⟩ =>
      match block.ops[i]?, block.ops[j]? with
      | some a, some b =>
          let rewire : Splice.Renaming :=
            (b.results.map Prod.fst).zip (a.results.map Prod.fst)
          { boundary :=
              { g.boundary with
                outputs := g.boundary.outputs.map
                  (fun o => (Splice.renameValue rewire o.1, o.2)) }
            body := ⟨kind,
              ⟨block.id, block.args,
                block.ops.take j ++
                  (block.ops.drop (j + 1)).map
                    (Splice.renameOp fuel rewire)⟩ :: rest⟩ }
      | _, _ => g
  | _ => g

/-- CSE as an engine rule: one proposal per definitely
equivalent pair in the first block of an `ssacfg` body, where
order gives dominance of the earlier operation. A body of
unknown or graph kind proposes nothing here; absence of a
proposal is not a verdict. -/
def cseRule (ctx : DeclarationContext) (fuel : Nat) :
    Engine.Rule where
  name := "cse"
  propose := fun g =>
    match g.body with
    | ⟨.ssacfg, block :: _⟩ =>
        (List.range block.ops.length).flatMap (fun i =>
          (List.range block.ops.length).filterMap (fun j =>
            match block.ops[i]?, block.ops[j]? with
            | some a, some b =>
                if i < j && equivVerdict ctx a b = .accept then
                  some (eliminateAt fuel i j g)
                else none
            | _, _ => none))
    | _ => []

/-- Every CSE proposal eliminates a definitely equivalent,
definitely pure later operation in favor of an earlier one. -/
theorem mem_cseRule_propose {ctx : DeclarationContext}
    {fuel : Nat} {g tgt : Graph}
    (h : tgt ∈ (cseRule ctx fuel).propose g) :
    ∃ (block : Block) (rest : List Block) (i j : Nat)
      (a b : Operation),
      g.body = ⟨.ssacfg, block :: rest⟩ ∧
      block.ops[i]? = some a ∧ block.ops[j]? = some b ∧
      i < j ∧ equivVerdict ctx a b = .accept ∧
      ctx.pureVerdict a.decl = .accept ∧
      tgt = eliminateAt fuel i j g := by
  unfold cseRule at h
  dsimp only at h
  cases hb : g.body with
  | mk kind blocks =>
      cases kind with
      | graph => simp [hb] at h
      | unknown => simp [hb] at h
      | ssacfg =>
          cases blocks with
          | nil => simp [hb] at h
          | cons block rest =>
              rw [hb] at h
              dsimp only at h
              rw [List.mem_flatMap] at h
              obtain ⟨i, _, hi⟩ := h
              rw [List.mem_filterMap] at hi
              obtain ⟨j, _, hj⟩ := hi
              cases ha : block.ops[i]? with
              | none => simp [ha] at hj
              | some a =>
                  cases hb' : block.ops[j]? with
                  | none => simp [ha, hb'] at hj
                  | some b =>
                      rw [ha, hb'] at hj
                      by_cases hcond :
                          (decide (i < j) &&
                            decide (equivVerdict ctx a b =
                              .accept)) = true
                      · simp [hcond] at hj
                        simp only [Bool.and_eq_true,
                          decide_eq_true_eq] at hcond
                        exact ⟨block, rest, i, j, a, b, rfl, ha,
                          hb', hcond.1, hcond.2,
                          (equivVerdict_accept hcond.2).2.2,
                          hj.symm⟩
                      · simp [hcond] at hj

/-- CSE runs through the greedy engine unchanged: same morphism
judgment, same report taxonomy, blocked never converged. -/
def runCse (ec : Engine.Context) (fuel : Nat) (g : Graph) :
    Engine.Outcome :=
  Engine.run ec [cseRule ec.declarations fuel] fuel g

/-- An applied CSE step's target is well-formed and cast-free,
by morphism acceptance — CSE adds no acceptance of its own. -/
theorem cse_applied_wellFormed {ec : Engine.Context}
    {fuel : Nat} {src tgt : Graph}
    (h : Engine.candidateVerdict ec
        (cseRule ec.declarations fuel) src tgt = .accept) :
    WellFormed.graphVerdict ec.declarations ec.oracle ec.wfFuel
        ec.noTerminator tgt = .accept ∧
      castResidueVerdict (Definition.regionOps tgt.body) =
        .accept :=
  Engine.applied_target_wellFormed h

#print axioms equivVerdict_accept
#print axioms equivVerdict_ne_accept_of_pure
#print axioms equivVerdict_ne_accept_of_regions
#print axioms mem_cseRule_propose
#print axioms cse_applied_wellFormed

end Cse

end Essence
