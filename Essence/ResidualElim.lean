import Essence.Residual

/-!
# Automatic equality-defined variable elimination

Single-variable elimination in `Essence.Residual` requires a
supplied membership proof naming the defining obligation, and
iterating it over several variables is not stated there. This
module closes that mechanism gap: recognition scans the
obligation record itself for an equality obligation defining a
retained variable by a term not mentioning it, elimination
iterates recognition until no retained variable is
equality-defined, and each step is the proved single-variable
elimination, so the iterated record is two-sided boundary
equivalent to the original. A variable with no defining
equality is retained, never eliminated by choosing a favorable
value; a defining term mentioning the variable itself does not
license elimination, since substitution would not remove the
variable. The retained variables of the result are exactly
those the record does not define by equality — the existential
residual that presentation cannot remove.
-/

namespace Essence


/-- First successful recognition in a list, by direct
recursion so recognition computes on concrete records. -/
def findFirst? {α β : Type} (f : α → Option β) :
    List α → Option β
  | [] => none
  | a :: l =>
      match f a with
      | some b => some b
      | none => findFirst? f l

theorem findFirst?_some {α β : Type} {f : α → Option β}
    {l : List α} {b : β}
    (h : findFirst? f l = some b) :
    ∃ a ∈ l, f a = some b := by
  induction l with
  | nil => simp [findFirst?] at h
  | cons a l ih =>
      simp only [findFirst?] at h
      cases hf : f a with
      | some b' =>
          rw [hf] at h
          simp only [Option.some.injEq] at h
          subst h
          exact ⟨a, List.mem_cons_self, hf⟩
      | none =>
          rw [hf] at h
          obtain ⟨a', ha', hf'⟩ := ih h
          exact ⟨a', List.mem_cons_of_mem a ha', hf'⟩

theorem findFirst?_none {α β : Type} {f : α → Option β}
    {l : List α} (h : findFirst? f l = none) :
    ∀ a ∈ l, f a = none := by
  induction l with
  | nil => intro a ha; simp at ha
  | cons a l ih =>
      simp only [findFirst?] at h
      cases hf : f a with
      | some b => rw [hf] at h; simp at h
      | none =>
          rw [hf] at h
          intro a' ha'
          rw [List.mem_cons] at ha'
          cases ha' with
          | inl ha' => subst ha'; exact hf
          | inr ha' => exact ih h a' ha'

/-- One obligation as a defining equality for `v`: its formula
is `v = t` with `v` not occurring in `t`. -/
def eqDefinitionOf? (v : Nat) (o : ResidualObligation) :
    Option Term :=
  match o.formula with
  | .eq (.var u) t =>
      if u = v then
        if v ∈ t.vars then none else some t
      else none
  | _ => none

theorem eqDefinitionOf?_some {v : Nat}
    {o : ResidualObligation} {t : Term}
    (h : eqDefinitionOf? v o = some t) :
    o.formula = Formula.eq (.var v) t ∧ v ∉ t.vars := by
  unfold eqDefinitionOf? at h
  cases hf : o.formula with
  | eq lhs rhs =>
      cases lhs with
      | var u =>
          rw [hf] at h
          simp only [] at h
          by_cases hu : u = v
          · by_cases hv : v ∈ rhs.vars
            · simp [hu, hv] at h
            · simp [hu, hv] at h
              subst h
              exact ⟨by rw [hu], hv⟩
          · simp [hu] at h
      | ctor s id ps => simp [hf] at h
      | int n => simp [hf] at h
      | str s => simp [hf] at h
  | top => simp [hf] at h
  | bot => simp [hf] at h
  | check pred arg => simp [hf] at h
  | «opaque» pred => simp [hf] at h
  | «and» lhs rhs => simp [hf] at h
  | «or» lhs rhs => simp [hf] at h
  | «not» inner => simp [hf] at h
  | agree lhs rhs => simp [hf] at h

theorem eqDefinitionOf?_eq_none_of {v : Nat}
    {o : ResidualObligation} {t : Term}
    (hf : o.formula = Formula.eq (.var v) t)
    (hv : v ∉ t.vars) :
    eqDefinitionOf? v o = some t := by
  unfold eqDefinitionOf?
  rw [hf]
  simp [hv]

/-- Recognize a defining equality for `v` in the obligation
record. Recognition is over the record as data; no membership
proof is supplied by the caller. -/
def eqDefinition? (obligations : List ResidualObligation)
    (v : Nat) : Option Term :=
  findFirst? (eqDefinitionOf? v) obligations

theorem eqDefinition?_some {obligations : List ResidualObligation}
    {v : Nat} {t : Term}
    (h : eqDefinition? obligations v = some t) :
    (∃ o ∈ obligations, o.formula = Formula.eq (.var v) t) ∧
      v ∉ t.vars := by
  obtain ⟨o, ho, hfo⟩ := findFirst?_some h
  obtain ⟨hf, hv⟩ := eqDefinitionOf?_some hfo
  exact ⟨⟨o, ho, hf⟩, hv⟩

theorem eqDefinition?_none {obligations : List ResidualObligation}
    {v : Nat} (h : eqDefinition? obligations v = none) :
    ¬ ∃ t, (∃ o ∈ obligations,
      o.formula = Formula.eq (.var v) t) ∧ v ∉ t.vars := by
  rintro ⟨t, ⟨o, ho, hf⟩, hv⟩
  have hall := findFirst?_none h o ho
  rw [eqDefinitionOf?_eq_none_of hf hv] at hall
  simp at hall

/-- The first retained variable the record defines by equality,
with its defining term. -/
def firstEqDefined? (vars : List Nat)
    (obligations : List ResidualObligation) :
    Option (Nat × Term) :=
  findFirst? (fun v =>
    (eqDefinition? obligations v).map fun t => (v, t)) vars

theorem firstEqDefined?_some {vars : List Nat}
    {obligations : List ResidualObligation} {v : Nat}
    {t : Term}
    (h : firstEqDefined? vars obligations = some (v, t)) :
    v ∈ vars ∧ eqDefinition? obligations v = some t := by
  obtain ⟨u, hu_mem, hu⟩ := findFirst?_some h
  cases hdef : eqDefinition? obligations u with
  | none => simp [hdef] at hu
  | some t' =>
      simp [hdef] at hu
      obtain ⟨rfl, rfl⟩ := hu
      exact ⟨hu_mem, hdef⟩

theorem firstEqDefined?_none {vars : List Nat}
    {obligations : List ResidualObligation}
    (h : firstEqDefined? vars obligations = none) :
    ∀ v ∈ vars, eqDefinition? obligations v = none := by
  intro v hv
  have hall := findFirst?_none h v hv
  cases hdef : eqDefinition? obligations v with
  | none => rfl
  | some t => simp [hdef] at hall

/-- Iterated elimination: repeatedly recognize and eliminate an
equality-defined retained variable. Fuel bounds the number of
eliminations; each elimination removes one retained variable,
so fuel equal to the retained count always suffices, as
`eliminateEqVars_complete` states. -/
def eliminateEqVars : Nat → List Nat →
    List ResidualObligation →
    List Nat × List ResidualObligation
  | 0, vars, obligations => (vars, obligations)
  | fuel + 1, vars, obligations =>
      match firstEqDefined? vars obligations with
      | none => (vars, obligations)
      | some (v, t) =>
          eliminateEqVars fuel (vars.erase v)
            (eliminateObligations v t obligations)

theorem obligationsBoundaryEquiv_refl (boundary : List Nat)
    (obligations : List ResidualObligation) :
    obligationsBoundaryEquiv boundary obligations
      obligations :=
  ⟨fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩

theorem obligationsBoundaryEquiv_trans {boundary : List Nat}
    {o₁ o₂ o₃ : List ResidualObligation}
    (h₁₂ : obligationsBoundaryEquiv boundary o₁ o₂)
    (h₂₃ : obligationsBoundaryEquiv boundary o₂ o₃) :
    obligationsBoundaryEquiv boundary o₁ o₃ :=
  ⟨fun oracle env₀ htotal =>
      (h₁₂.1 oracle env₀ htotal).trans
        (h₂₃.1 oracle env₀ htotal),
   fun oracle env₀ htotal =>
      (h₁₂.2 oracle env₀ htotal).trans
        (h₂₃.2 oracle env₀ htotal)⟩

/-- Iterated elimination is two-sided boundary equivalent to
the original record, provided no retained variable is a
boundary variable. Each recognized step is the proved
single-variable elimination; recognition supplies the
membership proof the single-variable statement required. -/
theorem eliminateEqVars_boundaryEquiv {boundary : List Nat} :
    ∀ (fuel : Nat) (vars : List Nat)
      (obligations : List ResidualObligation),
      (∀ v ∈ vars, v ∉ boundary) →
      obligationsBoundaryEquiv boundary obligations
        (eliminateEqVars fuel vars obligations).2
  | 0, vars, obligations, _ =>
      obligationsBoundaryEquiv_refl boundary obligations
  | fuel + 1, vars, obligations, hvars => by
      unfold eliminateEqVars
      cases hfirst : firstEqDefined? vars obligations with
      | none =>
          exact obligationsBoundaryEquiv_refl boundary
            obligations
      | some vt =>
          obtain ⟨v, t⟩ := vt
          obtain ⟨hv, hdef⟩ := firstEqDefined?_some hfirst
          obtain ⟨hmem, -⟩ := eqDefinition?_some hdef
          exact obligationsBoundaryEquiv_trans
            (obligations_eliminateEqVar_boundaryEquiv hmem
              (hvars v hv))
            (eliminateEqVars_boundaryEquiv fuel
              (vars.erase v)
              (eliminateObligations v t obligations)
              (fun u hu => hvars u
                (List.mem_of_mem_erase hu)))

/-- Elimination only removes retained variables. -/
theorem eliminateEqVars_remaining_subset :
    ∀ (fuel : Nat) (vars : List Nat)
      (obligations : List ResidualObligation),
      ∀ v ∈ (eliminateEqVars fuel vars obligations).1,
        v ∈ vars
  | 0, vars, obligations, v, hv => hv
  | fuel + 1, vars, obligations, v, hv => by
      unfold eliminateEqVars at hv
      cases hfirst : firstEqDefined? vars obligations with
      | none => rw [hfirst] at hv; exact hv
      | some vt =>
          obtain ⟨u, t⟩ := vt
          rw [hfirst] at hv
          exact List.mem_of_mem_erase
            (eliminateEqVars_remaining_subset fuel
              (vars.erase u)
              (eliminateObligations u t obligations) v hv)

/-- With fuel at least the retained count, elimination is
complete: no retained variable of the result is
equality-defined in the result record. What remains retained
is the existential residual presentation cannot remove. -/
theorem eliminateEqVars_complete :
    ∀ (fuel : Nat) (vars : List Nat)
      (obligations : List ResidualObligation),
      vars.length ≤ fuel →
      ∀ v ∈ (eliminateEqVars fuel vars obligations).1,
        eqDefinition?
          (eliminateEqVars fuel vars obligations).2 v = none
  | 0, vars, obligations, hlen, v, hv => by
      have : vars = [] := List.length_eq_zero_iff.mp
        (Nat.le_zero.mp hlen)
      subst this
      simp [eliminateEqVars] at hv
  | fuel + 1, vars, obligations, hlen, v, hv => by
      unfold eliminateEqVars at hv ⊢
      cases hfirst : firstEqDefined? vars obligations with
      | none =>
          rw [hfirst] at hv
          exact firstEqDefined?_none hfirst v hv
      | some vt =>
          obtain ⟨u, t⟩ := vt
          rw [hfirst] at hv
          obtain ⟨hu, -⟩ := firstEqDefined?_some hfirst
          change v ∈ (eliminateEqVars fuel (vars.erase u)
            (eliminateObligations u t obligations)).1 at hv
          change eqDefinition?
            (eliminateEqVars fuel (vars.erase u)
              (eliminateObligations u t obligations)).2 v =
            none
          apply eliminateEqVars_complete fuel (vars.erase u)
            (eliminateObligations u t obligations) _ v hv
          have herase : (vars.erase u).length =
              vars.length - 1 :=
            List.length_erase_of_mem hu
          omega

mutual

/-- A variable occurring after substitution occurred before,
or in the substituted term. -/
theorem Term.mem_vars_subst_varSubst_or {v w : Nat}
    {t : Term} :
    ∀ {s : Term}, w ∈ (s.subst (varSubst v t)).vars →
      w ∈ s.vars ∨ w ∈ t.vars
  | .ctor _ _ ps, h => by
      simp only [Term.subst, Term.vars] at h ⊢
      exact Term.mem_varsList_subst_varSubst_or h
  | .var u, h => by
      by_cases hu : u = v
      · subst hu
        simp only [Term.subst, varSubst, if_pos rfl] at h
        exact Or.inr h
      · simp only [Term.subst, varSubst, if_neg hu,
          Term.vars] at h ⊢
        exact Or.inl h
  | .int _, h => by simp [Term.subst, Term.vars] at h
  | .str _, h => by simp [Term.subst, Term.vars] at h

theorem Term.mem_varsList_subst_varSubst_or {v w : Nat}
    {t : Term} :
    ∀ {ps : List Term},
      w ∈ Term.varsList
          (ps.map (Term.subst (varSubst v t))) →
        w ∈ Term.varsList ps ∨ w ∈ t.vars
  | [], h => by simp [Term.varsList] at h
  | p :: ps, h => by
      simp only [List.map_cons, Term.varsList,
        List.mem_append] at h ⊢
      cases h with
      | inl h =>
          cases Term.mem_vars_subst_varSubst_or h with
          | inl h => exact Or.inl (Or.inl h)
          | inr h => exact Or.inr h
      | inr h =>
          cases Term.mem_varsList_subst_varSubst_or h with
          | inl h => exact Or.inl (Or.inr h)
          | inr h => exact Or.inr h

end

/-- Substitution introduces no variable beyond the formula's
own and the substituted term's. -/
theorem Formula.not_mem_vars_substVar_of_not_mem
    {v w : Nat} {t : Term} (ht : w ∉ t.vars) :
    ∀ {f : Formula}, w ∉ f.vars →
      w ∉ (f.substVar v t).vars := by
  intro f
  induction f with
  | top => simp [Formula.substVar, Formula.vars]
  | bot => simp [Formula.substVar, Formula.vars]
  | eq lhs rhs =>
      intro h
      simp only [Formula.vars, List.mem_append, not_or] at h
      simp only [Formula.substVar, Formula.vars,
        List.mem_append, not_or]
      constructor
      · intro hmem
        cases Term.mem_vars_subst_varSubst_or hmem with
        | inl hmem => exact h.1 hmem
        | inr hmem => exact ht hmem
      · intro hmem
        cases Term.mem_vars_subst_varSubst_or hmem with
        | inl hmem => exact h.2 hmem
        | inr hmem => exact ht hmem
  | check pred arg =>
      intro h
      simp only [Formula.vars] at h
      simp only [Formula.substVar, Formula.vars]
      intro hmem
      cases Term.mem_vars_subst_varSubst_or hmem with
      | inl hmem => exact h hmem
      | inr hmem => exact ht hmem
  | «opaque» pred => simp [Formula.substVar, Formula.vars]
  | «and» lhs rhs ihl ihr =>
      intro h
      simp only [Formula.vars, List.mem_append, not_or] at h
      simp [Formula.substVar, Formula.vars, ihl h.1, ihr h.2]
  | «or» lhs rhs ihl ihr =>
      intro h
      simp only [Formula.vars, List.mem_append, not_or] at h
      simp [Formula.substVar, Formula.vars, ihl h.1, ihr h.2]
  | «not» inner ih =>
      intro h
      simp only [Formula.vars] at h
      simp [Formula.substVar, Formula.vars, ih h]
  | agree lhs rhs ihl ihr =>
      intro h
      simp only [Formula.vars, List.mem_append, not_or] at h
      simp [Formula.substVar, Formula.vars, ihl h.1, ihr h.2]

/-- Later eliminations preserve absence of a variable the
record is already free of: their defining terms are drawn
from that record, so no substitution reintroduces it. -/
theorem eliminateEqVars_preserves_not_mem :
    ∀ (fuel : Nat) (vars : List Nat)
      (obligations : List ResidualObligation) (w : Nat),
      (∀ o ∈ obligations, w ∉ o.formula.vars) →
      ∀ o ∈ (eliminateEqVars fuel vars obligations).2,
        w ∉ o.formula.vars
  | 0, vars, obligations, w, hfree, o, ho => hfree o ho
  | fuel + 1, vars, obligations, w, hfree, o, ho => by
      unfold eliminateEqVars at ho
      cases hfirst : firstEqDefined? vars obligations with
      | none => rw [hfirst] at ho; exact hfree o ho
      | some vt =>
          obtain ⟨u, t⟩ := vt
          rw [hfirst] at ho
          obtain ⟨-, hdef⟩ := firstEqDefined?_some hfirst
          obtain ⟨⟨o', ho', hfo'⟩, -⟩ :=
            eqDefinition?_some hdef
          have htw : w ∉ t.vars := by
            intro hmem
            apply hfree o' ho'
            rw [hfo']
            simp only [Formula.vars, List.mem_append]
            exact Or.inr hmem
          apply eliminateEqVars_preserves_not_mem fuel
            (vars.erase u) (eliminateObligations u t
              obligations) w _ o ho
          intro o'' ho''
          obtain ⟨o''', ho''', rfl⟩ := List.mem_map.mp ho''
          exact Formula.not_mem_vars_substVar_of_not_mem
            htw (hfree o''' ho''')

/-- An eliminated variable occurs in no obligation of the
result: its own elimination removes it, and later steps
preserve its absence. -/
theorem eliminateEqVars_eliminated_not_mem :
    ∀ (fuel : Nat) (vars : List Nat)
      (obligations : List ResidualObligation) (w : Nat),
      w ∈ vars →
      w ∉ (eliminateEqVars fuel vars obligations).1 →
      ∀ o ∈ (eliminateEqVars fuel vars obligations).2,
        w ∉ o.formula.vars
  | 0, vars, obligations, w, hw, hnot, o, ho => by
      simp [eliminateEqVars] at hnot
      exact absurd hw hnot
  | fuel + 1, vars, obligations, w, hw, hnot, o, ho => by
      unfold eliminateEqVars at hnot ho
      cases hfirst : firstEqDefined? vars obligations with
      | none =>
          rw [hfirst] at hnot
          exact absurd hw hnot
      | some vt =>
          obtain ⟨u, t⟩ := vt
          rw [hfirst] at hnot ho
          obtain ⟨hu, hdef⟩ := firstEqDefined?_some hfirst
          obtain ⟨hmem, hut⟩ := eqDefinition?_some hdef
          by_cases hwu : w = u
          · subst hwu
            have hfree : ∀ o' ∈ eliminateObligations w t
                obligations, w ∉ o'.formula.vars :=
              fun o' ho' =>
                eliminateObligations_not_mem_vars hut
                  obligations o' ho'
            exact eliminateEqVars_preserves_not_mem fuel
              (vars.erase w) (eliminateObligations w t
                obligations) w hfree o ho
          · have hw' : w ∈ vars.erase u :=
              (List.mem_erase_of_ne hwu).mpr hw
            exact eliminateEqVars_eliminated_not_mem fuel
              (vars.erase u) (eliminateObligations u t
                obligations) w hw' hnot o ho

/-- The principal residual with every equality-defined
retained variable eliminated automatically. The schema's
formula is the eliminated record's conjunction; its slots are
unchanged boundary presentation. -/
def PrincipalResidual.eliminateEqVars
    (r : PrincipalResidual) : PrincipalResidual :=
  let result := Essence.eliminateEqVars
    r.internalVars.length
    r.internalVars r.obligations
  { schema := { r.schema with
      formula := andFormula
        (result.2.map ResidualObligation.formula) }
    obligations := result.2
    internalVars := result.1 }

/-- Automatic elimination applied to a definition's residual:
two-sided boundary equivalence, completeness, and absence of
eliminated variables, with no supplied membership proof. The
retained variables that remain are exactly those the record
does not define by equality. -/
theorem Definition.principalResidual_eliminateEqVars
    {ctx : DeclarationContext} {noTerminator : Verdict}
    {d : Definition} :
    obligationsBoundaryEquiv d.boundaryVars
        (d.principalResidual ctx noTerminator).obligations
        ((d.principalResidual ctx noTerminator)
          |>.eliminateEqVars).obligations ∧
      (∀ v ∈ ((d.principalResidual ctx noTerminator)
            |>.eliminateEqVars).internalVars,
          eqDefinition?
            ((d.principalResidual ctx noTerminator)
              |>.eliminateEqVars).obligations v = none) ∧
      (∀ w ∈ d.internalVars,
          w ∉ ((d.principalResidual ctx noTerminator)
              |>.eliminateEqVars).internalVars →
          ∀ o ∈ ((d.principalResidual ctx noTerminator)
              |>.eliminateEqVars).obligations,
            w ∉ o.formula.vars) := by
  unfold PrincipalResidual.eliminateEqVars
    Definition.principalResidual
  refine ⟨?_, ?_, ?_⟩
  · exact eliminateEqVars_boundaryEquiv _
      d.internalVars _ (fun v hv =>
        Definition.internalVars_not_mem_boundary hv)
  · exact eliminateEqVars_complete _ d.internalVars _
      (Nat.le_refl _)
  · intro w hw hnot o ho
    exact eliminateEqVars_eliminated_not_mem _
      d.internalVars _ w hw hnot o ho

/-! Specification example: a chain of definitions is
eliminated regardless of order, and a variable defined only
by a self-mentioning term is retained. -/

example :
    (eliminateEqVars 3 [2, 3, 4]
      [⟨.wholeOp, ⟨"example", "inner"⟩,
         .eq (.var 2) (.var 3)⟩,
       ⟨.wholeOp, ⟨"example", "inner"⟩,
         .eq (.var 3)
           (.ctor .type ⟨"builtin", "i32"⟩ [])⟩,
       ⟨.wholeOp, ⟨"example", "inner"⟩,
         .eq (.var 4)
           (.ctor .type ⟨"example", "wrap"⟩
             [.var 4])⟩]).1 = [4] := by
  simp [eliminateEqVars, firstEqDefined?, eqDefinition?,
    eqDefinitionOf?, findFirst?, eliminateObligations,
    Formula.substVar, Term.subst, varSubst, Term.vars,
    Term.varsList]

#print axioms eqDefinition?_some
#print axioms eqDefinition?_none
#print axioms firstEqDefined?_some
#print axioms firstEqDefined?_none
#print axioms eliminateEqVars_boundaryEquiv
#print axioms eliminateEqVars_remaining_subset
#print axioms eliminateEqVars_complete
#print axioms eliminateEqVars_eliminated_not_mem
#print axioms Definition.principalResidual_eliminateEqVars

end Essence
