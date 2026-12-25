import Essence.Residual

/-!
# Trait-family frozen verdicts under renaming

The ground obligations of the residual record rename to
themselves, so identifying the renamed record with the record
derived from a renamed definition is frozen-verdict invariance
under renaming the definition. `Essence.Residual` proves that
invariance for every ground family but the trait family, whose
shaped, all-match, and destination-style components preserve
decided values under substitution only under a ground hypothesis
— substitution can create a shaped encoding inside a known
scalar constructor's parameters. Renaming creates nothing: the
shift is injective, fixes constructor structure, and neither
grounds nor ungrounds a term, so those components are invariant
here directly, with no ground hypothesis. The structured
component is invariant for the same reason once its
memoized-indexing-maps cache comparison decides only over
ground result terms, which renaming fixes; unresolved result
terms stay `unknown` on both sides rather than agreeing or
disagreeing by variable name. This module therefore identifies
the full trait conjunction, structured component included.
-/

namespace Essence

mutual

/-- Injective renaming preserves term identity exactly: renamed
terms agree if and only if the originals do. -/
theorem Term.beq_rename_of_injective {ρ : Nat → Nat}
    (hρ : Function.Injective ρ) :
    ∀ a b : Term, (a.rename ρ).beq (b.rename ρ) = a.beq b
  | .ctor s₁ id₁ ps₁, .ctor s₂ id₂ ps₂ => by
      simp only [Term.rename, Term.beq]
      rw [Term.beqList_rename_of_injective hρ ps₁ ps₂]
  | .var a, .var b => by
      by_cases hab : a = b
      · subst hab; simp [Term.rename, Term.beq]
      · have hne : ρ a ≠ ρ b := fun h => hab (hρ h)
        simp [Term.rename, Term.beq, hab, hne]
  | .int a, .int b => by simp [Term.rename, Term.beq]
  | .str a, .str b => by simp [Term.rename, Term.beq]
  | .ctor _ _ _, .var _ => by simp [Term.rename, Term.beq]
  | .ctor _ _ _, .int _ => by simp [Term.rename, Term.beq]
  | .ctor _ _ _, .str _ => by simp [Term.rename, Term.beq]
  | .var _, .ctor _ _ _ => by simp [Term.rename, Term.beq]
  | .var _, .int _ => by simp [Term.rename, Term.beq]
  | .var _, .str _ => by simp [Term.rename, Term.beq]
  | .int _, .ctor _ _ _ => by simp [Term.rename, Term.beq]
  | .int _, .var _ => by simp [Term.rename, Term.beq]
  | .int _, .str _ => by simp [Term.rename, Term.beq]
  | .str _, .ctor _ _ _ => by simp [Term.rename, Term.beq]
  | .str _, .var _ => by simp [Term.rename, Term.beq]
  | .str _, .int _ => by simp [Term.rename, Term.beq]

theorem Term.beqList_rename_of_injective {ρ : Nat → Nat}
    (hρ : Function.Injective ρ) :
    ∀ ps qs : List Term,
      Term.beqList (ps.map (Term.rename ρ))
          (qs.map (Term.rename ρ)) =
        Term.beqList ps qs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | p :: ps, q :: qs => by
      simp only [List.map_cons, Term.beqList,
        Term.beq_rename_of_injective hρ p q,
        Term.beqList_rename_of_injective hρ ps qs]

end

/-- A dimension term mentions no variable, so renaming fixes it:
dimension lists in the shaped encoding are renaming-invariant
as lists, not merely in verdict. -/
theorem Shaped.rename_eq_of_isDimTerm (ρ : Nat → Nat)
    {t : Term} (h : Shaped.isDimTerm t = true) :
    t.rename ρ = t := by
  unfold Shaped.isDimTerm at h
  cases t with
  | ctor s id ps =>
      obtain ⟨dialect, name⟩ := id
      cases s <;> simp_all [Term.rename]
      · -- type sort: the listed constructors are ground
        by_cases hname : name = "dynamic" ∨ name = "unranked" ∨
            name = "scalable"
        · rcases hname with rfl | rfl | rfl <;>
            cases ps with
            | nil => simp_all [Term.rename]
            | cons p ps =>
                cases ps with
                | nil =>
                    cases p <;> simp_all [Term.rename]
                | cons q qs => simp_all
        · simp_all
  | var v => simp at h
  | int n => simp [Term.rename]
  | str s => simp at h


theorem Shaped.isDimTerm_rename (ρ : Nat → Nat) (t : Term) :
    Shaped.isDimTerm (t.rename ρ) = Shaped.isDimTerm t := by
  cases t with
  | ctor s id ps =>
      obtain ⟨dialect, name⟩ := id
      cases s with
      | type =>
          by_cases h : dialect = "builtin" ∧
              (name = "dynamic" ∨ name = "unranked" ∨
                name = "scalable")
          · obtain ⟨rfl, rfl | rfl | rfl⟩ := h <;>
              cases ps with
              | nil => simp [Term.rename, Shaped.isDimTerm]
              | cons p ps =>
                  cases ps with
                  | nil =>
                      cases p <;> simp [Term.rename,
                        Shaped.isDimTerm]
                  | cons q qs =>
                      simp [Term.rename, Shaped.isDimTerm]
          · simp only [Term.rename, Shaped.isDimTerm]
            split <;> split <;> simp_all
      | attr => simp [Term.rename, Shaped.isDimTerm]
      | prop => simp [Term.rename, Shaped.isDimTerm]
      | affine => simp [Term.rename, Shaped.isDimTerm]
      | symbolRef => simp [Term.rename, Shaped.isDimTerm]
  | var v => simp [Term.rename, Shaped.isDimTerm]
  | int n => simp [Term.rename, Shaped.isDimTerm]
  | str s => simp [Term.rename, Shaped.isDimTerm]

theorem Shaped.all_isDimTerm_map_rename (ρ : Nat → Nat)
    (dims : List Term) :
    (dims.map (Term.rename ρ)).all Shaped.isDimTerm =
      dims.all Shaped.isDimTerm := by
  induction dims with
  | nil => rfl
  | cons d dims ih =>
      simp [Shaped.isDimTerm_rename, ih]

theorem Shaped.map_rename_dims (ρ : Nat → Nat)
    {dims : List Term} (h : dims.all Shaped.isDimTerm = true) :
    dims.map (Term.rename ρ) = dims := by
  induction dims with
  | nil => rfl
  | cons d dims ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp [Shaped.rename_eq_of_isDimTerm ρ h.1, ih h.2]

/-- The shaped view under renaming: constructor structure and
dimension lists are fixed, the element type renames, and
undecided shapedness stays undecided. This is the direct
renaming lemma substitution preservation could not supply,
because substitution can manufacture the encoding renaming
cannot. -/
def Shaped.View.rename (ρ : Nat → Nat) : Shaped.View → Shaped.View
  | .ranked dims element => .ranked dims (element.rename ρ)
  | .unranked element => .unranked (element.rename ρ)
  | .scalar => .scalar
  | .unknown => .unknown

theorem Shaped.isKnownScalar_rename (ρ : Nat → Nat) (t : Term) :
    Shaped.isKnownScalar (t.rename ρ) = Shaped.isKnownScalar t := by
  cases t with
  | ctor s id ps =>
      obtain ⟨dialect, name⟩ := id
      cases s with
      | type =>
          by_cases hd : dialect = "builtin"
          · subst hd; simp [Term.rename, Shaped.isKnownScalar]
          · simp [Term.rename, Shaped.isKnownScalar, hd]
      | attr => simp [Term.rename, Shaped.isKnownScalar]
      | prop => simp [Term.rename, Shaped.isKnownScalar]
      | affine => simp [Term.rename, Shaped.isKnownScalar]
      | symbolRef => simp [Term.rename, Shaped.isKnownScalar]
  | var v => simp [Term.rename, Shaped.isKnownScalar]
  | int n => simp [Term.rename, Shaped.isKnownScalar]
  | str s => simp [Term.rename, Shaped.isKnownScalar]


theorem Shaped.isKnownScalar_ctor_params (s : TermSort)
    (id : CtorId) (ps qs : List Term) :
    Shaped.isKnownScalar (.ctor s id ps) =
      Shaped.isKnownScalar (.ctor s id qs) := by
  obtain ⟨dialect, name⟩ := id
  cases s with
  | type =>
      by_cases hd : dialect = "builtin"
      · subst hd; simp [Shaped.isKnownScalar]
      · simp [Shaped.isKnownScalar, hd]
  | attr => simp [Shaped.isKnownScalar]
  | prop => simp [Shaped.isKnownScalar]
  | affine => simp [Shaped.isKnownScalar]
  | symbolRef => simp [Shaped.isKnownScalar]

theorem Shaped.view_rename (ρ : Nat → Nat) (t : Term) :
    Shaped.view (t.rename ρ) = (Shaped.view t).rename ρ := by
  cases t with
  | ctor s id ps =>
      obtain ⟨dialect, name⟩ := id
      cases s with
      | type =>
          cases ps with
          | nil =>
              simp [Term.rename, Shaped.view, Shaped.View.rename,
                Shaped.isKnownScalar_ctor_params]; split <;> rfl
          | cons p ps =>
              cases p with
              | ctor s' id' dims =>
                  obtain ⟨dialect', name'⟩ := id'
                  cases s' with
                  | type =>
                      cases ps with
                      | nil =>
                          by_cases hshape :
                              dialect = "builtin" ∧
                                name' = "shape" ∧
                                dialect' = "builtin"
                          · obtain ⟨rfl, rfl, rfl⟩ := hshape
                            have hscalar :
                                Shaped.isKnownScalar
                                    (.ctor .type ⟨"builtin", name⟩
                                      [.ctor .type
                                        ⟨"builtin", "shape"⟩
                                        (dims.map
                                          (Term.rename ρ))]) =
                                  Shaped.isKnownScalar
                                    (.ctor .type ⟨"builtin", name⟩
                                      [.ctor .type
                                        ⟨"builtin", "shape"⟩ dims]) :=
                              Shaped.isKnownScalar_ctor_params _ _ _ _
                            simp [Term.rename, Shaped.view,
                              Shaped.View.rename, hscalar]
                            split <;> rfl
                          · have hscalar :
                                Shaped.isKnownScalar
                                    (.ctor .type ⟨dialect, name⟩
                                      [.ctor .type
                                        ⟨dialect', name'⟩
                                        (dims.map
                                          (Term.rename ρ))]) =
                                  Shaped.isKnownScalar
                                    (.ctor .type ⟨dialect, name⟩
                                      [.ctor .type
                                        ⟨dialect', name'⟩ dims]) :=
                              Shaped.isKnownScalar_ctor_params _ _ _ _
                            simp [Term.rename, Shaped.view,
                              Shaped.View.rename, hscalar, hshape]
                            split <;> rfl
                      | cons element rest =>
                          by_cases hshape :
                              dialect = "builtin" ∧
                                name' = "shape" ∧
                                dialect' = "builtin"
                          · obtain ⟨rfl, rfl, rfl⟩ := hshape
                            by_cases hname :
                                name = "tensor" ∨ name = "memref" ∨
                                  name = "vector"
                            · by_cases hdims :
                                  dims.all Shaped.isDimTerm = true
                              · have hdims' :
                                    (dims.map (Term.rename ρ)).all
                                        Shaped.isDimTerm = true := by
                                  rw [Shaped.map_rename_dims ρ hdims]
                                  exact hdims
                                have hunranked :
                                    (dims.map (Term.rename ρ)).any
                                        Shaped.isUnrankedDim =
                                      dims.any Shaped.isUnrankedDim := by
                                  rw [Shaped.map_rename_dims ρ hdims]
                                rcases hname with rfl | rfl | rfl <;>
                                  simp [Term.rename, Shaped.view,
                                    Shaped.View.rename, hdims, hdims',
                                    hunranked,
                                    Shaped.map_rename_dims ρ hdims] <;>
                                  split <;> rfl
                              · have hdims' :
                                    (dims.map (Term.rename ρ)).all
                                        Shaped.isDimTerm = false := by
                                  rw [Shaped.all_isDimTerm_map_rename]
                                  cases h : dims.all
                                      Shaped.isDimTerm with
                                  | false => rfl
                                  | true => exact absurd h hdims
                                have hdims'' :
                                    dims.all Shaped.isDimTerm =
                                      false := by
                                  cases h : dims.all
                                      Shaped.isDimTerm with
                                  | false => rfl
                                  | true => exact absurd h hdims
                                rcases hname with rfl | rfl | rfl <;>
                                  simp [Term.rename, Shaped.view,
                                    Shaped.View.rename, hdims',
                                    hdims'']
                            · simp [Term.rename, Shaped.view,
                                Shaped.View.rename, hname,
                                Shaped.isKnownScalar_ctor_params]
                              split <;> simp_all
                          · by_cases hd : dialect = "builtin"
                            · subst hd
                              by_cases hn' : name' = "shape"
                              · subst hn'
                                by_cases hd' : dialect' = "builtin"
                                · subst hd'
                                  exact absurd ⟨rfl, rfl, rfl⟩ hshape
                                · have hscalar :
                                      Shaped.isKnownScalar
                                          (.ctor .type
                                            ⟨"builtin", name⟩
                                            (.ctor .type
                                              ⟨dialect', "shape"⟩
                                              (dims.map
                                                (Term.rename ρ)) ::
                                              element.rename ρ ::
                                              rest.map
                                                (Term.rename ρ))) =
                                        Shaped.isKnownScalar
                                          (.ctor .type
                                            ⟨"builtin", name⟩
                                            (.ctor .type
                                              ⟨dialect', "shape"⟩ dims ::
                                              element :: rest)) :=
                                    Shaped.isKnownScalar_ctor_params
                                      _ _ _ _
                                  simp [Term.rename, Shaped.view,
                                    Shaped.View.rename, hscalar, hd']
                                  split <;> rfl
                              · have hscalar :
                                    Shaped.isKnownScalar
                                        (.ctor .type ⟨"builtin", name⟩
                                          (.ctor .type
                                            ⟨dialect', name'⟩
                                            (dims.map
                                              (Term.rename ρ)) ::
                                            element.rename ρ ::
                                            rest.map
                                              (Term.rename ρ))) =
                                      Shaped.isKnownScalar
                                        (.ctor .type ⟨"builtin", name⟩
                                          (.ctor .type
                                            ⟨dialect', name'⟩ dims ::
                                            element :: rest)) :=
                                  Shaped.isKnownScalar_ctor_params
                                    _ _ _ _
                                simp [Term.rename, Shaped.view,
                                  Shaped.View.rename, hscalar, hn']
                                split <;> simp_all [Shaped.isKnownScalar_ctor_params]
                            · have hscalar :
                                  Shaped.isKnownScalar
                                      (.ctor .type ⟨dialect, name⟩
                                        (.ctor .type
                                          ⟨dialect', name'⟩
                                          (dims.map
                                            (Term.rename ρ)) ::
                                          element.rename ρ ::
                                          rest.map
                                            (Term.rename ρ))) =
                                    Shaped.isKnownScalar
                                      (.ctor .type ⟨dialect, name⟩
                                        (.ctor .type
                                          ⟨dialect', name'⟩ dims ::
                                          element :: rest)) :=
                                Shaped.isKnownScalar_ctor_params _ _ _ _
                              simp [Term.rename, Shaped.view,
                                Shaped.View.rename, hscalar, hd]
                              split <;> rfl
                  | attr =>
                      have hscalar :
                          Shaped.isKnownScalar
                              (.ctor .type ⟨dialect, name⟩
                                (.ctor .attr ⟨dialect', name'⟩
                                  (dims.map (Term.rename ρ)) ::
                                  ps.map (Term.rename ρ))) =
                            Shaped.isKnownScalar
                              (.ctor .type ⟨dialect, name⟩
                                (.ctor .attr ⟨dialect', name'⟩
                                  dims :: ps)) :=
                        Shaped.isKnownScalar_ctor_params _ _ _ _
                      simp [Term.rename, Shaped.view,
                        Shaped.View.rename, hscalar]
                      split <;> rfl
                  | prop =>
                      have hscalar :
                          Shaped.isKnownScalar
                              (.ctor .type ⟨dialect, name⟩
                                (.ctor .prop ⟨dialect', name'⟩
                                  (dims.map (Term.rename ρ)) ::
                                  ps.map (Term.rename ρ))) =
                            Shaped.isKnownScalar
                              (.ctor .type ⟨dialect, name⟩
                                (.ctor .prop ⟨dialect', name'⟩
                                  dims :: ps)) :=
                        Shaped.isKnownScalar_ctor_params _ _ _ _
                      simp [Term.rename, Shaped.view,
                        Shaped.View.rename, hscalar]
                      split <;> rfl
                  | affine =>
                      have hscalar :
                          Shaped.isKnownScalar
                              (.ctor .type ⟨dialect, name⟩
                                (.ctor .affine ⟨dialect', name'⟩
                                  (dims.map (Term.rename ρ)) ::
                                  ps.map (Term.rename ρ))) =
                            Shaped.isKnownScalar
                              (.ctor .type ⟨dialect, name⟩
                                (.ctor .affine ⟨dialect', name'⟩
                                  dims :: ps)) :=
                        Shaped.isKnownScalar_ctor_params _ _ _ _
                      simp [Term.rename, Shaped.view,
                        Shaped.View.rename, hscalar]
                      split <;> rfl
                  | symbolRef =>
                      have hscalar :
                          Shaped.isKnownScalar
                              (.ctor .type ⟨dialect, name⟩
                                (.ctor .symbolRef ⟨dialect', name'⟩
                                  (dims.map (Term.rename ρ)) ::
                                  ps.map (Term.rename ρ))) =
                            Shaped.isKnownScalar
                              (.ctor .type ⟨dialect, name⟩
                                (.ctor .symbolRef ⟨dialect', name'⟩
                                  dims :: ps)) :=
                        Shaped.isKnownScalar_ctor_params _ _ _ _
                      simp [Term.rename, Shaped.view,
                        Shaped.View.rename, hscalar]
                      split <;> rfl
              | var v =>
                  have hscalar :
                      Shaped.isKnownScalar
                          (.ctor .type ⟨dialect, name⟩
                            (.var (ρ v) ::
                              ps.map (Term.rename ρ))) =
                        Shaped.isKnownScalar
                          (.ctor .type ⟨dialect, name⟩
                            (.var v :: ps)) :=
                    Shaped.isKnownScalar_ctor_params _ _ _ _
                  simp [Term.rename, Shaped.view,
                    Shaped.View.rename, hscalar]
                  split <;> rfl
              | int n =>
                  have hscalar :
                      Shaped.isKnownScalar
                          (.ctor .type ⟨dialect, name⟩
                            (.int n ::
                              ps.map (Term.rename ρ))) =
                        Shaped.isKnownScalar
                          (.ctor .type ⟨dialect, name⟩
                            (.int n :: ps)) :=
                    Shaped.isKnownScalar_ctor_params _ _ _ _
                  simp [Term.rename, Shaped.view,
                    Shaped.View.rename, hscalar]
                  split <;> rfl
              | str s =>
                  have hscalar :
                      Shaped.isKnownScalar
                          (.ctor .type ⟨dialect, name⟩
                            (.str s ::
                              ps.map (Term.rename ρ))) =
                        Shaped.isKnownScalar
                          (.ctor .type ⟨dialect, name⟩
                            (.str s :: ps)) :=
                    Shaped.isKnownScalar_ctor_params _ _ _ _
                  simp [Term.rename, Shaped.view,
                    Shaped.View.rename, hscalar]
                  split <;> rfl
      | attr =>
          have hscalar :
              Shaped.isKnownScalar
                  (.ctor .attr ⟨dialect, name⟩
                    (ps.map (Term.rename ρ))) =
                Shaped.isKnownScalar
                  (.ctor .attr ⟨dialect, name⟩ ps) :=
            Shaped.isKnownScalar_ctor_params _ _ _ _
          simp [Term.rename, Shaped.view, Shaped.View.rename,
            hscalar]
          split <;> rfl
      | prop =>
          have hscalar :
              Shaped.isKnownScalar
                  (.ctor .prop ⟨dialect, name⟩
                    (ps.map (Term.rename ρ))) =
                Shaped.isKnownScalar
                  (.ctor .prop ⟨dialect, name⟩ ps) :=
            Shaped.isKnownScalar_ctor_params _ _ _ _
          simp [Term.rename, Shaped.view, Shaped.View.rename,
            hscalar]
          split <;> rfl
      | affine =>
          have hscalar :
              Shaped.isKnownScalar
                  (.ctor .affine ⟨dialect, name⟩
                    (ps.map (Term.rename ρ))) =
                Shaped.isKnownScalar
                  (.ctor .affine ⟨dialect, name⟩ ps) :=
            Shaped.isKnownScalar_ctor_params _ _ _ _
          simp [Term.rename, Shaped.view, Shaped.View.rename,
            hscalar]
          split <;> rfl
      | symbolRef =>
          have hscalar :
              Shaped.isKnownScalar
                  (.ctor .symbolRef ⟨dialect, name⟩
                    (ps.map (Term.rename ρ))) =
                Shaped.isKnownScalar
                  (.ctor .symbolRef ⟨dialect, name⟩ ps) :=
            Shaped.isKnownScalar_ctor_params _ _ _ _
          simp [Term.rename, Shaped.view, Shaped.View.rename,
            hscalar]
          split <;> rfl
  | var v =>
      simp [Term.rename, Shaped.view, Shaped.View.rename,
        Shaped.isKnownScalar]
  | int n =>
      simp [Term.rename, Shaped.view, Shaped.View.rename,
        Shaped.isKnownScalar]
  | str s =>
      simp [Term.rename, Shaped.view, Shaped.View.rename,
        Shaped.isKnownScalar]

/-- Term-equality verdicts are renaming-invariant under an
injective renaming: identity and groundness both are. -/
theorem Shaped.termEqVerdict_rename {ρ : Nat → Nat}
    (hρ : Function.Injective ρ) (a b : Term) :
    Shaped.termEqVerdict (a.rename ρ) (b.rename ρ) =
      Shaped.termEqVerdict a b := by
  unfold Shaped.termEqVerdict
  rw [Term.beq_rename_of_injective hρ,
    Term.isGround_rename, Term.isGround_rename]

theorem Shaped.dimSize_rename (ρ : Nat → Nat) (t : Term) :
    Shaped.dimSize (t.rename ρ) = Shaped.dimSize t := by
  cases t with
  | ctor s id ps =>
      obtain ⟨dialect, name⟩ := id
      cases s with
      | type =>
          by_cases h : dialect = "builtin" ∧ name = "scalable"
          · obtain ⟨rfl, rfl⟩ := h
            cases ps with
            | nil => simp [Term.rename, Shaped.dimSize]
            | cons p ps =>
                cases ps with
                | nil =>
                    cases p <;> simp [Term.rename, Shaped.dimSize]
                | cons q qs => simp [Term.rename, Shaped.dimSize]
          · simp only [Term.rename, Shaped.dimSize]
            split <;> split <;> simp_all
      | attr => simp [Term.rename, Shaped.dimSize]
      | prop => simp [Term.rename, Shaped.dimSize]
      | affine => simp [Term.rename, Shaped.dimSize]
      | symbolRef => simp [Term.rename, Shaped.dimSize]
  | var v => simp [Term.rename, Shaped.dimSize]
  | int n => simp [Term.rename, Shaped.dimSize]
  | str s => simp [Term.rename, Shaped.dimSize]

theorem Shaped.isDynamic_rename (ρ : Nat → Nat) (t : Term) :
    (t.rename ρ =
        .ctor .type ⟨"builtin", "dynamic"⟩ []) ↔
      t = .ctor .type ⟨"builtin", "dynamic"⟩ [] := by
  cases t with
  | ctor s id ps =>
      obtain ⟨dialect, name⟩ := id
      cases s <;> cases ps <;> simp [Term.rename]
  | var v => simp [Term.rename]
  | int n => simp [Term.rename]
  | str s => simp [Term.rename]

/-- Dimension verdicts read only the dynamic marker and sizes,
both renaming-invariant. -/
theorem Shaped.dimVerdict_rename (ρ : Nat → Nat) (a b : Term) :
    Shaped.dimVerdict (a.rename ρ) (b.rename ρ) =
      Shaped.dimVerdict a b := by
  unfold Shaped.dimVerdict
  by_cases ha : a = .ctor .type ⟨"builtin", "dynamic"⟩ []
  · subst ha; simp [Term.rename]
  · by_cases hb : b = .ctor .type ⟨"builtin", "dynamic"⟩ []
    · subst hb
      have ha' : a.rename ρ ≠
          .ctor .type ⟨"builtin", "dynamic"⟩ [] :=
        fun h => ha ((Shaped.isDynamic_rename ρ a).mp h)
      simp [Term.rename, ha, ha']
    · have ha' : a.rename ρ ≠
          .ctor .type ⟨"builtin", "dynamic"⟩ [] :=
        fun h => ha ((Shaped.isDynamic_rename ρ a).mp h)
      have hb' : b.rename ρ ≠
          .ctor .type ⟨"builtin", "dynamic"⟩ [] :=
        fun h => hb ((Shaped.isDynamic_rename ρ b).mp h)
      simp only [ha, hb, ha', hb', Shaped.dimSize_rename]

theorem Shaped.dimEqVerdict_rename (ρ : Nat → Nat) (a b : Term) :
    Shaped.dimEqVerdict (a.rename ρ) (b.rename ρ) =
      Shaped.dimEqVerdict a b := by
  unfold Shaped.dimEqVerdict
  by_cases ha : a = .ctor .type ⟨"builtin", "dynamic"⟩ []
  · subst ha
    by_cases hb : b = .ctor .type ⟨"builtin", "dynamic"⟩ []
    · subst hb; simp [Term.rename]
    · have hb' : b.rename ρ ≠
          .ctor .type ⟨"builtin", "dynamic"⟩ [] :=
        fun h => hb ((Shaped.isDynamic_rename ρ b).mp h)
      simp [Term.rename, hb, hb', Shaped.dimSize_rename]
  · by_cases hb : b = .ctor .type ⟨"builtin", "dynamic"⟩ []
    · subst hb
      have ha' : a.rename ρ ≠
          .ctor .type ⟨"builtin", "dynamic"⟩ [] :=
        fun h => ha ((Shaped.isDynamic_rename ρ a).mp h)
      simp [Term.rename, ha, ha', Shaped.dimSize_rename]
    · have ha' : a.rename ρ ≠
          .ctor .type ⟨"builtin", "dynamic"⟩ [] :=
        fun h => ha ((Shaped.isDynamic_rename ρ a).mp h)
      have hb' : b.rename ρ ≠
          .ctor .type ⟨"builtin", "dynamic"⟩ [] :=
        fun h => hb ((Shaped.isDynamic_rename ρ b).mp h)
      split <;> split <;> simp_all [Shaped.dimSize_rename]

theorem Shaped.dimsVerdict_rename (ρ : Nat → Nat) :
    ∀ ds es : List Term,
      Shaped.dimsVerdict (ds.map (Term.rename ρ))
          (es.map (Term.rename ρ)) =
        Shaped.dimsVerdict ds es
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | d :: ds, e :: es => by
      simp only [List.map_cons, Shaped.dimsVerdict,
        Shaped.dimVerdict_rename,
        Shaped.dimsVerdict_rename ρ ds es]

/-- Shape compatibility is renaming-invariant: the view
renames, dimension lists are fixed, and identity is preserved
by injectivity. No ground hypothesis: renaming cannot create
the shaped encoding substitution can. -/
theorem Shaped.shapeVerdict_rename {ρ : Nat → Nat}
    (hρ : Function.Injective ρ) (a b : Term) :
    Shaped.shapeVerdict (a.rename ρ) (b.rename ρ) =
      Shaped.shapeVerdict a b := by
  unfold Shaped.shapeVerdict
  rw [Term.beq_rename_of_injective hρ,
    Shaped.view_rename, Shaped.view_rename]
  cases Shaped.view a <;> cases Shaped.view b <;>
    simp [Shaped.View.rename, Shaped.dimsVerdict_rename]

theorem Shaped.rankVerdict_rename (ρ : Nat → Nat) (a b : Term) :
    Shaped.rankVerdict (a.rename ρ) (b.rename ρ) =
      Shaped.rankVerdict a b := by
  unfold Shaped.rankVerdict
  rw [Shaped.view_rename, Shaped.view_rename]
  cases Shaped.view a <;> cases Shaped.view b <;>
    simp [Shaped.View.rename]

theorem Shaped.shapeEqVerdict_rename (ρ : Nat → Nat)
    (a b : Term) :
    Shaped.shapeEqVerdict (a.rename ρ) (b.rename ρ) =
      Shaped.shapeEqVerdict a b := by
  unfold Shaped.shapeEqVerdict
  rw [Shaped.view_rename, Shaped.view_rename]
  cases Shaped.view a <;> cases Shaped.view b <;>
    simp [Shaped.View.rename, Shaped.dimEqVerdict_rename]

theorem Shaped.shapedCastVerdict_rename (ρ : Nat → Nat)
    (t : Term) :
    Shaped.shapedCastVerdict (t.rename ρ) =
      Shaped.shapedCastVerdict t := by
  unfold Shaped.shapedCastVerdict
  rw [Shaped.view_rename]
  cases Shaped.view t <;> simp [Shaped.View.rename]

theorem Shaped.elementOrSelf_rename (ρ : Nat → Nat) (t : Term) :
    Shaped.elementOrSelf (t.rename ρ) =
      (Shaped.elementOrSelf t).map (Term.rename ρ) := by
  unfold Shaped.elementOrSelf
  rw [Shaped.view_rename]
  cases Shaped.view t <;> simp [Shaped.View.rename]

theorem Shaped.elementVerdict_rename {ρ : Nat → Nat}
    (hρ : Function.Injective ρ) (a b : Term) :
    Shaped.elementVerdict (a.rename ρ) (b.rename ρ) =
      Shaped.elementVerdict a b := by
  unfold Shaped.elementVerdict
  rw [Term.beq_rename_of_injective hρ,
    Shaped.elementOrSelf_rename, Shaped.elementOrSelf_rename]
  cases Shaped.elementOrSelf a <;>
    cases Shaped.elementOrSelf b <;>
    simp [Shaped.termEqVerdict_rename hρ]


theorem Shaped.tensorDims_rename (ρ : Nat → Nat) (t : Term) :
    Shaped.tensorDims (t.rename ρ) = Shaped.tensorDims t := by
  by_cases hpat : ∃ (dims : List Term) (e : Term)
      (rest : List Term),
      t = .ctor .type ⟨"builtin", "tensor"⟩
        (.ctor .type ⟨"builtin", "shape"⟩ dims :: e :: rest)
  · obtain ⟨dims, e, rest, rfl⟩ := hpat
    have hrename :
        (Term.ctor .type ⟨"builtin", "tensor"⟩
            (.ctor .type ⟨"builtin", "shape"⟩ dims ::
              e :: rest)).rename ρ =
          .ctor .type ⟨"builtin", "tensor"⟩
            (.ctor .type ⟨"builtin", "shape"⟩
              (dims.map (Term.rename ρ)) ::
              e.rename ρ :: rest.map (Term.rename ρ)) := by
      simp [Term.rename]
    rw [hrename, Shaped.tensorDims.eq_1, Shaped.tensorDims.eq_1]
    by_cases hd : dims.all Shaped.isDimTerm = true
    · rw [Shaped.map_rename_dims ρ hd]
    · have hd' : dims.all Shaped.isDimTerm = false := by
        cases hh : dims.all Shaped.isDimTerm with
        | false => rfl
        | true => exact absurd hh hd
      have hd₁ :
          (dims.map (Term.rename ρ)).all Shaped.isDimTerm =
            false := by
        rw [Shaped.all_isDimTerm_map_rename]
        exact hd'
      simp [hd', hd₁]
  · push Not at hpat
    have hrename_not : ∀ (dims : List Term) (e : Term)
        (rest : List Term),
        t.rename ρ ≠ .ctor .type ⟨"builtin", "tensor"⟩
          (.ctor .type ⟨"builtin", "shape"⟩ dims :: e :: rest) := by
      intro dims e rest heq
      cases t with
      | ctor s id ps =>
          obtain ⟨dialect, name⟩ := id
          cases s with
          | type =>
              by_cases h : dialect = "builtin" ∧ name = "tensor"
              · obtain ⟨rfl, rfl⟩ := h
                cases ps with
                | nil => simp [Term.rename] at heq
                | cons p ps =>
                    cases p with
                    | ctor s' id' dims' =>
                        obtain ⟨dialect', name'⟩ := id'
                        cases s' with
                        | type =>
                            by_cases h' : dialect' = "builtin" ∧
                                name' = "shape"
                            · obtain ⟨rfl, rfl⟩ := h'
                              cases ps with
                              | nil => simp [Term.rename] at heq
                              | cons e' rest' =>
                                  exact hpat dims' e' rest' rfl
                            · simp [Term.rename, h'] at heq
                        | attr => simp [Term.rename] at heq
                        | prop => simp [Term.rename] at heq
                        | affine => simp [Term.rename] at heq
                        | symbolRef => simp [Term.rename] at heq
                    | var v => simp [Term.rename] at heq
                    | int n => simp [Term.rename] at heq
                    | str s => simp [Term.rename] at heq
              · simp [Term.rename, h] at heq
          | attr => simp [Term.rename] at heq
          | prop => simp [Term.rename] at heq
          | affine => simp [Term.rename] at heq
          | symbolRef => simp [Term.rename] at heq
      | var v => simp [Term.rename] at heq
      | int n => simp [Term.rename] at heq
      | str s => simp [Term.rename] at heq
    rw [Shaped.tensorDims.eq_2 _ (fun dims e rest heq =>
        hrename_not dims e rest heq),
      Shaped.tensorDims.eq_2 _ (fun dims e rest heq =>
        hpat dims e rest heq),
      Shaped.view_rename]
    cases Shaped.view t <;> simp [Shaped.View.rename]

theorem Shaped.tensorDimsVerdict_rename {ρ : Nat → Nat}
    (hρ : Function.Injective ρ) (a b : Term) :
    Shaped.tensorDimsVerdict (a.rename ρ) (b.rename ρ) =
      Shaped.tensorDimsVerdict a b := by
  unfold Shaped.tensorDimsVerdict
  rw [Term.beq_rename_of_injective hρ,
    Shaped.tensorDims_rename, Shaped.tensorDims_rename]

/-- Pairwise carried verdicts are renaming-invariant when the
pair judgment is: presence is structure, pairs rename
componentwise. -/
theorem Shaped.allVerdictOf_rename {ρ : Nat → Nat}
    {pair : Term → Term → Verdict}
    (hpair : ∀ a b, pair (a.rename ρ) (b.rename ρ) = pair a b)
    (carried : List (Option Term)) :
    Shaped.allVerdictOf pair
        (carried.map (Option.map (Term.rename ρ))) =
      Shaped.allVerdictOf pair carried := by
  have hall : ∀ carried : List (Option Term),
      (carried.map (Option.map (Term.rename ρ))).all
          Option.isSome =
        carried.all Option.isSome := by
    intro carried
    induction carried with
    | nil => rfl
    | cons t carried ih =>
        cases t with
        | none => simp only [List.map_cons, Option.map_none,
            List.all_cons, Option.isSome_none, Bool.false_and,
            ih]
        | some t => simp only [List.map_cons, Option.map_some,
            List.all_cons, Option.isSome_some, Bool.true_and, ih]
  have hpresent : ∀ carried : List (Option Term),
      (carried.map (Option.map (Term.rename ρ))).filterMap id =
        (carried.filterMap id).map (Term.rename ρ) := by
    intro carried
    induction carried with
    | nil => rfl
    | cons t carried ih =>
        cases t with
        | none =>
            simp only [List.map_cons, Option.map_none,
              List.filterMap_cons, id_eq]
            exact ih
        | some t =>
            simp only [List.map_cons, Option.map_some,
              List.filterMap_cons, id_eq, List.map_cons]
            congr 1
  have hpairs :
      ∀ ts : List Term,
        Shaped.pairs (ts.map (Term.rename ρ)) =
          (Shaped.pairs ts).map
            (fun p => (p.1.rename ρ, p.2.rename ρ)) := by
    intro ts
    induction ts with
    | nil => rfl
    | cons t ts ih =>
        simp only [List.map_cons, Shaped.pairs, ih,
          List.map_append, List.map_map, Function.comp_def]
  unfold Shaped.allVerdictOf
  simp only [hpresent carried, hall carried, hpairs,
    List.map_map, Function.comp_def, hpair]

theorem Shaped.allShapesVerdict_rename {ρ : Nat → Nat}
    (hρ : Function.Injective ρ) (carried : List (Option Term)) :
    Shaped.allShapesVerdict
        (carried.map (Option.map (Term.rename ρ))) =
      Shaped.allShapesVerdict carried :=
  Shaped.allVerdictOf_rename
    (Shaped.shapeVerdict_rename hρ) carried

theorem Shaped.allElementsVerdict_rename {ρ : Nat → Nat}
    (hρ : Function.Injective ρ) (carried : List (Option Term)) :
    Shaped.allElementsVerdict
        (carried.map (Option.map (Term.rename ρ))) =
      Shaped.allElementsVerdict carried :=
  Shaped.allVerdictOf_rename
    (Shaped.elementVerdict_rename hρ) carried

theorem Shaped.allRanksVerdict_rename (ρ : Nat → Nat)
    (carried : List (Option Term)) :
    Shaped.allRanksVerdict
        (carried.map (Option.map (Term.rename ρ))) =
      Shaped.allRanksVerdict carried :=
  Shaped.allVerdictOf_rename (Shaped.rankVerdict_rename ρ) carried

theorem Shaped.allShapeEqVerdict_rename (ρ : Nat → Nat)
    (carried : List (Option Term)) :
    Shaped.allShapeEqVerdict
        (carried.map (Option.map (Term.rename ρ))) =
      Shaped.allShapeEqVerdict carried :=
  Shaped.allVerdictOf_rename
    (Shaped.shapeEqVerdict_rename ρ) carried

theorem Shaped.allTypesVerdict_rename {ρ : Nat → Nat}
    (hρ : Function.Injective ρ) (carried : List (Option Term)) :
    Shaped.allTypesVerdict
        (carried.map (Option.map (Term.rename ρ))) =
      Shaped.allTypesVerdict carried :=
  Shaped.allVerdictOf_rename
    (Shaped.termEqVerdict_rename hρ) carried

theorem Shaped.allTensorDimsVerdict_rename {ρ : Nat → Nat}
    (hρ : Function.Injective ρ) (carried : List (Option Term)) :
    Shaped.allTensorDimsVerdict
        (carried.map (Option.map (Term.rename ρ))) =
      Shaped.allTensorDimsVerdict carried :=
  Shaped.allVerdictOf_rename
    (Shaped.tensorDimsVerdict_rename hρ) carried


theorem WellFormed.attrCarriedType?_rename (ρ : Nat → Nat)
    (t : Term) :
    WellFormed.attrCarriedType? (t.rename ρ) =
      (WellFormed.attrCarriedType? t).map (Term.rename ρ) := by
  cases t with
  | ctor s id ps =>
      obtain ⟨dialect, name⟩ := id
      cases s with
      | attr =>
          by_cases h : dialect = "builtin" ∧
              (name = "typedLiteral" ∨ name = "dense")
          · obtain ⟨rfl, rfl | rfl⟩ := h <;>
              cases ps with
              | nil => simp [Term.rename,
                  WellFormed.attrCarriedType?]
              | cons p ps =>
                  cases ps with
                  | nil => simp [Term.rename,
                      WellFormed.attrCarriedType?]
                  | cons q qs =>
                      cases qs with
                      | nil => simp [Term.rename,
                          WellFormed.attrCarriedType?]
                      | cons r rs => simp [Term.rename,
                          WellFormed.attrCarriedType?]
          · simp only [Term.rename, WellFormed.attrCarriedType?]
            split <;> split <;> simp_all
      | type => simp [Term.rename, WellFormed.attrCarriedType?]
      | prop => simp [Term.rename, WellFormed.attrCarriedType?]
      | affine => simp [Term.rename, WellFormed.attrCarriedType?]
      | symbolRef =>
          simp [Term.rename, WellFormed.attrCarriedType?]
  | var v => simp [Term.rename, WellFormed.attrCarriedType?]
  | int n => simp [Term.rename, WellFormed.attrCarriedType?]
  | str s => simp [Term.rename, WellFormed.attrCarriedType?]


/-- Named-slot carried types rename with the instance: slot
resolution is by name and arity, operand types come from the
renamed typed definitions, result and attribute types are
carried terms. -/
theorem WellFormed.namedSlotType?_shiftEnv (k : Nat)
    (types : List (ValueId × Term)) (schema : OpSchema)
    (op : Operation) (name : String) :
    WellFormed.namedSlotType?
        (types.map (fun p => (p.1, p.2.subst (shiftEnv k))))
        schema (op.instantiateTerms (shiftEnv k)) name =
      (WellFormed.namedSlotType? types schema op name).map
        (Term.rename (shiftApart k)) := by
  obtain ⟨decl, operands, results, properties, inherentAttrs,
    discardableAttrs, successors, regions⟩ := op
  unfold WellFormed.namedSlotType? Operation.instantiateTerms
  dsimp only
  generalize schema.operands.zipIdx.filter
      (fun p => p.1.name = name) = operandMatches
  generalize schema.results.zipIdx.filter
      (fun p => p.1.name = name) = resultMatches
  generalize (schema.properties ++ schema.inherentAttrs).filter
      (fun s => s.name = name) = attrMatches
  cases operandMatches with
  | nil =>
      cases resultMatches with
      | nil =>
          cases attrMatches with
          | nil => rfl
          | cons slot attrMatches =>
              cases attrMatches with
              | nil =>
                  have hfilter :
                      ((properties.map
                          (fun p =>
                            (p.1, p.2.subst (shiftEnv k)))) ++
                        (inherentAttrs.map
                          (fun p =>
                            (p.1, p.2.subst (shiftEnv k))))).filter
                          (fun p => p.1 = name) =
                        ((properties ++ inherentAttrs).filter
                          (fun p => p.1 = name)).map
                          (fun p =>
                            (p.1, p.2.subst (shiftEnv k))) := by
                    rw [← List.map_append]
                    induction (properties ++ inherentAttrs) with
                    | nil => rfl
                    | cons p ps ih =>
                        obtain ⟨n, t⟩ := p
                        by_cases hn : n = name
                        · simp [hn, ih]
                        · simp [hn, ih]
                  rw [hfilter]
                  cases hmatch :
                      (properties ++ inherentAttrs).filter
                        (fun p => p.1 = name) with
                  | nil => simp [hmatch]
                  | cons p ps =>
                      cases ps with
                      | nil =>
                          obtain ⟨n, t⟩ := p
                          simp only [hmatch, List.map_cons,
                            List.map_nil]
                          rw [show t.subst (shiftEnv k) =
                              t.rename (shiftApart k) from
                            Term.subst_shiftEnv k t,
                            WellFormed.attrCarriedType?_rename]
                      | cons q qs => simp [hmatch]
              | cons slot' attrMatches => rfl
      | cons p resultMatches =>
          obtain ⟨slot, i⟩ := p
          cases resultMatches with
          | nil =>
              cases attrMatches with
              | nil =>
                  by_cases harity : slot.arity = .single
                  · simp only [harity, ite_true]
                    cases hresult : results[i]? with
                    | none =>
                        have hmap : (results.map
                            (fun p =>
                              (p.1, p.2.subst (shiftEnv k))))[i]? =
                            none := by
                          rw [List.getElem?_map, hresult]
                          rfl
                        simp [hmap, hresult]
                    | some r =>
                        obtain ⟨v, t⟩ := r
                        have hmap : (results.map
                            (fun p =>
                              (p.1, p.2.subst (shiftEnv k))))[i]? =
                            some (v, t.subst (shiftEnv k)) := by
                          rw [List.getElem?_map, hresult]
                          rfl
                        simp [hmap, hresult, Term.subst_shiftEnv]
                  · simp [harity]
              | cons slot' attrMatches => rfl
          | cons p' resultMatches => rfl
  | cons p operandMatches =>
      obtain ⟨slot, i⟩ := p
      cases operandMatches with
      | nil =>
          cases resultMatches with
          | nil =>
              cases attrMatches with
              | nil =>
                  by_cases harity : slot.arity = .single
                  · simp only [harity, ite_true]
                    cases hoperand : operands[i]? with
                    | none => simp [hoperand]
                    | some v =>
                        simp only [hoperand, Option.bind_some]
                        rw [Typing.typeOf?_map_subst]
                        cases Typing.typeOf? types v with
                        | none => rfl
                        | some t => simp [Term.subst_shiftEnv]
                  · simp [harity]
              | cons slot' attrMatches => rfl
          | cons p' resultMatches => rfl
      | cons p' operandMatches => rfl

theorem WellFormed.allMatchVerdict_shiftEnv (k : Nat)
    (kind : AllMatchKind)
    (types : List (ValueId × Term))
    (schema : Option OpSchema) (op : Operation)
    (names : List String) :
    WellFormed.allMatchVerdict kind
        (types.map (fun p => (p.1, p.2.subst (shiftEnv k))))
        schema (op.instantiateTerms (shiftEnv k)) names =
      WellFormed.allMatchVerdict kind types schema op names := by
  cases schema with
  | none => rfl
  | some schema =>
      unfold WellFormed.allMatchVerdict
      dsimp only
      have hcarried :
          names.map (WellFormed.namedSlotType?
              (types.map
                (fun p => (p.1, p.2.subst (shiftEnv k))))
              schema (op.instantiateTerms (shiftEnv k))) =
            (names.map (WellFormed.namedSlotType? types schema
              op)).map (Option.map
                (Term.rename (shiftApart k))) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro name _
        exact WellFormed.namedSlotType?_shiftEnv k types schema
          op name
      rw [hcarried]
      cases kind with
      | rank => exact Shaped.allRanksVerdict_rename _ _
      | elementType =>
          exact Shaped.allElementsVerdict_rename
            (shiftApart_injective k) _
      | shape => exact Shaped.allShapeEqVerdict_rename _ _
      | type =>
          exact Shaped.allTypesVerdict_rename
            (shiftApart_injective k) _
      | tensorDims =>
          exact Shaped.allTensorDimsVerdict_rename
            (shiftApart_injective k) _

theorem WellFormed.variadicRunVerdict_rename (k : Nat)
    (kind : AllMatchKind)
    (carried : List (Option Term)) :
    WellFormed.variadicRunVerdict kind
        (carried.map (Option.map
          (Term.rename (shiftApart k)))) =
      WellFormed.variadicRunVerdict kind carried := by
  unfold WellFormed.variadicRunVerdict
  have hunary :
      ∀ (f : Term → Verdict),
        allVerdict ((carried.map (Option.map
            (Term.rename (shiftApart k)))).map
            (fun t => t.map f |>.getD .unknown)) =
          allVerdict (carried.map
            (fun t => (t.map (Term.rename (shiftApart k))).map
              f |>.getD .unknown)) := by
    intro f
    rw [List.map_map]
    rfl
  cases kind with
  | rank =>
      simp only [Shaped.allRanksVerdict_rename]
      congr 1
      rw [List.map_map]
      apply congrArg allVerdict
      apply List.map_congr_left
      intro t _
      cases t with
      | none => rfl
      | some t =>
          simp [Shaped.shapedCastVerdict_rename]
  | elementType =>
      simp [Shaped.allElementsVerdict_rename
        (shiftApart_injective k)]
  | shape =>
      simp only [Shaped.allShapeEqVerdict_rename]
      congr 1
      rw [List.map_map]
      apply congrArg allVerdict
      apply List.map_congr_left
      intro t _
      cases t with
      | none => rfl
      | some t =>
          simp [Shaped.shapedCastVerdict_rename]
  | type =>
      simp [Shaped.allTypesVerdict_rename
        (shiftApart_injective k)]
  | tensorDims =>
      simp [Shaped.allTensorDimsVerdict_rename
        (shiftApart_injective k)]


/-- Slot-run bindings depend on items only through their
positions: mapping items maps every run componentwise. -/
theorem slotRunBindings_map {α β γ : Type}
    (arityOf : α → SlotArity) (f : β → γ) :
    ∀ (slots : List α) (items : List β),
      slotRunBindings arityOf slots (items.map f) =
        (slotRunBindings arityOf slots items).map
          (fun runs => runs.map (List.map f)) := by
  intro slots
  induction slots with
  | nil =>
      intro items
      cases items with
      | nil => rfl
      | cons r rs => rfl
  | cons slot rest ih =>
      intro items
      unfold slotRunBindings
      cases harity : arityOf slot with
      | single =>
          cases items with
          | nil => rfl
          | cons r rs =>
              simp only [List.map_cons, ih rs, List.map_map]
              rfl
      | optional =>
          cases items with
          | nil =>
              have ih' : slotRunBindings arityOf rest [] =
                  (slotRunBindings arityOf rest []).map
                    (fun runs => runs.map (List.map f)) := ih []
              simp only [List.map_nil, ih', List.map_append,
                List.map_map, Function.comp_def, List.map_cons,
                List.map_nil]
          | cons r rs =>
              have ih' : slotRunBindings arityOf rest
                    (f r :: rs.map f) =
                  (slotRunBindings arityOf rest (r :: rs)).map
                    (fun runs => runs.map (List.map f)) :=
                ih (r :: rs)
              simp only [List.map_cons, ih', ih rs,
                List.map_append, List.map_map, Function.comp_def,
                List.map_cons, List.map_nil]
      | variadic =>
          simp only [List.length_map, List.map_flatMap]
          apply List.flatMap_congr
          intro k _
          rw [← List.map_drop, ← List.map_take, ih (items.drop k),
            List.map_map, List.map_map]
          apply List.map_congr_left
          intro runs _
          rfl
      | variadicOfVariadic name =>
          simp only [List.length_map, List.map_flatMap]
          apply List.flatMap_congr
          intro k _
          rw [← List.map_drop, ← List.map_take, ih (items.drop k),
            List.map_map, List.map_map]
          apply List.map_congr_left
          intro runs _
          rfl

theorem WellFormed.variadicAllMatchVerdict_shiftEnv (k : Nat)
    (kind : AllMatchKind)
    (types : List (ValueId × Term))
    (schema : Option OpSchema) (op : Operation)
    (name : String) :
    WellFormed.variadicAllMatchVerdict kind
        (types.map (fun p => (p.1, p.2.subst (shiftEnv k))))
        schema (op.instantiateTerms (shiftEnv k)) name =
      WellFormed.variadicAllMatchVerdict kind types schema op
        name := by
  cases schema with
  | none => rfl
  | some schema =>
      unfold WellFormed.variadicAllMatchVerdict
      dsimp only
      rw [Operation.operands_instantiateTerms]
      have hresults :
          (op.instantiateTerms (shiftEnv k)).results =
            op.results.map
              (fun p => (p.1, p.2.subst (shiftEnv k))) := by
        cases op
        simp [Operation.instantiateTerms]
      rw [hresults]
      generalize schema.operands.zipIdx.filter
          (fun p => p.1.name = name) = operandMatches
      generalize schema.results.zipIdx.filter
          (fun p => p.1.name = name) = resultMatches
      cases operandMatches with
      | nil =>
          cases resultMatches with
          | nil => rfl
          | cons p resultMatches =>
              obtain ⟨slot, i⟩ := p
              cases resultMatches with
              | nil =>
                  dsimp only
                  split
                  · rw [slotRunBindings_map]
                    apply congrArg bindingsVerdict
                    have hfilter : ∀ (l : List (List
                        (List (ValueId × Term)))),
                        (l.map (fun runs => runs.map
                            (List.map (fun p =>
                              (p.1, p.2.subst
                                (shiftEnv k)))))).filterMap
                            (fun runs => runs[i]?) =
                          (l.filterMap (fun runs => runs[i]?)).map
                            (List.map (fun p =>
                              (p.1, p.2.subst (shiftEnv k)))) := by
                      intro l
                      induction l with
                      | nil => rfl
                      | cons runs l ih =>
                          simp only [List.map_cons,
                            List.filterMap_cons, ih]
                          cases hruns : runs[i]? with
                          | none =>
                              simp [List.getElem?_map, hruns]
                          | some run =>
                              simp [List.getElem?_map, hruns]
                    rw [hfilter, List.map_map]
                    apply List.map_congr_left
                    intro run _
                    simp only [Function.comp_def]
                    have hrename :
                        ((run.map
                            (fun p =>
                              (p.1, p.2.subst
                                (shiftEnv k)))).map
                            (fun r => some r.2)) =
                          (run.map (fun r => some r.2)).map
                            (Option.map
                              (Term.rename
                                (shiftApart k))) := by
                      rw [List.map_map, List.map_map]
                      apply List.map_congr_left
                      intro r _
                      simp [Term.subst_shiftEnv]
                    rw [hrename]
                    exact
                      WellFormed.variadicRunVerdict_rename
                        k kind _
                  · rfl
              | cons p' resultMatches => rfl
      | cons p operandMatches =>
          obtain ⟨slot, i⟩ := p
          cases operandMatches with
          | nil =>
              cases resultMatches with
              | nil =>
                  dsimp only
                  split
                  · apply congrArg bindingsVerdict
                    apply List.map_congr_left
                    intro run _
                    have hcarried :
                        run.map (Typing.typeOf?
                            (types.map
                              (fun p =>
                                (p.1, p.2.subst
                                  (shiftEnv k))))) =
                          (run.map (Typing.typeOf? types)).map
                            (Option.map
                              (Term.rename (shiftApart k))) := by
                      rw [List.map_map]
                      apply List.map_congr_left
                      intro v _
                      rw [Typing.typeOf?_map_subst]
                      cases htype : Typing.typeOf? types v with
                      | none => simp [htype]
                      | some t =>
                          simp [htype, Term.subst_shiftEnv]
                    rw [hcarried]
                    exact WellFormed.variadicRunVerdict_rename
                      k kind _
                  · rfl
              | cons p' resultMatches => rfl
          | cons p' operandMatches => rfl


theorem WellFormed.shapedTypeVerdict_rename (k : Nat)
    (t : Term) :
    WellFormed.shapedTypeVerdict
        (t.rename (shiftApart k)) =
      WellFormed.shapedTypeVerdict t := by
  unfold WellFormed.shapedTypeVerdict
  rw [Shaped.view_rename]
  cases Shaped.view t <;> rfl

theorem WellFormed.typesMatchVerdict_shiftEnv (k : Nat)
    (kind : TypesMatchKind)
    (types : List (ValueId × Term)) (schema : Option OpSchema)
    (op : Operation) (lhs rhs : String) :
    WellFormed.typesMatchVerdict kind
        (types.map (fun p => (p.1, p.2.subst (shiftEnv k))))
        schema (op.instantiateTerms (shiftEnv k)) lhs rhs =
      WellFormed.typesMatchVerdict kind types schema op lhs rhs := by
  cases schema with
  | none => rfl
  | some schema =>
      unfold WellFormed.typesMatchVerdict
      dsimp only
      rw [WellFormed.namedSlotType?_shiftEnv,
        WellFormed.namedSlotType?_shiftEnv]
      cases h1 : WellFormed.namedSlotType? types schema op lhs with
      | none => simp [h1]
      | some lt =>
          cases h2 : WellFormed.namedSlotType? types schema op rhs with
          | none => simp [h1, h2]
          | some rt =>
              simp only [h1, h2, Option.map_some]
              cases kind with
              | type =>
                  exact Shaped.termEqVerdict_rename
                    (shiftApart_injective k) lt rt
              | element =>
                  rw [Shaped.view_rename]
                  cases hv : Shaped.view lt with
                  | ranked dims e =>
                      simp [hv, Shaped.View.rename, Shaped.termEqVerdict_rename (shiftApart_injective k)]
                  | unranked e =>
                      simp [hv, Shaped.View.rename, Shaped.termEqVerdict_rename (shiftApart_injective k)]
                  | scalar =>
                      simp only [hv, Shaped.View.rename]
                      cases lt with
                      | ctor sort id params =>
                          cases params with
                          | nil => simp [Term.rename]
                          | cons e params =>
                              cases params with
                              | nil =>
                                  by_cases hid :
                                      sort = .type ∧
                                        id = ⟨"builtin",
                                          "complex"⟩
                                  · obtain ⟨rfl, rfl⟩ := hid
                                    simp [Term.rename,
                                      Shaped.termEqVerdict_rename (shiftApart_injective k)]
                                  · cases sort with
                                    | type =>
                                        simp [Term.rename,
                                          show id ≠ ⟨"builtin",
                                              "complex"⟩ from
                                            fun h => hid ⟨rfl, h⟩]
                                    | attr => simp [Term.rename]
                                    | prop => simp [Term.rename]
                                    | affine => simp [Term.rename]
                                    | symbolRef =>
                                        simp [Term.rename]
                              | cons e' params =>
                                  simp [Term.rename]
                      | var v => simp [Term.rename]
                      | int n => simp [Term.rename]
                      | str str => simp [Term.rename]
                  | unknown => simp [hv, Shaped.View.rename]
              | bufferization =>
                  rw [Shaped.view_rename, Shaped.view_rename]
                  cases Shaped.view lt <;>
                    cases Shaped.view rt <;>
                    simp only [Shaped.View.rename,
                      Shaped.termEqVerdict_rename
                        (shiftApart_injective k)]
              | i1SameShape =>
                  have hi1 : ∀ e : Term,
                      Shaped.termEqVerdict
                          (e.rename (shiftApart k))
                          (.ctor .type ⟨"builtin", "i1"⟩ []) =
                        Shaped.termEqVerdict e
                          (.ctor .type ⟨"builtin", "i1"⟩ []) := by
                    intro e
                    have h := Shaped.termEqVerdict_rename
                      (shiftApart_injective k) e
                      (.ctor .type ⟨"builtin", "i1"⟩ [] : Term)
                    simpa [Term.rename] using h
                  rw [Shaped.view_rename, Shaped.view_rename]
                  cases Shaped.view lt <;>
                    cases Shaped.view rt <;>
                    simp only [Shaped.View.rename, hi1]

theorem WellFormed.operandElementSameVerdict_shiftEnv
    (k : Nat) (types : List (ValueId × Term))
    (op : Operation) (i j : Nat) :
    WellFormed.operandElementSameVerdict
        (types.map (fun p => (p.1, p.2.subst (shiftEnv k))))
        (op.instantiateTerms (shiftEnv k)) i j =
      WellFormed.operandElementSameVerdict types op i j := by
  unfold WellFormed.operandElementSameVerdict
  rw [Operation.operands_instantiateTerms]
  simp only [List.length_map]
  split
  · rfl
  · have hcarried : ∀ idx : Nat,
        (op.operands[idx]?).bind
            (Typing.typeOf?
              (types.map
                (fun p => (p.1, p.2.subst (shiftEnv k))))) =
          ((op.operands[idx]?).bind
            (Typing.typeOf? types)).map
            (Term.rename (shiftApart k)) := by
      intro idx
      cases hop : op.operands[idx]? with
      | none => rfl
      | some v =>
          simp only [hop, Option.bind_some]
          rw [Typing.typeOf?_map_subst]
          cases htype : Typing.typeOf? types v with
          | none => simp [htype]
          | some t => simp [htype, Term.subst_shiftEnv]
    rw [hcarried i, hcarried j]
    cases h1 : (op.operands[i]?).bind (Typing.typeOf? types) with
    | none =>
        cases h2 : (op.operands[j]?).bind
            (Typing.typeOf? types) with
        | none => simp [h1, h2]
        | some b =>
            simp [h1, h2,
              WellFormed.shapedTypeVerdict_rename]
    | some a =>
        cases h2 : (op.operands[j]?).bind
            (Typing.typeOf? types) with
        | none =>
            simp [h1, h2,
              WellFormed.shapedTypeVerdict_rename]
        | some b =>
            simp only [h1, h2, Option.map_some]
            rw [WellFormed.shapedTypeVerdict_rename,
              WellFormed.shapedTypeVerdict_rename,
              Shaped.elementOrSelf_rename,
              Shaped.elementOrSelf_rename]
            cases Shaped.elementOrSelf a <;>
              cases Shaped.elementOrSelf b <;>
              simp [Shaped.termEqVerdict_rename (shiftApart_injective k)]

theorem WellFormed.booleanConditionVerdict_shiftEnv
    (k : Nat) (types : List (ValueId × Term))
    (schema : Option OpSchema) (op : Operation)
    (condition result : String) :
    WellFormed.booleanConditionVerdict
        (types.map (fun p => (p.1, p.2.subst (shiftEnv k))))
        schema (op.instantiateTerms (shiftEnv k))
        condition result =
      WellFormed.booleanConditionVerdict types schema op
        condition result := by
  cases schema with
  | none => rfl
  | some schema =>
      unfold WellFormed.booleanConditionVerdict
      dsimp only
      rw [WellFormed.namedSlotType?_shiftEnv,
        WellFormed.namedSlotType?_shiftEnv]
      cases h1 : WellFormed.namedSlotType? types schema op
          condition with
      | none => simp [h1]
      | some ct =>
          cases h2 : WellFormed.namedSlotType? types schema op
              result with
          | none => simp [h1, h2]
          | some rt =>
              simp only [h1, h2, Option.map_some]
              have hi1 : Shaped.termEqVerdict
                    (ct.rename (shiftApart k))
                    (.ctor .type ⟨"builtin", "i1"⟩ []) =
                  Shaped.termEqVerdict ct
                    (.ctor .type ⟨"builtin", "i1"⟩ []) := by
                have h := Shaped.termEqVerdict_rename
                  (shiftApart_injective k) ct
                  (.ctor .type ⟨"builtin", "i1"⟩ [] : Term)
                simpa [Term.rename] using h
              rw [hi1, Shaped.view_rename, Shaped.view_rename]
              cases Shaped.view ct <;>
                cases Shaped.view rt <;>
                simp [Shaped.View.rename,
                  Shaped.dimsVerdict_rename]

/-- The recorded all-match obligations rename to themselves:
claim identities and trait verdicts are declaration data, and
each component verdict is renaming-invariant. -/
theorem WellFormed.allMatchObligations_shiftEnv (k : Nat)
    (ctx : DeclarationContext)
    (types : List (ValueId × Term)) (schema : Option OpSchema)
    (op : Operation) :
    WellFormed.allMatchObligations ctx
        (types.map (fun p => (p.1, p.2.subst (shiftEnv k))))
        schema (op.instantiateTerms (shiftEnv k)) =
      WellFormed.allMatchObligations ctx types schema op := by
  unfold WellFormed.allMatchObligations
  rw [Operation.decl_instantiateTerms]
  cases ctx.summary? op.decl with
  | none => rfl
  | some summary =>
      dsimp only
      generalize (summary.traits.filterMap
        (fun claim =>
          ((WellFormed.parseAllMatchClaimId claim.id).map
            (fun _ => claim.id)) <|>
          ((WellFormed.parseVariadicAllMatchClaimId claim.id).map
            (fun _ => claim.id)) <|>
          ((WellFormed.parseTypesMatchClaimId claim.id).map
            (fun _ => claim.id)) <|>
          ((WellFormed.parseOperandElementSameClaimId claim.id).map
            (fun _ => claim.id)) <|>
          ((WellFormed.parseBooleanConditionClaimId claim.id).map
            (fun _ => claim.id)))).foldl
        (fun acc id => if id ∈ acc then acc else acc ++ [id]) [] = ids
      induction ids with
      | nil => rfl
      | cons id ids ih =>
          simp only [List.filterMap_cons, ih]
          cases WellFormed.parseAllMatchClaimId id with
      | some p =>
          obtain ⟨kind, names⟩ := p
          simp [WellFormed.allMatchVerdict_shiftEnv]
      | none =>
          cases WellFormed.parseVariadicAllMatchClaimId id with
          | some p =>
              obtain ⟨kind, name⟩ := p
              simp [WellFormed.variadicAllMatchVerdict_shiftEnv]
          | none =>
              cases WellFormed.parseTypesMatchClaimId id with
              | some p =>
                  obtain ⟨kind, lhs, rhs⟩ := p
                  simp [WellFormed.typesMatchVerdict_shiftEnv]
              | none =>
                  cases WellFormed.parseOperandElementSameClaimId
                      id with
                  | some p =>
                      obtain ⟨i, j⟩ := p
                      simp [WellFormed.operandElementSameVerdict_shiftEnv]
                  | none =>
                      cases WellFormed.parseBooleanConditionClaimId
                          id with
                      | some p =>
                          obtain ⟨condition, result⟩ := p
                          simp [WellFormed.booleanConditionVerdict_shiftEnv]
                      | none => rfl


theorem intParams?_rename (ρ : Nat → Nat) :
    ∀ params : List Term,
      intParams? (params.map (Term.rename ρ)) =
        intParams? params
  | [] => rfl
  | .int n :: rest => by
      simp [Term.rename, intParams?, intParams?_rename ρ rest]
  | .ctor _ _ _ :: _ => by simp [Term.rename, intParams?]
  | .var _ :: _ => by simp [Term.rename, intParams?]
  | .str _ :: _ => by simp [Term.rename, intParams?]

theorem segmentSizes?_rename (ρ : Nat → Nat) (t : Term) :
    segmentSizes? (t.rename ρ) = segmentSizes? t := by
  cases t with
  | ctor sort id params =>
      cases sort with
      | attr =>
          simp [segmentSizes?, Term.rename, intParams?_rename]
      | type => simp [segmentSizes?, Term.rename]
      | prop => simp [segmentSizes?, Term.rename]
      | affine => simp [segmentSizes?, Term.rename]
      | symbolRef => simp [segmentSizes?, Term.rename]
  | var v => simp [segmentSizes?, Term.rename]
  | int n => simp [segmentSizes?, Term.rename]
  | str str => simp [segmentSizes?, Term.rename]


theorem DestinationStyle.classify_fallback {t : Term}
    (h : ∀ (name : String) (dims : List Term) (head : Term)
      (tail : List Term),
      t ≠ .ctor .type ⟨"builtin", name⟩
        (.ctor .type ⟨"builtin", "shape"⟩ dims :: head :: tail)) :
    DestinationStyle.classify t =
      if Shaped.isKnownScalar t then .other else .unknown := by
  unfold DestinationStyle.classify
  split
  · rename_i _ name dims head tail
    exact absurd rfl (h name dims head tail)
  · rfl

theorem DestinationStyle.classify_rename (ρ : Nat → Nat)
    (t : Term) :
    DestinationStyle.classify (t.rename ρ) =
      DestinationStyle.classify t := by
  cases t with
  | ctor sort id params =>
      obtain ⟨dialect, name⟩ := id
      cases params with
      | nil =>
          simp only [DestinationStyle.classify, Term.rename,
            List.map_nil]
      | cons p params =>
          cases p with
          | ctor psort pid pparams =>
              obtain ⟨pdialect, pname⟩ := pid
              cases params with
              | nil =>
                  simp only [DestinationStyle.classify,
                    Term.rename, List.map_cons, List.map_nil]
                  conv_lhs => rw [Shaped.isKnownScalar_ctor_params (qs := [])]
                  conv_rhs => rw [Shaped.isKnownScalar_ctor_params (qs := [])]
              | cons q params =>
                  by_cases h : sort = .type ∧ dialect = "builtin" ∧
                      psort = .type ∧ pdialect = "builtin" ∧
                      pname = "shape"
                  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
                    simp [DestinationStyle.classify, Term.rename,
                      Shaped.isDimTerm_rename]
                  · have hnot : ∀ (name' : String)
                        (dims : List Term) (head : Term)
                        (tail : List Term),
                        Term.ctor sort ⟨dialect, name⟩
                            (Term.ctor psort
                              ⟨pdialect, pname⟩ pparams ::
                              q :: params) ≠
                          .ctor .type ⟨"builtin", name'⟩
                            (.ctor .type
                              ⟨"builtin", "shape"⟩ dims ::
                              head :: tail) := by
                      intro name' dims head tail heq
                      simp only [Term.ctor.injEq,
                        CtorId.mk.injEq, List.cons.injEq] at heq
                      obtain ⟨hsort, ⟨hdialect, -⟩,
                        ⟨hpsort, ⟨hpdialect, hpname⟩, -⟩,
                        -⟩ := heq
                      exact h ⟨hsort, hdialect, hpsort,
                        hpdialect, hpname⟩
                    have hnot' : ∀ (name' : String)
                        (dims : List Term) (head : Term)
                        (tail : List Term),
                        (Term.ctor sort ⟨dialect, name⟩
                            (Term.ctor psort
                              ⟨pdialect, pname⟩ pparams ::
                              q :: params)).rename ρ ≠
                          .ctor .type ⟨"builtin", name'⟩
                            (.ctor .type
                              ⟨"builtin", "shape"⟩ dims ::
                              head :: tail) := by
                      intro name' dims head tail heq
                      simp only [Term.rename, List.map_cons] at heq
                      simp only [Term.ctor.injEq,
                        CtorId.mk.injEq, List.cons.injEq] at heq
                      obtain ⟨hsort, ⟨hdialect, -⟩,
                        ⟨hpsort, ⟨hpdialect, hpname⟩, -⟩,
                        -⟩ := heq
                      exact h ⟨hsort, hdialect, hpsort,
                        hpdialect, hpname⟩
                    rw [DestinationStyle.classify_fallback hnot',
                      DestinationStyle.classify_fallback hnot]
                    congr 2
                    exact Shaped.isKnownScalar_rename ρ _
          | var v =>
              simp only [DestinationStyle.classify, Term.rename,
                List.map_cons]
              conv_lhs => rw [Shaped.isKnownScalar_ctor_params (qs := [])]
              conv_rhs => rw [Shaped.isKnownScalar_ctor_params (qs := [])]
          | int n =>
              simp only [DestinationStyle.classify, Term.rename,
                List.map_cons]
              conv_lhs => rw [Shaped.isKnownScalar_ctor_params (qs := [])]
              conv_rhs => rw [Shaped.isKnownScalar_ctor_params (qs := [])]
          | str str =>
              simp only [DestinationStyle.classify, Term.rename,
                List.map_cons]
              conv_lhs => rw [Shaped.isKnownScalar_ctor_params (qs := [])]
              conv_rhs => rw [Shaped.isKnownScalar_ctor_params (qs := [])]
  | var v =>
      simp [DestinationStyle.classify, Term.rename,
        Shaped.isKnownScalar]
  | int n =>
      simp [DestinationStyle.classify, Term.rename,
        Shaped.isKnownScalar]
  | str str =>
      simp [DestinationStyle.classify, Term.rename,
        Shaped.isKnownScalar]

theorem DestinationStyle.classifyOpt_rename (ρ : Nat → Nat)
    (t : Option Term) :
    DestinationStyle.classifyOpt (t.map (Term.rename ρ)) =
      DestinationStyle.classifyOpt t := by
  cases t with
  | none => rfl
  | some t =>
      simp [DestinationStyle.classifyOpt,
        DestinationStyle.classify_rename]

theorem DestinationStyle.initVerdict_rename (ρ : Nat → Nat)
    (t : Option Term) :
    DestinationStyle.initVerdict (t.map (Term.rename ρ)) =
      DestinationStyle.initVerdict t := by
  unfold DestinationStyle.initVerdict
  rw [DestinationStyle.classifyOpt_rename]

theorem DestinationStyle.countInterval_rename (ρ : Nat → Nat)
    (c : DestinationStyle.Class) (ts : List (Option Term)) :
    DestinationStyle.countInterval c
        (ts.map (Option.map (Term.rename ρ))) =
      DestinationStyle.countInterval c ts := by
  unfold DestinationStyle.countInterval
  simp only [List.countP_map, Function.comp_def,
    DestinationStyle.classifyOpt_rename]

theorem DestinationStyle.countVerdict_rename (ρ : Nat → Nat)
    (_hρ : Function.Injective ρ)
    (initTypes : List (Option Term)) (results : List Term) :
    DestinationStyle.countVerdict
        (initTypes.map (Option.map (Term.rename ρ)))
        (results.map (Term.rename ρ)) =
      DestinationStyle.countVerdict initTypes results := by
  unfold DestinationStyle.countVerdict
  rw [DestinationStyle.countInterval_rename]
  have hresults :
      (results.map (Term.rename ρ)).map some =
        (results.map some).map (Option.map (Term.rename ρ)) := by
    rw [List.map_map, List.map_map]
    rfl
  rw [hresults, DestinationStyle.countInterval_rename]

theorem DestinationStyle.tiedVerdict_rename (ρ : Nat → Nat)
    (hρ : Function.Injective ρ) (i : Nat) (t : Option Term)
    (results : List Term) :
    DestinationStyle.tiedVerdict i (t.map (Term.rename ρ))
        (results.map (Term.rename ρ)) =
      DestinationStyle.tiedVerdict i t results := by
  unfold DestinationStyle.tiedVerdict
  rw [DestinationStyle.classifyOpt_rename, List.getElem?_map]
  cases DestinationStyle.classifyOpt t with
  | tensor =>
      cases t with
      | none => simp
      | some initType =>
          cases hresult : results[i]? with
          | none => simp [hresult]
          | some resultType =>
              simp [hresult,
                Shaped.termEqVerdict_rename hρ]
  | memref => rfl
  | other => rfl
  | unknown => rfl

theorem DestinationStyle.checkingVerdict_rename (k : Nat)
    (range : Option DestinationStyle.InitRange)
    (operands : List (Option Term)) (results : List Term) :
    DestinationStyle.checkingVerdict range
        (operands.map (Option.map (Term.rename (shiftApart k))))
        (results.map (Term.rename (shiftApart k))) =
      DestinationStyle.checkingVerdict range operands results := by
  cases range with
  | none => rfl
  | some range =>
      unfold DestinationStyle.checkingVerdict
        DestinationStyle.inits
      simp only [List.length_map]
      by_cases hrange :
          range.start + range.count ≤ operands.length
      · simp only [hrange, ite_true, Option.some.injEq]
        simp only [← List.map_drop, ← List.map_take]
        rw [List.append_assoc, List.append_assoc]
        congr 1
        congr 1
        · rw [List.map_map]
          apply List.map_congr_left
          intro t _
          simp [DestinationStyle.initVerdict_rename]
        · congr 1
          · congr 1
            exact DestinationStyle.countVerdict_rename
              (shiftApart k) (shiftApart_injective k) _ _
          · rw [List.zipIdx_map, List.map_map]
            apply List.map_congr_left
            intro p _
            simp only [Function.comp_def]
            exact DestinationStyle.tiedVerdict_rename
              (shiftApart k) (shiftApart_injective k) _ _ _
      · simp [hrange]

theorem Operation.results_instantiateTerms
    (env : BoundaryAssignment) (op : Operation) :
    (op.instantiateTerms env).results =
      op.results.map (fun p => (p.1, p.2.subst env)) := by
  cases op
  simp [Operation.instantiateTerms]

theorem Operation.inherentAttrs_instantiateTerms
    (env : BoundaryAssignment) (op : Operation) :
    (op.instantiateTerms env).inherentAttrs =
      op.inherentAttrs.map (fun p => (p.1, p.2.subst env)) := by
  cases op
  simp [Operation.instantiateTerms]

theorem DestinationStyle.operandRuns_shiftEnv (k : Nat)
    (ctx : DeclarationContext) (decl : Declaration)
    (op : Operation) :
    DestinationStyle.operandRuns ctx decl
        (op.instantiateTerms (shiftEnv k)) =
      DestinationStyle.operandRuns ctx decl op := by
  unfold DestinationStyle.operandRuns
  rw [Operation.operands_instantiateTerms,
    Operation.inherentAttrs_instantiateTerms]
  split
  · have hfilter :
        ((op.inherentAttrs.map
            (fun p => (p.1, p.2.subst (shiftEnv k)))).filter
            (fun p => p.1 = "operandSegmentSizes")) =
          (op.inherentAttrs.filter
            (fun p => p.1 = "operandSegmentSizes")).map
            (fun p => (p.1, p.2.subst (shiftEnv k))) := by
      rw [List.filter_map]
      rfl
    rw [hfilter]
    cases hmatches : op.inherentAttrs.filter
        (fun p => p.1 = "operandSegmentSizes") with
    | nil => rfl
    | cons p rest =>
        obtain ⟨name, term⟩ := p
        cases rest with
        | nil =>
            simp only [List.map_cons, List.map_nil]
            rw [show term.subst (shiftEnv k) =
                term.rename (shiftApart k) from
              Term.subst_shiftEnv k term,
              segmentSizes?_rename]
        | cons p' rest => rfl
  · rfl

theorem DestinationStyle.suppliedRange_shiftEnv (k : Nat)
    (ctx : DeclarationContext) (decl : Declaration)
    (op : Operation) :
    DestinationStyle.suppliedRange ctx decl
        (op.instantiateTerms (shiftEnv k)) =
      DestinationStyle.suppliedRange ctx decl op := by
  unfold DestinationStyle.suppliedRange
  rw [DestinationStyle.operandRuns_shiftEnv]

/-- The destination-style obligation renames to itself:
membership and supplied range are declaration data, operand
carried types and result types rename uniformly. -/
theorem DestinationStyle.obligationVerdict_shiftEnv (k : Nat)
    (ctx : DeclarationContext)
    (types : List (ValueId × Term)) (op : Operation) :
    DestinationStyle.obligationVerdict ctx
        (types.map (fun p => (p.1, p.2.subst (shiftEnv k))))
        (op.instantiateTerms (shiftEnv k)) =
      DestinationStyle.obligationVerdict ctx types op := by
  unfold DestinationStyle.obligationVerdict
  rw [Operation.decl_instantiateTerms]
  cases ctx.environment.lookup op.decl with
  | none => rfl
  | some decl =>
      dsimp only
      rw [DestinationStyle.suppliedRange_shiftEnv,
        Operation.operands_instantiateTerms,
        Operation.results_instantiateTerms]
      have hoperands :
          op.operands.map
              (Typing.typeOf?
                (types.map
                  (fun p => (p.1, p.2.subst (shiftEnv k))))) =
            (op.operands.map (Typing.typeOf? types)).map
              (Option.map (Term.rename (shiftApart k))) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro v _
        rw [Typing.typeOf?_map_subst]
        cases htype : Typing.typeOf? types v with
        | none => simp [htype]
        | some t => simp [htype, Term.subst_shiftEnv]
      have hresults :
          (op.results.map
              (fun p => (p.1, p.2.subst (shiftEnv k)))).map
              Prod.snd =
            (op.results.map Prod.snd).map
              (Term.rename (shiftApart k)) := by
        rw [List.map_map, List.map_map]
        apply List.map_congr_left
        intro p _
        simp [Term.subst_shiftEnv]
      rw [hoperands, hresults]
      congr 1
      exact DestinationStyle.checkingVerdict_rename k _ _ _


theorem carriedOperands_shiftEnv (k : Nat)
    (types : List (ValueId × Term)) (op : Operation) :
    op.operands.map
        (Typing.typeOf?
          (types.map (fun p => (p.1, p.2.subst (shiftEnv k))))) =
      (op.operands.map (Typing.typeOf? types)).map
        (Option.map (Term.rename (shiftApart k))) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro v _
  rw [Typing.typeOf?_map_subst]
  cases htype : Typing.typeOf? types v with
  | none => simp [htype]
  | some t => simp [htype, Term.subst_shiftEnv]

theorem carriedResults_shiftEnv (k : Nat) (op : Operation) :
    (op.instantiateTerms (shiftEnv k)).results.map
        (fun r => some r.2) =
      (op.results.map (fun r => some r.2)).map
        (Option.map (Term.rename (shiftApart k))) := by
  rw [Operation.results_instantiateTerms, List.map_map,
    List.map_map]
  apply List.map_congr_left
  intro r _
  simp [Term.subst_shiftEnv]

theorem WellFormed.sameTypeVerdict_rename (k : Nat)
    (a b : Term) :
    WellFormed.sameTypeVerdict (a.rename (shiftApart k))
        (b.rename (shiftApart k)) =
      WellFormed.sameTypeVerdict a b := by
  unfold WellFormed.sameTypeVerdict
  rw [Term.beq_rename_of_injective (shiftApart_injective k),
    Term.isGround_rename, Term.isGround_rename]

theorem WellFormed.allSameTypesVerdict_rename (k : Nat)
    (carried : List (Option Term)) :
    WellFormed.allSameTypesVerdict
        (carried.map (Option.map (Term.rename (shiftApart k)))) =
      WellFormed.allSameTypesVerdict carried := by
  unfold WellFormed.allSameTypesVerdict
  have hpresent :
      (carried.map
          (Option.map (Term.rename (shiftApart k)))).filterMap
          id =
        (carried.filterMap id).map (Term.rename (shiftApart k)) := by
    induction carried with
    | nil => rfl
    | cons t carried ih =>
        cases t with
        | none => simpa using ih
        | some t =>
            simp only [List.map_cons, Option.map_some,
              List.filterMap_cons, id_eq]
            congr 1
  have hall : ∀ carried : List (Option Term),
      (carried.map
          (Option.map (Term.rename (shiftApart k)))).all
          Option.isSome =
        carried.all Option.isSome := by
    intro carried
    induction carried with
    | nil => rfl
    | cons t carried ih =>
        cases t <;> simp [ih]
  rw [hpresent, hall]
  cases hfilter : carried.filterMap id with
  | nil => simp [hfilter]
  | cons t rest =>
      simp only [hfilter, List.map_cons]
      congr 1
      congr 1
      rw [List.map_map]
      apply List.map_congr_left
      intro u _
      simp only [Function.comp_def]
      exact WellFormed.sameTypeVerdict_rename k t u


theorem Shaped.isUnrankedDim_rename (ρ : Nat → Nat) (t : Term) :
    Shaped.isUnrankedDim (t.rename ρ) =
      Shaped.isUnrankedDim t := by
  cases t with
  | ctor sort id params =>
      obtain ⟨dialect, name⟩ := id
      cases sort <;> cases params <;>
        simp [Shaped.isUnrankedDim, Term.rename]
  | var v => simp [Shaped.isUnrankedDim, Term.rename]
  | int n => simp [Shaped.isUnrankedDim, Term.rename]
  | str str => simp [Shaped.isUnrankedDim, Term.rename]

theorem Elementwise.classify_fallback {t : Term}
    (h : ∀ (name : String) (dims : List Term) (head : Term)
      (tail : List Term),
      t ≠ .ctor .type ⟨"builtin", name⟩
        (.ctor .type ⟨"builtin", "shape"⟩ dims :: head :: tail)) :
    Elementwise.classify (some t) =
      if t.isGround then .nonMappable else .unknown := by
  exact Elementwise.classify.eq_3 t
    (fun name dims head tail heq => h name dims head tail heq)


theorem scalableAny_rename (ρ : Nat → Nat)
    (dims : List Term) :
    (dims.map (Term.rename ρ)).any (fun d => match d with
      | .ctor .type ⟨"builtin", "scalable"⟩ [.int _] => true
      | _ => false) =
    dims.any (fun d => match d with
      | .ctor .type ⟨"builtin", "scalable"⟩ [.int _] => true
      | _ => false) := by
  induction dims with
  | nil => rfl
  | cons d dims ih =>
      cases d with
      | ctor sort id params =>
          obtain ⟨dialect, name⟩ := id
          cases sort <;> cases params with
          | nil => simp [Term.rename, ih]
          | cons p params =>
              cases p <;> cases params <;>
                simp [Term.rename, ih]
      | var v => simp [Term.rename, ih]
      | int n => simp [Term.rename, ih]
      | str str => simp [Term.rename, ih]

theorem Term.isGround_ctor_map_rename (ρ : Nat → Nat)
    (sort : TermSort) (id : CtorId) (params : List Term) :
    (Term.ctor sort id (params.map (Term.rename ρ))).isGround =
      (Term.ctor sort id params).isGround := by
  have h : Term.ctor sort id (params.map (Term.rename ρ)) =
      (Term.ctor sort id params).rename ρ := by
    simp [Term.rename]
  rw [h, Term.isGround_rename]

theorem Elementwise.classify_rename (ρ : Nat → Nat)
    (t : Option Term) :
    Elementwise.classify (t.map (Term.rename ρ)) =
      Elementwise.classify t := by
  cases t with
  | none => rfl
  | some t =>
      by_cases hshaped : ∃ (name : String) (dims : List Term)
          (head : Term) (tail : List Term),
          t = .ctor .type ⟨"builtin", name⟩
            (.ctor .type ⟨"builtin", "shape"⟩ dims ::
              head :: tail)
      · obtain ⟨name, dims, head, tail, rfl⟩ := hshaped
        simp only [Option.map_some, Term.rename, List.map_cons]
        rw [Elementwise.classify.eq_2, Elementwise.classify.eq_2]
        by_cases hall : dims.all Shaped.isDimTerm = true
        · simp [Shaped.isDimTerm_rename,
            Shaped.isUnrankedDim_rename, scalableAny_rename,
            Shaped.map_rename_dims ρ hall, hall]
        · simp only [List.all_eq_true] at hall
          simp [Shaped.isDimTerm_rename, hall]
      · have hnot : ∀ (name : String) (dims : List Term)
            (head : Term) (tail : List Term),
            t ≠ .ctor .type ⟨"builtin", name⟩
              (.ctor .type ⟨"builtin", "shape"⟩ dims ::
                head :: tail) := by
          intro name dims head tail heq
          exact hshaped ⟨name, dims, head, tail, heq⟩
        have hnot' : ∀ (name : String) (dims : List Term)
            (head : Term) (tail : List Term),
            t.rename ρ ≠ .ctor .type ⟨"builtin", name⟩
              (.ctor .type ⟨"builtin", "shape"⟩ dims ::
                head :: tail) := by
          intro name dims head tail heq
          cases t with
          | ctor sort id params =>
              obtain ⟨dialect, tname⟩ := id
              cases params with
              | nil =>
                  simp [Term.rename] at heq
              | cons p params =>
                  cases p with
                  | ctor psort pid pparams =>
                      obtain ⟨pdialect, pname⟩ := pid
                      cases params with
                      | nil => simp [Term.rename] at heq
                      | cons q params =>
                          simp only [Term.rename, List.map_cons,
                            Term.ctor.injEq, CtorId.mk.injEq,
                            List.cons.injEq] at heq
                          obtain ⟨hsort, ⟨hdialect, htname⟩,
                            ⟨hpsort, ⟨hpdialect, hpname⟩,
                              hdims⟩, hhead, htail⟩ := heq
                          exact hnot name pparams q params (by
                            simp [hsort, hdialect, htname,
                              hpsort, hpdialect, hpname])
                  | var v => simp [Term.rename] at heq
                  | int n => simp [Term.rename] at heq
                  | str str => simp [Term.rename] at heq
          | var v => simp [Term.rename] at heq
          | int n => simp [Term.rename] at heq
          | str str => simp [Term.rename] at heq
        simp only [Option.map_some]
        rw [Elementwise.classify_fallback hnot',
          Elementwise.classify_fallback hnot,
          Term.isGround_rename]

theorem Elementwise.verdict_rename (ρ : Nat → Nat)
    (operands results : List (Option Term)) :
    Elementwise.verdict
        (operands.map (Option.map (Term.rename ρ)))
        (results.map (Option.map (Term.rename ρ))) =
      Elementwise.verdict operands results := by
  unfold Elementwise.verdict
  have hclasses : ∀ ts : List (Option Term),
      (ts.map (Option.map (Term.rename ρ))).map
          Elementwise.classify =
        ts.map Elementwise.classify := by
    intro ts
    rw [List.map_map]
    apply List.map_congr_left
    intro t _
    exact Elementwise.classify_rename ρ t
  rw [hclasses, hclasses]

theorem segmentSizesVerdict_shiftEnv (k : Nat)
    (op : Operation) (name : String)
    (declared : Option Nat) (actual : Nat) :
    segmentSizesVerdict
        (op.instantiateTerms (shiftEnv k)).inherentAttrs
        name declared actual =
      segmentSizesVerdict op.inherentAttrs name declared
        actual := by
  unfold segmentSizesVerdict
  rw [Operation.inherentAttrs_filter_instantiateTerms]
  cases hfilter : op.inherentAttrs.filter
      (fun p => p.1 = name) with
  | nil => rfl
  | cons p ps =>
      cases ps with
      | cons q qs => rfl
      | nil =>
          obtain ⟨n, term⟩ := p
          simp only [List.map_cons, List.map_nil]
          rw [show term.subst (shiftEnv k) =
              term.rename (shiftApart k) from
            Term.subst_shiftEnv k term,
            Term.isGround_rename, segmentSizes?_rename]

theorem opTokenVerdict_shiftEnv (k : Nat)
    (ctx : DeclarationContext)
    (types : List (ValueId × Term)) (op : Operation) :
    opTokenVerdict ctx
        (types.map (fun p => (p.1, p.2.subst (shiftEnv k))))
        (op.instantiateTerms (shiftEnv k)) =
      opTokenVerdict ctx types op := by
  apply verdict_eq_of_decided_preserved_both
  · intro v hv h
    exact opTokenVerdict_instantiateTerms_of_decided
      ctx (shiftEnv k) types op hv h
  · intro v hv h
    have h' := opTokenVerdict_instantiateTerms_of_decided
      ctx (unshiftEnv k)
      (types.map (fun p => (p.1, p.2.subst (shiftEnv k))))
      (op.instantiateTerms (shiftEnv k)) hv h
    rw [Operation.instantiateTerms_unshiftEnv_shiftEnv] at h'
    have htypes :
        (types.map
            (fun p => (p.1, p.2.subst (shiftEnv k)))).map
            (fun p => (p.1, p.2.subst (unshiftEnv k))) =
          types := by
      rw [List.map_map]
      simpa [Function.comp_def] using
        map_pair_subst_unshiftEnv_shiftEnv k types
    rwa [htypes] at h'

/-- The trait prefix components rename to themselves,
component for component: structure recomputes, segment sizes
decode identically, and carried-type components read renamed
carried types through renaming-invariant verdicts. -/
theorem traitPrefixComponents_shiftEnv (k : Nat)
    (ctx : DeclarationContext)
    (types : List (ValueId × Term)) (schema : Option OpSchema)
    (op : Operation) :
    traitPrefixComponents ctx
        (types.map (fun p => (p.1, p.2.subst (shiftEnv k))))
        schema (op.instantiateTerms (shiftEnv k)) =
      traitPrefixComponents ctx types schema op := by
  unfold traitPrefixComponents
  rw [Operation.decl_instantiateTerms,
    Operation.regions_instantiateTerms,
    Operation.operands_instantiateTerms,
    Operation.results_length_instantiateTerms,
    segmentSizesVerdict_shiftEnv,
    segmentSizesVerdict_shiftEnv,
    carriedOperands_shiftEnv, carriedResults_shiftEnv]
  have hregions : ∀ (f : Region → Verdict)
      (hf : ∀ r : Region,
        f (r.instantiateTerms (shiftEnv k)) = f r),
      ((op.regions.map
          (Region.instantiateTerms (shiftEnv k))).map f) =
        op.regions.map f := by
    intro f hf
    rw [List.map_map]
    apply List.map_congr_left
    intro r _
    exact hf r
  rw [hregions _ (isolatedVerdict_instantiateTerms _),
    hregions _
      (singleBlockRegionVerdict_instantiateTerms
        _ _),
    hregions _
      (noRegionArgumentsVerdict_instantiateTerms _)]
  simp only [← List.map_append]
  rw [WellFormed.allSameTypesVerdict_rename,
    WellFormed.allSameTypesVerdict_rename,
    Shaped.allShapesVerdict_rename (shiftApart_injective k),
    Shaped.allShapesVerdict_rename (shiftApart_injective k),
    Shaped.allElementsVerdict_rename (shiftApart_injective k),
    Shaped.allElementsVerdict_rename (shiftApart_injective k),
    Elementwise.verdict_rename]

theorem traitSuffixExceptStructured_shiftEnv (k : Nat)
    (ctx : DeclarationContext)
    (types : List (ValueId × Term)) (schema : Option OpSchema)
    (op : Operation) :
    traitSuffixExceptStructured ctx
        (types.map (fun p => (p.1, p.2.subst (shiftEnv k))))
        schema (op.instantiateTerms (shiftEnv k)) =
      traitSuffixExceptStructured ctx types schema op := by
  unfold traitSuffixExceptStructured
  rw [Operation.decl_instantiateTerms,
    Operation.results_instantiateTerms,
    Operation.successors_instantiateTerms,
    opTokenVerdict_shiftEnv,
    DestinationStyle.obligationVerdict_shiftEnv]
  simp

/-- The trait conjunction other than the structured-operation
component is invariant under renaming apart, in all three
values and component for component. Renaming creates no shaped
encoding and decides nothing, so no ground hypothesis is
needed; the structured component is split out by
`traitObligationsVerdict_split` and proved below. -/
theorem traitComponentsExceptStructured_shiftEnv (k : Nat)
    (ctx : DeclarationContext)
    (types : List (ValueId × Term)) (schema : Option OpSchema)
    (ancestors : WellFormed.Ancestors) (op : Operation) :
    traitComponentsExceptStructured ctx
        (types.map (fun p => (p.1, p.2.subst (shiftEnv k))))
        schema ancestors (op.instantiateTerms (shiftEnv k)) =
      traitComponentsExceptStructured ctx types schema
        ancestors op := by
  unfold traitComponentsExceptStructured
  rw [traitPrefixComponents_shiftEnv,
    WellFormed.allMatchObligations_shiftEnv,
    placementObligations_instantiateTerms,
    traitSuffixExceptStructured_shiftEnv]


/-- The renamed trait conjunction differs from the original
only in the structured-operation component: every other
component is the original record's. -/
theorem traitObligationsVerdict_shiftEnv_split (k : Nat)
    (ctx : DeclarationContext)
    (types : List (ValueId × Term)) (schema : Option OpSchema)
    (ancestors : WellFormed.Ancestors) (op : Operation) :
    WellFormed.traitObligationsVerdict ctx
        (types.map (fun p => (p.1, p.2.subst (shiftEnv k))))
        schema ancestors (op.instantiateTerms (shiftEnv k)) =
      Verdict.and
        (allVerdict (traitComponentsExceptStructured ctx types
          schema ancestors op))
        (Linalg.obligationVerdict
          ((ctx.environment.lookup op.decl).bind
            Declaration.structured)
          (types.map (fun p => (p.1, p.2.subst (shiftEnv k))))
          (op.instantiateTerms (shiftEnv k))) := by
  rw [traitObligationsVerdict_split,
    traitComponentsExceptStructured_shiftEnv,
    Operation.decl_instantiateTerms]

/-! ## The structured component under renaming

The structured judgment reads decoded indexing maps, iterator
types, region payload types, and the memoized-indexing-maps
cache. Renaming moves every variable in the instance and cache
terms together and neither grounds nor ungrounds a term. The
cache comparison decides agreement only over ground result
terms, which renaming fixes; unresolved result terms stay
`unknown` on both sides, since agreement or disagreement by
variable name alone would be manufactured by the names rather
than decided by the maps. -/

/-- A decoded indexing map under renaming: domain and symbol
counts are structure, result terms rename. -/
def Linalg.MapView.rename (ρ : Nat → Nat) (m : Linalg.MapView) :
    Linalg.MapView :=
  ⟨m.dims, m.syms, m.results.map (Term.rename ρ)⟩

/-- Decoded instance semantics under renaming. -/
def Linalg.InstanceSemantics.rename (ρ : Nat → Nat) :
    Linalg.InstanceSemantics → Linalg.InstanceSemantics
  | .absent => .absent
  | .malformed => .malformed
  | .present maps iterators =>
      .present (maps.map (Linalg.MapView.rename ρ)) iterators

theorem filter_pair_subst_shiftEnv (k : Nat)
    (ps : List (String × Term)) (name : String) :
    ((ps.map (fun p => (p.1, p.2.subst (shiftEnv k)))).filter
        (fun kv => kv.1 = name)) =
      (ps.filter (fun kv => kv.1 = name)).map
        (fun p => (p.1, p.2.rename (shiftApart k))) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      obtain ⟨n, t⟩ := p
      by_cases hn : n = name
      · simp [hn, Term.subst_shiftEnv, List.filter_map, Function.comp_def]
      · simp [hn, Term.subst_shiftEnv, List.filter_map, Function.comp_def]

theorem Linalg.attrOf_shiftEnv (k : Nat) (op : Operation)
    (name : String) :
    Linalg.attrOf (op.instantiateTerms (shiftEnv k)) name =
      (Linalg.attrOf op name).map
        (Option.map (Term.rename (shiftApart k))) := by
  obtain ⟨decl, operands, results, properties, inherentAttrs,
    discardableAttrs, successors, regions⟩ := op
  unfold Linalg.attrOf Operation.instantiateTerms
  dsimp only
  rw [← List.map_append, filter_pair_subst_shiftEnv]
  cases (properties ++ inherentAttrs).filter
      (fun kv => kv.1 = name) with
  | nil => rfl
  | cons kv rest =>
      cases rest with
      | nil => rfl
      | cons kv' rest => rfl

theorem Linalg.arrayElems_rename (ρ : Nat → Nat) (t : Term) :
    Linalg.arrayElems (t.rename ρ) =
      (Linalg.arrayElems t).map (List.map (Term.rename ρ)) := by
  cases t with
  | ctor sort id params =>
      obtain ⟨dialect, name⟩ := id
      cases sort with
      | attr =>
          by_cases h : dialect = "builtin" ∧ name = "array"
          · obtain ⟨rfl, rfl⟩ := h
            simp [Linalg.arrayElems, Term.rename]
          · simp only [Linalg.arrayElems, Term.rename]
            split <;> split <;> simp_all
      | type => simp [Linalg.arrayElems, Term.rename]
      | prop => simp [Linalg.arrayElems, Term.rename]
      | affine => simp [Linalg.arrayElems, Term.rename]
      | symbolRef => simp [Linalg.arrayElems, Term.rename]
  | var v => simp [Linalg.arrayElems, Term.rename]
  | int n => simp [Linalg.arrayElems, Term.rename]
  | str s => simp [Linalg.arrayElems, Term.rename]

theorem Linalg.mapView_rename (ρ : Nat → Nat) (t : Term) :
    Linalg.mapView (t.rename ρ) =
      (Linalg.mapView t).map (Linalg.MapView.rename ρ) := by
  cases t with
  | ctor sort id params =>
      obtain ⟨dialect, name⟩ := id
      cases sort with
      | affine =>
          by_cases h : dialect = "builtin" ∧ name = "affineMap"
          · obtain ⟨rfl, rfl⟩ := h
            cases params with
            | nil => simp [Linalg.mapView, Term.rename]
            | cons p params =>
                cases p with
                | int d =>
                    cases params with
                    | nil => simp [Linalg.mapView, Term.rename]
                    | cons q rs =>
                        cases q with
                        | int s =>
                            simp [Linalg.mapView, Term.rename,
                              Linalg.MapView.rename]
                        | ctor _ _ _ =>
                            simp [Linalg.mapView, Term.rename]
                        | var v => simp [Linalg.mapView, Term.rename]
                        | str s => simp [Linalg.mapView, Term.rename]
                | ctor _ _ _ => simp [Linalg.mapView, Term.rename]
                | var v => simp [Linalg.mapView, Term.rename]
                | str s => simp [Linalg.mapView, Term.rename]
          · simp only [Linalg.mapView, Term.rename]
            split <;> split <;> simp_all
      | type => simp [Linalg.mapView, Term.rename]
      | attr => simp [Linalg.mapView, Term.rename]
      | prop => simp [Linalg.mapView, Term.rename]
      | symbolRef => simp [Linalg.mapView, Term.rename]
  | var v => simp [Linalg.mapView, Term.rename]
  | int n => simp [Linalg.mapView, Term.rename]
  | str s => simp [Linalg.mapView, Term.rename]

theorem mapM_map_option_map {α β γ : Type} (f : β → γ)
    (g : α → Option β) :
    ∀ l : List α,
      l.mapM (fun a => (g a).map f) =
        (l.mapM g).map (List.map f) := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
      cases hg : g a with
      | none => simp [hg]
      | some b =>
          cases h : l.mapM g with
          | none => simp [ih, h, hg]
          | some bs => simp [ih, h, hg]

theorem Linalg.mapViews_rename (ρ : Nat → Nat)
    (elems : List Term) :
    (elems.map (Term.rename ρ)).mapM Linalg.mapView =
      (elems.mapM Linalg.mapView).map
        (List.map (Linalg.MapView.rename ρ)) := by
  rw [List.mapM_map]
  simp only [Function.comp_def, Linalg.mapView_rename]
  exact mapM_map_option_map _ _ _

theorem iteratorDecode_rename (ρ : Nat → Nat) (t : Term) :
    (match t.rename ρ with
     | .str s => Linalg.IteratorKind.ofString s
     | .ctor .attr ⟨"linalg", "iterator_type"⟩ [.str s] =>
         Linalg.IteratorKind.ofString s
     | _ => none) =
    (match t with
     | .str s => Linalg.IteratorKind.ofString s
     | .ctor .attr ⟨"linalg", "iterator_type"⟩ [.str s] =>
         Linalg.IteratorKind.ofString s
     | _ => none) := by
  cases t with
  | ctor sort id params =>
      obtain ⟨dialect, name⟩ := id
      cases sort with
      | attr =>
          by_cases h : dialect = "linalg" ∧
              name = "iterator_type"
          · obtain ⟨rfl, rfl⟩ := h
            cases params with
            | nil => simp [Term.rename]
            | cons p params =>
                cases params with
                | nil =>
                    cases p <;> simp [Term.rename]
                | cons q qs => simp [Term.rename]
          · simp only [Term.rename]
            split <;> split <;> simp_all
      | type => simp [Term.rename]
      | prop => simp [Term.rename]
      | affine => simp [Term.rename]
      | symbolRef => simp [Term.rename]
  | var v => simp [Term.rename]
  | int n => simp [Term.rename]
  | str s => simp [Term.rename]

theorem mapM_map_of_forall {α β : Type} (f : α → α)
    (decode : α → Option β)
    (h : ∀ a, decode (f a) = decode a) :
    ∀ l : List α, (l.map f).mapM decode = l.mapM decode := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => simp [h a, ih]

theorem Linalg.instanceSemantics_shiftEnv (k : Nat)
    (op : Operation) :
    Linalg.instanceSemantics (op.instantiateTerms (shiftEnv k)) =
      (Linalg.instanceSemantics op).rename (shiftApart k) := by
  unfold Linalg.instanceSemantics
  rw [Linalg.attrOf_shiftEnv, Linalg.attrOf_shiftEnv]
  cases hmaps : Linalg.attrOf op "indexing_maps" with
  | none =>
      cases hiters : Linalg.attrOf op "iterator_types" with
      | none => rfl
      | some iters => cases iters <;> rfl
  | some mapsOpt =>
      cases mapsOpt with
      | none =>
          cases hiters : Linalg.attrOf op "iterator_types" with
          | none => rfl
          | some iters => cases iters <;> rfl
      | some mapsTerm =>
          cases hiters : Linalg.attrOf op "iterator_types" with
          | none =>
              simp only [Option.map_some]
              rw [Linalg.arrayElems_rename]
              cases harray : Linalg.arrayElems mapsTerm with
              | none => rfl
              | some elems =>
                  simp only [Option.map_some, Option.map_none]
                  rw [Linalg.mapViews_rename]
                  cases elems.mapM Linalg.mapView <;> rfl
          | some itersOpt =>
              cases itersOpt with
              | none => simp [Linalg.InstanceSemantics.rename]
              | some itersTerm =>
                  simp only [Option.map_some]
                  rw [Linalg.arrayElems_rename,
                    Linalg.arrayElems_rename]
                  cases harray : Linalg.arrayElems mapsTerm with
                  | none =>
                      cases Linalg.arrayElems itersTerm <;> rfl
                  | some elems =>
                      cases hiterarray :
                          Linalg.arrayElems itersTerm with
                      | none => rfl
                      | some iterTerms =>
                          simp only [Option.map_some]
                          rw [mapM_map_of_forall _ _
                              (fun t =>
                                iteratorDecode_rename _ t)
                              iterTerms]
                          cases hiterM : iterTerms.mapM
                              (fun t => match t with
                                | .str s =>
                                    Linalg.IteratorKind.ofString s
                                | .ctor .attr
                                    ⟨"linalg", "iterator_type"⟩
                                    [.str s] =>
                                    Linalg.IteratorKind.ofString s
                                | _ => none) with
                          | none =>
                              simp [Linalg.InstanceSemantics.rename]
                          | some kinds =>
                              simp only [Option.map_some]
                              rw [Linalg.mapViews_rename]
                              cases elems.mapM Linalg.mapView with
                              | none =>
                                  simp [Linalg.InstanceSemantics.rename]
                              | some maps => rfl

theorem Linalg.semanticsClass_rename (ρ : Nat → Nat)
    (t : Option Term) :
    Linalg.semanticsClass (t.map (Term.rename ρ)) =
      Linalg.semanticsClass t := by
  cases t with
  | none => rfl
  | some t =>
      cases t with
      | ctor sort id params =>
          by_cases h1 : sort = .type ∧
              id = ⟨"builtin", "tensor"⟩
          · obtain ⟨rfl, rfl⟩ := h1
            simp [Linalg.semanticsClass, Term.rename]
          · by_cases h2 : sort = .type ∧
                id = ⟨"builtin", "memref"⟩
            · obtain ⟨rfl, rfl⟩ := h2
              simp [Linalg.semanticsClass, Term.rename]
            · have hparams :
                  Shaped.isKnownScalar
                      (Term.ctor sort id
                        (params.map (Term.rename ρ))) =
                    Shaped.isKnownScalar
                      (Term.ctor sort id params) :=
                Shaped.isKnownScalar_ctor_params sort id _ _
              simp only [Option.map_some, Term.rename,
                Linalg.semanticsClass]
              split <;> split <;> simp_all
      | var v =>
          simp [Linalg.semanticsClass, Term.rename,
            Shaped.isKnownScalar]
      | int n =>
          simp [Linalg.semanticsClass, Term.rename,
            Shaped.isKnownScalar]
      | str s =>
          simp [Linalg.semanticsClass, Term.rename,
            Shaped.isKnownScalar]

theorem Linalg.pureVerdict_rename (ρ : Nat → Nat)
    (types : List (Option Term)) :
    Linalg.pureVerdict
        (types.map (Option.map (Term.rename ρ))) =
      Linalg.pureVerdict types := by
  unfold Linalg.pureVerdict
  have hclasses :
      (types.map (Option.map (Term.rename ρ))).map
          Linalg.semanticsClass =
        types.map Linalg.semanticsClass := by
    rw [List.map_map]
    apply List.map_congr_left
    intro t _
    exact Linalg.semanticsClass_rename ρ t
  rw [hclasses, List.length_map]

theorem Linalg.mapRankVerdict_rename (ρ : Nat → Nat)
    (m : Linalg.MapView) (t : Option Term) :
    Linalg.mapRankVerdict (m.rename ρ)
        (t.map (Term.rename ρ)) =
      Linalg.mapRankVerdict m t := by
  cases t with
  | none => rfl
  | some t =>
      unfold Linalg.mapRankVerdict Linalg.MapView.rename
      simp only [Option.map_some]
      rw [Shaped.view_rename, List.length_map]
      cases Shaped.view t <;> simp [Shaped.View.rename]

theorem zip_map_pair_subst_shiftEnv (k : Nat) :
    ∀ (vs : List ValueId) (args : List (ValueId × Term)),
      vs.zip (args.map
          (fun p => (p.1, p.2.subst (shiftEnv k)))) =
        (vs.zip args).map
          (fun (v, arg) =>
            (v, (arg.1, arg.2.rename (shiftApart k))))
  | [], _ => rfl
  | _ :: _, [] => rfl
  | v :: vs, arg :: args => by
      simp only [List.map_cons, List.zip_cons_cons]
      rw [show arg.2.subst (shiftEnv k) =
          arg.2.rename (shiftApart k) from
        Term.subst_shiftEnv k arg.2]
      congr 1
      exact zip_map_pair_subst_shiftEnv k vs args

theorem Linalg.regionVerdict_shiftEnv (k : Nat)
    (types : List (ValueId × Term)) (op : Operation) :
    Linalg.regionVerdict
        (types.map (fun p => (p.1, p.2.subst (shiftEnv k))))
        (op.instantiateTerms (shiftEnv k)) =
      Linalg.regionVerdict types op := by
  unfold Linalg.regionVerdict
  rw [Operation.regions_instantiateTerms,
    Operation.operands_instantiateTerms]
  cases hregions : op.regions with
  | nil => rfl
  | cons region rest =>
      cases rest with
      | cons region' rest => simp
      | nil =>
          obtain ⟨kind, blocks⟩ := region
          cases blocks with
          | nil => simp [Region.instantiateTerms]
          | cons block blocks =>
              cases blocks with
              | cons block' blocks =>
                  simp [Region.instantiateTerms]
              | nil =>
                  obtain ⟨id, args, ops⟩ := block
                  simp only [Region.instantiateTerms,
                    Block.instantiateTerms, List.map_cons,
                    List.map_nil, List.length_map]
                  by_cases hlen :
                      args.length ≠ op.operands.length
                  · simp [hlen]
                  · simp only [hlen, ↓reduceIte]
                    congr 1
                    rw [zip_map_pair_subst_shiftEnv, List.map_map]
                    apply List.map_congr_left
                    intro p _
                    obtain ⟨v, arg⟩ := p
                    dsimp only [Function.comp_def]
                    rw [Typing.typeOf?_map_subst]
                    cases htype : Typing.typeOf? types v with
                    | none => simp
                    | some t =>
                        simp only [Option.map_some]
                        rw [show t.subst (shiftEnv k) =
                            t.rename (shiftApart k) from
                          Term.subst_shiftEnv k t,
                          Shaped.elementOrSelf_rename]
                        cases helem : Shaped.elementOrSelf t with
                        | none => simp
                        | some e =>
                            simp only [Option.map_some,
                              Term.isGround_rename,
                              Term.beq_rename_of_injective
                                (shiftApart_injective k)]

theorem Linalg.typeVarVerdict_rename (ρ : Nat → Nat)
    (hρ : Function.Injective ρ) (d : Linalg.DeclSemantics)
    (operandTypes : List (Option Term)) :
    Linalg.typeVarVerdict d
        (operandTypes.map (Option.map (Term.rename ρ))) =
      Linalg.typeVarVerdict d operandTypes := by
  unfold Linalg.typeVarVerdict
  dsimp only
  have hprojected :
      (d.operandArgs.zip
          (operandTypes.map (Option.map (Term.rename ρ)))).filterMap
          (fun x => x.1.typeVar.map (fun var =>
            (var, x.2.bind (fun t =>
              match x.1.kind with
              | .scalar => some t
              | _ => Shaped.elementOrSelf t)))) =
        ((d.operandArgs.zip operandTypes).filterMap
          (fun x => x.1.typeVar.map (fun var =>
            (var, x.2.bind (fun t =>
              match x.1.kind with
              | .scalar => some t
              | _ => Shaped.elementOrSelf t))))).map
          (fun p => (p.1, p.2.map (Term.rename ρ))) := by
    have hzip :
        d.operandArgs.zip
            (operandTypes.map (Option.map (Term.rename ρ))) =
          (d.operandArgs.zip operandTypes).map
            (fun x => (x.1, x.2.map (Term.rename ρ))) := by
      induction d.operandArgs generalizing operandTypes with
      | nil => rfl
      | cons arg args ih =>
          cases operandTypes with
          | nil => rfl
          | cons carried operandTypes =>
              simp [ih operandTypes]
    rw [hzip, List.filterMap_map]
    induction (d.operandArgs.zip operandTypes) with
    | nil => rfl
    | cons p ps ih =>
        obtain ⟨arg, carried⟩ := p
        cases hvar : arg.typeVar with
        | none =>
            simp only [Function.comp_def] at ih
            simp [hvar, ih]
        | some var =>
            cases carried with
            | none =>
                simp only [Function.comp_def] at ih
                simp [hvar, ih]
            | some t =>
                cases hkind : arg.kind <;>
                  simp only [Function.comp_def] at ih <;>
                  simp [hvar, hkind, ih,
                    Shaped.elementOrSelf_rename]
  erw [hprojected]
  have hvars :
      ∀ (ps : List (String × Option Term))
        (acc : List String),
        (ps.map (fun p => (p.1, p.2.map (Term.rename ρ)))).foldl
            (fun acc p => if p.1 ∈ acc then acc else acc ++ [p.1])
            acc =
          ps.foldl
            (fun acc p => if p.1 ∈ acc then acc else acc ++ [p.1])
            acc := by
    intro ps
    induction ps with
    | nil => intro acc; rfl
    | cons p ps ih =>
        intro acc
        simp only [List.map_cons, List.foldl_cons]
        exact ih _
  rw [hvars]
  congr 1
  apply List.map_congr_left
  intro var _
  have hcarried :
      ((((d.operandArgs.zip operandTypes).filterMap
          (fun x => x.1.typeVar.map (fun var =>
            (var, x.2.bind (fun t =>
              match x.1.kind with
              | .scalar => some t
              | _ => Shaped.elementOrSelf t))))).map
          (fun p => (p.1, p.2.map (Term.rename ρ)))).filter
          (fun p => p.1 = var)).map Prod.snd =
        ((((d.operandArgs.zip operandTypes).filterMap
          (fun x => x.1.typeVar.map (fun var =>
            (var, x.2.bind (fun t =>
              match x.1.kind with
              | .scalar => some t
              | _ => Shaped.elementOrSelf t))))).filter
          (fun p => p.1 = var)).map Prod.snd).map
          (Option.map (Term.rename ρ)) := by
    rw [List.filter_map, List.map_map, List.map_map]
    apply List.map_congr_left
    intro p _
    simp
  rw [hcarried]
  have hall :
      ∀ carried : List (Option Term),
        (carried.map (Option.map (Term.rename ρ))).all
            Option.isSome =
          carried.all Option.isSome := by
    intro carried
    induction carried with
    | nil => rfl
    | cons t carried ih =>
        cases t <;> simp [ih]
  rw [hall]
  congr 1
  have hpresent :
      ∀ carried : List (Option Term),
        (carried.map (Option.map (Term.rename ρ))).filterMap id =
          (carried.filterMap id).map (Term.rename ρ) := by
    intro carried
    induction carried with
    | nil => rfl
    | cons t carried ih =>
        cases t with
        | none => simpa using ih
        | some t =>
            simp only [List.map_cons, Option.map_some,
              List.filterMap_cons, id_eq]
            congr 1
  rw [hpresent]
  cases hfilter :
      ((((d.operandArgs.zip operandTypes).filterMap
          (fun x => x.1.typeVar.map (fun var =>
            (var, x.2.bind (fun t =>
              match x.1.kind with
              | .scalar => some t
              | _ => Shaped.elementOrSelf t))))).filter
          (fun p => p.1 = var)).map Prod.snd).filterMap id with
  | nil => simp
  | cons t rest =>
      simp only [List.map_cons]
      congr 1
      rw [List.map_map]
      apply List.map_congr_left
      intro u _
      exact Shaped.termEqVerdict_rename hρ t u

theorem Linalg.instanceVerdict_shiftEnv (k : Nat)
    (types : List (ValueId × Term)) (op : Operation) :
    Linalg.instanceVerdict
        (types.map (fun p => (p.1, p.2.subst (shiftEnv k))))
        (op.instantiateTerms (shiftEnv k)) =
      Linalg.instanceVerdict types op := by
  unfold Linalg.instanceVerdict
  rw [Linalg.instanceSemantics_shiftEnv,
    Operation.operands_instantiateTerms]
  cases hsem : Linalg.instanceSemantics op with
  | absent => rfl
  | malformed => rfl
  | present maps iterators =>
      dsimp only [Linalg.InstanceSemantics.rename]
      rw [carriedOperands_shiftEnv]
      congr 1
      simp only [List.cons.injEq]
      refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
      · simp [List.length_map]
      · rw [List.map_map]
        congr 1
        apply List.map_congr_left
        intro m _
        simp only [Function.comp_def, Linalg.MapView.rename,
          List.all_map]
        rfl
      · have hzip : ∀ (ms : List Linalg.MapView)
            (ts : List (Option Term)),
            (ms.map (Linalg.MapView.rename (shiftApart k))).zip
                (ts.map (Option.map (Term.rename (shiftApart k)))) =
              (ms.zip ts).map
                (fun (m, t) =>
                  (m.rename (shiftApart k),
                    t.map (Term.rename (shiftApart k)))) := by
          intro ms
          induction ms with
          | nil => intro ts; rfl
          | cons m ms ih =>
              intro ts
              cases ts with
              | nil => rfl
              | cons t ts => simp [ih ts]
        rw [hzip, List.map_map]
        congr 1
        apply List.map_congr_left
        intro p _
        obtain ⟨m, t⟩ := p
        exact Linalg.mapRankVerdict_rename _ m t
      · exact Linalg.pureVerdict_rename _ _
      · exact Linalg.regionVerdict_shiftEnv k types op

theorem Linalg.declInstanceVerdict_shiftEnv (k : Nat)
    (d : Linalg.DeclSemantics)
    (types : List (ValueId × Term)) (op : Operation) :
    Linalg.declInstanceVerdict d
        (types.map (fun p => (p.1, p.2.subst (shiftEnv k))))
        (op.instantiateTerms (shiftEnv k)) =
      Linalg.declInstanceVerdict d types op := by
  unfold Linalg.declInstanceVerdict
  rw [Operation.operands_instantiateTerms,
    carriedOperands_shiftEnv]
  apply congrArg allVerdict
  simp only [List.cons.injEq, and_true]
  refine ⟨trivial, trivial, ?_, ?_, ?_⟩
  · exact Linalg.pureVerdict_rename _ _
  · exact Linalg.typeVarVerdict_rename _
      (shiftApart_injective k) d _
  · exact Linalg.regionVerdict_shiftEnv k types op

theorem intDecode_mapM_rename (ρ : Nat → Nat) :
    ∀ elems : List Term,
      (elems.map (Term.rename ρ)).mapM (fun t => match t with
          | .int n => some n
          | _ => none) =
        elems.mapM (fun t => match t with
          | .int n => some n
          | _ => none)
  | [] => rfl
  | t :: elems => by
      cases t <;> simp [Term.rename,
        intDecode_mapM_rename ρ elems]

theorem Linalg.indexAttrValues_rename (ρ : Nat → Nat)
    (expected : Nat) (t : Term) :
    Linalg.indexAttrValues expected (t.rename ρ) =
      Linalg.indexAttrValues expected t := by
  cases t with
  | ctor sort id params =>
      obtain ⟨dialect, name⟩ := id
      cases sort with
      | attr =>
          by_cases h : dialect = "builtin" ∧ name = "dense"
          · obtain ⟨rfl, rfl⟩ := h
            cases params with
            | nil => simp [Linalg.indexAttrValues, Term.rename]
            | cons p params =>
                cases p with
                | int v =>
                    cases params with
                    | nil =>
                        simp [Linalg.indexAttrValues, Term.rename]
                    | cons q params =>
                        cases params with
                        | nil =>
                            simp [Linalg.indexAttrValues,
                              Term.rename]
                        | cons r params =>
                            simp [Linalg.indexAttrValues,
                              Term.rename]
                | ctor psort pid pparams =>
                    obtain ⟨pdialect, pname⟩ := pid
                    cases psort with
                    | attr =>
                        by_cases hp : pdialect = "builtin" ∧
                            pname = "denseArray"
                        · obtain ⟨rfl, rfl⟩ := hp
                          cases params with
                          | nil =>
                              simp only [Term.rename,
                                List.map_cons, List.map_nil,
                                Linalg.indexAttrValues]
                              erw [intDecode_mapM_rename]
                              rfl
                          | cons q params =>
                              cases params with
                              | nil =>
                                  simp only [Term.rename,
                                    List.map_cons, List.map_nil,
                                    Linalg.indexAttrValues]
                                  erw [intDecode_mapM_rename]
                                  rfl
                              | cons r params =>
                                  simp [Linalg.indexAttrValues,
                                    Term.rename]
                        · simp only [Linalg.indexAttrValues,
                            Term.rename]
                          split <;> split <;>
                            simp_all [Term.rename]
                    | type =>
                        simp [Linalg.indexAttrValues, Term.rename]
                    | prop =>
                        simp [Linalg.indexAttrValues, Term.rename]
                    | affine =>
                        simp [Linalg.indexAttrValues, Term.rename]
                    | symbolRef =>
                        simp [Linalg.indexAttrValues, Term.rename]
                | var v =>
                    simp [Linalg.indexAttrValues, Term.rename]
                | str s =>
                    simp [Linalg.indexAttrValues, Term.rename]
          · simp only [Linalg.indexAttrValues, Term.rename]
            split <;> split <;> simp_all
      | type => simp [Linalg.indexAttrValues, Term.rename]
      | prop => simp [Linalg.indexAttrValues, Term.rename]
      | affine => simp [Linalg.indexAttrValues, Term.rename]
      | symbolRef => simp [Linalg.indexAttrValues, Term.rename]
  | var v => simp [Linalg.indexAttrValues, Term.rename]
  | int n => simp [Linalg.indexAttrValues, Term.rename]
  | str s => simp [Linalg.indexAttrValues, Term.rename]

theorem Linalg.argSubstitutions_shiftEnv (k : Nat)
    (op : Operation) (arg : Linalg.DeclArg) :
    Linalg.argSubstitutions (op.instantiateTerms (shiftEnv k))
        arg =
      Linalg.argSubstitutions op arg := by
  unfold Linalg.argSubstitutions
  by_cases hkind : arg.kind ≠ .indexAttr
  · simp [hkind]
  · simp only [hkind, ↓reduceIte]
    cases arg.indexAttrMap with
    | none => rfl
    | some m =>
        rw [Linalg.attrOf_shiftEnv]
        cases hvalues : Linalg.attrOf op arg.name with
        | none => rfl
        | some valuesOpt =>
            cases valuesOpt with
            | none => rfl
            | some term =>
                simp only [Option.map_some]
                rw [Linalg.indexAttrValues_rename]

theorem Linalg.derivedMaps_shiftEnv (k : Nat)
    (d : Linalg.DeclSemantics) (op : Operation) :
    Linalg.derivedMaps d (op.instantiateTerms (shiftEnv k)) =
      Linalg.derivedMaps d op := by
  unfold Linalg.derivedMaps
  congr 1
  induction d.args with
  | nil => rfl
  | cons arg args ih =>
      simp [Linalg.argSubstitutions_shiftEnv, ih]

theorem Operation.discardableAttrs_filter_instantiateTerms
    (env : BoundaryAssignment) (op : Operation)
    (name : String) :
    ((op.instantiateTerms env).discardableAttrs.filter
        (fun p => p.1 = name)) =
      (op.discardableAttrs.filter (fun p => p.1 = name)).map
        (fun p => (p.1, p.2.subst env)) := by
  obtain ⟨decl, operands, results, properties, inherentAttrs,
    discardableAttrs, successors, regions⟩ := op
  simp only [Operation.instantiateTerms, List.filter_map,
    Function.comp_def]

theorem all_congr_mem {α : Type} {p q : α → Bool}
    {l : List α} (h : ∀ a ∈ l, p a = q a) :
    l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp [h a (by simp), ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem zip_map_left {α β γ : Type} (f : α → γ) :
    ∀ (l : List α) (m : List β),
      (l.map f).zip m = (l.zip m).map (fun (a, b) => (f a, b))
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: l, b :: m => by simp [zip_map_left f l m]

/-- The memoized-cache judgment is invariant under renaming
apart, with no ground hypothesis: the cache decodes to renamed
maps, the derived maps do not move, shape disagreement and
result groundness are renaming-invariant, and ground result
terms rename to themselves, so the agreement comparison decides
identically. Unresolved result terms are `unknown` on both
sides; agreement by name coincidence decides neither. -/
theorem Linalg.memoizedVerdict_shiftEnv (k : Nat)
    (structured : Option Linalg.DeclSemantics)
    (op : Operation) :
    Linalg.memoizedVerdict structured
        (op.instantiateTerms (shiftEnv k)) =
      Linalg.memoizedVerdict structured op := by
  unfold Linalg.memoizedVerdict
  rw [Operation.discardableAttrs_filter_instantiateTerms]
  cases hfilter : op.discardableAttrs.filter
      (fun kv => kv.1 = Linalg.memoizedIndexingMapsName) with
  | nil => rfl
  | cons kv rest =>
      cases rest with
      | cons kv' rest => rfl
      | nil =>
          obtain ⟨name, term⟩ := kv
          simp only [List.map_cons, List.map_nil]
          cases structured with
          | none => rfl
          | some d =>
              dsimp only
              rw [show term.subst (shiftEnv k) =
                  term.rename (shiftApart k) from
                Term.subst_shiftEnv k term,
                Linalg.arrayElems_rename]
              erw [Linalg.derivedMaps_shiftEnv]
              cases harray : Linalg.arrayElems term with
              | none => rfl
              | some elems =>
                  simp only [Option.map_some]
                  rw [Linalg.mapViews_rename]
                  cases hcached : elems.mapM Linalg.mapView with
                  | none => rfl
                  | some cached =>
                      simp only [Option.map_some]
                      cases hderived : Linalg.derivedMaps d op with
                      | none => rfl
                      | some expected =>
                          have hzip := zip_map_left
                            (Linalg.MapView.rename (shiftApart k))
                            cached expected
                          have hshape :
                              ((cached.map
                                  (Linalg.MapView.rename
                                    (shiftApart k))).length =
                                expected.length &&
                                ((cached.map
                                    (Linalg.MapView.rename
                                      (shiftApart k))).zip
                                    expected).all
                                  (fun (a, b) =>
                                    a.dims = b.dims &&
                                    a.syms = b.syms &&
                                    a.results.length =
                                      b.results.length)) =
                              (cached.length = expected.length &&
                                (cached.zip expected).all
                                  (fun (a, b) =>
                                    a.dims = b.dims &&
                                    a.syms = b.syms &&
                                    a.results.length =
                                      b.results.length)) := by
                            rw [hzip, List.length_map,
                              List.all_map]
                            congr 1
                            apply all_congr_mem
                            intro p _
                            obtain ⟨a, b⟩ := p
                            simp [Linalg.MapView.rename, List.length_map]
                          have hground :
                              ((cached.map
                                  (Linalg.MapView.rename
                                    (shiftApart k))).zip
                                  expected).all
                                  (fun (a, b) =>
                                    (a.results.zip
                                      b.results).all
                                      (fun (x, y) =>
                                        x.isGround &&
                                        y.isGround)) =
                              (cached.zip expected).all
                                  (fun (a, b) =>
                                    (a.results.zip
                                      b.results).all
                                      (fun (x, y) =>
                                        x.isGround &&
                                        y.isGround)) := by
                            rw [hzip, List.all_map]
                            apply all_congr_mem
                            intro p _
                            obtain ⟨a, b⟩ := p
                            simp only [Function.comp_def,
                              Linalg.MapView.rename]
                            have hzip2 := zip_map_left
                              (Term.rename (shiftApart k))
                              a.results b.results
                            rw [hzip2, List.all_map]
                            apply all_congr_mem
                            intro q _
                            obtain ⟨x, y⟩ := q
                            simp [Term.isGround_rename]
                          dsimp only
                          erw [hshape, hground]
                          by_cases hshape' :
                              (cached.length = expected.length &&
                                (cached.zip expected).all
                                  (fun (a, b) =>
                                    a.dims = b.dims &&
                                    a.syms = b.syms &&
                                    a.results.length =
                                      b.results.length)) =
                                true
                          · simp only [hshape', Bool.not_true]
                            by_cases hground' :
                                (cached.zip expected).all
                                    (fun (a, b) =>
                                      (a.results.zip
                                        b.results).all
                                        (fun (x, y) =>
                                          x.isGround &&
                                          y.isGround)) =
                                  true
                            · simp only [hground', ↓reduceIte]
                              have hagree :
                                  ((cached.map
                                      (Linalg.MapView.rename
                                        (shiftApart k))).zip
                                      expected).all
                                      (fun (a, b) =>
                                        (a.results.zip
                                          b.results).all
                                          (fun (x, y) =>
                                            Term.beq
                                              (Linalg.normalizeAffine
                                                64 [] x) y)) =
                                  (cached.zip expected).all
                                      (fun (a, b) =>
                                        (a.results.zip
                                          b.results).all
                                          (fun (x, y) =>
                                            Term.beq
                                              (Linalg.normalizeAffine
                                                64 [] x) y)) := by
                                rw [hzip, List.all_map]
                                apply all_congr_mem
                                intro p hp
                                obtain ⟨a, b⟩ := p
                                simp only [Function.comp_def,
                                  Linalg.MapView.rename]
                                have hzip2 := zip_map_left
                                  (Term.rename (shiftApart k))
                                  a.results b.results
                                rw [hzip2, List.all_map]
                                apply all_congr_mem
                                intro q hq
                                obtain ⟨x, y⟩ := q
                                simp only [Function.comp_def]
                                have hxground :
                                    x.isGround = true := by
                                  have hall :=
                                    List.all_eq_true.mp
                                      hground' (a, b) hp
                                  have hq' :=
                                    List.all_eq_true.mp
                                      hall (x, y) hq
                                  exact Bool.and_eq_true_iff.mp
                                    hq' |>.1
                                rw [Term.rename_eq_of_ground _
                                  hxground]
                              rw [hagree]
                            · have hground'' :
                                  (cached.zip expected).all
                                      (fun (a, b) =>
                                        (a.results.zip
                                          b.results).all
                                          (fun (x, y) =>
                                            x.isGround &&
                                            y.isGround)) =
                                    false := by
                                cases h :
                                    (cached.zip expected).all
                                        (fun (a, b) =>
                                          (a.results.zip
                                            b.results).all
                                            (fun (x, y) =>
                                              x.isGround &&
                                              y.isGround)) with
                                | false => rfl
                                | true =>
                                    exact absurd h hground'
                              simp [hground'']
                          · have hshape'' :
                                (cached.length =
                                    expected.length &&
                                  (cached.zip expected).all
                                    (fun (a, b) =>
                                      a.dims = b.dims &&
                                      a.syms = b.syms &&
                                      a.results.length =
                                        b.results.length)) =
                                  false := by
                              cases h :
                                  (cached.length =
                                      expected.length &&
                                    (cached.zip expected).all
                                      (fun (a, b) =>
                                        a.dims = b.dims &&
                                        a.syms = b.syms &&
                                        a.results.length =
                                          b.results.length)) with
                              | false => rfl
                              | true =>
                                  exact absurd h hshape'
                            simp [hshape'']

/-- The structured-operation component is invariant under
renaming apart, in all three values and with no ground
hypothesis. Renaming neither grounds nor ungrounds a term, so
the instance, declaration-instance, and memoized-cache
judgments each decide identically; the cache comparison decides
only over ground result terms, which renaming fixes, and
unresolved result terms stay `unknown` on both sides rather
than agreeing or disagreeing by name. -/
theorem Linalg.obligationVerdict_shiftEnv (k : Nat)
    (structured : Option Linalg.DeclSemantics)
    (types : List (ValueId × Term)) (op : Operation) :
    Linalg.obligationVerdict structured
        (types.map (fun p => (p.1, p.2.subst (shiftEnv k))))
        (op.instantiateTerms (shiftEnv k)) =
      Linalg.obligationVerdict structured types op := by
  unfold Linalg.obligationVerdict
  rw [Linalg.instanceSemantics_shiftEnv,
    Linalg.memoizedVerdict_shiftEnv]
  cases hsem : Linalg.instanceSemantics op with
  | absent =>
      cases structured with
      | none => rfl
      | some d =>
          dsimp only [Linalg.InstanceSemantics.rename]
          rw [Linalg.declInstanceVerdict_shiftEnv]
  | malformed =>
      dsimp only [Linalg.InstanceSemantics.rename]
      rw [Linalg.instanceVerdict_shiftEnv]
  | present maps iterators =>
      dsimp only [Linalg.InstanceSemantics.rename]
      rw [Linalg.instanceVerdict_shiftEnv]

/-- The full trait conjunction, structured component included,
is invariant under renaming apart, component for component and
in all three values. No ground hypothesis remains: the
except-structured components rename by direct lemmas, and the
structured component's cache comparison no longer decides by
name coincidence. -/
theorem traitObligationsVerdict_shiftEnv (k : Nat)
    (ctx : DeclarationContext)
    (types : List (ValueId × Term)) (schema : Option OpSchema)
    (ancestors : WellFormed.Ancestors) (op : Operation) :
    WellFormed.traitObligationsVerdict ctx
        (types.map (fun p => (p.1, p.2.subst (shiftEnv k))))
        schema ancestors (op.instantiateTerms (shiftEnv k)) =
      WellFormed.traitObligationsVerdict ctx types schema
        ancestors op := by
  rw [traitObligationsVerdict_shiftEnv_split,
    Linalg.obligationVerdict_shiftEnv,
    ← traitObligationsVerdict_split]

/- Agreement between unresolved cache and template terms by
shared variable name decides nothing, before or after renaming
apart: both sides are `unknown`, not an acceptance renaming
overturns. -/
#guard Linalg.memoizedVerdict
    (some (Linalg.DeclSemantics.mk []
      [{ dims := 0, syms := 0, results := [.var 0] }] [] []))
    { decl := (⟨"linalg", "copy"⟩ : CtorId), operands := [],
      results := [], properties := [], inherentAttrs := [],
      discardableAttrs :=
        [(Linalg.memoizedIndexingMapsName,
          .ctor .attr ⟨"builtin", "array"⟩
            [.ctor .affine ⟨"builtin", "affineMap"⟩
               [.int 0, .int 0, .var 0]])],
      successors := [], regions := [] } = .unknown
#guard Linalg.memoizedVerdict
    (some (Linalg.DeclSemantics.mk []
      [{ dims := 0, syms := 0, results := [.var 0] }] [] []))
    (Operation.instantiateTerms (shiftEnv 1)
      (Operation.mk ⟨"linalg", "copy"⟩ [] [] [] []
        [(Linalg.memoizedIndexingMapsName,
          .ctor .attr ⟨"builtin", "array"⟩
            [.ctor .affine ⟨"builtin", "affineMap"⟩
               [.int 0, .int 0, .var 0]])]
        [] [])) = .unknown

#print axioms traitComponentsExceptStructured_shiftEnv
#print axioms traitObligationsVerdict_shiftEnv_split
#print axioms Linalg.obligationVerdict_shiftEnv
#print axioms traitObligationsVerdict_shiftEnv
#print axioms WellFormed.allMatchObligations_shiftEnv
#print axioms DestinationStyle.obligationVerdict_shiftEnv


end Essence
