import Essence.Symbol

/-!
# Symbol interface judgment

`SymbolOpInterface` (`SymbolInterfaces.td`, pinned snapshot) carries
its verifier in the declaration: an optional symbol without a name
bails out, `verifySymbol` requires a name and a visibility string in
{public, private, nested}, a declaration may not be public, a symbol
may not have results, and a registered parent must carry the
`SymbolTable` trait. `verifySymbol` itself (`SymbolTable.cpp`, pinned
snapshot) checks exactly the name and visibility conditions. This
module is that verifier as a judgment; the per-operation hooks it
consults (`isOptionalSymbol`, `isDeclaration`, both with declaration
defaults an operation may override) enter as verdicts, so an
unmodeled override is `unknown`, never the default.

Capability is separate: `canDiscardOnUseEmpty` defaults to
non-public visibility in the declaration, but an operation may
override it, so capability stays `unknown` at summary level and the
default is recorded here only as the named fallback.
-/

namespace Essence

/-- Inputs to the symbol verifier judgment. `parentTable` is
`accept` when there is no parent or the parent carries `SymbolTable`,
`reject` for a registered parent without it, and `unknown` when the
parent's registration or trait list is undetermined. -/
structure SymbolInstance where
  namePresent : Bool
  visibilityValid : Verdict
  isOptional : Verdict
  isDeclaration : Verdict
  visibility : Option Visibility
  numResults : Nat
  parentTable : Verdict
deriving Repr

/-- The `SymbolOpInterface` verifier as a three-valued judgment.
Definite violations reject even when a hook verdict is unknown;
unknown hooks block accept without manufacturing rejection. -/
def symbolCheckingVerdict (s : SymbolInstance) : Verdict :=
  if s.isOptional = .accept && !s.namePresent then .accept
  else
    Verdict.and
      (if s.namePresent then .accept
       else if s.isOptional = .reject then .reject else .unknown)
      (Verdict.and s.visibilityValid
        (Verdict.and
          (match s.isDeclaration, s.visibility with
           | .accept, some .visPublic => .reject
           | .accept, some _ => .accept
           | .accept, none => .unknown
           | .reject, _ => .accept
           | .unknown, some .visPublic => .unknown
           | .unknown, _ => .accept)
          (Verdict.and
            (if s.numResults = 0 then .accept else .reject)
            s.parentTable)))

private theorem and_reject_right {a : Verdict} :
    Verdict.and a .reject = .reject := by cases a <;> rfl

private theorem and_reject_left {a : Verdict} :
    Verdict.and .reject a = .reject := by cases a <;> rfl

theorem symbolCheckingVerdict_optional_absent
    {s : SymbolInstance} (h : s.isOptional = .accept)
    (hn : s.namePresent = false) :
    symbolCheckingVerdict s = .accept := by
  unfold symbolCheckingVerdict
  simp [h, hn]

theorem symbolCheckingVerdict_results_reject
    {s : SymbolInstance} (h : s.numResults ≠ 0)
    (ho : ¬ (s.isOptional = .accept ∧ s.namePresent = false)) :
    symbolCheckingVerdict s = .reject := by
  unfold symbolCheckingVerdict
  have hcond : ¬ (s.isOptional = .accept && !s.namePresent) = true := by
    intro h
    apply ho
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨of_decide_eq_true h1, by
      cases hb : s.namePresent with
      | false => rfl
      | true => simp [hb] at h2⟩
  rw [if_neg hcond]
  have hinner : Verdict.and (if s.numResults = 0 then Verdict.accept
      else Verdict.reject) s.parentTable = .reject := by
    rw [if_neg h]; exact and_reject_left
  rw [hinner, and_reject_right, and_reject_right, and_reject_right]

theorem symbolCheckingVerdict_declaration_public_reject
    {s : SymbolInstance} (hd : s.isDeclaration = .accept)
    (hv : s.visibility = some .visPublic)
    (ho : ¬ (s.isOptional = .accept ∧ s.namePresent = false)) :
    symbolCheckingVerdict s = .reject := by
  unfold symbolCheckingVerdict
  have hcond : ¬ (s.isOptional = .accept && !s.namePresent) = true := by
    intro h
    apply ho
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨of_decide_eq_true h1, by
      cases hb : s.namePresent with
      | false => rfl
      | true => simp [hb] at h2⟩
  rw [if_neg hcond, hd, hv]
  simp only []
  rw [and_reject_left, and_reject_right, and_reject_right]

theorem symbolCheckingVerdict_accept_name
    {s : SymbolInstance} (h : symbolCheckingVerdict s = .accept) :
    s.namePresent = true ∨ s.isOptional = .accept := by
  unfold symbolCheckingVerdict at h
  by_cases ho : (s.isOptional = .accept && !s.namePresent) = true
  · right
    simpa using (Bool.and_eq_true_iff.mp ho).1
  · rw [if_neg ho] at h
    rw [Verdict.and_accept_iff] at h
    by_cases hn : s.namePresent = true
    · exact Or.inl hn
    · have hnf : s.namePresent = false := by
        cases hb : s.namePresent with
        | false => rfl
        | true => exact absurd hb hn
      rw [hnf] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · simp at h
      · simp at h

#print axioms symbolCheckingVerdict_optional_absent
#print axioms symbolCheckingVerdict_results_reject
#print axioms symbolCheckingVerdict_declaration_public_reject
#print axioms symbolCheckingVerdict_accept_name

end Essence
