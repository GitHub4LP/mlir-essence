/-!
# Compile-time terms

MLIR types, attributes, properties, affine objects, and symbol references are
open compile-time terms: dialects introduce constructors without changing the
kernel. Openness must not erase category, so every constructor term carries a
`TermSort`. Identity is dialect-qualified; a bare name is never an identity.

This module is definition only. Registry validation (whether a constructor is
declared, and with what parameter sorts) belongs to the declaration
environment, not to term syntax.
-/

namespace Essence

/-- Category of a compile-time term. Distinct sorts are never identified,
even when their constructor names coincide. -/
inductive TermSort where
  | type
  | attr
  | prop
  | affine
  | symbolRef
deriving DecidableEq, Repr

/-- Dialect-qualified constructor identity. -/
structure CtorId where
  dialect : String
  name : String
deriving DecidableEq, Repr

/-- An open compile-time term. Variables are kernel-internal identities;
their sort discipline is imposed by the constraint environment. -/
inductive Term where
  | ctor (sort : TermSort) (id : CtorId) (params : List Term)
  | var (id : Nat)
  | int (value : Int)
  | str (value : String)
deriving Repr

namespace Term

/-- A term is ground when it contains no variables. -/
def isGround : Term → Bool
  | .ctor _ _ params => params.all isGround
  | .var _ => false
  | .int _ => true
  | .str _ => true

/-- Substitute variables by an environment. Unbound variables are left
unchanged, so partial substitution is explicit in the result. -/
def subst (env : Nat → Option Term) : Term → Term
  | .ctor s id params => .ctor s id (params.map (subst env))
  | .var id => (env id).getD (.var id)
  | .int n => .int n
  | .str s => .str s

theorem subst_int (env : Nat → Option Term) (n : Int) :
    subst env (.int n) = .int n := by simp [subst]

theorem subst_str (env : Nat → Option Term) (s : String) :
    subst env (.str s) = .str s := by simp [subst]

theorem subst_var_bound {env : Nat → Option Term} {id : Nat} {t : Term}
    (h : env id = some t) : subst env (.var id) = t := by
  simp [subst, h]

theorem subst_var_unbound {env : Nat → Option Term} {id : Nat}
    (h : env id = none) : subst env (.var id) = .var id := by
  simp [subst, h]

mutual

/-- Substitution fixes ground terms: an environment cannot change a
term with no variables, which satisfaction of a self equality against
a ground expected term relies on. -/
theorem subst_ground (env : Nat → Option Term) :
    ∀ t : Term, t.isGround = true → subst env t = t
  | .ctor s id ps, h => by
      simp only [subst]
      rw [subst_ground_list env ps (by simpa [isGround] using h)]
  | .var _, h => by simp [isGround] at h
  | .int _, _ => by simp [subst]
  | .str _, _ => by simp [subst]

theorem subst_ground_list (env : Nat → Option Term) :
    ∀ ps : List Term, ps.all isGround = true →
      ps.map (subst env) = ps
  | [], _ => rfl
  | t :: ts, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp [subst_ground env t h.1, subst_ground_list env ts h.2]

end

mutual
def beq : Term → Term → Bool
  | .ctor s₁ id₁ ps₁, .ctor s₂ id₂ ps₂ =>
      s₁ == s₂ && id₁ == id₂ && beqList ps₁ ps₂
  | .var a, .var b => a == b
  | .int a, .int b => a == b
  | .str a, .str b => a == b
  | _, _ => false

def beqList : List Term → List Term → Bool
  | [], [] => true
  | x :: xs, y :: ys => beq x y && beqList xs ys
  | _, _ => false
end

mutual

/-- Term equality is reflexive: a ground term always matches itself,
which satisfaction of a self equality relies on. -/
theorem beq_refl : ∀ t : Term, beq t t = true
  | .ctor _ _ ps => by simp [beq, beqList_refl ps]
  | .var _ => by simp [beq]
  | .int _ => by simp [beq]
  | .str _ => by simp [beq]

theorem beqList_refl : ∀ ps : List Term, beqList ps ps = true
  | [] => rfl
  | t :: ts => by simp [beqList, beq_refl t, beqList_refl ts]

end

end Term

/-- The builtin token type term: parameterless and opaque upstream
(LangRef, Token Type), so identity is the whole content. Its
discipline is judged in `Essence.Token`. -/
def tokenType : Term := .ctor .type ⟨"builtin", "token"⟩ []

end Essence
