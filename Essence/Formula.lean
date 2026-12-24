import Essence.Term

/-!
# Three-valued constraint formulas

Constraint evaluation is three-valued: `accept`, `reject`, or `unknown`.
Unknown is never collapsed to a boolean. Opaque predicates carry source
identity, dependency scope, and provenance; an oracle may decide them, but
the kernel semantics does not assume locality or decidability.

This is the minimal M1 denotation: equality of ground terms and opaque
predicates under Kleene logic. Richer constraint vocabulary (integer and
range variables, shape relations) is added only as inventory entries demand
it, each with its denotation stated before any solver.
-/

namespace Essence

/-- Three-valued verdict. -/
inductive Verdict where
  | accept
  | reject
  | unknown
deriving DecidableEq, Repr

namespace Verdict

def not : Verdict → Verdict
  | .accept => .reject
  | .reject => .accept
  | .unknown => .unknown

/-- Kleene conjunction: reject dominates, then unknown. -/
def and : Verdict → Verdict → Verdict
  | .reject, _ => .reject
  | _, .reject => .reject
  | .accept, .accept => .accept
  | _, _ => .unknown

/-- Kleene disjunction: accept dominates, then unknown. -/
def or : Verdict → Verdict → Verdict
  | .accept, _ => .accept
  | _, .accept => .accept
  | .reject, .reject => .reject
  | _, _ => .unknown

theorem and_accept_iff {a b : Verdict} :
    and a b = .accept ↔ a = .accept ∧ b = .accept := by
  cases a <;> cases b <;> simp [and]

theorem and_reject_iff {a b : Verdict} :
    and a b = .reject ↔ a = .reject ∨ b = .reject := by
  cases a <;> cases b <;> simp [and]

theorem or_accept_iff {a b : Verdict} :
    or a b = .accept ↔ a = .accept ∨ b = .accept := by
  cases a <;> cases b <;> simp [or]

theorem or_reject_iff {a b : Verdict} :
    or a b = .reject ↔ a = .reject ∧ b = .reject := by
  cases a <;> cases b <;> simp [or]

/-- Kleene implication, for conditional obligations: a known-absent
condition imposes nothing, a known-present condition imposes the
consequent, and an unknown condition with a violated consequent is
unknown — neither a manufactured rejection nor a guessed accept. -/
def implies (a b : Verdict) : Verdict := or (not a) b

theorem implies_accept_iff {a b : Verdict} :
    implies a b = .accept ↔ a = .reject ∨ b = .accept := by
  cases a <;> cases b <;> simp [implies, or, not]

theorem implies_reject_iff {a b : Verdict} :
    implies a b = .reject ↔ a = .accept ∧ b = .reject := by
  cases a <;> cases b <;> simp [implies, or, not]

theorem implies_unknown_reject : implies .unknown .reject = .unknown :=
  rfl

theorem not_unknown : not .unknown = .unknown := rfl

theorem not_not (v : Verdict) : not (not v) = v := by cases v <;> rfl

/-- Consensus of independent claims about one fact, as when several
declaration channels each record a verdict for the same trait or
interface. This is neither Kleene conjunction nor disjunction: an
`unknown` claim does not weaken a decided one, but an `accept` and a
`reject` claim conflict, and the conflict is `unknown` regardless of
claim order or of further claims. No claims at all is `unknown`. -/
def consensus (vs : List Verdict) : Verdict :=
  if vs.any (fun v => decide (v = .accept)) &&
      vs.any (fun v => decide (v = .reject)) then .unknown
  else if vs.any (fun v => decide (v = .accept)) then .accept
  else if vs.any (fun v => decide (v = .reject)) then .reject
  else .unknown

private theorem any_eq_true_iff_mem {vs : List Verdict} (v : Verdict) :
    (vs.any (fun x => decide (x = v))) = true ↔ v ∈ vs := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, hx, h⟩
    simp only [decide_eq_true_eq] at h
    subst h
    exact hx
  · intro h
    exact ⟨v, h, by simp⟩

theorem consensus_accept_iff {vs : List Verdict} :
    consensus vs = .accept ↔
      .accept ∈ vs ∧ .reject ∉ vs := by
  unfold consensus
  by_cases ha : .accept ∈ vs <;> by_cases hr : .reject ∈ vs <;>
    simp [ha, hr, any_eq_true_iff_mem (vs := vs)]

theorem consensus_reject_iff {vs : List Verdict} :
    consensus vs = .reject ↔
      .reject ∈ vs ∧ .accept ∉ vs := by
  unfold consensus
  by_cases ha : .accept ∈ vs <;> by_cases hr : .reject ∈ vs <;>
    simp [ha, hr, any_eq_true_iff_mem (vs := vs)]

/-- Conflicting claims are unknown: neither side wins by position. -/
theorem consensus_conflict {vs : List Verdict}
    (ha : .accept ∈ vs) (hr : .reject ∈ vs) :
    consensus vs = .unknown := by
  unfold consensus
  have ha' : vs.any (fun v => decide (v = .accept)) = true :=
    List.any_eq_true.mpr ⟨.accept, ha, by simp⟩
  have hr' : vs.any (fun v => decide (v = .reject)) = true :=
    List.any_eq_true.mpr ⟨.reject, hr, by simp⟩
  simp [ha', hr']

theorem consensus_nil : consensus [] = .unknown := rfl

theorem consensus_singleton (v : Verdict) : consensus [v] = v := by
  cases v <;> rfl

end Verdict

/-- Dependency scope of an opaque predicate: the declared slot it is
attached to, by slot kind and position within that kind, or the whole
operation. Slot kinds are distinct scopes: the first operand and the
first result are different dependencies, and a bare index would
identify them. -/
inductive DepScope where
  | wholeOp
  | wholeTerm
  | parameter (index : Nat)
  | operand (index : Nat)
  | result (index : Nat)
  | attribute (index : Nat)
  | region (index : Nat)
  | successor (index : Nat)
deriving DecidableEq, Repr

/-- An opaque upstream predicate: identity, the scopes it may depend on,
and where it came from. The dependency list is a may-depend claim to
audit, not a kernel guarantee of locality: an uncompiled ODS `CPred`
may mention `$_op` besides the `$_self` it is attached to
(`Constraints.td`), so slot-attached leaves record both scopes. -/
structure OpaquePred where
  id : String
  deps : List DepScope
  provenance : String
deriving DecidableEq, Repr

/-- Minimal constraint formula. -/
inductive Formula where
  | top
  | bot
  | eq (lhs rhs : Term)
  | opaque (pred : OpaquePred)
  | and (lhs rhs : Formula)
  | or (lhs rhs : Formula)
  | not (inner : Formula)
deriving Repr

/-- An oracle decides opaque predicates. The kernel does not assume the
oracle is correct, complete, or local; those are ledger claims. -/
abbrev Oracle := OpaquePred → Verdict

namespace Formula

/-- Denotation under a variable environment and an oracle. Equality is
decided only for ground terms; unbound variables yield `unknown`, never a
guessed verdict. -/
def eval (env : Nat → Option Term) (oracle : Oracle) : Formula → Verdict
  | .top => .accept
  | .bot => .reject
  | .eq lhs rhs =>
      let lhs' := lhs.subst env
      let rhs' := rhs.subst env
      if lhs'.isGround && rhs'.isGround then
        if lhs'.beq rhs' then .accept else .reject
      else .unknown
  | .opaque pred => oracle pred
  | .and lhs rhs => Verdict.and (eval env oracle lhs) (eval env oracle rhs)
  | .or lhs rhs => Verdict.or (eval env oracle lhs) (eval env oracle rhs)
  | .not inner => Verdict.not (eval env oracle inner)

theorem eval_top (env : Nat → Option Term) (oracle : Oracle) :
    eval env oracle .top = .accept := rfl

theorem eval_bot (env : Nat → Option Term) (oracle : Oracle) :
    eval env oracle .bot = .reject := rfl

theorem eval_and_accept_iff {env : Nat → Option Term} {oracle : Oracle}
    {f g : Formula} :
    eval env oracle (.and f g) = .accept ↔
      eval env oracle f = .accept ∧ eval env oracle g = .accept :=
  Verdict.and_accept_iff

theorem eval_or_reject_iff {env : Nat → Option Term} {oracle : Oracle}
    {f g : Formula} :
    eval env oracle (.or f g) = .reject ↔
      eval env oracle f = .reject ∧ eval env oracle g = .reject :=
  Verdict.or_reject_iff

/-- Unknown under negation stays unknown: negation never manufactures
information. -/
theorem eval_not_unknown {env : Nat → Option Term} {oracle : Oracle}
    {f : Formula} (h : eval env oracle f = .unknown) :
    eval env oracle (.not f) = .unknown := by
  simp [eval, h, Verdict.not]

/-- An opaque predicate the oracle cannot decide makes a conjunction at
best unknown, never accept. -/
theorem eval_and_opaque_unknown_ne_accept {env : Nat → Option Term}
    {oracle : Oracle} {p : OpaquePred} {g : Formula}
    (h : oracle p = .unknown) :
    eval env oracle (.and (.opaque p) g) ≠ .accept := by
  intro hacc
  rw [eval_and_accept_iff] at hacc
  simp [eval, h] at hacc

end Formula

#print axioms Verdict.and_accept_iff
#print axioms Verdict.consensus_accept_iff
#print axioms Verdict.consensus_reject_iff
#print axioms Verdict.consensus_conflict
#print axioms Verdict.implies_reject_iff
#print axioms Verdict.implies_unknown_reject
#print axioms Formula.eval_and_accept_iff
#print axioms Formula.eval_and_opaque_unknown_ne_accept

end Essence
