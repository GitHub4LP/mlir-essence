import Essence.Morphism

/-!
# Rule fidelity judgments

A conversion rule body is an opaque C++ implementation. The
morphism judgment decides whether a proposed target graph is
well-formed, legal, and boundary-consistent; it does not decide
whether the target is the one the rule was supposed to produce.
Fidelity is that second question, stated generically over data
a rule declaration supplies: which attribute values each created
operation must carry as a function of the source attribute, and
which wiring the created operations must exhibit. Neither
judgment borrows from the other: a target can be a perfectly
legal morphism and still be the wrong rule output, and a
faithful output of an illegal conversion is still illegal.
-/

namespace Essence

namespace RuleFidelity

/-- Attribute value carried by an operation under a name, in
either storage channel. Absence is `none`, not a default. -/
def attrValue (op : Operation) (name : String) : Option Term :=
  (op.properties.lookup name).or (op.inherentAttrs.lookup name)

/-- Attribute propagation fidelity: every created operation
carries exactly the attribute value the rule's transform
prescribes for it from the source value. An operation the
transform does not mention must not carry the attribute; a
source value that cannot be read is `unknown`, not absent. -/
def attrPropagationVerdict (name : String)
    (transform : Operation → Term → Option Term)
    (source : Operation) (created : List Operation) : Verdict :=
  match attrValue source name with
  | none => .unknown
  | some src =>
      if created.all (fun op =>
          match attrValue op name, transform op src with
          | none, none => true
          | some a, some b => a.beq b
          | _, _ => false)
      then .accept else .reject

theorem attrPropagationVerdict_unknown_of_no_source
    {name : String} {transform : Operation → Term → Option Term}
    {source : Operation} {created : List Operation}
    (h : attrValue source name = none) :
    attrPropagationVerdict name transform source created =
      .unknown := by
  unfold attrPropagationVerdict
  rw [h]

theorem attrPropagationVerdict_reject_of_mismatch
    {name : String} {transform : Operation → Term → Option Term}
    {source : Operation} {created : List Operation}
    {src : Term} {op : Operation}
    (hsrc : attrValue source name = some src)
    (hop : op ∈ created)
    (h : (match attrValue op name, transform op src with
          | none, none => true
          | some a, some b => a.beq b
          | _, _ => false) = false) :
    attrPropagationVerdict name transform source created =
      .reject := by
  unfold attrPropagationVerdict
  rw [hsrc]
  simp only [List.all_eq_true]
  rw [if_neg]
  intro hall
  exact absurd (hall op hop) (by simp [h])

/-- Wiring fidelity: the created operations exhibit exactly the
declared wiring, as a list of (operation identity, operand
positions) pairs in order. Order matters: a permuted wiring is
a different rule output, however legal. -/
def wiringVerdict (expected : List (CtorId × List Nat))
    (created : List Operation)
    (operandPositions : Operation → List Nat) : Verdict :=
  if created.map (fun op => (op.decl, operandPositions op)) =
      expected
  then .accept else .reject

theorem wiringVerdict_accept_iff
    {expected : List (CtorId × List Nat)}
    {created : List Operation}
    {operandPositions : Operation → List Nat} :
    wiringVerdict expected created operandPositions = .accept ↔
      created.map (fun op => (op.decl, operandPositions op)) =
        expected := by
  unfold wiringVerdict
  by_cases h : created.map
      (fun op => (op.decl, operandPositions op)) = expected
  · simp [h]
  · simp [h]

/-- Fidelity and morphism acceptance are independent questions:
their conjunction decomposes, and neither component's verdict
is evidence for the other. -/
theorem fidelity_and_morphism_accept_iff
    {fidelity morphism : Verdict} :
    Verdict.and fidelity morphism = .accept ↔
      fidelity = .accept ∧ morphism = .accept :=
  Verdict.and_accept_iff

#print axioms attrPropagationVerdict_reject_of_mismatch
#print axioms wiringVerdict_accept_iff
#print axioms fidelity_and_morphism_accept_iff

end RuleFidelity

end Essence
