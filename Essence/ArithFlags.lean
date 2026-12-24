import Essence.Graph
import Essence.Mechanism

/-!
# Arith flag interface judgments

The arith flag interfaces (`ArithOpsInterfaces.td`, pinned snapshot)
expose a named flag attribute through default implementations that
are declaration data in the `.td` file: `ArithFastMathInterface`
reads the inherent `fastmath` attribute, `ArithIntegerOverflowFlagsInterface`
reads `overflowFlags` and derives the no-signed-wrap and
no-unsigned-wrap bits from it, `ArithRoundingModeInterface` reads
`roundingmode`, and `ArithNonNegFlagInterface` reports whether the
unit attribute `nonNeg` is present. Operations may override the
accessors, so a schema without the named slot decides nothing here.

Capability and checking are separate judgments. Capability computes
the flag answer the default implementation returns for an instance.
Checking is the validation obligation the interface expects of
implementations: a carried flag attribute has the declared
constructor (or, for the enum attributes, a declared case), so a
value of another form is capable of being read by name and still
rejected by checking. Neither verdict borrows the other, and these
interfaces declare no verifier of their own: checking here is the
recorded obligation, not an upstream verify body.
-/

namespace Essence

namespace ArithFlags

inductive FlagForm where
  | ctor (id : CtorId)
  | enumCases (width : Nat) (maxCase : Int)
  | unit
deriving Repr

/-- One arith flag interface: identity, the inherent attribute name
its default accessor reads, and the carried-value form checking
expects. -/
structure FlagInterface where
  id : InterfaceId
  attrName : String
  /-- Expected carried form: a dialect attribute constructor, an
  enum case range over a typed integer literal, or a unit
  attribute whose presence is the flag. -/
  form : FlagForm
deriving Repr

def fastMath : FlagInterface :=
  ⟨⟨.op, ⟨"mlir.arith", "ArithFastMathInterface"⟩⟩, "fastmath",
    .ctor ⟨"arith", "fastmath"⟩⟩

def overflowFlags : FlagInterface :=
  ⟨⟨.op, ⟨"mlir.arith", "ArithIntegerOverflowFlagsInterface"⟩⟩,
    "overflowFlags", .ctor ⟨"arith", "overflow"⟩⟩

def roundingMode : FlagInterface :=
  ⟨⟨.op, ⟨"mlir.arith", "ArithRoundingModeInterface"⟩⟩,
    "roundingmode", .enumCases 32 4⟩

def nonNeg : FlagInterface :=
  ⟨⟨.op, ⟨"mlir.arith", "ArithNonNegFlagInterface"⟩⟩, "nonNeg",
    .unit⟩

/-- Whether the schema declares the slot the default accessor reads,
in either inherent channel. -/
def declaresSlot (flag : FlagInterface) (schema : OpSchema) : Bool :=
  (schema.properties ++ schema.inherentAttrs).any
    (fun slot => slot.name == flag.attrName)

/-- Flag values carried by an instance, from the inherent channels
only: a discardable attribute of the same name is not the declared
flag. -/
def values (flag : FlagInterface) (op : Operation) : List Term :=
  ((op.properties ++ op.inherentAttrs).filter
    (fun entry => entry.1 == flag.attrName)).map Prod.snd

/-- Capability verdict for one instance against its schema. Accept
means the default accessor answer is determined: the flag is absent
(the declared default applies) or carried exactly once. A schema
without the slot is `unknown` (an override accessor may exist),
and duplicate carried values reject. -/
def capabilityVerdict (flag : FlagInterface) (schema : OpSchema)
    (op : Operation) : Verdict :=
  if !declaresSlot flag schema then .unknown
  else match values flag op with
    | [] => .accept
    | [_] => .accept
    | _ :: _ :: _ => .reject

/-- Whether a carried value has the declared form. -/
def formVerdict : FlagForm → Term → Verdict
  | .ctor id, .ctor .attr termId _ =>
      if termId = id then .accept else .reject
  | .ctor _, .var _ => .unknown
  | .ctor _, _ => .reject
  | .enumCases width maxCase, term =>
      TermPred.enumAttrVerdict width maxCase term
  | .unit, .ctor .attr ⟨"builtin", "unit"⟩ _ => .accept
  | .unit, .var _ => .unknown
  | .unit, _ => .reject

/-- Checking verdict: a carried flag must have the declared form.
Absence accepts; an undetermined accessor is `unknown`; duplicates
reject. -/
def checkingVerdict (flag : FlagInterface) (schema : OpSchema)
    (op : Operation) : Verdict :=
  if !declaresSlot flag schema then .unknown
  else match values flag op with
    | [] => .accept
    | [value] => formVerdict flag.form value
    | _ :: _ :: _ => .reject

/-- The non-negative flag answer: present exactly when the unit
attribute is carried under a declared slot. Outer `none` is
undetermined. -/
def nonNegAnswer (schema : OpSchema) (op : Operation) :
    Option Bool :=
  if !declaresSlot nonNeg schema then none
  else match values nonNeg op with
    | [] => some false
    | [_] => some true
    | _ :: _ :: _ => none

theorem capability_unknown_of_no_slot {flag : FlagInterface}
    {schema : OpSchema} {op : Operation}
    (h : declaresSlot flag schema = false) :
    capabilityVerdict flag schema op = .unknown := by
  unfold capabilityVerdict
  simp [h]

theorem checking_unknown_of_no_slot {flag : FlagInterface}
    {schema : OpSchema} {op : Operation}
    (h : declaresSlot flag schema = false) :
    checkingVerdict flag schema op = .unknown := by
  unfold checkingVerdict
  simp [h]

/-- Checking accept implies capability accept: a checked instance
always has a determined flag answer. The converse fails: a carried
value of another form is read by name and rejected by checking. -/
theorem capability_accept_of_checking_accept
    {flag : FlagInterface} {schema : OpSchema} {op : Operation}
    (h : checkingVerdict flag schema op = .accept) :
    capabilityVerdict flag schema op = .accept := by
  unfold checkingVerdict capabilityVerdict at *
  by_cases hs : declaresSlot flag schema
  · simp only [hs, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte] at *
    match hv : values flag op with
    | [] => rfl
    | [_] => rfl
    | _ :: _ :: _ => simp [hv] at h
  · simp [Bool.not_eq_true] at hs
    simp [hs] at h

/-- A carried value of another form separates the questions:
capability accepts, checking rejects. -/
theorem wrong_form_capable_but_rejected
    {flag : FlagInterface} {schema : OpSchema} {op : Operation}
    {value : Term} (hs : declaresSlot flag schema = true)
    (hv : values flag op = [value])
    (hform : formVerdict flag.form value = .reject) :
    capabilityVerdict flag schema op = .accept ∧
    checkingVerdict flag schema op = .reject := by
  unfold capabilityVerdict checkingVerdict
  simp [hs, hv, hform]

#print axioms ArithFlags.capability_accept_of_checking_accept
#print axioms ArithFlags.wrong_form_capable_but_rejected

end ArithFlags

end Essence
