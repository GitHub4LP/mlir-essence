import Essence.Typing

/-!
# Constraint-formula satisfaction

Conformance judges slot counts and attribute presence; this module
judges the constraint formulas themselves against an operation
instance. The binding discipline is the one conformance already
states: counts do not always determine which declared slot a value
binds to, so per-slot checks quantify over every feasible binding
(`slotBindingVerdicts` combined by `bindingsVerdict`), unless the
schema declares segment sizes, in which case the sizes the instance
carries determine the binding and each slot is checked over its
declared run. Acceptance under count quantification requires every
feasible binding to accept, rejection requires every feasible
binding to reject, and a split is `unknown` — no binding is guessed,
and no declared constraint is silently dropped. A variadic slot's
constraint applies to each value it expands to; an absent optional
slot checks nothing.

A slot constraint is a predicate over the bound term, the kernel
counterpart of ODS `$_self` (`Constraints.td`): variable `selfVar`
denotes the bound term. Every other variable is a free parameter this
judgment does not bind, so an equality mentioning one is `unknown`,
never a guessed verdict. Opaque leaves are decided by the supplied
oracle. The oracle is an obligation of the caller, not a kernel
guarantee: its verdicts must be verdicts for this instance, and the
dependency scopes recorded on each `OpaquePred` state what such a
verdict may depend on. An oracle that cannot decide yields `unknown`,
which blocks acceptance without manufacturing a rejection.

Operand satisfaction needs the carried type of each operand value,
supplied as a typed-definition list (boundary inputs and definitions,
as in `Typing`). An operand with no carried type in that list is
`unknown` here: definedness and scope are structural and dominance
judgments, and this judgment neither borrows their rejections nor
invents a type. Result types are carried by the instance itself.
Attribute values are checked by name against the declared slots;
presence, duplicate names, and channel disjointness remain
conformance components, and an absent slot — required, optional, or
defaulted — has no value to check here. A default's constraint
obligation belongs to the declaration, whose default text ingestion
records as opaque; absence satisfaction is vacuous, not exactness.

Region and successor slots bind objects, not terms, and no term
denotes them in this kernel. Their constraint formulas therefore
evaluate with no variable bound: constant structure decides, an
equality over the unbound self variable is `unknown`, and an opaque
leaf is the oracle's to decide. The schema formula — predicate-trait
contributions over the whole operation — evaluates the same way.
Discardable attributes carry no declared constraint; their opaque
owning-dialect verification stays a conformance `unknown`.
-/

namespace Essence

namespace Satisfaction

/-- The variable denoting the term bound to a slot, the kernel
counterpart of ODS `$_self`. -/
def selfVar : Nat := 0

/-- Environment binding only the self variable to a bound term. -/
def selfEnv (term : Term) : Nat → Option Term :=
  fun v => if v = selfVar then some term else none

/-- A bound term against a slot constraint, under an oracle for the
opaque leaves. -/
def termVerdict (oracle : Oracle) (constraint : Formula)
    (term : Term) : Verdict :=
  constraint.eval (selfEnv term) oracle

theorem termVerdict_top (oracle : Oracle) (term : Term) :
    termVerdict oracle .top term = .accept := rfl

theorem termVerdict_bot (oracle : Oracle) (term : Term) :
    termVerdict oracle .bot term = .reject := rfl

/-- A ground self equality accepts exactly the bound term it names. -/
theorem termVerdict_eq_self_accept {oracle : Oracle} {term : Term}
    (hground : term.isGround = true) :
    termVerdict oracle (.eq (.var selfVar) term) term = .accept := by
  simp [termVerdict, Formula.eval, selfEnv, selfVar, Term.subst,
    Term.subst_ground _ term hground, hground, Term.beq_refl]

/-- A ground self equality against a different ground term rejects:
the bound term is known and does not match. -/
theorem termVerdict_eq_self_reject {oracle : Oracle}
    {expected term : Term} (hexpected : expected.isGround = true)
    (hterm : term.isGround = true)
    (hbeq : term.beq expected = false) :
    termVerdict oracle (.eq (.var selfVar) expected) term =
      .reject := by
  simp [termVerdict, Formula.eval, selfEnv, selfVar, Term.subst,
    Term.subst_ground _ expected hexpected, hexpected, hterm, hbeq]

/-- An equality over a free parameter is `unknown`: this judgment binds
the self variable only, and an unbound parameter is not a mismatch. -/
theorem termVerdict_eq_free_unknown {oracle : Oracle} {v : Nat}
    (hv : v ≠ selfVar) {expected term : Term} :
    termVerdict oracle (.eq (.var v) expected) term = .unknown := by
  simp [termVerdict, Formula.eval, selfEnv, Term.subst, hv,
    Term.isGround]

/-- An opaque leaf the oracle cannot decide blocks acceptance of the
slot, whatever the rest of the constraint says. -/
theorem termVerdict_opaque_unknown_ne_accept {oracle : Oracle}
    {pred : OpaquePred} {term : Term}
    (h : oracle pred = .unknown) :
    termVerdict oracle (.opaque pred) term ≠ .accept := by
  simp [termVerdict, Formula.eval, h]

/-- One bound port value against its slot constraint. No carried type
is `unknown`, not a guessed type and not a rejection. -/
def portCheck (oracle : Oracle) (slot : PortSlot) :
    Option Term → Verdict
  | none => .unknown
  | some term => termVerdict oracle slot.constraint term

/-- Port-slot satisfaction over every feasible binding of the actual
terms to the declared slots. -/
def portsVerdict (oracle : Oracle) (slots : List PortSlot)
    (terms : List (Option Term)) : Verdict :=
  bindingsVerdict (slotBindingVerdicts PortSlot.arity
    (portCheck oracle) slots terms)

/-- A lone single port slot's verdict is exactly its check. -/
theorem portsVerdict_single {oracle : Oracle} {slot : PortSlot}
    (h : slot.arity = .single) {term : Option Term} :
    portsVerdict oracle [slot] [term] = portCheck oracle slot term := by
  cases hc : portCheck oracle slot term <;>
    simp [portsVerdict, slotBindingVerdicts, bindingsVerdict, Verdict.unanimous,
      Verdict.and, h, hc]

/-- Split actual terms into the runs segment sizes declare, in slot
order. Sizes are validated before this is applied; a negative size
never reaches the split. -/
def segmentRuns : List Int → List (Option Term) →
    List (List (Option Term))
  | [], _ => []
  | n :: rest, terms =>
      terms.take n.toNat :: segmentRuns rest (terms.drop n.toNat)

/-- Port-slot satisfaction under declared segment sizes. When the
schema declares the segment-size slot the trait generates
(`operandSegmentSizes` / `resultSegmentSizes`), the sizes the
instance carries determine which values each slot expands to, so
each slot's constraint is checked over its declared run and no
other binding is quantified over: a scalar input beside a shaped
output is decided by the sizes, not split by every feasible
rebinding. Missing, duplicated, or undecodable sizes reject and a
non-ground size attribute is `unknown`, mirroring conformance;
sizes that do not fit their slots reject rather than re-bind.
Without the declared slot, counts alone decide through
`portsVerdict`: an undeclared size attribute determines nothing. -/
def segmentedPortsVerdict (oracle : Oracle) (schema : OpSchema)
    (segmentName : String) (slots : List PortSlot)
    (terms : List (Option Term)) (op : Operation) : Verdict :=
  if segmentName ∉ schema.inherentAttrs.map AttrSlot.name then
    portsVerdict oracle slots terms
  else match op.inherentAttrs.filter (fun p => p.1 = segmentName) with
    | [] => .reject
    | [(_, term)] =>
        if !term.isGround then .unknown
        else match segmentSizes? term with
          | none => .reject
          | some sizes =>
              match segmentBindingVerdict
                  (slots.map PortSlot.arity) sizes terms.length with
              | .accept =>
                  allVerdict ((slots.zip (segmentRuns sizes terms)).map
                    (fun (slot, run) =>
                      allVerdict (run.map (portCheck oracle slot))))
              | v => v
    | _ :: _ :: _ => .reject

/-- Without the declared segment slot, segmented satisfaction is
count-quantified satisfaction: no binding is borrowed from an
undeclared attribute. -/
theorem segmentedPortsVerdict_of_undeclared {oracle : Oracle}
    {schema : OpSchema} {segmentName : String}
    {slots : List PortSlot} {terms : List (Option Term)}
    {op : Operation}
    (h : segmentName ∉ schema.inherentAttrs.map AttrSlot.name) :
    segmentedPortsVerdict oracle schema segmentName slots terms op =
      portsVerdict oracle slots terms := by
  simp [segmentedPortsVerdict, h]

/-- Declared segment sizes decide a scalar-operand form: the scalar
binds to the input slot and the shaped value to the output slot, so
satisfaction accepts where count quantification splits. The same
instance without the declared segment slot stays `unknown`. -/
private def scalarOperandSchema (segmented : Bool) : OpSchema where
  operands :=
    [⟨"inputs", .variadic, .top⟩,
     ⟨"outputs", .variadic,
       .check (.isaClass "::mlir::ShapedType") (.var 0)⟩]
  results := []
  properties := []
  inherentAttrs :=
    if segmented then
      [⟨"operandSegmentSizes",
        ⟨false, none⟩, .top⟩]
    else []
  regions := []
  successors := []
  formula := .top

private def scalarOperandOp : Operation where
  decl := ⟨"example", "fill"⟩
  operands := [0, 1]
  results := []
  properties := []
  inherentAttrs :=
    [("operandSegmentSizes",
      .ctor .attr denseI32ArrayId [.int 1, .int 1])]
  discardableAttrs := []
  successors := []
  regions := []

private def scalarOperandTypes : List (Option Term) :=
  [some (.ctor .type ⟨"builtin", "f32"⟩ []),
   some (.ctor .type ⟨"builtin", "tensor"⟩
     [.ctor .type ⟨"builtin", "shape"⟩ [.int 4],
      .ctor .type ⟨"builtin", "f32"⟩ []])]

#guard segmentedPortsVerdict (fun _ => .unknown)
    (scalarOperandSchema true) "operandSegmentSizes"
    (scalarOperandSchema true).operands scalarOperandTypes
    scalarOperandOp = .accept
#guard segmentedPortsVerdict (fun _ => .unknown)
    (scalarOperandSchema false) "operandSegmentSizes"
    (scalarOperandSchema false).operands scalarOperandTypes
    scalarOperandOp = .unknown

/-- Attribute-value satisfaction by name. Duplicate declared names
make binding ambiguous, hence `unknown`, mirroring presence
conformance; a present name with no declared slot rejects, since no
constraint governs it and accepting it would drop it silently.
Absent slots check nothing here; presence is conformance. -/
def attrValuesVerdict (oracle : Oracle) (slots : List AttrSlot)
    (present : List (String × Term)) : Verdict :=
  if ¬ (slots.map AttrSlot.name).Nodup then .unknown
  else allVerdict (present.map (fun p =>
    match slots.find? (fun s => s.name = p.1) with
    | none => .reject
    | some slot => termVerdict oracle slot.constraint p.2))

theorem attrValuesVerdict_duplicate_declared {oracle : Oracle}
    {slots : List AttrSlot} {present : List (String × Term)}
    (h : ¬ (slots.map AttrSlot.name).Nodup) :
    attrValuesVerdict oracle slots present = .unknown := by
  simp [attrValuesVerdict, h]

theorem attrValuesVerdict_absent {oracle : Oracle}
    {slots : List AttrSlot}
    (h : (slots.map AttrSlot.name).Nodup) :
    attrValuesVerdict oracle slots [] = .accept := by
  simp [attrValuesVerdict, h, allVerdict]

/-- A constraint over an object no term denotes — a region, a
successor, the whole operation — evaluates with no variable bound.
Constant structure decides; self equalities stay `unknown`; opaque
leaves are the oracle's. -/
def objectVerdict (oracle : Oracle) (constraint : Formula) :
    Verdict :=
  constraint.eval (fun _ => none) oracle

theorem objectVerdict_top (oracle : Oracle) :
    objectVerdict oracle .top = .accept := rfl

theorem objectVerdict_bot (oracle : Oracle) :
    objectVerdict oracle .bot = .reject := rfl

/-- A self equality over a region or successor is `unknown`: the
kernel has no term for the bound object, so the equality is neither
satisfied nor violated by fiat. -/
theorem objectVerdict_eq_self_unknown {oracle : Oracle}
    {expected : Term} :
    objectVerdict oracle (.eq (.var selfVar) expected) =
      .unknown := by
  simp [objectVerdict, Formula.eval, Term.subst, Term.isGround]

/-- Region-slot constraint satisfaction over every feasible binding.
Block counts and kind agreement are separate conformance components;
this is the constraint formula each bound region must satisfy. -/
def regionsVerdict (oracle : Oracle) (slots : List RegionSlot)
    (regions : List Region) : Verdict :=
  bindingsVerdict (slotBindingVerdicts RegionSlot.arity
    (fun slot _ => objectVerdict oracle slot.constraint) slots regions)

/-- Successor-slot constraint satisfaction over every feasible
binding, under the same discipline as regions. -/
def successorsVerdict (oracle : Oracle)
    (slots : List SuccessorSlot)
    (successors : List (BlockId × List ValueId)) : Verdict :=
  bindingsVerdict (slotBindingVerdicts SuccessorSlot.arity
    (fun slot _ => objectVerdict oracle slot.constraint)
    slots successors)

/-- Constraint satisfaction of one operation instance against its
schema: operand types from the typed-definition list, result types
and attribute values from the instance, region and successor
constraints as object formulas, and the whole-operation schema
formula. No component is silently skipped. -/
def opVerdict (oracle : Oracle) (types : List (ValueId × Term))
    (schema : OpSchema) (op : Operation) : Verdict :=
  allVerdict
    [segmentedPortsVerdict oracle schema "operandSegmentSizes"
       schema.operands (op.operands.map (Typing.typeOf? types)) op,
     segmentedPortsVerdict oracle schema "resultSegmentSizes"
       schema.results (op.results.map (fun p => some p.2)) op,
     attrValuesVerdict oracle schema.properties op.properties,
     attrValuesVerdict oracle schema.inherentAttrs op.inherentAttrs,
     regionsVerdict oracle schema.regions op.regions,
     successorsVerdict oracle schema.successors op.successors,
     objectVerdict oracle schema.formula]

/-- Acceptance decomposes: every slot kind and the schema formula
accept, and those components together are sufficient. No component
borrows acceptance from another. -/
theorem opVerdict_accept_iff {oracle : Oracle}
    {types : List (ValueId × Term)} {schema : OpSchema}
    {op : Operation} :
    opVerdict oracle types schema op = .accept ↔
      segmentedPortsVerdict oracle schema "operandSegmentSizes"
          schema.operands (op.operands.map (Typing.typeOf? types))
          op = .accept ∧
        segmentedPortsVerdict oracle schema "resultSegmentSizes"
          schema.results (op.results.map (fun p => some p.2)) op =
          .accept ∧
        attrValuesVerdict oracle schema.properties op.properties =
          .accept ∧
        attrValuesVerdict oracle schema.inherentAttrs
          op.inherentAttrs = .accept ∧
        regionsVerdict oracle schema.regions op.regions = .accept ∧
        successorsVerdict oracle schema.successors op.successors =
          .accept ∧
        objectVerdict oracle schema.formula = .accept := by
  unfold opVerdict
  rw [allVerdict_accept_iff]
  constructor
  · intro h
    exact ⟨h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp),
      h _ (by simp), h _ (by simp), h _ (by simp)⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩ v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7

/-- Rejection decomposes likewise: some slot kind or the schema
formula rejects, and any one such rejection is sufficient. -/
theorem opVerdict_reject_iff {oracle : Oracle}
    {types : List (ValueId × Term)} {schema : OpSchema}
    {op : Operation} :
    opVerdict oracle types schema op = .reject ↔
      segmentedPortsVerdict oracle schema "operandSegmentSizes"
          schema.operands (op.operands.map (Typing.typeOf? types))
          op = .reject ∨
        segmentedPortsVerdict oracle schema "resultSegmentSizes"
          schema.results (op.results.map (fun p => some p.2)) op =
          .reject ∨
        attrValuesVerdict oracle schema.properties op.properties =
          .reject ∨
        attrValuesVerdict oracle schema.inherentAttrs
          op.inherentAttrs = .reject ∨
        regionsVerdict oracle schema.regions op.regions = .reject ∨
        successorsVerdict oracle schema.successors op.successors =
          .reject ∨
        objectVerdict oracle schema.formula = .reject := by
  unfold opVerdict
  rw [allVerdict_reject_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (h | h | h | h | h | h | h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr (Or.inl h.symm))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h.symm)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.symm))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.symm)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h.symm)))))
  · rintro (h | h | h | h | h | h | h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr (Or.inl h.symm))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h.symm)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.symm))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.symm)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h.symm)))))

/-- A rejected component rejects the operation's satisfaction,
whatever the remaining components say. -/
theorem opVerdict_reject_of_mem {oracle : Oracle}
    {types : List (ValueId × Term)} {schema : OpSchema}
    {op : Operation} {v : Verdict}
    (hmem : v ∈ [segmentedPortsVerdict oracle schema
        "operandSegmentSizes" schema.operands
        (op.operands.map (Typing.typeOf? types)) op,
      segmentedPortsVerdict oracle schema "resultSegmentSizes"
        schema.results (op.results.map (fun p => some p.2)) op,
      attrValuesVerdict oracle schema.properties op.properties,
      attrValuesVerdict oracle schema.inherentAttrs op.inherentAttrs,
      regionsVerdict oracle schema.regions op.regions,
      successorsVerdict oracle schema.successors op.successors,
      objectVerdict oracle schema.formula])
    (h : v = .reject) :
    opVerdict oracle types schema op = .reject :=
  allVerdict_reject_of_mem hmem h

/-- The schema-instance judgment: structural conformance, region-kind
agreement, and constraint satisfaction of one operation instance
against one schema, conjoined three-valuedly. This is the single
authority for what an instance owes its schema; graph well-formedness
and definition use sites compose this judgment rather than
recombining its components, so no component can be dropped by one
caller and kept by another. Identity, environment resolution, trait
obligations, dominance, and mechanism summaries are not components:
they are judgments about the instance in context, not about the
instance against its schema. -/
def instanceVerdictWith (knownDiscardable : List String)
    (oracle : Oracle) (types : List (ValueId × Term))
    (schema : OpSchema) (op : Operation) : Verdict :=
  allVerdict
    [conformanceVerdictWith knownDiscardable schema op,
     regionKindsVerdict schema.regions op.regions,
     opVerdict oracle types schema op]

/-- Instance judgment with no caller-checked discardable
attributes. A caller that checks a discardable attribute by value
uses `instanceVerdictWith` and conjoins that check itself; naming
the attribute here without the check would borrow acceptance. -/
def instanceVerdict (oracle : Oracle) (types : List (ValueId × Term))
    (schema : OpSchema) (op : Operation) : Verdict :=
  instanceVerdictWith [] oracle types schema op

/-- Instance acceptance decomposes into conformance, region-kind
agreement, and satisfaction, and those three together suffice. -/
theorem instanceVerdict_accept_iff {oracle : Oracle}
    {types : List (ValueId × Term)} {schema : OpSchema}
    {op : Operation} :
    instanceVerdict oracle types schema op = .accept ↔
      conformanceVerdict schema op = .accept ∧
        regionKindsVerdict schema.regions op.regions = .accept ∧
        opVerdict oracle types schema op = .accept := by
  unfold instanceVerdict instanceVerdictWith conformanceVerdict
  rw [allVerdict_accept_iff]
  constructor
  · intro h
    exact ⟨h _ (by simp), h _ (by simp), h _ (by simp)⟩
  · rintro ⟨h1, h2, h3⟩ v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3

theorem instanceVerdictWith_accept_iff
    {knownDiscardable : List String} {oracle : Oracle}
    {types : List (ValueId × Term)} {schema : OpSchema}
    {op : Operation} :
    instanceVerdictWith knownDiscardable oracle types schema op =
        .accept ↔
      conformanceVerdictWith knownDiscardable schema op = .accept ∧
        regionKindsVerdict schema.regions op.regions = .accept ∧
        opVerdict oracle types schema op = .accept := by
  unfold instanceVerdictWith
  rw [allVerdict_accept_iff]
  constructor
  · intro h
    exact ⟨h _ (by simp), h _ (by simp), h _ (by simp)⟩
  · rintro ⟨h1, h2, h3⟩ v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3

/-- Instance rejection is rejection of at least one component, and
any one component rejection rejects the instance. -/
theorem instanceVerdict_reject_iff {oracle : Oracle}
    {types : List (ValueId × Term)} {schema : OpSchema}
    {op : Operation} :
    instanceVerdict oracle types schema op = .reject ↔
      conformanceVerdict schema op = .reject ∨
        regionKindsVerdict schema.regions op.regions = .reject ∨
        opVerdict oracle types schema op = .reject := by
  unfold instanceVerdict instanceVerdictWith conformanceVerdict
  rw [allVerdict_reject_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h.symm)
  · rintro (h | h | h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h.symm)

/-- Rejected constraint satisfaction rejects the instance under any
caller-checked discardable set: conformance accounting for a
discardable name does not outvote a violated slot constraint. -/
theorem instanceVerdictWith_reject_of_opVerdict
    {knownDiscardable : List String} {oracle : Oracle}
    {types : List (ValueId × Term)} {schema : OpSchema}
    {op : Operation}
    (h : opVerdict oracle types schema op = .reject) :
    instanceVerdictWith knownDiscardable oracle types schema op =
      .reject := by
  unfold instanceVerdictWith
  exact allVerdict_reject_of_mem (by simp) h

/-- A constant-false schema formula rejects every instance: the
whole-operation obligation alone decides, whatever the slots say. -/
theorem instanceVerdict_reject_of_formula_bot {oracle : Oracle}
    {types : List (ValueId × Term)} {schema : OpSchema}
    {op : Operation} (h : schema.formula = .bot) :
    instanceVerdict oracle types schema op = .reject :=
  instanceVerdict_reject_iff.mpr (Or.inr (Or.inr
    (opVerdict_reject_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (by simp [objectVerdict, h,
        Formula.eval]))))))))))

/-! Specification examples: binding quantification and unknown. -/

private def indexType : Term := .ctor .type ⟨"builtin", "index"⟩ []

private def i32Type : Term := .ctor .type ⟨"builtin", "i32"⟩ []

private def eqSlot (name : String) (arity : SlotArity)
    (expected : Term) : PortSlot :=
  ⟨name, arity, .eq (.var selfVar) expected⟩

private def unknownOracle : Oracle := fun _ => .unknown

/-- A variadic slot's constraint applies to each value it expands to:
one mismatching element rejects. -/
example :
    portsVerdict unknownOracle [eqSlot "xs" .variadic i32Type]
      [some i32Type, some indexType] = .reject := by
  simp [portsVerdict, slotBindingVerdicts, bindingsVerdict, Verdict.unanimous,
    portCheck, termVerdict, Formula.eval, selfEnv, selfVar,
    Term.subst, eqSlot, i32Type, indexType, allVerdict, Verdict.and,
    Term.isGround, Term.beq, Term.beqList, List.range_succ]

example :
    portsVerdict unknownOracle [eqSlot "xs" .variadic i32Type]
      [some i32Type, some i32Type] = .accept := by
  simp [portsVerdict, slotBindingVerdicts, bindingsVerdict, Verdict.unanimous,
    portCheck, termVerdict, Formula.eval, selfEnv, selfVar,
    Term.subst, eqSlot, i32Type, allVerdict, Verdict.and,
    Term.isGround, Term.beq, Term.beqList, List.range_succ]

/-- Two optional slots sharing one value: the binding that assigns it
to the first slot accepts and the binding that assigns it to the
second rejects, so satisfaction is `unknown`. Positional pairing
would manufacture one of the two verdicts. -/
example :
    portsVerdict unknownOracle
      [eqSlot "a" .optional i32Type, eqSlot "b" .optional indexType]
      [some i32Type] = .unknown := by
  simp [portsVerdict, slotBindingVerdicts, bindingsVerdict, Verdict.unanimous,
    portCheck, termVerdict, Formula.eval, selfEnv, selfVar,
    Term.subst, eqSlot, i32Type, indexType, allVerdict, Verdict.and,
    Term.isGround, Term.beq, Term.beqList]

/-- An operand with no carried type is `unknown` even under a
constant-true constraint: no type, no satisfaction claim. -/
example :
    portsVerdict unknownOracle [⟨"x", .single, .top⟩] [none] =
      .unknown := by
  simp [portsVerdict, slotBindingVerdicts, bindingsVerdict, Verdict.unanimous,
    portCheck, Verdict.and]

/-- An opaque slot constraint the oracle cannot decide is `unknown`,
not accepted and not rejected. -/
example :
    portsVerdict unknownOracle
      [⟨"x", .single,
        .opaque ⟨"AnyType:cpred", [.operand 0, .wholeOp],
          "Constraints.td"⟩⟩]
      [some i32Type] = .unknown := by
  simp [portsVerdict, slotBindingVerdicts, bindingsVerdict, Verdict.unanimous,
    portCheck, termVerdict, Formula.eval, unknownOracle, Verdict.and]

/-- Attribute values are checked by name: a mismatching value
rejects, and an undeclared present name rejects rather than being
dropped. -/
example :
    attrValuesVerdict unknownOracle
      [⟨"predicate", ⟨false, none⟩, .eq (.var selfVar) i32Type⟩]
      [("predicate", indexType)] = .reject := by
  simp [attrValuesVerdict, termVerdict, Formula.eval, selfEnv,
    selfVar, Term.subst, i32Type, indexType, allVerdict, Verdict.and,
    Term.isGround, Term.beq, Term.beqList]

example :
    attrValuesVerdict unknownOracle
      [⟨"predicate", ⟨false, none⟩, .top⟩]
      [("other", indexType)] = .reject := by
  simp [attrValuesVerdict, allVerdict, Verdict.and]

/-- A region constraint that is not constant structure stays
`unknown`: no term denotes the bound region. -/
example :
    regionsVerdict unknownOracle
      [⟨"body", .single, .ssacfg, .unconstrained,
        .eq (.var selfVar) i32Type⟩]
      [⟨.ssacfg, []⟩] = .unknown := by
  simp [regionsVerdict, slotBindingVerdicts, bindingsVerdict, Verdict.unanimous,
    objectVerdict, Formula.eval, Term.subst, Term.isGround, selfVar,
    i32Type, Verdict.and]

#print axioms termVerdict_eq_self_accept
#print axioms termVerdict_eq_self_reject
#print axioms termVerdict_eq_free_unknown
#print axioms termVerdict_opaque_unknown_ne_accept
#print axioms portsVerdict_single
#print axioms attrValuesVerdict_duplicate_declared
#print axioms objectVerdict_eq_self_unknown
#print axioms opVerdict_accept_iff
#print axioms opVerdict_reject_iff
#print axioms opVerdict_reject_of_mem
#print axioms instanceVerdict_accept_iff
#print axioms instanceVerdict_reject_iff
#print axioms instanceVerdict_reject_of_formula_bot

end Satisfaction

end Essence
