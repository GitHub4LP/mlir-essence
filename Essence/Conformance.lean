import Essence.Graph

/-!
# Schema conformance and captures

An operation instance conforms to its declaration when its slot counts
bind to the declared arities. Constraint-formula satisfaction is a
separate judgment over an assignment; conformance here is structural.
Count feasibility and binding determinacy are distinct: a count may be
feasible under several bindings (two optional slots sharing one value,
two variadic slots sharing a run), and then which constraint governs
which value is not determined by counts alone, so the verdict is
`unknown`, not a guessed binding. Variadic region and successor slots
expand to zero or more instances (`VariadicRegion` / `VariadicSuccessor`
in `OpBase.td`), so region and successor counts go through the same
judgment as operand and result counts rather than exact length equality.
Variadic-of-variadic slots depend on segment attributes, so a feasible
count involving one is `unknown` until segment values are supplied —
but an infeasible count still rejects.

Attribute presence is a named-slot judgment, not a count. The two ODS
presence axes are independent (`CommonAttrConstraints.td`):
`DefaultValuedAttr` records a default without setting `isOptional`, yet
absence is permitted and the accessor supplies the default;
`OptionalAttr` permits absence with no default. A slot is therefore
required only when neither axis permits absence. Discardable attributes
are an open channel verified by their owning dialect
(`Dialect::verifyOperationAttribute`, called from `Verifier.cpp`), an
opaque hook: a nonempty discardable set is `unknown`, never accepted on
presence alone. Properties storage and the inherent-attribute channel
are two storage forms of one semantic classification (LangRef,
Properties and Attributes): inherent attributes live in properties
storage when adopted and in the top-level dictionary otherwise. The
name discipline therefore applies to both forms — a declared inherent
name carrying a dialect prefix is a declaration defect, since such an
entry would be classified discardable, never inherent — and the three
instance channels share one name space, so a name claimed by two of
them rejects. A name declared in both storage forms is likewise a
declaration defect: which form binds the instance value is ambiguous,
so conformance is `unknown`, mirroring duplicate declared names within
one channel.

Captures of a region are SSA uses not defined inside it. Isolation from
above is the judgment that captures are empty; whether an op requires
isolation is a mechanism declaration, not a structural fact.

Two structural trait families constrain slot binding beyond counts.
`AttrSizedOperandSegments` / `AttrSizedResultSegments` name an inherent
dense-i32-array attribute whose elements size each declared slot
(`OpBase.td`; the trait verifier in `Operation.cpp` checks presence,
non-negativity, and that the elements sum to the actual count). Essence
also checks one element per declared slot, as the declaration states;
without a declaration that length is `unknown`, not assumed.
`SameVariadicOperandSize` / `SameVariadicResultSize` require every
variadic slot to bind the same number of values; the declaration states
the requirement while generated verification is marked TODO upstream
(`OpBase.td`), so enforcing it here is a recorded remedy. Both judgments
keep binding determinacy: a feasible binding that counts and the trait
together still leave ambiguous is `unknown`.

Region block-count bounds (`SizedRegion` and its `Min` / `Max` variants
in `OpBase.td`) and region-kind agreement are per-region checks under a
slot binding, and counts do not always determine that binding (an
optional slot beside a variadic one, two variadic slots). Positional
pairing would then manufacture rejections and borrow acceptances, so
both judgments quantify over every feasible binding: acceptance
requires every binding to accept, rejection requires every binding to
reject, and a split between bindings is `unknown`. A variadic slot's
check applies to each region it expands to; an absent optional slot
checks nothing.
-/

namespace Essence

/-- Does an actual count satisfy a declared slot arity? Segment-sized
slots are undecidable from counts alone. -/
def arityVerdict : SlotArity → Nat → Verdict
  | .single, 1 => .accept
  | .single, _ => .reject
  | .optional, 0 => .accept
  | .optional, 1 => .accept
  | .optional, _ => .reject
  | .variadic, _ => .accept
  | .variadicOfVariadic _, _ => .unknown

theorem arityVerdict_single_accept {n : Nat}
    (h : arityVerdict .single n = .accept) : n = 1 := by
  cases n with
  | zero => simp [arityVerdict] at h
  | succ n => cases n with
    | zero => rfl
    | succ n => simp [arityVerdict] at h

/-- Number of ways an actual count binds to declared arities in order:
`single` consumes one, `optional` zero or one, `variadic` any run.
A variadic-of-variadic slot is counted as a run for feasibility only;
its segment attribute, not the count, determines the binding, which
`countVerdict` records as unknown. This is the judgment definition,
not a solver: engines may compute it however they prove equivalent. -/
def countAssignments : List SlotArity → Nat → Nat
  | [], 0 => 1
  | [], _ + 1 => 0
  | .single :: _, 0 => 0
  | .single :: rest, n + 1 => countAssignments rest n
  | .optional :: rest, 0 => countAssignments rest 0
  | .optional :: rest, n + 1 =>
      countAssignments rest (n + 1) + countAssignments rest n
  | .variadic :: rest, n =>
      (List.range (n + 1)).foldl
        (fun acc k => acc + countAssignments rest (n - k)) 0
  | .variadicOfVariadic _ :: rest, n =>
      (List.range (n + 1)).foldl
        (fun acc k => acc + countAssignments rest (n - k)) 0

/-- Whether any declared slot is segment-sized. -/
def hasSegmentSlot (arities : List SlotArity) : Bool :=
  arities.any (fun a => a matches .variadicOfVariadic _)

/-- Count-binding verdict: no assignment rejects; exactly one assignment
with no segment-sized slot accepts; several assignments, or a feasible
count whose binding a segment attribute must determine, is unknown.
Accept therefore means the binding is determined by counts alone, which
is what later per-slot constraint checking may rely on. -/
def countVerdict (arities : List SlotArity) (actual : Nat) : Verdict :=
  if countAssignments arities actual = 0 then .reject
  else if hasSegmentSlot arities then .unknown
  else if countAssignments arities actual = 1 then .accept
  else .unknown

theorem countVerdict_reject_iff {arities : List SlotArity} {actual : Nat} :
    countVerdict arities actual = .reject ↔
      countAssignments arities actual = 0 := by
  unfold countVerdict
  by_cases h0 : countAssignments arities actual = 0
  · simp [h0]
  · by_cases hseg : hasSegmentSlot arities
    · simp [h0, hseg]
    · by_cases h1 : countAssignments arities actual = 1 <;> simp [h0, hseg, h1]

theorem countVerdict_accept_iff {arities : List SlotArity} {actual : Nat} :
    countVerdict arities actual = .accept ↔
      countAssignments arities actual = 1 ∧
        hasSegmentSlot arities = false := by
  unfold countVerdict
  split
  · simp_all
  · split
    · simp_all
    · split <;> simp_all

/-- A feasible count over a segment-sized slot is unknown, never
accepted on counts alone; an infeasible one still rejects. -/
theorem countVerdict_segment_unknown {arities : List SlotArity}
    {actual : Nat} (hseg : hasSegmentSlot arities = true)
    (hfeasible : countAssignments arities actual ≠ 0) :
    countVerdict arities actual = .unknown := by
  unfold countVerdict
  simp [hseg, hfeasible]

/-- Kernel encoding identity of the builtin dense i32 array attribute
that carries segment sizes. Other term forms are not segment sizes. -/
def denseI32ArrayId : CtorId := ⟨"builtin", "DenseI32Array"⟩

/-- Integer parameters of a term list, when every parameter is an
integer literal. -/
def intParams? : List Term → Option (List Int)
  | [] => some []
  | .int n :: rest => (intParams? rest).map (n :: ·)
  | _ :: _ => none

/-- Decode a segment-size attribute value. Only the dense i32 array
encoding decodes; a differently shaped ground term is a wrong-typed
attribute, not an unknown one. -/
def segmentSizes? : Term → Option (List Int)
  | .ctor .attr id params =>
      if id = denseI32ArrayId then intParams? params else none
  | _ => none

/-- Segment-size verdict for one named inherent attribute against the
actual operand or result count. `declared` is the number of declared
slots the sizes must cover, when a declaration is known. Missing,
duplicated, wrong-typed, negative, sum-mismatched, or wrong-length
sizes reject, matching the official trait verifier plus the declared
one-element-per-slot requirement. A non-ground value is `unknown`: its
sizes are not yet determined, so nothing is guessed. -/
def segmentSizesVerdict (inherent : List (String × Term)) (name : String)
    (declared : Option Nat) (actual : Nat) : Verdict :=
  match inherent.filter (fun p => p.1 = name) with
  | [] => .reject
  | [(_, term)] =>
      if !term.isGround then .unknown
      else match segmentSizes? term with
        | none => .reject
        | some sizes =>
            if sizes.any (· < 0) then .reject
            else if sizes.sum ≠ (actual : Int) then .reject
            else match declared with
              | none => .unknown
              | some n => if sizes.length = n then .accept else .reject
  | _ :: _ :: _ => .reject

/-- A missing segment-size attribute rejects: the trait requires it. -/
theorem segmentSizesVerdict_missing {inherent : List (String × Term)}
    {name : String} {declared : Option Nat} {actual : Nat}
    (h : inherent.filter (fun p => p.1 = name) = []) :
    segmentSizesVerdict inherent name declared actual = .reject := by
  simp [segmentSizesVerdict, h]

/-- Sizes summing to a different count reject, whatever the declared
slot count says. -/
theorem segmentSizesVerdict_reject_of_sum
    {inherent : List (String × Term)} {name : String}
    {declared : Option Nat} {actual : Nat} {term : Term}
    {sizes : List Int}
    (hfilter : inherent.filter (fun p => p.1 = name) = [(name, term)])
    (hground : term.isGround = true)
    (hdecode : segmentSizes? term = some sizes)
    (hsum : sizes.sum ≠ (actual : Int)) :
    segmentSizesVerdict inherent name declared actual = .reject := by
  unfold segmentSizesVerdict
  rw [hfilter]
  simp only [hground, Bool.not_true, Bool.false_eq_true, if_false]
  rw [hdecode]
  by_cases hneg : sizes.any (· < 0) = true <;> simp [hneg, hsum]

/-- Acceptance is exactly the conjunction of the checks: one ground
dense-i32-array entry, non-negative sizes summing to the actual count,
and one size per declared slot. -/
theorem segmentSizesVerdict_accept
    {inherent : List (String × Term)} {name : String} {actual : Nat}
    {term : Term} {sizes : List Int}
    (hfilter : inherent.filter (fun p => p.1 = name) = [(name, term)])
    (hground : term.isGround = true)
    (hdecode : segmentSizes? term = some sizes)
    (hnonneg : sizes.any (· < 0) = false)
    (hsum : sizes.sum = (actual : Int)) :
    segmentSizesVerdict inherent name (some sizes.length) actual =
      .accept := by
  unfold segmentSizesVerdict
  rw [hfilter]
  simp [hground, hdecode, hnonneg, hsum]

/-- Whether one segment size can bind one declared slot: a single
slot takes exactly one value, an optional slot at most one, and a
variadic or variadic-of-variadic slot any run. -/
def segmentSizeFits : SlotArity → Int → Bool
  | .single, n => n = 1
  | .optional, n => n = 0 || n = 1
  | .variadic, n => 0 ≤ n
  | .variadicOfVariadic _, n => 0 ≤ n

/-- Binding verdict when segment sizes determine the binding: one
size per declared slot, every size fitting its slot, summing to the
actual count. This is what `AttrSizedOperandSegments` /
`AttrSizedResultSegments` declare; counts alone leave two variadic
slots ambiguous, but the sizes the instance carries do not. A size
that does not fit its slot rejects rather than re-binding. -/
def segmentBindingVerdict (arities : List SlotArity)
    (sizes : List Int) (actual : Nat) : Verdict :=
  if sizes.length ≠ arities.length then .reject
  else if sizes.sum ≠ (actual : Int) then .reject
  else if (arities.zip sizes).all
      (fun p => segmentSizeFits p.1 p.2) then .accept
  else .reject

theorem segmentBindingVerdict_accept {arities : List SlotArity}
    {sizes : List Int} {actual : Nat}
    (hlen : sizes.length = arities.length)
    (hsum : sizes.sum = (actual : Int))
    (hfit : (arities.zip sizes).all
      (fun p => segmentSizeFits p.1 p.2) = true) :
    segmentBindingVerdict arities sizes actual = .accept := by
  simp [segmentBindingVerdict, hlen, hsum, hfit]

theorem segmentBindingVerdict_reject_of_sum
    {arities : List SlotArity} {sizes : List Int} {actual : Nat}
    (hlen : sizes.length = arities.length)
    (hsum : sizes.sum ≠ (actual : Int)) :
    segmentBindingVerdict arities sizes actual = .reject := by
  simp [segmentBindingVerdict, hlen, hsum]

/-- Count-binding verdict for operands or results under a schema.
When the schema declares the segment-size slot the trait generates
(`operandSegmentSizes` / `resultSegmentSizes`), the sizes the
instance carries determine the binding and are judged as such; a
missing, duplicated, or undecodable size attribute rejects, and a
non-ground one is `unknown`. Without the declared slot the count
alone decides, exactly as `countVerdict`: an undeclared size
attribute in some other channel determines nothing here. -/
def segmentedCountVerdict (schema : OpSchema) (segmentName : String)
    (arities : List SlotArity) (actual : Nat)
    (op : Operation) : Verdict :=
  if segmentName ∉ schema.inherentAttrs.map AttrSlot.name then
    countVerdict arities actual
  else match op.inherentAttrs.filter (fun p => p.1 = segmentName) with
    | [] => .reject
    | [(_, term)] =>
        if !term.isGround then .unknown
        else match segmentSizes? term with
          | none => .reject
          | some sizes => segmentBindingVerdict arities sizes actual
    | _ :: _ :: _ => .reject

/-- Without the declared segment slot, the segmented verdict is the
count verdict: no binding is borrowed from an undeclared attribute. -/
theorem segmentedCountVerdict_of_undeclared {schema : OpSchema}
    {segmentName : String} {arities : List SlotArity}
    {actual : Nat} {op : Operation}
    (h : segmentName ∉ schema.inherentAttrs.map AttrSlot.name) :
    segmentedCountVerdict schema segmentName arities actual op =
      countVerdict arities actual := by
  simp [segmentedCountVerdict, h]

theorem intParams?_map_int (sizes : List Int) :
    intParams? (sizes.map Term.int) = some sizes := by
  induction sizes with
  | nil => rfl
  | cons n rest ih => simp [intParams?, ih]

/-- Two variadic slots bind determinately once declared segment
sizes are carried: the sizes, not a guessed split, decide. -/
theorem segmentedCountVerdict_two_variadic {schema : OpSchema}
    {op : Operation} {sizes : List Int}
    (hslot : "operandSegmentSizes" ∈
      schema.inherentAttrs.map AttrSlot.name)
    (hfilter : op.inherentAttrs.filter
        (fun p => p.1 = "operandSegmentSizes") =
      [("operandSegmentSizes",
        .ctor .attr denseI32ArrayId (sizes.map Term.int))])
    (hlen : sizes.length = 2)
    (hsum : sizes.sum = (op.operands.length : Int))
    (hnonneg : sizes.all (fun n => 0 ≤ n) = true) :
    segmentedCountVerdict schema "operandSegmentSizes"
        [.variadic, .variadic] op.operands.length op = .accept := by
  unfold segmentedCountVerdict
  rw [if_neg (by simpa using hslot), hfilter]
  simp only [Term.isGround, List.all_map, Function.comp_def]
  rw [if_neg (by simp)]
  have hdecode : segmentSizes?
      (.ctor .attr denseI32ArrayId (sizes.map Term.int)) =
      some sizes := by
    simp [segmentSizes?, denseI32ArrayId, intParams?_map_int]
  rw [hdecode]
  apply segmentBindingVerdict_accept hlen hsum
  cases sizes with
  | nil => simp at hlen
  | cons a rest =>
    cases rest with
    | nil => simp at hlen
    | cons b rest =>
      cases rest with
      | nil =>
        simp only [List.all_cons, List.all_nil, Bool.and_true] at hnonneg
        simp [segmentSizeFits, hnonneg]
      | cons c rest => simp at hlen

/-- Number of ways an actual count binds when every variadic slot binds
exactly the common size `k`. A segment-sized slot is counted as a run
for feasibility only; `sameVariadicVerdict` never accepts through it. -/
def countEqualVariadicAssignments : List SlotArity → Nat → Nat → Nat
  | [], _, 0 => 1
  | [], _, _ + 1 => 0
  | .single :: _, _, 0 => 0
  | .single :: rest, k, n + 1 => countEqualVariadicAssignments rest k n
  | .optional :: rest, k, 0 => countEqualVariadicAssignments rest k 0
  | .optional :: rest, k, n + 1 =>
      countEqualVariadicAssignments rest k (n + 1) +
        countEqualVariadicAssignments rest k n
  | .variadic :: rest, k, n =>
      if k ≤ n then countEqualVariadicAssignments rest k (n - k) else 0
  | .variadicOfVariadic _ :: rest, k, n =>
      (List.range (n + 1)).foldl
        (fun acc j => acc + countEqualVariadicAssignments rest k (n - j)) 0

/-- Number of bindings in which all variadic slots share one size,
summed over that size. With at least one variadic slot, distinct sizes
are distinct bindings; with none, the size is meaningless and this count
is not used. -/
def equalVariadicAssignments (arities : List SlotArity) (actual : Nat) :
    Nat :=
  (List.range (actual + 1)).foldl
    (fun acc k => acc + countEqualVariadicAssignments arities k actual) 0

/-- Whether any declared slot is variadic. -/
def hasVariadicSlot (arities : List SlotArity) : Bool :=
  arities.any (fun a => a matches .variadic)

/-- Same-variadic-size verdict: an infeasible count rejects; a feasible
count with a segment-sized slot is `unknown`; with no variadic slot the
requirement is vacuous once feasible; otherwise exactly one equal-size
binding accepts, none rejects, and several are `unknown` because which
values each slot governs is still undetermined. -/
def sameVariadicVerdict (arities : List SlotArity) (actual : Nat) :
    Verdict :=
  if countAssignments arities actual = 0 then .reject
  else if hasSegmentSlot arities then .unknown
  else if !hasVariadicSlot arities then .accept
  else if equalVariadicAssignments arities actual = 0 then .reject
  else if equalVariadicAssignments arities actual = 1 then .accept
  else .unknown

/-- A feasible count with no equal-size binding rejects: the trait
rules out every binding counts alone would allow. -/
theorem sameVariadicVerdict_reject_of_no_equal
    {arities : List SlotArity} {actual : Nat}
    (hfeasible : countAssignments arities actual ≠ 0)
    (hsegment : hasSegmentSlot arities = false)
    (hvariadic : hasVariadicSlot arities = true)
    (hequal : equalVariadicAssignments arities actual = 0) :
    sameVariadicVerdict arities actual = .reject := by
  simp [sameVariadicVerdict, hfeasible, hsegment, hvariadic, hequal]

/-- Acceptance never comes from an infeasible count or through a
segment-sized slot, and with a variadic slot present it means the
equal-size binding is unique. -/
theorem sameVariadicVerdict_accept {arities : List SlotArity}
    {actual : Nat} (h : sameVariadicVerdict arities actual = .accept) :
    countAssignments arities actual ≠ 0 ∧
    hasSegmentSlot arities = false ∧
    (hasVariadicSlot arities = false ∨
      equalVariadicAssignments arities actual = 1) := by
  unfold sameVariadicVerdict at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp_all
      · split at h
        · simp at h
        · split at h
          · simp_all
          · simp at h

/-- Combined verdict of a list of slot checks. -/
def allVerdict : List Verdict → Verdict
  | [] => .accept
  | v :: vs => Verdict.and v (allVerdict vs)

theorem allVerdict_accept_iff {vs : List Verdict} :
    allVerdict vs = .accept ↔ ∀ v ∈ vs, v = .accept := by
  induction vs with
  | nil => simp [allVerdict]
  | cons v vs ih =>
      simp only [allVerdict, Verdict.and_accept_iff, ih, List.mem_cons,
        forall_eq_or_imp]

/-- A definite rejection inside a verdict list rejects the conjunction,
whatever the remaining verdicts are. -/
theorem allVerdict_reject_of_mem {vs : List Verdict} {v : Verdict}
    (hmem : v ∈ vs) (h : v = .reject) : allVerdict vs = .reject := by
  induction vs with
  | nil => simp at hmem
  | cons w ws ih =>
      rw [List.mem_cons] at hmem
      cases hmem with
      | inl hmem => subst hmem; subst h; rfl
      | inr hmem =>
          have := ih hmem
          cases w <;> simp [allVerdict, Verdict.and, this]

/-- Rejection of a verdict conjunction is exactly rejection of one
component: Kleene conjunction neither manufactures rejection from
unknowns nor hides a definite one. -/
theorem allVerdict_reject_iff {vs : List Verdict} :
    allVerdict vs = .reject ↔ .reject ∈ vs := by
  induction vs with
  | nil => simp [allVerdict]
  | cons v vs ih =>
      simp only [allVerdict, Verdict.and_reject_iff, ih, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl h.symm
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl h.symm
        · exact Or.inr h

/-- A declared attribute slot must be present exactly when neither
presence axis permits absence: not optional, and no default for an
accessor to supply. Collapsing either axis to required would reject
instances upstream accepts. -/
def AttrSlot.required (s : AttrSlot) : Bool :=
  !s.presence.mayBeAbsent && s.presence.defaultValue.isNone

/-- Presence conformance of named attribute slots against the names an
instance carries. Duplicate or undeclared present names and absent
required slots reject. Duplicate declared names are a schema defect
that makes binding ambiguous, hence `unknown`, mirroring ambiguous
count binding. Value-constraint satisfaction is a separate judgment;
acceptance here is presence structure only. -/
def presenceVerdict (slots : List AttrSlot) (present : List String) :
    Verdict :=
  if ¬ present.Nodup then .reject
  else if present.any (fun n => n ∉ slots.map AttrSlot.name) then .reject
  else if ¬ (slots.map AttrSlot.name).Nodup then .unknown
  else if slots.any (fun s => s.required && s.name ∉ present) then .reject
  else .accept

theorem presenceVerdict_accept_iff {slots : List AttrSlot}
    {present : List String} :
    presenceVerdict slots present = .accept ↔
      present.Nodup ∧
      (∀ n ∈ present, n ∈ slots.map AttrSlot.name) ∧
      (slots.map AttrSlot.name).Nodup ∧
      ∀ s ∈ slots, s.required = true → s.name ∈ present := by
  have hdeclared : (∀ n ∈ present, n ∈ slots.map AttrSlot.name) ↔
      ¬ present.any (fun n => n ∉ slots.map AttrSlot.name) = true := by
    simp [List.any_eq_true]
  have hrequired : (∀ s ∈ slots, s.required = true → s.name ∈ present) ↔
      ¬ slots.any (fun s => s.required && s.name ∉ present) = true := by
    simp [List.any_eq_true]
  rw [hdeclared, hrequired]
  unfold presenceVerdict
  by_cases h1 : present.Nodup <;>
    by_cases h2 : present.any
      (fun n => n ∉ slots.map AttrSlot.name) = true <;>
    by_cases h3 : (slots.map AttrSlot.name).Nodup <;>
    by_cases h4 : slots.any
      (fun s => s.required && s.name ∉ present) = true <;>
    simp only [h1, h2, h3, h4, not_true_eq_false, not_false_eq_true,
      ite_true, ite_false, true_and, and_false, false_and] <;>
    simp

/-- An absent required slot rejects, provided the instance names are
otherwise well-formed and declared names are unambiguous. -/
theorem presenceVerdict_required_missing_reject {slots : List AttrSlot}
    {present : List String} {s : AttrSlot} (hs : s ∈ slots)
    (hreq : s.required = true) (hmissing : s.name ∉ present)
    (hpresent : present.Nodup)
    (hdeclared : ∀ n ∈ present, n ∈ slots.map AttrSlot.name)
    (hnames : (slots.map AttrSlot.name).Nodup) :
    presenceVerdict slots present = .reject := by
  unfold presenceVerdict
  have hany : ¬ present.any
      (fun n => n ∉ slots.map AttrSlot.name) = true := by
    intro h
    rw [List.any_eq_true] at h
    obtain ⟨n, hn, hdec⟩ := h
    simp only [decide_eq_true_eq] at hdec
    exact hdec (hdeclared n hn)
  have hmissing' : slots.any
      (fun s => s.required && s.name ∉ present) = true :=
    List.any_eq_true.mpr ⟨s, hs, by simp [hreq, hmissing]⟩
  rw [ite_eq_right (by simp [hpresent]), ite_eq_right hany,
    ite_eq_right (by simp [hnames]), ite_eq_left hmissing']

/-- Discardable-attribute verdict. Duplicate names reject (dictionary
uniqueness). A nonempty set is `unknown`: each entry is verified by
its owning dialect, an opaque hook, and an unprefixed name has no
owning dialect to verify it — LangRef requires a dialect prefix while
the core verifier skips unprefixed entries, a divergence recorded as
unknown rather than resolved by fiat. -/
def discardableVerdict (present : List String) : Verdict :=
  if ¬ present.Nodup then .reject
  else if present.isEmpty then .accept
  else .unknown

/-- Discardable verdict relative to names a caller judgment checks
by value: a present name in `known` is accounted here and judged
there — this verdict alone never accepts its value, and a caller
that names a discardable attribute without checking it borrows
acceptance. Any other present name stays `unknown`. -/
def discardableVerdictWith (known present : List String) : Verdict :=
  if ¬ present.Nodup then .reject
  else if present.all (fun n => n ∈ known) then .accept
  else .unknown

theorem discardableVerdictWith_nil (present : List String) :
    discardableVerdictWith [] present = discardableVerdict present := by
  unfold discardableVerdictWith discardableVerdict
  split
  · rfl
  · cases present with
    | nil => rfl
    | cons a rest => simp

/-- Acceptance accounts for every present name: each is in `known`,
so no discardable attribute is silently dropped. -/
theorem discardableVerdictWith_accept {known present : List String}
    (h : discardableVerdictWith known present = .accept) :
    ∀ n ∈ present, n ∈ known := by
  unfold discardableVerdictWith at h
  split at h
  · simp at h
  · split at h
    · intro n hn
      have := List.all_eq_true.mp (by assumption) n hn
      simpa using this
    · simp at h

theorem discardableVerdict_empty :
    discardableVerdict [] = .accept := rfl

/-- Nonempty discardable attributes are never accepted on presence
alone, however well-formed their names are. -/
theorem discardableVerdict_nonempty_ne_accept {present : List String}
    (h : present ≠ []) : discardableVerdict present ≠ .accept := by
  unfold discardableVerdict
  split
  · simp
  · split
    · simp_all
    · simp

/-- Inherent-attribute conformance, for either storage form: presence
against the declared slots, plus the name discipline that inherent
names carry no dialect prefix. A dotted declared name can never be
carried inherently, in properties storage or in the dictionary, so even
a presence-accepting instance is `unknown` — the declaration, not the
instance, is defective. Presence rejection still rejects. -/
def inherentAttrVerdict (slots : List AttrSlot) (present : List String) :
    Verdict :=
  match presenceVerdict slots present with
  | .reject => .reject
  | .unknown => .unknown
  | .accept =>
      if slots.any (fun s => decide ('.' ∈ s.name.toList)) then .unknown
      else .accept

/-- A dotted declared inherent name is never accepted, however well the
instance matches presence. -/
theorem inherentAttrVerdict_dotted_ne_accept {slots : List AttrSlot}
    {present : List String} {s : AttrSlot} (hs : s ∈ slots)
    (hdotted : '.' ∈ s.name.toList) :
    inherentAttrVerdict slots present ≠ .accept := by
  unfold inherentAttrVerdict
  have hany : slots.any (fun s => decide ('.' ∈ s.name.toList)) = true :=
    List.any_eq_true.mpr ⟨s, hs, by simp [hdotted]⟩
  cases presenceVerdict slots present <;> simp [hany]

/-- Inherent accept decomposes into presence accept and undotted
declared names; neither half is borrowed from the other. -/
theorem inherentAttrVerdict_accept_iff {slots : List AttrSlot}
    {present : List String} :
    inherentAttrVerdict slots present = .accept ↔
      presenceVerdict slots present = .accept ∧
      ∀ s ∈ slots, '.' ∉ s.name.toList := by
  unfold inherentAttrVerdict
  cases hp : presenceVerdict slots present
  · simp
  · simp
  · by_cases hany :
        slots.any (fun s => decide ('.' ∈ s.name.toList)) = true
    · have hany' := hany
      rw [List.any_eq_true] at hany'
      obtain ⟨s, hs, hd⟩ := hany'
      simp only [decide_eq_true_eq] at hd
      constructor
      · intro hcon
        simp [hany] at hcon
      · intro h
        exact absurd hd (h.2 s hs)
    · have hnone : ∀ s ∈ slots, '.' ∉ s.name.toList := by
        intro s hs hd
        exact hany (List.any_eq_true.mpr ⟨s, hs, by simp [hd]⟩)
      simp [hany, hnone]

/-- Channel disjointness between two attribute channels of one
instance. The properties, inherent, and discardable channels share one
name space across their storage forms, so a name in two channels is one
attribute claimed by two classifications or two values for one inherent
attribute. -/
def channelDisjointVerdict (lhs rhs : List String) : Verdict :=
  if lhs.any (fun n => n ∈ rhs) then .reject else .accept

theorem channelDisjointVerdict_accept_iff {lhs rhs : List String} :
    channelDisjointVerdict lhs rhs = .accept ↔
      ∀ n ∈ lhs, n ∉ rhs := by
  unfold channelDisjointVerdict
  by_cases h : lhs.any (fun n => n ∈ rhs) = true
  · have h' := h
    rw [List.any_eq_true] at h'
    obtain ⟨n, hn, hd⟩ := h'
    simp only [decide_eq_true_eq] at hd
    constructor
    · intro hcon
      simp [h] at hcon
    · intro hall
      exact absurd hd (hall n hn)
  · have hnone : ∀ n ∈ lhs, n ∉ rhs := by
      intro n hn hd
      exact h (List.any_eq_true.mpr ⟨n, hn, by simp [hd]⟩)
    rw [if_neg h]
    exact ⟨fun _ => hnone, fun _ => rfl⟩

/-- A name declared in both inherent storage forms — properties and the
dictionary channel — is a declaration defect: the two forms are one
classification, so which slot an instance value binds is ambiguous.
Like duplicate declared names within one channel, this is `unknown`,
not an instance rejection; an instance actually carrying the name in
both channels still rejects through `channelDisjointVerdict`. -/
def declaredAttrOverlapVerdict (properties inherentAttrs :
    List AttrSlot) : Verdict :=
  if (properties.map AttrSlot.name).any
      (fun n => n ∈ inherentAttrs.map AttrSlot.name)
  then .unknown else .accept

theorem declaredAttrOverlapVerdict_accept_iff
    {properties inherentAttrs : List AttrSlot} :
    declaredAttrOverlapVerdict properties inherentAttrs = .accept ↔
      ∀ n ∈ properties.map AttrSlot.name,
        n ∉ inherentAttrs.map AttrSlot.name := by
  unfold declaredAttrOverlapVerdict
  by_cases h : (properties.map AttrSlot.name).any
      (fun n => n ∈ inherentAttrs.map AttrSlot.name) = true
  · have h' := h
    rw [List.any_eq_true] at h'
    obtain ⟨n, hn, hd⟩ := h'
    simp only [decide_eq_true_eq] at hd
    constructor
    · intro hcon
      rw [ite_eq_left h] at hcon
      cases hcon
    · intro hall
      exact absurd hd (hall n hn)
  · have hnone : ∀ n ∈ properties.map AttrSlot.name,
        n ∉ inherentAttrs.map AttrSlot.name := by
      intro n hn hd
      exact h (List.any_eq_true.mpr ⟨n, hn, by simp [hd]⟩)
    rw [ite_eq_right h]
    exact ⟨fun _ => hnone, fun _ => rfl⟩

/-- A declared overlap is never accepted, however the instance
carries the name. -/
theorem declaredAttrOverlapVerdict_overlap_ne_accept
    {properties inherentAttrs : List AttrSlot} {n : String}
    (hprop : n ∈ properties.map AttrSlot.name)
    (hinh : n ∈ inherentAttrs.map AttrSlot.name) :
    declaredAttrOverlapVerdict properties inherentAttrs ≠ .accept := by
  intro hacc
  rw [declaredAttrOverlapVerdict_accept_iff] at hacc
  exact hacc n hprop hinh

/-- Does an actual block count satisfy a declared bound? The bound is
decidable structure, so this verdict is never `unknown`. -/
def blockCountVerdict : BlockCount → Nat → Verdict
  | .unconstrained, _ => .accept
  | .exactly n, actual => if actual = n then .accept else .reject
  | .atLeast n, actual => if n ≤ actual then .accept else .reject
  | .atMost n, actual => if actual ≤ n then .accept else .reject

theorem blockCountVerdict_exactly_reject {n actual : Nat}
    (h : actual ≠ n) :
    blockCountVerdict (.exactly n) actual = .reject := by
  simp [blockCountVerdict, h]

/-- Verdict of every feasible binding of actual items to declared
slots, under a per-item check. `single` consumes one item, `optional`
zero or one, and a variadic slot any run, checking each item it
expands to. A segment-sized slot is enumerated as a run: its segment
attribute selects one of these bindings, so quantifying over all of
them is sound even though the binding itself is not determined. No
feasible binding yields the empty list. This is the judgment
definition, not a solver; region, port, and successor checks share it
so binding discipline has one authority. -/
def slotBindingVerdicts {α β : Type} (arityOf : α → SlotArity)
    (check : α → β → Verdict) : List α → List β → List Verdict
  | [], [] => [.accept]
  | [], _ :: _ => []
  | slot :: rest, items =>
      match arityOf slot with
      | .single =>
          match items with
          | [] => []
          | r :: rs =>
              (slotBindingVerdicts arityOf check rest rs).map
                (Verdict.and (check slot r))
      | .optional =>
          slotBindingVerdicts arityOf check rest items ++
            match items with
            | [] => []
            | r :: rs =>
                (slotBindingVerdicts arityOf check rest rs).map
                  (Verdict.and (check slot r))
      | .variadic =>
          (List.range (items.length + 1)).flatMap (fun k =>
            (slotBindingVerdicts arityOf check rest (items.drop k)).map
              (Verdict.and
                (allVerdict ((items.take k).map (check slot)))))
      | .variadicOfVariadic _ =>
          (List.range (items.length + 1)).flatMap (fun k =>
            (slotBindingVerdicts arityOf check rest (items.drop k)).map
              (Verdict.and
                (allVerdict ((items.take k).map (check slot)))))

/-- Region-slot binding verdicts, the region instance of
`slotBindingVerdicts`. -/
def regionBindingVerdicts (check : RegionSlot → Region → Verdict) :
    List RegionSlot → List Region → List Verdict :=
  slotBindingVerdicts RegionSlot.arity check

/-- Every feasible binding of actual items to declared slots, as
the run of items each slot expands to, in slot order. This is the
group-level companion of `slotBindingVerdicts` for obligations
over a whole slot run (a variadic agreement trait); the same
binding discipline applies, so callers combine per-binding verdicts
with `bindingsVerdict` rather than guessing one binding. No
feasible binding yields the empty list. -/
def slotRunBindings {α β : Type} (arityOf : α → SlotArity) :
    List α → List β → List (List (List β))
  | [], [] => [[]]
  | [], _ :: _ => []
  | slot :: rest, items =>
      match arityOf slot with
      | .single =>
          match items with
          | [] => []
          | r :: rs =>
              (slotRunBindings arityOf rest rs).map ([r] :: ·)
      | .optional =>
          (slotRunBindings arityOf rest items).map ([] :: ·) ++
            match items with
            | [] => []
            | r :: rs =>
                (slotRunBindings arityOf rest rs).map ([r] :: ·)
      | .variadic =>
          (List.range (items.length + 1)).flatMap (fun k =>
            (slotRunBindings arityOf rest (items.drop k)).map
              ((items.take k) :: ·))
      | .variadicOfVariadic _ =>
          (List.range (items.length + 1)).flatMap (fun k =>
            (slotRunBindings arityOf rest (items.drop k)).map
              ((items.take k) :: ·))

/-- Combine binding verdicts. No feasible binding rejects. Acceptance
requires every feasible binding to accept and rejection requires
every feasible binding to reject; bindings that split, or a binding
whose check is `unknown`, leave the judgment `unknown` — the actual
binding is one of them, and counts alone do not say which. -/
def bindingsVerdict (vs : List Verdict) : Verdict :=
  if vs.isEmpty then .reject
  else if vs.all (· == .accept) then .accept
  else if vs.all (· == .reject) then .reject
  else .unknown

theorem bindingsVerdict_accept_iff {vs : List Verdict} :
    bindingsVerdict vs = .accept ↔
      vs ≠ [] ∧ ∀ v ∈ vs, v = .accept := by
  unfold bindingsVerdict
  by_cases hempty : vs.isEmpty = true
  · have : vs = [] := by simpa using hempty
    simp [this]
  · have hne : vs ≠ [] := by
      intro h; simp [h] at hempty
    by_cases hall : vs.all (· == .accept) = true
    · have hmem : ∀ v ∈ vs, v = .accept := by
        intro v hv
        have := List.all_eq_true.mp hall v hv
        simpa using this
      rw [ite_eq_right hempty, ite_eq_left hall]
      exact ⟨fun _ => ⟨hne, hmem⟩, fun _ => rfl⟩
    · have hnot : ¬ ∀ v ∈ vs, v = .accept := by
        intro hmem
        exact hall (List.all_eq_true.mpr (fun v hv => by
          simp [hmem v hv]))
      by_cases hrej : vs.all (· == .reject) = true <;>
        simp [hempty, hall, hrej, hnot]

/-- Rejection is likewise unanimous: one accepting or undecided
binding is enough to withhold it. -/
theorem bindingsVerdict_reject_iff {vs : List Verdict} :
    bindingsVerdict vs = .reject ↔
      vs = [] ∨ ∀ v ∈ vs, v = .reject := by
  unfold bindingsVerdict
  by_cases hempty : vs.isEmpty = true
  · have : vs = [] := by simpa using hempty
    simp [this]
  · have hne : vs ≠ [] := by
      intro h; simp [h] at hempty
    by_cases hall : vs.all (· == .accept) = true
    · have hmem : ∀ v ∈ vs, v = .accept := by
        intro v hv
        have := List.all_eq_true.mp hall v hv
        simpa using this
      have hnot : ¬ ∀ v ∈ vs, v = .reject := by
        intro hrej
        obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil vs hne
        have h1 := hmem v hv
        have h2 := hrej v hv
        rw [h1] at h2
        simp at h2
      simp [hempty, hall, hne, hnot]
    · by_cases hrej : vs.all (· == .reject) = true
      · have hmem : ∀ v ∈ vs, v = .reject := by
          intro v hv
          have := List.all_eq_true.mp hrej v hv
          simpa using this
        rw [ite_eq_right hempty, ite_eq_right hall, ite_eq_left hrej]
        exact ⟨fun _ => Or.inr hmem, fun _ => rfl⟩
      · have hnot : ¬ ∀ v ∈ vs, v = .reject := by
          intro hmem
          exact hrej (List.all_eq_true.mpr (fun v hv => by
            simp [hmem v hv]))
        simp [hempty, hall, hrej, hne, hnot]

/-- Block-count conformance of the actual regions against the declared
slots, quantified over feasible bindings. A bound is checked against
every region its slot may expand to, and an absent optional slot's
bound is vacuous; no region is guessed as a slot's instance and no
bound is silently dropped. Count feasibility itself is the separate
`countVerdict` component, whose rejection this verdict cannot mask. -/
def regionBlockCountsVerdict (slots : List RegionSlot)
    (regions : List Region) : Verdict :=
  bindingsVerdict (regionBindingVerdicts
    (fun slot r => blockCountVerdict slot.blockCount r.blocks.length)
    slots regions)

/-- A lone single slot's verdict is exactly its bound check. -/
theorem regionBlockCountsVerdict_single {name : String}
    {kind : RegionKind} {bound : BlockCount} {f : Formula}
    {r : Region} :
    regionBlockCountsVerdict [⟨name, .single, kind, bound, f⟩] [r] =
      blockCountVerdict bound r.blocks.length := by
  cases h : blockCountVerdict bound r.blocks.length <;>
    simp [regionBlockCountsVerdict, regionBindingVerdicts,
      slotBindingVerdicts, bindingsVerdict, Verdict.and, h]

/-- Agreement between the region kind a declaration requires and the
kind an instance carries. An unknown kind on either side is
`unknown`, not a default: unregistered ops have unknown kind, and a
declaration that does not fix the kind does not silently mean
SSACFG. -/
def regionKindVerdict : RegionKind → RegionKind → Verdict
  | .unknown, _ => .unknown
  | _, .unknown => .unknown
  | .ssacfg, .ssacfg => .accept
  | .graph, .graph => .accept
  | _, _ => .reject

theorem regionKindVerdict_unknown_left {k : RegionKind} :
    regionKindVerdict .unknown k = .unknown := by cases k <;> rfl

theorem regionKindVerdict_unknown_right {k : RegionKind} :
    regionKindVerdict k .unknown = .unknown := by cases k <;> rfl

/-- Accepted kind agreement means both kinds are known and equal. -/
theorem regionKindVerdict_accept {a b : RegionKind}
    (h : regionKindVerdict a b = .accept) :
    a = b ∧ a ≠ .unknown := by
  cases a <;> cases b <;> simp [regionKindVerdict] at h ⊢

/-- Region-kind agreement of the actual regions against the declared
slots, quantified over feasible bindings under the same discipline
as block counts. Pairing slots and regions positionally would check
a variadic slot's kind against whichever region happens to come
first and ignore the rest. -/
def regionKindsVerdict (slots : List RegionSlot)
    (regions : List Region) : Verdict :=
  bindingsVerdict (regionBindingVerdicts
    (fun slot r => regionKindVerdict slot.kind r.kind) slots regions)

/-- Structural conformance of an operation instance to a schema: the
count-binding verdict of each counted slot kind (segment-determined
where the schema declares the segment-size slot), region block-count
bounds, inherent presence and name discipline in both storage forms,
declared-overlap and pairwise channel disjointness across the
properties, inherent, and discardable channels, and discardable
attributes. `knownDiscardable` names discardable attributes a caller
judgment checks by value; naming one without checking it borrows
acceptance. No component is silently skipped. -/
def conformanceVerdictWith (knownDiscardable : List String)
    (schema : OpSchema) (op : Operation) : Verdict :=
  allVerdict
    [segmentedCountVerdict schema "operandSegmentSizes"
       (schema.operands.map PortSlot.arity) op.operands.length op,
     segmentedCountVerdict schema "resultSegmentSizes"
       (schema.results.map PortSlot.arity) op.results.length op,
     countVerdict (schema.regions.map RegionSlot.arity) op.regions.length,
     regionBlockCountsVerdict schema.regions op.regions,
     countVerdict (schema.successors.map SuccessorSlot.arity)
       op.successors.length,
     inherentAttrVerdict schema.properties (op.properties.map Prod.fst),
     inherentAttrVerdict schema.inherentAttrs
       (op.inherentAttrs.map Prod.fst),
     declaredAttrOverlapVerdict schema.properties schema.inherentAttrs,
     channelDisjointVerdict (op.properties.map Prod.fst)
       (op.inherentAttrs.map Prod.fst),
     channelDisjointVerdict (op.properties.map Prod.fst)
       (op.discardableAttrs.map Prod.fst),
     channelDisjointVerdict (op.inherentAttrs.map Prod.fst)
       (op.discardableAttrs.map Prod.fst),
     discardableVerdictWith knownDiscardable
       (op.discardableAttrs.map Prod.fst)]

/-- Conformance with no caller-checked discardable attributes: any
present discardable attribute is `unknown`. -/
def conformanceVerdict (schema : OpSchema) (op : Operation) : Verdict :=
  conformanceVerdictWith [] schema op

/-- Conformance accept implies every counted slot kind binds
determinately: operand and result bindings are determined by counts
or by declared segment sizes, never merely feasible under an
ambiguous binding. -/
theorem conformanceVerdictWith_accept_counts
    {knownDiscardable : List String} {schema : OpSchema}
    {op : Operation}
    (h : conformanceVerdictWith knownDiscardable schema op =
      .accept) :
    segmentedCountVerdict schema "operandSegmentSizes"
        (schema.operands.map PortSlot.arity) op.operands.length op =
        .accept ∧
      segmentedCountVerdict schema "resultSegmentSizes"
        (schema.results.map PortSlot.arity) op.results.length op =
        .accept ∧
      countVerdict (schema.regions.map RegionSlot.arity)
        op.regions.length = .accept ∧
      countVerdict (schema.successors.map SuccessorSlot.arity)
        op.successors.length = .accept := by
  unfold conformanceVerdictWith at h
  rw [allVerdict_accept_iff] at h
  exact ⟨h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp)⟩

theorem conformanceVerdict_accept_counts {schema : OpSchema}
    {op : Operation} (h : conformanceVerdict schema op = .accept) :
    segmentedCountVerdict schema "operandSegmentSizes"
        (schema.operands.map PortSlot.arity) op.operands.length op =
        .accept ∧
      segmentedCountVerdict schema "resultSegmentSizes"
        (schema.results.map PortSlot.arity) op.results.length op =
        .accept ∧
      countVerdict (schema.regions.map RegionSlot.arity)
        op.regions.length = .accept ∧
      countVerdict (schema.successors.map SuccessorSlot.arity)
        op.successors.length = .accept :=
  conformanceVerdictWith_accept_counts h

/-- Conformance accept also decomposes over the attribute channels:
inherent presence and name discipline accept in both storage forms, no
name is declared in both forms, the three instance channels are
pairwise disjoint, and no discardable attribute is present to be
verified by its owning dialect. -/
theorem conformanceVerdict_accept_attrs {schema : OpSchema}
    {op : Operation} (h : conformanceVerdict schema op = .accept) :
    inherentAttrVerdict schema.properties
        (op.properties.map Prod.fst) = .accept ∧
      inherentAttrVerdict schema.inherentAttrs
          (op.inherentAttrs.map Prod.fst) = .accept ∧
      declaredAttrOverlapVerdict schema.properties
          schema.inherentAttrs = .accept ∧
      channelDisjointVerdict (op.properties.map Prod.fst)
          (op.inherentAttrs.map Prod.fst) = .accept ∧
      channelDisjointVerdict (op.properties.map Prod.fst)
          (op.discardableAttrs.map Prod.fst) = .accept ∧
      channelDisjointVerdict (op.inherentAttrs.map Prod.fst)
          (op.discardableAttrs.map Prod.fst) = .accept ∧
      op.discardableAttrs = [] := by
  unfold conformanceVerdict conformanceVerdictWith at h
  rw [allVerdict_accept_iff] at h
  refine ⟨h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp),
    h _ (by simp), h _ (by simp), ?_⟩
  · by_contra hne
    have hnames : op.discardableAttrs.map Prod.fst ≠ [] := by
      intro hmap
      cases hd : op.discardableAttrs with
      | nil => exact hne hd
      | cons a rest => simp [hd] at hmap
    have hd : discardableVerdictWith []
        (op.discardableAttrs.map Prod.fst) = .accept := h _ (by simp)
    rw [discardableVerdictWith_nil] at hd
    exact discardableVerdict_nonempty_ne_accept hnames hd

/-- Conformance accept also means every declared region block-count
bound was satisfied under every feasible binding: acceptance is
never borrowed over an undetermined binding. -/
theorem conformanceVerdict_accept_blockCounts {schema : OpSchema}
    {op : Operation} (h : conformanceVerdict schema op = .accept) :
    regionBlockCountsVerdict schema.regions op.regions = .accept := by
  unfold conformanceVerdict conformanceVerdictWith at h
  rw [allVerdict_accept_iff] at h
  exact h _ (by simp)

/-- SSA captures of a region: uses whose definition is outside it. -/
def regionCaptures (r : Region) : List ValueId :=
  (Graph.regionUses r).filter (fun u => u ∉ Graph.regionDefs r)

/-- Every capture is used inside and not defined inside, by construction. -/
theorem mem_regionCaptures {r : Region} {v : ValueId}
    (h : v ∈ regionCaptures r) :
    v ∈ Graph.regionUses r ∧ v ∉ Graph.regionDefs r := by
  unfold regionCaptures at h
  rw [List.mem_filter] at h
  exact ⟨h.1, by simpa using h.2⟩

/-- Isolation judgment: a region is isolated from above exactly when it
has no captures. Symbol references are not SSA captures and do not affect
isolation. -/
def isolatedVerdict (r : Region) : Verdict :=
  if regionCaptures r = [] then .accept else .reject

theorem isolatedVerdict_accept_iff {r : Region} :
    isolatedVerdict r = .accept ↔ regionCaptures r = [] := by
  unfold isolatedVerdict
  split <;> simp_all

/-! Specification examples: determinacy, not mere feasibility. -/

/-- A variadic region slot expands to zero or more regions, so counts
above the declared slot count accept when the binding is unique, and a
count below the fixed slots rejects. -/
example : countVerdict [.single, .variadic] 3 = .accept := by decide
example : countVerdict [.single, .variadic] 0 = .reject := by decide
example : countVerdict [.variadic] 0 = .accept := by decide

/-- Optional slots accept exactly the counts whose binding is forced. -/
example : countVerdict [.single, .optional] 1 = .accept := by decide
example : countVerdict [.single, .optional] 2 = .accept := by decide
example : countVerdict [.single, .optional] 3 = .reject := by decide

/-- Feasible but ambiguous counts are unknown: which slot a value binds
to is not determined, so per-slot constraints cannot be assigned. -/
example : countVerdict [.optional, .optional] 1 = .unknown := by decide
example : countVerdict [.variadic, .variadic] 1 = .unknown := by decide
example : countVerdict [.variadic, .optional] 1 = .unknown := by decide

/-- Segment-sized slots: feasible is unknown until segment values are
supplied, infeasible rejects. -/
example :
    countVerdict [.single, .variadicOfVariadic "operandSegmentSizes"] 3
      = .unknown := by decide
example :
    countVerdict [.single, .variadicOfVariadic "operandSegmentSizes"] 0
      = .reject := by decide

/-! Specification examples: presence axes and open channels. -/

private def requiredSlot : AttrSlot := ⟨"predicate", ⟨false, none⟩, .top⟩
private def defaultedSlot : AttrSlot :=
  ⟨"fastmath", ⟨false, some "none"⟩, .top⟩
private def optionalSlot : AttrSlot := ⟨"arg_attrs", ⟨true, none⟩, .top⟩

/-- Required absence rejects; present required accepts. -/
example : presenceVerdict [requiredSlot] [] = .reject := by decide
example : presenceVerdict [requiredSlot] ["predicate"] = .accept := by
  decide

/-- A default permits absence even though the slot is not optional,
and an optional slot permits absence with no default. Neither axis
collapses to required. -/
example : presenceVerdict [defaultedSlot] [] = .accept := by decide
example : presenceVerdict [optionalSlot] [] = .accept := by decide
example : presenceVerdict [defaultedSlot] ["fastmath"] = .accept := by
  decide

/-- Undeclared and duplicate present names reject; duplicate declared
names are ambiguous and therefore unknown. -/
example : presenceVerdict [requiredSlot] ["predicate", "extra"] =
    .reject := by decide
example : presenceVerdict [requiredSlot] ["predicate", "predicate"] =
    .reject := by decide
example : presenceVerdict [requiredSlot, optionalSlot] ["predicate"] =
    .accept := by decide
example : presenceVerdict [requiredSlot, ⟨"predicate", ⟨true, none⟩, .top⟩]
    ["predicate"] = .unknown := by decide

/-- Discardable attributes: empty accepts, nonempty is unknown pending
owning-dialect verification, duplicates reject. -/
example : discardableVerdict ["gpu.container_module"] = .unknown := by
  decide
example : discardableVerdict ["unprefixed"] = .unknown := by decide
example : discardableVerdict ["a.b", "a.b"] = .reject := by decide

/-- Inherent attributes: required presence accepts when carried, rejects
when absent; a dotted declared name is unknown even when carried, since
that entry would be discardable, not inherent. -/
example : inherentAttrVerdict [requiredSlot] ["predicate"] = .accept := by
  decide
example : inherentAttrVerdict [requiredSlot] [] = .reject := by decide
example : inherentAttrVerdict [⟨"gpu.predicate", ⟨false, none⟩, .top⟩]
    ["gpu.predicate"] = .unknown := by decide
example : inherentAttrVerdict [optionalSlot] [] = .accept := by decide

/-- A name claimed by two instance channels rejects; disjoint
channels accept. -/
example : channelDisjointVerdict ["predicate"] ["predicate"] =
    .reject := by decide
example : channelDisjointVerdict ["predicate"]
    ["gpu.container_module"] = .accept := by decide

private def attrSchema (properties inherentAttrs : List AttrSlot) :
    OpSchema :=
  ⟨[], [], properties, inherentAttrs, [], [], .top⟩

private def attrOp (properties inherentAttrs discardableAttrs :
    List (String × Term)) : Operation :=
  ⟨⟨"test", "op"⟩, [], [], properties, inherentAttrs,
    discardableAttrs, [], []⟩

/-- The inherent name discipline covers properties storage: a dotted
declared property name is `unknown` even when carried, exactly as in
the dictionary channel. -/
example :
    conformanceVerdict
      (attrSchema [⟨"gpu.predicate", ⟨false, none⟩, .top⟩] [])
      (attrOp [("gpu.predicate", .int 0)] [] []) = .unknown := by
  decide

/-- One name carried in both inherent storage forms rejects, and a
name claimed by properties and the discardable channel rejects rather
than resting at the discardable channel's `unknown`. -/
example :
    conformanceVerdict
      (attrSchema [⟨"predicate", ⟨true, none⟩, .top⟩]
        [⟨"predicate", ⟨true, none⟩, .top⟩])
      (attrOp [("predicate", .int 0)] [("predicate", .int 1)] []) =
      .reject := by decide
example :
    conformanceVerdict
      (attrSchema [⟨"predicate", ⟨true, none⟩, .top⟩] [])
      (attrOp [("predicate", .int 0)] [] [("predicate", .int 1)]) =
      .reject := by decide

/-- A name declared in both storage forms but carried in only one is
`unknown`: the declaration, not the instance, is ambiguous. A name
declared and carried in one form only accepts. -/
example :
    conformanceVerdict
      (attrSchema [⟨"predicate", ⟨true, none⟩, .top⟩]
        [⟨"predicate", ⟨true, none⟩, .top⟩])
      (attrOp [("predicate", .int 0)] [] []) = .unknown := by decide
example :
    conformanceVerdict
      (attrSchema [⟨"predicate", ⟨false, none⟩, .top⟩] [])
      (attrOp [("predicate", .int 0)] [] []) = .accept := by decide

/-! Specification examples: segment sizes and same-variadic binding. -/

private def segmentAttr (sizes : List Int) : List (String × Term) :=
  [("operandSegmentSizes",
    .ctor .attr denseI32ArrayId (sizes.map Term.int))]

/-- Segment sizes accept exactly when present once, non-negative,
summing to the actual count, and covering every declared slot. -/
example : segmentSizesVerdict (segmentAttr [1, 2]) "operandSegmentSizes"
    (some 2) 3 = .accept := by
  simp [segmentSizesVerdict, segmentAttr, segmentSizes?, intParams?,
    denseI32ArrayId, Term.isGround]
example : segmentSizesVerdict (segmentAttr [1, 2]) "operandSegmentSizes"
    (some 3) 3 = .reject := by
  simp [segmentSizesVerdict, segmentAttr, segmentSizes?, intParams?,
    denseI32ArrayId, Term.isGround]
example : segmentSizesVerdict (segmentAttr [1, 2]) "operandSegmentSizes"
    (some 2) 4 = .reject := by
  simp [segmentSizesVerdict, segmentAttr, segmentSizes?, intParams?,
    denseI32ArrayId, Term.isGround]
example : segmentSizesVerdict (segmentAttr [1, -1]) "operandSegmentSizes"
    (some 2) 0 = .reject := by
  simp [segmentSizesVerdict, segmentAttr, segmentSizes?, intParams?,
    denseI32ArrayId, Term.isGround]
example : segmentSizesVerdict [] "operandSegmentSizes" (some 2) 3 =
    .reject := by simp [segmentSizesVerdict]

/-- Without a declaration the slot coverage is unknown, and a non-ground
value determines no sizes; neither collapses to accept or reject. -/
example : segmentSizesVerdict (segmentAttr [1, 2]) "operandSegmentSizes"
    none 3 = .unknown := by
  simp [segmentSizesVerdict, segmentAttr, segmentSizes?, intParams?,
    denseI32ArrayId, Term.isGround]
example : segmentSizesVerdict
    [("operandSegmentSizes", .var 0)] "operandSegmentSizes" (some 2) 3 =
    .unknown := by simp [segmentSizesVerdict, Term.isGround]
example : segmentSizesVerdict
    [("operandSegmentSizes", .ctor .attr ⟨"builtin", "I32Attr"⟩ [.int 3])]
    "operandSegmentSizes" (some 1) 3 = .reject := by
  simp [segmentSizesVerdict, segmentSizes?, denseI32ArrayId, Term.isGround]

/-- Equal variadic sizes: a unique equal binding accepts even though
counts alone are ambiguous, and no equal binding rejects. -/
example : sameVariadicVerdict [.variadic, .variadic] 4 = .accept := by
  decide
example : sameVariadicVerdict [.variadic, .variadic] 3 = .reject := by
  decide
example : sameVariadicVerdict [.single, .variadic, .variadic] 5 =
    .accept := by decide
example : sameVariadicVerdict [.single, .variadic, .variadic] 4 =
    .reject := by decide

/-- Still-ambiguous equal bindings and segment-sized slots stay unknown;
no variadic slot is vacuous once feasible. -/
example : sameVariadicVerdict [.optional, .variadic] 1 = .unknown := by
  decide
example : sameVariadicVerdict
    [.variadicOfVariadic "operandSegmentSizes", .variadic] 2 =
    .unknown := by decide
example : sameVariadicVerdict [.single] 1 = .accept := by decide
example : sameVariadicVerdict [.single] 2 = .reject := by decide

/-! Specification examples: region block-count bounds. -/

/-- A positional binding checks the bound: two blocks against
`SizedRegion<1>` rejects, one block accepts, and an `atMost` bound
admits an empty region. -/
example :
    regionBlockCountsVerdict
      [⟨"region", .single, .ssacfg, .exactly 1, .top⟩]
      [⟨.ssacfg, [⟨0, [], []⟩, ⟨1, [], []⟩]⟩] = .reject := by decide
example :
    regionBlockCountsVerdict
      [⟨"thenRegion", .single, .ssacfg, .exactly 1, .top⟩,
       ⟨"elseRegion", .single, .ssacfg, .atMost 1, .top⟩]
      [⟨.ssacfg, [⟨0, [], []⟩]⟩, ⟨.ssacfg, []⟩] = .accept := by decide

/-- A bound under a variadic region slot applies to each region it
expands to: one single-block region accepts, and a two-block region
rejects however the expansion is counted. With no bound declared
there is nothing to check. -/
example :
    regionBlockCountsVerdict
      [⟨"reductions", .variadic, .ssacfg, .exactly 1, .top⟩]
      [⟨.ssacfg, [⟨0, [], []⟩]⟩] = .accept := by decide
example :
    regionBlockCountsVerdict
      [⟨"reductions", .variadic, .ssacfg, .exactly 1, .top⟩]
      [⟨.ssacfg, [⟨0, [], []⟩, ⟨1, [], []⟩]⟩] = .reject := by decide
example :
    regionBlockCountsVerdict
      [⟨"region", .variadic, .ssacfg, .unconstrained, .top⟩]
      [⟨.ssacfg, [⟨0, [], []⟩, ⟨1, [], []⟩]⟩] = .accept := by decide

/-- An absent optional slot's bound is vacuous, and counts that force
the optional slot absent check the remaining slot against its
region. Bindings that split on a bound are `unknown`: here the
optional slot may be present with a violated bound or absent beside
a variadic slot that accepts. -/
example :
    regionBlockCountsVerdict
      [⟨"elseRegion", .optional, .ssacfg, .exactly 1, .top⟩]
      [] = .accept := by decide
example :
    regionBlockCountsVerdict
      [⟨"thenRegion", .single, .ssacfg, .exactly 1, .top⟩,
       ⟨"elseRegion", .optional, .ssacfg, .exactly 1, .top⟩]
      [⟨.ssacfg, [⟨0, [], []⟩, ⟨1, [], []⟩]⟩] = .reject := by decide
example :
    regionBlockCountsVerdict
      [⟨"elseRegion", .optional, .ssacfg, .exactly 1, .top⟩,
       ⟨"reductions", .variadic, .ssacfg, .unconstrained, .top⟩]
      [⟨.ssacfg, [⟨0, [], []⟩, ⟨1, [], []⟩]⟩] = .unknown := by decide

/-! Specification examples: region-kind agreement over bindings. -/

/-- Positional pairing would reject this instance by checking the
optional graph slot against the SSACFG region; the binding in which
the optional slot is absent accepts, so the judgment is `unknown`,
not a manufactured rejection. Conversely, positional pairing would
accept the second instance by ignoring its last region; every
feasible binding puts an SSACFG region under the graph slot, so it
rejects. -/
example :
    regionKindsVerdict
      [⟨"region", .optional, .graph, .unconstrained, .top⟩,
       ⟨"body", .variadic, .ssacfg, .unconstrained, .top⟩]
      [⟨.ssacfg, []⟩] = .unknown := by decide
example :
    regionKindsVerdict
      [⟨"region", .variadic, .graph, .unconstrained, .top⟩,
       ⟨"elseRegion", .optional, .ssacfg, .unconstrained, .top⟩]
      [⟨.graph, []⟩, ⟨.ssacfg, []⟩, ⟨.graph, []⟩] = .reject := by
  decide
example :
    regionKindsVerdict
      [⟨"region", .variadic, .ssacfg, .unconstrained, .top⟩]
      [⟨.ssacfg, []⟩, ⟨.ssacfg, []⟩] = .accept := by decide
example :
    regionKindsVerdict
      [⟨"region", .single, .unknown, .unconstrained, .top⟩]
      [⟨.ssacfg, []⟩] = .unknown := by decide

#print axioms allVerdict_reject_iff
#print axioms segmentSizesVerdict_missing
#print axioms segmentSizesVerdict_reject_of_sum
#print axioms segmentSizesVerdict_accept
#print axioms sameVariadicVerdict_reject_of_no_equal
#print axioms sameVariadicVerdict_accept
#print axioms countVerdict_reject_iff
#print axioms countVerdict_accept_iff
#print axioms countVerdict_segment_unknown
#print axioms presenceVerdict_accept_iff
#print axioms presenceVerdict_required_missing_reject
#print axioms discardableVerdict_nonempty_ne_accept
#print axioms inherentAttrVerdict_dotted_ne_accept
#print axioms inherentAttrVerdict_accept_iff
#print axioms channelDisjointVerdict_accept_iff
#print axioms declaredAttrOverlapVerdict_accept_iff
#print axioms declaredAttrOverlapVerdict_overlap_ne_accept
#print axioms segmentBindingVerdict_accept
#print axioms segmentedCountVerdict_of_undeclared
#print axioms segmentedCountVerdict_two_variadic
#print axioms discardableVerdictWith_accept
#print axioms conformanceVerdict_accept_counts
#print axioms conformanceVerdict_accept_attrs
#print axioms blockCountVerdict_exactly_reject
#print axioms bindingsVerdict_accept_iff
#print axioms bindingsVerdict_reject_iff
#print axioms regionBlockCountsVerdict_single
#print axioms regionKindVerdict_accept
#print axioms conformanceVerdict_accept_blockCounts
#print axioms mem_regionCaptures
#print axioms isolatedVerdict_accept_iff

end Essence
