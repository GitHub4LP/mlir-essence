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

/-- Unanimity over feasible alternatives, as when counts admit
several bindings of items to slots and the actual binding is one
of them: acceptance requires every alternative to accept,
rejection requires every alternative to reject, and no feasible
alternative rejects. A split — one alternative accepting, another
rejecting — is `unknown`, as is any undecided alternative. This
is neither Kleene conjunction (which would reject a split) nor
disjunction (which would accept it), and it is not `consensus`:
consensus combines claims about one fact, where an undecided
claim does not weaken a decided one, while unanimity combines
alternatives, where an undecided alternative leaves the judgment
undecided. -/
def unanimous (vs : List Verdict) : Verdict :=
  if vs.isEmpty then .reject
  else if vs.all (· == .accept) then .accept
  else if vs.all (· == .reject) then .reject
  else .unknown

theorem unanimous_accept_iff {vs : List Verdict} :
    unanimous vs = .accept ↔
      vs ≠ [] ∧ ∀ v ∈ vs, v = .accept := by
  unfold unanimous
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

theorem unanimous_reject_iff {vs : List Verdict} :
    unanimous vs = .reject ↔
      vs = [] ∨ ∀ v ∈ vs, v = .reject := by
  unfold unanimous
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
        rw [ite_eq_right hempty, ite_eq_right hall,
          ite_eq_left hrej]
        exact ⟨fun _ => Or.inr hmem, fun _ => rfl⟩
      · have hnot : ¬ ∀ v ∈ vs, v = .reject := by
          intro hmem
          exact hrej (List.all_eq_true.mpr (fun v hv => by
            simp [hmem v hv]))
        simp [hempty, hall, hrej, hne, hnot]

/-- A split alternative set is undecided: neither side wins. -/
theorem unanimous_split : unanimous [.accept, .reject] = .unknown :=
  rfl

/-- An undecided alternative leaves unanimity undecided, unlike
consensus of claims. -/
theorem unanimous_unknown_mem {vs : List Verdict}
    (h : .unknown ∈ vs) : unanimous vs = .unknown := by
  cases hv : unanimous vs with
  | accept =>
      obtain ⟨-, hall⟩ := unanimous_accept_iff.mp hv
      simp [hall .unknown h]
  | reject =>
      rcases unanimous_reject_iff.mp hv with hempty | hall
      · simp [hempty] at h
      · simp [hall .unknown h]
  | unknown => rfl

theorem unanimous_nil : unanimous [] = .reject := rfl

theorem unanimous_singleton (v : Verdict) : unanimous [v] = v := by
  cases v <;> rfl

/-- Agreement of two alternatives: decided only when both decide
the same way. Folding agreement over a nonempty alternative set
is its unanimity; the fold has no identity element, since an
identity would have to agree with both acceptance and rejection,
so the empty set is handled by the caller, not by a unit. -/
def agree (a b : Verdict) : Verdict :=
  if a = b then a else .unknown

theorem agree_accept_iff {a b : Verdict} :
    agree a b = .accept ↔ a = .accept ∧ b = .accept := by
  cases a <;> cases b <;> simp [agree]

theorem agree_reject_iff {a b : Verdict} :
    agree a b = .reject ↔ a = .reject ∧ b = .reject := by
  cases a <;> cases b <;> simp [agree]

theorem agree_split : agree .accept .reject = .unknown := rfl

theorem foldl_agree_accept_iff {init : Verdict} {vs : List Verdict} :
    vs.foldl agree init = .accept ↔
      init = .accept ∧ ∀ v ∈ vs, v = .accept := by
  induction vs generalizing init with
  | nil => simp
  | cons v vs ih =>
      simp only [List.foldl_cons, ih, agree_accept_iff,
        List.mem_cons]
      constructor
      · rintro ⟨⟨hinit, hv⟩, hvs⟩
        exact ⟨hinit, fun w hw => by
          cases hw with
          | inl hw => rw [hw]; exact hv
          | inr hw => exact hvs w hw⟩
      · rintro ⟨hinit, hvs⟩
        exact ⟨⟨hinit, hvs v (Or.inl rfl)⟩,
          fun w hw => hvs w (Or.inr hw)⟩

theorem foldl_agree_reject_iff {init : Verdict} {vs : List Verdict} :
    vs.foldl agree init = .reject ↔
      init = .reject ∧ ∀ v ∈ vs, v = .reject := by
  induction vs generalizing init with
  | nil => simp
  | cons v vs ih =>
      simp only [List.foldl_cons, ih, agree_reject_iff,
        List.mem_cons]
      constructor
      · rintro ⟨⟨hinit, hv⟩, hvs⟩
        exact ⟨hinit, fun w hw => by
          cases hw with
          | inl hw => rw [hw]; exact hv
          | inr hw => exact hvs w hw⟩
      · rintro ⟨hinit, hvs⟩
        exact ⟨⟨hinit, hvs v (Or.inl rfl)⟩,
          fun w hw => hvs w (Or.inr hw)⟩

/-- Folding agreement over alternatives is their unanimity: the
fold order does not matter, because acceptance and rejection
both require every alternative to decide the same way. -/
theorem foldl_agree_eq_unanimous (init : Verdict)
    (vs : List Verdict) :
    vs.foldl agree init = unanimous (init :: vs) := by
  cases h : vs.foldl agree init with
  | accept =>
      obtain ⟨hinit, hvs⟩ := foldl_agree_accept_iff.mp h
      rw [unanimous_accept_iff.mpr ⟨by simp, fun v hv => by
        rw [List.mem_cons] at hv
        cases hv with
        | inl hv => rw [hv]; exact hinit
        | inr hv => exact hvs v hv⟩]
  | reject =>
      obtain ⟨hinit, hvs⟩ := foldl_agree_reject_iff.mp h
      rw [unanimous_reject_iff.mpr (Or.inr fun v hv => by
        rw [List.mem_cons] at hv
        cases hv with
        | inl hv => rw [hv]; exact hinit
        | inr hv => exact hvs v hv)]
  | unknown =>
      cases hu : unanimous (init :: vs) with
      | accept =>
          obtain ⟨-, hall⟩ := unanimous_accept_iff.mp hu
          have : vs.foldl agree init = .accept :=
            foldl_agree_accept_iff.mpr
              ⟨hall init (by simp),
               fun v hv => hall v (List.mem_cons_of_mem init hv)⟩
          rw [h] at this
          simp at this
      | reject =>
          rcases unanimous_reject_iff.mp hu with hempty | hall
          · simp at hempty
          · have : vs.foldl agree init = .reject :=
              foldl_agree_reject_iff.mpr
                ⟨hall init (by simp),
                 fun v hv => hall v (List.mem_cons_of_mem init hv)⟩
            rw [h] at this
            simp at this
      | unknown => rfl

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

/-- Structured term predicates: the compilable fragment of ODS
`CPred` leaves (`Constraints.td`, `CommonTypeConstraints.td`, pinned
snapshot). A `CPred` is C++ text over `$_self`; the families below
are the ones whose text is exact reconstruction of a declaration
mechanism — class membership (`::llvm::isa<...>`), integer-kind
queries, shaped-element projection (the `ShapedContainerType`
lambda), array-element quantification (`ArrayAttrOf`), and
integer-attribute projections. Recognition lives in
`Essence.Interpret`; denotation lives here. A predicate whose
projection is undefined on the term (element of a scalar, rank of
an unranked type) is `unknown`, never a manufactured rejection:
upstream guards such projections with a container predicate under
short-circuit conjunction, and Kleene conjunction with that guard
decides the composite. Interface membership is not a term
predicate: `isa` of an interface class depends on registration,
not constructor identity, so those leaves stay opaque. -/
inductive TermPred where
  /-- Negation inside a projection (`!elementType.isInteger(0)`
  under the `ShapedContainerType` lambda): Kleene negation, so an
  undecided inner predicate stays undecided. -/
  | not (inner : TermPred)
  /-- `::llvm::isa<Class>($_self)` for a registered concrete class. -/
  | isaClass (className : String)
  /-- `$_self.isSignlessInteger()` / `(width)`. -/
  | signlessInteger (width : Option Nat)
  /-- `$_self.isSignedInteger()` / `(width)`. -/
  | signedInteger (width : Option Nat)
  /-- `$_self.isUnsignedInteger()` / `(width)`. -/
  | unsignedInteger (width : Option Nat)
  /-- `$_self.isInteger(width)`, any signedness. -/
  | integer (width : Nat)
  /-- `$_self.isSignlessIntOrIndex()`. -/
  | signlessIntOrIndex
  /-- `$_self.hasTrait<::mlir::ValueSemantics>()`. -/
  | hasValueSemantics
  /-- Inner predicate over the shaped element type. -/
  | shapedElement (inner : TermPred)
  /-- Inner predicate over `getElementTypeOrSelf($_self)`
  (`TypeUtilities.h`, pinned snapshot): the element type of a
  shaped type, the type itself otherwise. A dialect type may be
  shaped with an element this kernel cannot see, so it is
  undecided rather than read as its own element. -/
  | elementOrSelf (inner : TermPred)
  /-- `isa<IntegerType>` with width at least the bound: the
  exponent-width test of dynamically legal `math.fpowi`
  (`MathToFuncs.cpp`, pinned snapshot). -/
  | integerWidthAtLeast (minWidth : Nat)
  /-- Inner predicate over the complex element type. -/
  | complexElement (inner : TermPred)
  /-- Inner predicate over every `ArrayAttr` element. -/
  | arrayAll (inner : TermPred)
  /-- `cast<ArrayAttr>($_self).size()` comparisons
  (`ArrayCount`/`ArrayMinCount`/`ArrayMaxCount` and the
  `IntArrayNthElem*` size guard, `CommonAttrConstraints.td`). -/
  | arraySizeEq (count : Nat)
  | arraySizeAtLeast (count : Nat)
  | arraySizeAtMost (count : Nat)
  | arraySizeAbove (count : Nat)
  /-- `cast<IntegerAttr>(cast<ArrayAttr>($_self)[index]).getInt()`
  comparisons (`IntArrayNthElemEq`/`MinValue`/`MaxValue`). -/
  | arrayNthIntEq (index : Nat) (value : Int)
  | arrayNthIntAtLeast (index : Nat) (value : Int)
  | arrayNthIntAtMost (index : Nat) (value : Int)
  /-- Inner predicate over the type carried by a `TypeAttr`. -/
  | typeAttrValue (inner : TermPred)
  /-- Inner predicate over an `IntegerAttr`'s type. -/
  | intAttrType (inner : TermPred)
  /-- Inner predicate over a `DenseIntElementsAttr`'s element type
  (`cast<DenseIntElementsAttr>($_self).getType().getElementType()`). -/
  | denseElementsElement (inner : TermPred)
  /-- `cast<DenseIntElementsAttr>($_self).getType().getShape()`
  equals the given concrete shape (`RankedI64ElementsAttr<dims>`). -/
  | denseElementsShape (dims : List Int)
  /-- `IntegerAttr` value checks: strictly positive, power of two,
  negative, and `getInt()` bounds. -/
  | intAttrPositive
  | intAttrPowerOfTwo
  | intAttrNegative
  | intAttrAtLeast (bound : Int)
  | intAttrAtMost (bound : Int)
  /-- `cast<ShapedType>($_self).hasRank()`. -/
  | hasRank
  /-- Rank comparisons; `vectorOnly` distinguishes the
  `cast<VectorType>` form from the `cast<ShapedType>` form. -/
  | rankEq (vectorOnly : Bool) (rank : Nat)
  | rankAtLeast (vectorOnly : Bool) (rank : Nat)
  | rankAbove (vectorOnly : Bool) (rank : Nat)
  /-- `cast<ShapedType>($_self).hasStaticShape()`. -/
  | hasStaticShape
  /-- `cast<VectorType>($_self).getScalableDims().back()`: the
  trailing dimension is scalable. Rank zero has no trailing
  dimension; the upstream predicate is only reached under a rank
  guard, and alone it is undecided there. -/
  | trailingScalable
  /-- `!llvm::is_contained(cast<VectorType>($_self)
  .getScalableDims().drop_back(), true)`: no non-trailing
  dimension is scalable. -/
  | noNonTrailingScalable
  /-- `cast<VectorType>($_self).allDimsScalable()`. -/
  | allDimsScalable
deriving DecidableEq, Repr

namespace TermPred

/-- Exchange-opaque text terms carry no structure to decide on. -/
def isExchangeOpaque : Term → Bool
  | .ctor _ ⟨dialect, _⟩ _ => "exchange.".toList.isPrefixOf dialect.toList
  | _ => false

/-- Width suffix of a builtin scalar name (`i32`, `f64`), if any. -/
def scalarWidth (name : String) : Option Nat :=
  (String.ofList (name.toList.drop 1)).toNat?

def isIntegerName (name : String) : Bool :=
  "i".toList.isPrefixOf name.toList && (scalarWidth name).isSome

def isFloatName (name : String) : Bool :=
  name = "bf16" ||
    ("f".toList.isPrefixOf name.toList && (scalarWidth name).isSome)

/-- Shaped encoding view: constructor name, dimensions, element. -/
def shapedView : Term →
    Option (String × List Term × Term)
  | .ctor .type ⟨"builtin", name⟩
      (.ctor .type ⟨"builtin", "shape"⟩ dims :: elem :: _) =>
      if name = "tensor" || name = "memref" || name = "vector" then
        some (name, dims, elem)
      else none
  | _ => none

/-- Whether a dimension term is the scalable marker `[n]`: a
known size times the runtime scalable factor. Only vector types
carry scalable dimensions upstream. -/
def isScalableDim : Term → Bool
  | .ctor .type ⟨"builtin", "scalable"⟩ [.int _] => true
  | _ => false

def hasUnrankedDim (dims : List Term) : Bool :=
  dims.any fun d => d.beq (.ctor .type ⟨"builtin", "unranked"⟩ [])

/-- Concrete dialect classes whose constructor identity is
registered, with provenance in the dialect's type/attribute
declarations at the pinned snapshot. Interface classes are absent
by design: their membership is registration, not identity. -/
def dialectClasses : List (String × TermSort × CtorId) :=
  [("::mlir::arith::FastMathFlagsAttr", .attr, ⟨"arith", "fastmath"⟩),
   ("::mlir::arith::IntegerOverflowFlagsAttr", .attr,
     ⟨"arith", "overflow"⟩),
   ("mlir::smt::BitVectorType", .type, ⟨"smt", "bv"⟩),
   ("mlir::smt::BoolType", .type, ⟨"smt", "bool"⟩),
   ("mlir::smt::IntType", .type, ⟨"smt", "int"⟩),
   ("mlir::smt::ArrayType", .type, ⟨"smt", "array"⟩),
   ("::mlir::async::ValueType", .type, ⟨"async", "value"⟩),
   ("::mlir::async::TokenType", .type, ⟨"async", "token"⟩),
   ("::mlir::async::GroupType", .type, ⟨"async", "group"⟩),
   ("::mlir::async::CoroIdType", .type, ⟨"async", "coro.id"⟩),
   ("::mlir::async::CoroHandleType", .type,
     ⟨"async", "coro.handle"⟩),
   ("::mlir::async::CoroStateType", .type, ⟨"async", "coro.state"⟩),
   ("::mlir::shape::ShapeType", .type, ⟨"shape", "shape"⟩),
   ("::mlir::shape::SizeType", .type, ⟨"shape", "size"⟩),
   ("::mlir::shape::WitnessType", .type, ⟨"shape", "witness"⟩),
   ("::mlir::shape::ValueShapeType", .type,
     ⟨"shape", "value_shape"⟩),
   ("::mlir::ptr::PtrType", .type, ⟨"ptr", "ptr"⟩),
   ("::mlir::ptr::PtrMetadataType", .type, ⟨"ptr", "ptr_metadata"⟩),
   ("::mlir::transform::OperationType", .type, ⟨"transform", "op"⟩),
   ("::mlir::transform::AnyValueType", .type,
     ⟨"transform", "any_value"⟩),
   ("::mlir::transform::AnyOpType", .type, ⟨"transform", "any_op"⟩),
   ("::mlir::transform::AffineMapParamType", .type,
     ⟨"transform", "affine_map"⟩)]

/-- Whether a class name is registered for compilation. Builtin
concrete classes and the dialect table above; anything else —
interfaces above all — stays an opaque leaf. -/
def classRegistered (className : String) : Bool :=
  ["::mlir::FloatType", "::mlir::IndexType", "::mlir::IntegerType",
   "::mlir::NoneType", "::mlir::FunctionType", "::mlir::TupleType",
   "::mlir::ComplexType", "::mlir::TokenType", "::mlir::TensorType",
   "::mlir::RankedTensorType", "::mlir::UnrankedTensorType",
   "::mlir::VectorType", "::mlir::FixedVectorType",
   "::mlir::ScalableVectorType", "::mlir::MemRefType",
   "::mlir::UnrankedMemRefType", "::mlir::BaseMemRefType",
   "::mlir::ShapedType", "::mlir::IntegerAttr", "::mlir::FloatAttr",
   "::mlir::BoolAttr", "::mlir::UnitAttr", "::mlir::StringAttr",
   "::mlir::ArrayAttr", "::mlir::DictionaryAttr",
   "::mlir::AffineMapAttr", "::mlir::SymbolRefAttr",
   "::mlir::FlatSymbolRefAttr", "::mlir::TypeAttr",
   "::mlir::DenseI32ArrayAttr", "::mlir::DenseI64ArrayAttr",
   "::mlir::DenseBoolArrayAttr", "::mlir::DenseElementsAttr",
   "::mlir::DenseIntElementsAttr", "::mlir::Type",
   -- Interface classes with a definite-instance fragment: a term
   -- whose constructor is a known implementer accepts, every
   -- other term stays `unknown` because registration may supply
   -- further implementers. Membership is never rejected here.
   "::mlir::TypedAttr", "::mlir::ub::PoisonAttrInterface",
   "::mlir::bufferization::TensorLikeType",
   "::mlir::bufferization::BufferLikeType",
   "::mlir::DLTIQueryInterface",
   -- Arith enum attributes (`ArithBase.td`, pinned snapshot) are
   -- integer attributes with a declared case range; membership is
   -- decided by `enumAttrVerdict` below, not constructor identity.
   "::mlir::arith::RoundingModeAttr",
   "::mlir::arith::CmpFPredicateAttr",
   "::mlir::arith::CmpIPredicateAttr"].contains
    className ||
  dialectClasses.any (fun entry => entry.1 = className)

/-- `DenseIntElementsAttr` membership: a dense term carrying a
shaped type with integer element accepts, a non-integer element
rejects, and a dense term without a carried type is undecided. -/
def denseIntElementsVerdict : Term → Verdict
  | .ctor .attr ⟨"builtin", "dense"⟩ [_, ty] =>
      match shapedView ty with
      | some (_, _, .ctor .type ⟨"builtin", name⟩ _) =>
          if isIntegerName name then .accept else .reject
      | _ => .unknown
  | .ctor .attr ⟨"builtin", "dense"⟩ _ => .unknown
  | .var _ => .unknown
  | _ => .reject

/-- Arith enum-attribute membership: a typed integer literal of the
declared width whose value is a declared case accepts; a value
outside the case range, or a literal of another width, rejects.
A bare integer term carries no width and stays undecided. Case
ranges are the declarations in `ArithBase.td` (pinned snapshot):
`RoundingMode` is `i32` cases `0`–`4`, `CmpFPredicate` is `i64`
cases `0`–`15`, `CmpIPredicate` is `i64` cases `0`–`9`. -/
def enumAttrVerdict (width : Nat) (maxCase : Int) : Term → Verdict
  | .ctor .attr ⟨"builtin", "typedLiteral"⟩
      [.int value, .ctor .type ⟨"builtin", name⟩ _] =>
      if name = s!"i{width}" then
        if 0 ≤ value && value ≤ maxCase then .accept else .reject
      else .reject
  | .int _ => .unknown
  | .var _ => .unknown
  | _ => .reject

/-- Class-membership denotation. A concrete class is decided by
constructor identity: a term of another concrete class rejects,
including dialect terms against builtin classes. Abstract shaped
membership and encoding-opaque attribute classes (dense, affine
map, dictionary) are `unknown` where the exchange encoding does
not carry the structure, never guessed. -/
def isaVerdict (className : String) (term : Term) : Verdict :=
  if isExchangeOpaque term then .unknown
  else
    match dialectClasses.find? (fun entry => entry.1 = className) with
    | some (_, sort, id) =>
        match term with
        | .ctor s termId _ =>
            if s = sort && termId = id then .accept else .reject
        | _ => .reject
    | none =>
        match className, term with
        | "::mlir::FloatType", .ctor .type ⟨"builtin", name⟩ _ =>
            if isFloatName name then .accept else .reject
        | "::mlir::IndexType", .ctor .type ⟨"builtin", name⟩ _ =>
            if name = "index" then .accept else .reject
        | "::mlir::IntegerType", .ctor .type ⟨"builtin", name⟩ _ =>
            if isIntegerName name then .accept else .reject
        | "::mlir::NoneType", .ctor .type ⟨"builtin", name⟩ _ =>
            if name = "none" then .accept else .reject
        | "::mlir::FunctionType", .ctor .type ⟨"builtin", name⟩ _ =>
            if name = "function" then .accept else .reject
        | "::mlir::TupleType", .ctor .type ⟨"builtin", name⟩ _ =>
            if name = "tuple" then .accept else .reject
        | "::mlir::ComplexType", .ctor .type ⟨"builtin", name⟩ _ =>
            if name = "complex" then .accept else .reject
        | "::mlir::TokenType", .ctor .type ⟨"builtin", name⟩ _ =>
            if name = "token" then .accept else .reject
        | "::mlir::TensorType", _ =>
            match shapedView term with
            | some ("tensor", _, _) => .accept
            | some _ => .reject
            | none =>
                match term with
                | .ctor .type ⟨"builtin", _⟩ _ => .reject
                | .ctor .type _ _ => .reject
                | _ => .reject
        | "::mlir::RankedTensorType", _ =>
            match shapedView term with
            | some ("tensor", dims, _) =>
                if hasUnrankedDim dims then .reject else .accept
            | some _ => .reject
            | none => .reject
        | "::mlir::UnrankedTensorType", _ =>
            match shapedView term with
            | some ("tensor", dims, _) =>
                if hasUnrankedDim dims then .accept else .reject
            | some _ => .reject
            | none => .reject
        | "::mlir::VectorType", _ =>
            match shapedView term with
            | some ("vector", _, _) => .accept
            | _ => .reject
        | "::mlir::FixedVectorType", _ =>
            match shapedView term with
            | some ("vector", dims, _) =>
                if dims.any isScalableDim then .reject else .accept
            | _ => .reject
        | "::mlir::ScalableVectorType", _ =>
            match shapedView term with
            | some ("vector", dims, _) =>
                if dims.any isScalableDim then .accept else .reject
            | _ => .reject
        | "::mlir::MemRefType", _ =>
            match shapedView term with
            | some ("memref", dims, _) =>
                if hasUnrankedDim dims then .reject else .accept
            | _ => .reject
        | "::mlir::UnrankedMemRefType", _ =>
            match shapedView term with
            | some ("memref", dims, _) =>
                if hasUnrankedDim dims then .accept else .reject
            | _ => .reject
        | "::mlir::BaseMemRefType", _ =>
            match shapedView term with
            | some ("memref", _, _) => .accept
            | _ => .reject
        | "::mlir::ShapedType", _ =>
            match shapedView term with
            | some _ => .accept
            | none =>
                match term with
                | .ctor .type ⟨"builtin", _⟩ _ => .reject
                | .ctor .type _ _ => .unknown
                | _ => .reject
        | "::mlir::IntegerAttr", .int _ => .accept
        | "::mlir::IntegerAttr",
            .ctor .attr ⟨"builtin", "typedLiteral"⟩ [.int _, _] =>
            .accept
        | "::mlir::FloatAttr",
            .ctor .attr ⟨"builtin", "typedLiteral"⟩
              [.ctor .attr ⟨"builtin", "float"⟩ _, _] => .accept
        | "::mlir::FloatAttr", .ctor .attr ⟨"builtin", "float"⟩ _ =>
            .accept
        | "::mlir::BoolAttr", .ctor .attr ⟨"builtin", "bool"⟩ _ =>
            .accept
        | "::mlir::UnitAttr", .ctor .attr ⟨"builtin", "unit"⟩ _ =>
            .accept
        | "::mlir::StringAttr", .str _ => .accept
        | "::mlir::ArrayAttr", .ctor .attr ⟨"builtin", "array"⟩ _ =>
            .accept
        | "::mlir::SymbolRefAttr", .ctor .symbolRef _ _ => .accept
        | "::mlir::FlatSymbolRefAttr", .ctor .symbolRef _ _ =>
            .accept
        | "::mlir::TypeAttr", .ctor .type _ _ => .accept
        | "::mlir::Type", .ctor .type _ _ => .accept
        | "::mlir::DenseI32ArrayAttr",
            .ctor .attr ⟨"builtin", "DenseI32Array"⟩ _ => .accept
        | "::mlir::DictionaryAttr",
            .ctor .attr ⟨"builtin", "dictionary"⟩ _ => .accept
        | "::mlir::AffineMapAttr",
            .ctor .affine ⟨"builtin", "affineMap"⟩ _ => .accept
        | "::mlir::AffineMapAttr",
            .ctor .affine ⟨"builtin", "affineSet"⟩ _ => .reject
        | "::mlir::DenseElementsAttr",
            .ctor .attr ⟨"builtin", "dense"⟩ _ => .accept
        | "::mlir::DenseI64ArrayAttr", _ => .unknown
        | "::mlir::DenseBoolArrayAttr", _ => .unknown
        | "::mlir::DenseIntElementsAttr", _ =>
            denseIntElementsVerdict term
        -- Definite-instance interface fragments: known implementers
        -- accept, everything else is `unknown`, never rejected,
        -- because interface registration is environment state.
        | "::mlir::TypedAttr",
            .ctor .attr ⟨"builtin", "typedLiteral"⟩ _ => .accept
        | "::mlir::TypedAttr",
            .ctor .attr ⟨"builtin", "dense"⟩ [_, _] => .accept
        | "::mlir::TypedAttr", _ => .unknown
        | "::mlir::ub::PoisonAttrInterface",
            .ctor .attr ⟨"ub", "poison"⟩ _ => .accept
        | "::mlir::ub::PoisonAttrInterface", _ => .unknown
        | "::mlir::bufferization::TensorLikeType", _ =>
            match shapedView term with
            | some ("tensor", _, _) => .accept
            | _ => .unknown
        | "::mlir::bufferization::BufferLikeType", _ =>
            match shapedView term with
            | some ("memref", _, _) => .accept
            | _ => .unknown
        -- `DLTIQueryAttr` (`DataLayoutInterfaces.td`, pinned
        -- snapshot) is `ConfinedAttr<AnyAttr,
        -- [ImplementsDLTIQueryInterface]>`, whose predicate is
        -- this `isa` leaf. The DLTI dialect's spec and map
        -- attributes declare the interface (directly or through
        -- the spec interfaces extending it, `DLTIAttrs.td`);
        -- any other attribute may implement it by registration,
        -- so membership is never rejected here.
        | "::mlir::DLTIQueryInterface",
            .ctor .attr ⟨"dlti", name⟩ _ =>
            if name = "map" || name = "dl_spec" ||
                name = "target_system_spec" ||
                name = "target_device_spec" then .accept
            else .unknown
        | "::mlir::DLTIQueryInterface", _ => .unknown
        | "::mlir::arith::RoundingModeAttr", _ =>
            enumAttrVerdict 32 4 term
        | "::mlir::arith::CmpFPredicateAttr", _ =>
            enumAttrVerdict 64 15 term
        | "::mlir::arith::CmpIPredicateAttr", _ =>
            enumAttrVerdict 64 9 term
        | _, .var _ => .unknown
        | _, _ => .reject

/-- Integer-kind denotation over a type term. Dialect types are
`unknown`: signedness is a property of the type class, and a
dialect class may be an integer type the kernel has not registered. -/
def integerKindVerdict (kind : String) (width : Option Nat)
    (term : Term) : Verdict :=
  if isExchangeOpaque term then .unknown
  else
    match term with
    | .ctor .type ⟨"builtin", name⟩ _ =>
        let widthOk := match width with
          | none => true
          | some w => scalarWidth name = some w
        if kind = "signless" then
          if isIntegerName name && widthOk then .accept else .reject
        else if kind = "any" then
          if isIntegerName name && widthOk then .accept else .reject
        else
          -- Signed and unsigned spellings are outside the exchange
          -- grammar; a builtin term here is signless or not integer.
          .reject
    | .ctor .type _ _ => .unknown
    | .var _ => .unknown
    | _ => .reject

/-- Rank of a shaped term: ranked dimension count, unranked, or
undecided shapedness. -/
inductive RankView where
  | ranked (rank : Nat)
  | unranked
  | unknown
deriving Repr

def rankView (vectorOnly : Bool) (term : Term) : RankView :=
  match shapedView term with
  | some (name, dims, _) =>
      if vectorOnly && name ≠ "vector" then .unknown
      else if hasUnrankedDim dims then .unranked
      else .ranked dims.length
  | none => .unknown

/-- Term-predicate denotation. -/
def verdict : TermPred → Term → Verdict
  | .not inner, term => Verdict.not (verdict inner term)
  | .isaClass className, term => isaVerdict className term
  | .signlessInteger width, term =>
      integerKindVerdict "signless" width term
  | .signedInteger width, term =>
      integerKindVerdict "signed" width term
  | .unsignedInteger width, term =>
      integerKindVerdict "unsigned" width term
  | .integer width, term =>
      integerKindVerdict "any" (some width) term
  | .signlessIntOrIndex, term =>
      if isExchangeOpaque term then .unknown
      else
        match term with
        | .ctor .type ⟨"builtin", name⟩ _ =>
            if name = "index" || isIntegerName name then .accept
            else .reject
        | .ctor .type _ _ => .unknown
        | .var _ => .unknown
        | _ => .reject
  | .hasValueSemantics, term =>
      -- Only tensor and vector declarations carry the trait among
      -- builtin types (`BuiltinTypes.td`); a dialect type may
      -- declare it, so dialect shapedness stays undecided.
      match shapedView term with
      | some ("tensor", _, _) => .accept
      | some ("vector", _, _) => .accept
      | some _ => .reject
      | none =>
          if isExchangeOpaque term then .unknown
          else
            match term with
            | .ctor .type ⟨"builtin", _⟩ _ => .reject
            | .ctor .type _ _ => .unknown
            | .var _ => .unknown
            | _ => .reject
  | .shapedElement inner, term =>
      match shapedView term with
      | some (_, _, elem) => verdict inner elem
      | none => .unknown
  | .elementOrSelf inner, term =>
      if isExchangeOpaque term then .unknown
      else
        match shapedView term with
        | some (_, _, elem) => verdict inner elem
        | none =>
            match term with
            | .ctor .type ⟨"builtin", _⟩ _ => verdict inner term
            | .ctor .type _ _ => .unknown
            | .var _ => .unknown
            | _ => .reject
  | .integerWidthAtLeast minWidth, term =>
      if isExchangeOpaque term then .unknown
      else
        match term with
        | .ctor .type ⟨"builtin", name⟩ _ =>
            if isIntegerName name then
              match scalarWidth name with
              | some width =>
                  if width ≥ minWidth then .accept else .reject
              | none => .unknown
            else .reject
        | .ctor .type _ _ => .unknown
        | .var _ => .unknown
        | _ => .reject
  | .complexElement inner, term =>
      match term with
      | .ctor .type ⟨"builtin", "complex"⟩ [element] =>
          verdict inner element
      | _ => .unknown
  | .arrayAll inner, term =>
      match term with
      | .ctor .attr ⟨"builtin", "array"⟩ elements =>
          elements.foldl
            (fun acc elem => Verdict.and acc (verdict inner elem))
            .accept
      | _ => if isExchangeOpaque term then .unknown else .reject
  | .arraySizeEq count, term => arraySizeVerdict term (· = count)
  | .arraySizeAtLeast count, term =>
      arraySizeVerdict term (· ≥ count)
  | .arraySizeAtMost count, term =>
      arraySizeVerdict term (· ≤ count)
  | .arraySizeAbove count, term => arraySizeVerdict term (· > count)
  | .arrayNthIntEq index value, term =>
      arrayNthIntVerdict term index (· = value)
  | .arrayNthIntAtLeast index value, term =>
      arrayNthIntVerdict term index (· ≥ value)
  | .arrayNthIntAtMost index value, term =>
      arrayNthIntVerdict term index (· ≤ value)
  | .typeAttrValue inner, term =>
      match term with
      | .ctor .type _ _ => verdict inner term
      | _ => .unknown
  | .intAttrType inner, term =>
      match term with
      | .ctor .attr ⟨"builtin", "typedLiteral"⟩ [.int _, ty] =>
          verdict inner ty
      | _ => .unknown
  | .denseElementsElement inner, term =>
      -- The cast guard decides the composite upstream; a term
      -- without a carried shaped type is undecided here, never
      -- rejected on the projection's behalf.
      match term with
      | .ctor .attr ⟨"builtin", "dense"⟩ [_, ty] =>
          match shapedView ty with
          | some (_, _, elem) => verdict inner elem
          | none => .unknown
      | _ => .unknown
  | .denseElementsShape dims, term =>
      match term with
      | .ctor .attr ⟨"builtin", "dense"⟩ [_, ty] =>
          match shapedView ty with
          | some (_, actual, _) =>
              match actual.mapM (fun d =>
                  match d with
                  | .int n => some n
                  | _ => none) with
              | some shape =>
                  if shape = dims then .accept else .reject
              | none =>
                  -- A dynamic or unranked dimension is a definite
                  -- shape, and it is not the concrete one.
                  if actual.all (fun d => match d with
                      | .int _ => true
                      | .ctor .type ⟨"builtin", "unranked"⟩ [] =>
                          true
                      | .ctor .type ⟨"builtin", "dynamic"⟩ [] =>
                          true
                      | _ => false) then .reject else .unknown
          | none => .unknown
      | _ => .unknown
  | .intAttrPositive, term => intValueVerdict term (· > 0)
  | .intAttrPowerOfTwo, term =>
      intValueVerdict term (fun n => n > 0 && (n.toNat &&& (n.toNat - 1)) = 0)
  | .intAttrNegative, term => intValueVerdict term (· < 0)
  | .intAttrAtLeast bound, term => intValueVerdict term (· ≥ bound)
  | .intAttrAtMost bound, term => intValueVerdict term (· ≤ bound)
  | .hasRank, term =>
      match rankView false term with
      | .ranked _ => .accept
      | .unranked => .reject
      | .unknown => .unknown
  | .rankEq vectorOnly rank, term =>
      match rankView vectorOnly term with
      | .ranked actual =>
          if actual = rank then .accept else .reject
      | _ => .unknown
  | .rankAtLeast vectorOnly rank, term =>
      match rankView vectorOnly term with
      | .ranked actual =>
          if actual ≥ rank then .accept else .reject
      | _ => .unknown
  | .rankAbove vectorOnly rank, term =>
      match rankView vectorOnly term with
      | .ranked actual =>
          if actual > rank then .accept else .reject
      | _ => .unknown
  | .trailingScalable, term =>
      match shapedView term with
      | some ("vector", dims, _) =>
          match dims.getLast? with
          | some d => if isScalableDim d then .accept else .reject
          | none => .unknown
      | some _ => .unknown
      | none => .unknown
  | .noNonTrailingScalable, term =>
      match shapedView term with
      | some ("vector", dims, _) =>
          if (dims.dropLast).any isScalableDim then .reject
          else .accept
      | _ => .unknown
  | .allDimsScalable, term =>
      match shapedView term with
      | some ("vector", dims, _) =>
          if dims.all isScalableDim then .accept else .reject
      | _ => .unknown
  | .hasStaticShape, term =>
      match shapedView term with
      | some (_, dims, _) =>
          if hasUnrankedDim dims then .reject
          else if dims.all (fun d => match d with
              | .int _ => true
              | .ctor .type ⟨"builtin", "scalable"⟩ [.int _] => true
              | _ => false) then .accept
          else .reject
      | none => .unknown
where
  /-- The `cast<ArrayAttr>` projection is undefined off an array
  term; the `isa<ArrayAttr>` guard decides the composite upstream,
  so a non-array term is undecided here, never rejected on the
  projection's behalf. -/
  arraySizeVerdict (term : Term) (check : Nat → Bool) : Verdict :=
    match term with
    | .ctor .attr ⟨"builtin", "array"⟩ elements =>
        if check elements.length then .accept else .reject
    | _ => .unknown
  /-- Likewise the element cast and indexing are undefined when the
  index is out of range or the element is not an integer attribute;
  the size guard conjunct decides the composite. -/
  arrayNthIntVerdict (term : Term) (index : Nat)
      (check : Int → Bool) : Verdict :=
    match term with
    | .ctor .attr ⟨"builtin", "array"⟩ elements =>
        match elements[index]? with
        | some (.int n) => if check n then .accept else .reject
        | some (.ctor .attr ⟨"builtin", "typedLiteral"⟩
            [.int n, _]) =>
            if check n then .accept else .reject
        | _ => .unknown
    | _ => .unknown
  intValueVerdict (term : Term) (check : Int → Bool) : Verdict :=
    match term with
    | .int n => if check n then .accept else .reject
    | .ctor .attr ⟨"builtin", "typedLiteral"⟩ [.int n, _] =>
        if check n then .accept else .reject
    | _ => .unknown

/-- An unregistered class is never decided by the registry: the
compiler does not emit it, and the denotation of a hand-written
one still follows constructor identity only where registered. -/
theorem isaVerdict_exchange_opaque (className : String)
    (sort : TermSort) (text : String) :
    isaVerdict className
      (.ctor sort ⟨"exchange.type", text⟩ []) = .unknown := by
  unfold isaVerdict
  simp [isExchangeOpaque]

/- Fixed and scalable vector classes partition vector terms: a
scalable dimension decides both, in opposite directions. -/
theorem isaVerdict_fixed_scalable_disjoint {dims : List Term}
    {elem : Term}
    (h : isaVerdict "::mlir::FixedVectorType"
      (.ctor .type ⟨"builtin", "vector"⟩
        (.ctor .type ⟨"builtin", "shape"⟩ dims :: [elem])) =
        .accept) :
    isaVerdict "::mlir::ScalableVectorType"
      (.ctor .type ⟨"builtin", "vector"⟩
        (.ctor .type ⟨"builtin", "shape"⟩ dims :: [elem])) =
        .reject := by
  have hfixed : isaVerdict "::mlir::FixedVectorType"
      (.ctor .type ⟨"builtin", "vector"⟩
        (.ctor .type ⟨"builtin", "shape"⟩ dims :: [elem])) =
      if dims.any isScalableDim then .reject else .accept := rfl
  have hscalable : isaVerdict "::mlir::ScalableVectorType"
      (.ctor .type ⟨"builtin", "vector"⟩
        (.ctor .type ⟨"builtin", "shape"⟩ dims :: [elem])) =
      if dims.any isScalableDim then .accept else .reject := rfl
  rw [hfixed] at h
  rw [hscalable]
  by_cases hscal : dims.any isScalableDim = true
  · simp [hscal] at h
  · simp [hscal]

private def scalableVector (dims : List Term) : Term :=
  .ctor .type ⟨"builtin", "vector"⟩
    [.ctor .type ⟨"builtin", "shape"⟩ dims,
     .ctor .type ⟨"builtin", "f32"⟩ []]

private def scalableDimTerm (n : Int) : Term :=
  .ctor .type ⟨"builtin", "scalable"⟩ [.int n]

#guard (TermPred.trailingScalable.verdict
    (scalableVector [.int 2, scalableDimTerm 4])) == .accept

#guard (TermPred.trailingScalable.verdict
    (scalableVector [scalableDimTerm 4, .int 2])) == .reject

#guard (TermPred.noNonTrailingScalable.verdict
    (scalableVector [.int 2, scalableDimTerm 4])) == .accept

#guard (TermPred.noNonTrailingScalable.verdict
    (scalableVector [scalableDimTerm 4, scalableDimTerm 2])) ==
    .reject

#guard (TermPred.allDimsScalable.verdict
    (scalableVector [scalableDimTerm 4, scalableDimTerm 2])) ==
    .accept

#guard (TermPred.allDimsScalable.verdict
    (scalableVector [.int 2, scalableDimTerm 4])) == .reject

#guard (isaVerdict "::mlir::ScalableVectorType"
    (scalableVector [.int 2, scalableDimTerm 4])) == .accept

#guard (isaVerdict "::mlir::FixedVectorType"
    (scalableVector [.int 2, scalableDimTerm 4])) == .reject

#guard (TermPred.hasStaticShape.verdict
    (scalableVector [.int 2, scalableDimTerm 4])) == .accept

/- Element-or-self: scalar reads itself, shaped reads its
element, a dialect type is undecided. -/
#guard (TermPred.elementOrSelf
    (.isaClass "::mlir::IntegerType")).verdict
    (.ctor .type ⟨"builtin", "i32"⟩ []) == .accept

#guard (TermPred.elementOrSelf
    (.isaClass "::mlir::IntegerType")).verdict
    (.ctor .type ⟨"builtin", "index"⟩ []) == .reject

#guard (TermPred.elementOrSelf
    (.isaClass "::mlir::IntegerType")).verdict
    (.ctor .type ⟨"example", "shaped"⟩ []) == .unknown

#guard (TermPred.integerWidthAtLeast 16).verdict
    (.ctor .type ⟨"builtin", "i32"⟩ []) == .accept

#guard (TermPred.integerWidthAtLeast 16).verdict
    (.ctor .type ⟨"builtin", "i8"⟩ []) == .reject

#guard (TermPred.integerWidthAtLeast 1).verdict
    (.ctor .type ⟨"builtin", "f32"⟩ []) == .reject

end TermPred

/-- Minimal constraint formula. -/
inductive Formula where
  | top
  | bot
  | eq (lhs rhs : Term)
  | check (pred : TermPred) (arg : Term)
  | opaque (pred : OpaquePred)
  | and (lhs rhs : Formula)
  | or (lhs rhs : Formula)
  | not (inner : Formula)
  /-- Agreement of two feasible alternatives (`Verdict.agree`):
  folding it over the alternatives the instance does not
  distinguish, such as count-feasible slot bindings, gives their
  unanimity. No Kleene connective expresses it — conjunction
  rejects a split binding, disjunction accepts it — so the
  language carries it directly rather than letting a residual
  obligation freeze a verdict the oracle has not yet decided. -/
  | agree (lhs rhs : Formula)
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
  | .check p arg =>
      let arg' := arg.subst env
      if arg'.isGround then p.verdict arg' else .unknown
  | .opaque pred => oracle pred
  | .and lhs rhs => Verdict.and (eval env oracle lhs) (eval env oracle rhs)
  | .or lhs rhs => Verdict.or (eval env oracle lhs) (eval env oracle rhs)
  | .not inner => Verdict.not (eval env oracle inner)
  | .agree lhs rhs =>
      Verdict.agree (eval env oracle lhs) (eval env oracle rhs)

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

theorem eval_agree_accept_iff {env : Nat → Option Term}
    {oracle : Oracle} {f g : Formula} :
    eval env oracle (.agree f g) = .accept ↔
      eval env oracle f = .accept ∧
        eval env oracle g = .accept :=
  Verdict.agree_accept_iff

theorem eval_agree_reject_iff {env : Nat → Option Term}
    {oracle : Oracle} {f g : Formula} :
    eval env oracle (.agree f g) = .reject ↔
      eval env oracle f = .reject ∧
        eval env oracle g = .reject :=
  Verdict.agree_reject_iff

/-- Split alternatives evaluate to `unknown`: the formula neither
accepts on one alternative nor rejects on the other. -/
theorem eval_agree_split (env : Nat → Option Term)
    (oracle : Oracle) :
    eval env oracle (.agree .top .bot) = .unknown := rfl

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
#print axioms Verdict.unanimous_accept_iff
#print axioms Verdict.unanimous_reject_iff
#print axioms Formula.eval_agree_accept_iff
#print axioms Formula.eval_agree_reject_iff
#print axioms Verdict.foldl_agree_eq_unanimous

end Essence
