import Essence.Conformance

/-!
# Shaped-type structure judgment

Shape, element-type, and rank obligations (`SameOperandsShape`,
`SameOperandsAndResultShape`, `SameOperandsElementType`,
`SameOperandsAndResultElementType`, and the `All*Match` /
`VariadicAll*Match` predicate traits in `OpBase.td`, pinned
snapshot) are decided here over carried type terms, before any trait
contract is registered for them. There is no native
same-operands-and-result-rank trait upstream; rank agreement exists
only as the named-slot predicate trait, so no such contract is
invented here.

Official semantics, from the trait verifiers: shape agreement is
compatibility, not equality — dynamic dimensions are compatible with
any static dimension, an unranked shaped type is compatible with any
shaped type, and a shaped type is never compatible with a scalar.
Element agreement compares `getElementTypeOrSelf`: the element type
of a shaped type, the type itself for a scalar.

Only builtin shaped constructors (`tensor`, `memref`, `vector`, in
the exchange encoding: a `builtin.shape` dimension list, the element
type, then any encoding/layout parameters) and known builtin scalar
constructors are decided. A dialect type may implement the shaped
type interface without the kernel knowing, so its shapedness and
element type are `unknown`, never guessed scalar. Identical terms
agree regardless: the same type is shape-compatible with itself and
has the same element type as itself, whatever it turns out to be.
Scalable vector dimensions carry a known size times the runtime
scalable factor. Upstream `getShape()` reports the size alone, so
shape compatibility and shape equality compare sizes and do not
distinguish a scalable dimension from a fixed one of the same
size; the scalable flag itself is decided by the vector class
predicates, not here.
-/

namespace Essence

namespace Shaped

/-- Structural view of a carried type term. `unknown` covers dialect
types (possibly shaped through an interface), unresolved variables,
and malformed shaped encodings. -/
inductive View where
  | ranked (dims : List Term) (element : Term)
  | unranked (element : Term)
  | scalar
  | unknown
deriving Repr

/-- Dimension terms the exchange encoding produces: static sizes,
the dynamic marker, and the unranked marker. -/
def isDimTerm : Term → Bool
  | .int _ => true
  | .ctor .type ⟨"builtin", "dynamic"⟩ [] => true
  | .ctor .type ⟨"builtin", "unranked"⟩ [] => true
  | .ctor .type ⟨"builtin", "scalable"⟩ [.int _] => true
  | _ => false

def isUnrankedDim : Term → Bool
  | .ctor .type ⟨"builtin", "unranked"⟩ [] => true
  | _ => false

/-- Builtin scalar constructors the kernel knows are not shaped.
Anything not listed — dialect types above all — is not assumed
scalar. -/
def isKnownScalar : Term → Bool
  | .ctor .type ⟨"builtin", name⟩ _ =>
      name = "index" || name = "none" || name = "bf16" ||
      name = "complex" || name = "tuple" || name = "function" ||
      ((name.startsWith "i" || name.startsWith "f") &&
        !(name.drop 1).isEmpty &&
        (name.drop 1).toString.toList.all Char.isDigit)
  | _ => false

/-- Decode a carried type term. The shaped encoding is unambiguous:
dimension list first, element type second, extra parameters after;
a shaped constructor in any other shape is malformed and unknown,
not reinterpreted. -/
def view : Term → View
  | .ctor .type ⟨"builtin", name⟩
      (.ctor .type ⟨"builtin", "shape"⟩ dims :: element :: _) =>
      if name = "tensor" || name = "memref" || name = "vector" then
        if dims.all isDimTerm then
          if dims.any isUnrankedDim then .unranked element
          else .ranked dims element
        else .unknown
      else .unknown
  | t => if isKnownScalar t then .scalar else .unknown

/-- Element type or self, when decided. -/
def elementOrSelf (t : Term) : Option Term :=
  match view t with
  | .ranked _ e => some e
  | .unranked e => some e
  | .scalar => some t
  | .unknown => none

/-- Term agreement under an equality obligation: identical terms
accept, distinct ground terms reject, unresolved terms stay
unknown. -/
def termEqVerdict (a b : Term) : Verdict :=
  if a.beq b then .accept
  else if a.isGround && b.isGround then .reject
  else .unknown

/-- The size `getShape()` reports for a dimension: the static
size, or a scalable dimension's known multiplier. Dynamic and
unranked dimensions have no size. -/
def dimSize : Term → Option Int
  | .int n => some n
  | .ctor .type ⟨"builtin", "scalable"⟩ [.int n] => some n
  | _ => none

/-- One dimension pair: dynamic is compatible with anything, sizes
must agree, anything else is unresolved. -/
def dimVerdict (a b : Term) : Verdict :=
  match a, b with
  | .ctor .type ⟨"builtin", "dynamic"⟩ [], _ => .accept
  | _, .ctor .type ⟨"builtin", "dynamic"⟩ [] => .accept
  | _, _ =>
      match dimSize a, dimSize b with
      | some m, some n => if m = n then .accept else .reject
      | _, _ => .unknown

/-- Dimension equality under `getShape()`: sizes equal, dynamic
only equal to dynamic, the scalable flag invisible. -/
def dimEqVerdict (a b : Term) : Verdict :=
  match a, b with
  | .ctor .type ⟨"builtin", "dynamic"⟩ [],
      .ctor .type ⟨"builtin", "dynamic"⟩ [] => .accept
  | .ctor .type ⟨"builtin", "dynamic"⟩ [], _ =>
      match dimSize b with
      | some _ => .reject
      | none => .unknown
  | _, .ctor .type ⟨"builtin", "dynamic"⟩ [] =>
      match dimSize a with
      | some _ => .reject
      | none => .unknown
  | _, _ =>
      match dimSize a, dimSize b with
      | some m, some n => if m = n then .accept else .reject
      | _, _ => .unknown

/-- Dimension lists of equal rank, pairwise. Rank mismatch is a
definite incompatibility, decided by the caller. -/
def dimsVerdict : List Term → List Term → Verdict
  | [], [] => .accept
  | a :: as, b :: bs => Verdict.and (dimVerdict a b) (dimsVerdict as bs)
  | _, _ => .reject

/-- Shape compatibility of two carried types, following the
official verifier: both scalar, or both shaped with compatible
dimensions (unranked compatible with any shaped type); shaped
against scalar rejects; undecided shapedness is unknown. -/
def shapeVerdict (a b : Term) : Verdict :=
  if a.beq b then .accept
  else
    match view a, view b with
    | .scalar, .scalar => .accept
    | .ranked dims₁ _, .ranked dims₂ _ => dimsVerdict dims₁ dims₂
    | .unranked _, .ranked _ _ => .accept
    | .ranked _ _, .unranked _ => .accept
    | .unranked _, .unranked _ => .accept
    | .ranked _ _, .scalar => .reject
    | .unranked _, .scalar => .reject
    | .scalar, .ranked _ _ => .reject
    | .scalar, .unranked _ => .reject
    | _, _ => .unknown

/-- Rank agreement of two carried types, following the
`AllRanksMatch` predicate: it casts both types to `ShapedType` and
compares `getRank()`, so a known scalar cannot satisfy it, ranked
types agree exactly when their dimension counts do, and an unranked
type (rank `-1` upstream) agrees only with an unranked type.
Undecided shapedness is unknown. -/
def rankVerdict (a b : Term) : Verdict :=
    match view a, view b with
    | .ranked dims₁ _, .ranked dims₂ _ =>
        if dims₁.length = dims₂.length then .accept else .reject
    | .unranked _, .unranked _ => .accept
    | .ranked _ _, .unranked _ => .reject
    | .unranked _, .ranked _ _ => .reject
    | .scalar, _ => .reject
    | _, .scalar => .reject
    | _, _ => .unknown

/-- Shape equality of two carried types, following the
`AllShapesMatch` / `VariadicAllShapesMatch` predicate: it casts both
types to `ShapedType` and compares `getShape()` for equality, which
is stricter than shape compatibility — a dynamic dimension equals
only a dynamic dimension, never a static size. Ranked dimension
lists must agree elementwise; two unranked types agree; unranked
against ranked is unknown rather than guessed from the upstream
shape accessor's convention for unranked types. A known scalar
cannot satisfy the cast and rejects. -/
def shapeEqVerdict (a b : Term) : Verdict :=
  match view a, view b with
  | .ranked dims₁ _, .ranked dims₂ _ =>
      if dims₁.length ≠ dims₂.length then .reject
      else allVerdict ((dims₁.zip dims₂).map
        (fun p => dimEqVerdict p.1 p.2))
  | .unranked _, .unranked _ => .accept
  | .scalar, _ => .reject
  | _, .scalar => .reject
  | _, _ => .unknown

/-- Unary validity of one carried type under an operator that casts
to `ShapedType` (`getRank()` / `getShape()`): a variadic agreement
over a single element still evaluates the operator on it, so a known
scalar rejects and undecided shapedness is unknown. Operators
without the cast (`getType()`, `getElementTypeOrSelf`) are valid on
every type. -/
def shapedCastVerdict (t : Term) : Verdict :=
  match view t with
  | .ranked _ _ => .accept
  | .unranked _ => .accept
  | .scalar => .reject
  | .unknown => .unknown

/-- Element-type agreement of two carried types. -/
def elementVerdict (a b : Term) : Verdict :=
  if a.beq b then .accept
  else
    match elementOrSelf a, elementOrSelf b with
    | some e₁, some e₂ => termEqVerdict e₁ e₂
    | _, _ => .unknown

/-- All unordered pairs of a list. Compatibility is not transitive
through dynamic dimensions, so agreement is checked pairwise, not
against a single representative. -/
def pairs : List Term → List (Term × Term)
  | [] => []
  | t :: rest => rest.map (fun u => (t, u)) ++ pairs rest

/-- Pairwise agreement over carried types under a pair judgment. A
missing carried type is unknown — the value may be defined outside
the judged graph — but does not mask a definite disagreement among
the types present. -/
def allVerdictOf (pair : Term → Term → Verdict)
    (carried : List (Option Term)) : Verdict :=
  let present := carried.filterMap id
  Verdict.and
    (if carried.all Option.isSome then .accept else .unknown)
    (allVerdict ((pairs present).map (fun p => pair p.1 p.2)))

/-- Shape compatibility over all carried types. -/
def allShapesVerdict (carried : List (Option Term)) : Verdict :=
  allVerdictOf shapeVerdict carried

/-- Element-type agreement over all carried types. -/
def allElementsVerdict (carried : List (Option Term)) : Verdict :=
  allVerdictOf elementVerdict carried

/-- Rank agreement over all carried types. -/
def allRanksVerdict (carried : List (Option Term)) : Verdict :=
  allVerdictOf rankVerdict carried

/-- Shape equality over all carried types. -/
def allShapeEqVerdict (carried : List (Option Term)) : Verdict :=
  allVerdictOf shapeEqVerdict carried

/-- Type equality over all carried types (`AllTypesMatch` /
`VariadicAllTypesMatch` compare `getType()`). -/
def allTypesVerdict (carried : List (Option Term)) : Verdict :=
  allVerdictOf termEqVerdict carried

/-- Tensor dimensions of a carried type under the
`SameInputOutputTensorDims` operator (`ArithOps.td`, pinned
snapshot): a ranked tensor contributes its shape, every known
non-tensor type contributes the empty shape, and an unranked
tensor or undecided shapedness is unknown rather than guessed
from the upstream shape accessor's convention. -/
def tensorDims : Term → Option (List Term)
  | .ctor .type ⟨"builtin", "tensor"⟩
      (.ctor .type ⟨"builtin", "shape"⟩ dims :: _ :: _) =>
      if dims.all isDimTerm && !dims.any isUnrankedDim then
        some dims
      else none
  | t =>
      match view t with
      | .ranked _ _ => some []
      | .unranked _ => some []
      | .scalar => some []
      | .unknown => none

/-- Tensor-dimension agreement of two carried types: dimension
lists equal elementwise under `getShape()` equality, so a dynamic
dimension equals only a dynamic dimension. -/
def tensorDimsVerdict (a b : Term) : Verdict :=
  if a.beq b then .accept
  else
    match tensorDims a, tensorDims b with
    | some dims₁, some dims₂ =>
        if dims₁.length ≠ dims₂.length then .reject
        else allVerdict ((dims₁.zip dims₂).map
          (fun p => dimEqVerdict p.1 p.2))
    | _, _ => .unknown

/-- Tensor-dimension agreement over all carried types. -/
def allTensorDimsVerdict (carried : List (Option Term)) : Verdict :=
  allVerdictOf tensorDimsVerdict carried

theorem shapeVerdict_refl (t : Term) : shapeVerdict t t = .accept := by
  simp [shapeVerdict, Term.beq_refl]

theorem elementVerdict_refl (t : Term) :
    elementVerdict t t = .accept := by
  simp [elementVerdict, Term.beq_refl]

/-! Specification examples: compatibility is not equality, shaped
against scalar rejects, and dialect shapedness stays unknown. -/

private def tensorOf (dims : List Term) (e : Term) : Term :=
  .ctor .type ⟨"builtin", "tensor"⟩
    (.ctor .type ⟨"builtin", "shape"⟩ dims :: [e])

private def f32 : Term := .ctor .type ⟨"builtin", "f32"⟩ []
private def i32 : Term := .ctor .type ⟨"builtin", "i32"⟩ []
private def vectorOf (dims : List Term) (e : Term) : Term :=
  .ctor .type ⟨"builtin", "vector"⟩
    (.ctor .type ⟨"builtin", "shape"⟩ dims :: [e])

private def scalable (n : Int) : Term :=
  .ctor .type ⟨"builtin", "scalable"⟩ [.int n]

private def dynamic : Term := .ctor .type ⟨"builtin", "dynamic"⟩ []
private def unranked : Term := .ctor .type ⟨"builtin", "unranked"⟩ []

#guard (shapeVerdict (tensorOf [.int 4, dynamic] f32)
    (tensorOf [dynamic, .int 5] i32)) == .accept

#guard (shapeVerdict (tensorOf [.int 4] f32)
    (tensorOf [.int 5] f32)) == .reject

#guard (shapeVerdict (tensorOf [.int 4] f32)
    (tensorOf [.int 4, .int 4] f32)) == .reject

#guard (shapeVerdict (tensorOf [unranked] f32)
    (tensorOf [.int 4, .int 5] f32)) == .accept

#guard (shapeVerdict (tensorOf [] f32) f32) == .reject

#guard (shapeVerdict f32 i32) == .accept

#guard (shapeVerdict (.ctor .type ⟨"example", "shaped"⟩ [])
    (tensorOf [.int 4] f32)) == .unknown

#guard (elementVerdict (tensorOf [.int 4] f32) f32) == .accept

#guard (elementVerdict (tensorOf [.int 4] f32)
    (tensorOf [.int 4] i32)) == .reject

#guard (elementVerdict (.ctor .type ⟨"example", "shaped"⟩ [])
    f32) == .unknown

#guard (rankVerdict (tensorOf [.int 4, dynamic] f32)
    (tensorOf [dynamic, .int 5] i32)) == .accept

#guard (rankVerdict (tensorOf [.int 4] f32)
    (tensorOf [.int 4, .int 4] f32)) == .reject

#guard (rankVerdict (tensorOf [unranked] f32)
    (tensorOf [unranked] i32)) == .accept

#guard (rankVerdict (tensorOf [unranked] f32)
    (tensorOf [.int 4] f32)) == .reject

/- Identical scalars still reject: the predicate casts to
`ShapedType`, so identity does not discharge rank agreement. -/
#guard (rankVerdict f32 f32) == .reject

#guard (rankVerdict (.ctor .type ⟨"example", "shaped"⟩ [])
    (tensorOf [.int 4] f32)) == .unknown

/- Compatibility through dynamic dimensions is not transitive:
the first shape is compatible with each of the others, and only
pairwise checking catches the static disagreement between them. -/
#guard (allShapesVerdict
    [some (tensorOf [.int 4, dynamic] f32),
     some (tensorOf [dynamic, .int 5] f32),
     some (tensorOf [.int 4, .int 6] f32)]) == .reject

/- Shape equality is not compatibility: dynamic equals dynamic but
never a static size, and identical scalars still reject the cast. -/
#guard (shapeEqVerdict (tensorOf [.int 4, dynamic] f32)
    (tensorOf [.int 4, dynamic] i32)) == .accept

#guard (shapeEqVerdict (tensorOf [.int 4, dynamic] f32)
    (tensorOf [.int 4, .int 5] f32)) == .reject

#guard (shapeEqVerdict f32 f32) == .reject

#guard (shapeEqVerdict (tensorOf [unranked] f32)
    (tensorOf [] f32)) == .unknown

#guard (shapedCastVerdict f32) == .reject

#guard (allTypesVerdict [some f32, some f32]) == .accept

#guard (allTypesVerdict [some f32, some i32]) == .reject

/- `getShape()` reports a scalable dimension's size alone, so
compatibility and shape equality do not distinguish it from a
fixed dimension of the same size; a different size rejects. -/
#guard (shapeVerdict (vectorOf [scalable 4] f32)
    (vectorOf [.int 4] f32)) == .accept

#guard (shapeVerdict (vectorOf [scalable 4] f32)
    (vectorOf [.int 5] f32)) == .reject

#guard (shapeEqVerdict (vectorOf [.int 2, scalable 4] f32)
    (vectorOf [.int 2, .int 4] i32)) == .accept

#guard (tensorDimsVerdict (tensorOf [.int 4, dynamic] f32)
    (tensorOf [.int 4, dynamic] i32)) == .accept

#guard (tensorDimsVerdict (tensorOf [.int 4] f32) f32) == .reject

#guard (tensorDimsVerdict f32 i32) == .accept

#guard (tensorDimsVerdict (tensorOf [unranked] f32) f32) == .unknown

#print axioms shapeVerdict_refl
#print axioms elementVerdict_refl

end Shaped

end Essence

