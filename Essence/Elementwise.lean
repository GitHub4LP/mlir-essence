import Essence.Shaped
import Essence.Mechanism

/-!
# Elementwise trait family: judgment and promise

The family (`OpBase.td`, `OpDefinition.h`, pinned snapshot) mixes two
different kinds of claim, and they are kept separate here.

`Elementwise` carries a verifier body (`verifyElementwise` in
`Operation.cpp`, pinned snapshot), so it is a structural obligation
over an instance, judged below and enforced by well-formedness:
mappable types are exactly the builtin tensor and vector classes;
with no mappable operand or result there is nothing to check; a
mappable result requires a mappable operand and conversely; when an
operand is mappable every result must be mappable; and all mappable
operands and results share one base class and pairwise compatible
shapes, with scalable and non-scalable mappable types never mixed
(`verifyCompatibleShapes`, `TypeUtilities.cpp`, pinned snapshot).
Element types are not compared: the verifier does not compare them.

`Scalarizable`, `Vectorizable`, and `Tensorizable` are semantic
promises: the declaration asserts the operation can be applied to
scalars, all-vector, or all-tensor operands and results
respectively. Their verifier bodies only static-assert the dependent
`Elementwise` trait, so per instance they impose no obligation
beyond that dependence. The promise itself — that scalarization,
vectorization, or tensorization preserves meaning — is a trusted
declaration claim, recorded in the mechanism summary like the
algebraic promise traits; no instance judgment decides it, and it
never discharges the `Elementwise` obligation. Conversely, a
satisfied `Elementwise` obligation does not manufacture any of the
three promises: mappability in one direction is declared, not
derived from shape agreement.
-/

namespace Essence

namespace Elementwise

/-- ODS identity of the elementwise trait. -/
def traitId : CtorId := ⟨"ods", "Elementwise"⟩

/-- ODS identities of the three mappable promise traits. -/
def scalarizableTraitId : CtorId := ⟨"ods", "Scalarizable"⟩
def vectorizableTraitId : CtorId := ⟨"ods", "Vectorizable"⟩
def tensorizableTraitId : CtorId := ⟨"ods", "Tensorizable"⟩

/-- Mappability of one carried type under `verifyElementwise`:
`mappable` records the base class (`tensor` or `vector`), the ranked
dimensions when ranked, and whether a vector dimension is scalable;
`nonMappable` is a definite other type — a scalar, a memref, or any
ground dialect type, none of which is an instance of the builtin
tensor or vector classes the verifier tests; `unknown` is a missing
carried type, an unresolved term, or a malformed tensor/vector
encoding, none of which is guessed either way. -/
inductive Class where
  | mappable (base : String) (dims : Option (List Term))
      (scalable : Bool)
  | nonMappable
  | unknown
deriving Repr

def classify : Option Term → Class
  | none => .unknown
  | some (.ctor .type ⟨"builtin", name⟩
      (.ctor .type ⟨"builtin", "shape"⟩ dims :: _ :: _)) =>
      if (name = "tensor" || name = "vector") &&
          dims.all Shaped.isDimTerm then
        .mappable name
          (if dims.any Shaped.isUnrankedDim then none
           else some dims)
          (dims.any (fun d => match d with
            | .ctor .type ⟨"builtin", "scalable"⟩ [.int _] => true
            | _ => false))
      else if name = "tensor" || name = "vector" then .unknown
      else .nonMappable
  | some t => if t.isGround then .nonMappable else .unknown

/-- Pairwise agreement of two mappable classes: one base class,
compatible ranked shapes (unranked compatible with any ranked
shape), and no scalable/non-scalable mix. -/
def pairVerdict : Class → Class → Verdict
  | .mappable base₁ dims₁ scalable₁,
      .mappable base₂ dims₂ scalable₂ =>
      if base₁ ≠ base₂ || scalable₁ ≠ scalable₂ then .reject
      else
        match dims₁, dims₂ with
        | some ds₁, some ds₂ => Shaped.dimsVerdict ds₁ ds₂
        | _, _ => .accept
  | _, _ => .accept

/-- All unordered pairs of classes, as shape compatibility is not
transitive through dynamic dimensions. -/
def pairs : List Class → List (Class × Class)
  | [] => []
  | c :: rest => rest.map (fun d => (c, d)) ++ pairs rest

/-- The `Elementwise` obligation over carried operand and result
types. A definite violation among the types present rejects even
beside an unknown type, which cannot repair it; acceptance requires
every type classified and the verifier's conditions met, so an
unknown type blocks acceptance without manufacturing a rejection. -/
def verdict (operands results : List (Option Term)) : Verdict :=
  let operandClasses := operands.map classify
  let resultClasses := results.map classify
  let isMappable : Class → Bool
    | .mappable _ _ _ => true
    | _ => false
  let isNonMappable : Class → Bool
    | .nonMappable => true
    | _ => false
  let isUnknown : Class → Bool
    | .unknown => true
    | _ => false
  let operandMappable := operandClasses.any isMappable
  let resultMappable := resultClasses.any isMappable
  let definiteReject :=
    (resultMappable && operandClasses.all isNonMappable) ||
    (operandMappable && resultClasses.all isNonMappable) ||
    (operandMappable && resultClasses.any isNonMappable) ||
    ((pairs (operandClasses ++ resultClasses)).any
      (fun p => pairVerdict p.1 p.2 = .reject))
  if definiteReject then .reject
  else if operandClasses.any isUnknown ||
      resultClasses.any isUnknown then .unknown
  else .accept

/-- Applicability of one mappable promise: the promise trait is
declared and its dependent `Elementwise` trait is present. The
promise content itself is trusted declaration data; this verdict
decides only that the promise was made over an elementwise
declaration, never that scalarization, vectorization, or
tensorization preserves meaning, and it is not a well-formedness
obligation. -/
def promiseVerdict (summary : MechanismSummary)
    (promiseId : CtorId) : Verdict :=
  Verdict.and (summary.traitVerdict promiseId)
    (summary.traitVerdict traitId)

theorem promiseVerdict_accept_iff {summary : MechanismSummary}
    {promiseId : CtorId} :
    promiseVerdict summary promiseId = .accept ↔
      summary.traitVerdict promiseId = .accept ∧
        summary.traitVerdict traitId = .accept :=
  Verdict.and_accept_iff

/-- A promise beside a known-absent `Elementwise` trait does not
apply: the dependence is part of the declaration, and a promise
never manufactures its dependent trait. -/
theorem promiseVerdict_reject_of_elementwise_absent
    {summary : MechanismSummary} {promiseId : CtorId}
    (h : summary.traitVerdict traitId = .reject) :
    promiseVerdict summary promiseId = .reject := by
  unfold promiseVerdict
  cases hp : summary.traitVerdict promiseId <;> simp [Verdict.and, h]

/-- The `ElementwiseMappable` package as a three-valued verdict,
mirroring `hasElementwiseMappableTraits` (`Operation.cpp`, pinned
snapshot): all four traits present accepts, any known absent
rejects, and an unrecorded trait is unknown, never a guessed
boolean. -/
def mappableVerdict (summary : MechanismSummary) : Verdict :=
  allVerdict [summary.traitVerdict traitId,
    summary.traitVerdict scalarizableTraitId,
    summary.traitVerdict vectorizableTraitId,
    summary.traitVerdict tensorizableTraitId]

theorem mappableVerdict_accept_iff {summary : MechanismSummary} :
    mappableVerdict summary = .accept ↔
      summary.traitVerdict traitId = .accept ∧
        summary.traitVerdict scalarizableTraitId = .accept ∧
        summary.traitVerdict vectorizableTraitId = .accept ∧
        summary.traitVerdict tensorizableTraitId = .accept := by
  simp [mappableVerdict, allVerdict_accept_iff]

/- Specification examples over the exchange encoding. -/

private def tensorOf (dims : List Term) (e : Term) : Term :=
  .ctor .type ⟨"builtin", "tensor"⟩
    (.ctor .type ⟨"builtin", "shape"⟩ dims :: [e])

private def vectorOf (dims : List Term) (e : Term) : Term :=
  .ctor .type ⟨"builtin", "vector"⟩
    (.ctor .type ⟨"builtin", "shape"⟩ dims :: [e])

private def memrefOf (dims : List Term) (e : Term) : Term :=
  .ctor .type ⟨"builtin", "memref"⟩
    (.ctor .type ⟨"builtin", "shape"⟩ dims :: [e])

private def f32 : Term := .ctor .type ⟨"builtin", "f32"⟩ []
private def i32 : Term := .ctor .type ⟨"builtin", "i32"⟩ []
private def dynamic : Term := .ctor .type ⟨"builtin", "dynamic"⟩ []
private def unranked : Term := .ctor .type ⟨"builtin", "unranked"⟩ []
private def scalable (n : Int) : Term :=
  .ctor .type ⟨"builtin", "scalable"⟩ [.int n]

/- Scalar-only instances have nothing to check. -/
#guard verdict [some f32] [some i32] == .accept

/- Compatible tensor shapes accept; element types are not compared. -/
#guard verdict [some (tensorOf [.int 4, dynamic] f32)]
    [some (tensorOf [dynamic, .int 5] i32)] == .accept

/- Unranked is compatible with any ranked tensor shape. -/
#guard verdict [some (tensorOf [unranked] f32)]
    [some (tensorOf [.int 4] f32)] == .accept

/- A mappable result without a mappable operand rejects, and a
mappable operand with a scalar result rejects: every result must
be mappable. -/
#guard verdict [some f32] [some (tensorOf [.int 4] f32)] == .reject
#guard verdict [some (tensorOf [.int 4] f32)] [some f32] == .reject
#guard verdict [some (tensorOf [.int 4] f32)]
    [some (tensorOf [.int 4] f32), some f32] == .reject

/- Tensor and vector are different base classes, and a memref is
not mappable at all. -/
#guard verdict [some (tensorOf [.int 4] f32)]
    [some (vectorOf [.int 4] f32)] == .reject
#guard verdict [some (memrefOf [.int 4] f32)] [some f32] == .accept

/- Incompatible static dimensions reject; scalable and
non-scalable vectors never mix. -/
#guard verdict [some (tensorOf [.int 4] f32)]
    [some (tensorOf [.int 5] f32)] == .reject
#guard verdict [some (vectorOf [scalable 4] f32)]
    [some (vectorOf [.int 4] f32)] == .reject

/- An unknown type blocks acceptance without manufacturing a
rejection, and does not mask a definite violation beside it. -/
#guard verdict [none] [some (tensorOf [.int 4] f32)] == .unknown
#guard verdict [some (tensorOf [.int 4] f32), none]
    [some f32] == .reject

#print axioms promiseVerdict_accept_iff
#print axioms promiseVerdict_reject_of_elementwise_absent
#print axioms mappableVerdict_accept_iff

end Elementwise

end Essence
