import Essence.Shaped
import Essence.Mechanism
import Essence.Typing

/-!
# Destination-style interface judgment

`DestinationStyleOpInterface` (`DestinationStyleOpInterface.td`,
pinned snapshot) designates a consecutive range of init operands.
Which range is the per-operation C++ method `getDpsInitsMutable`.
Where the declaration states that method exactly — an
`extraClassDeclaration` definition returning one declared operand
slot's mutable range, including the fixed header template that
generates named structured operations — ingestion captures the
designated slot as declaration evidence (`Declaration.dpsInitSlot`)
and this module supplies the instance range from it: segment sizes
where the segment trait is accepted, otherwise the unique count
binding.
Any other method body, and any slot merely named like an output,
supplies nothing: capability and checking stay `unknown`, and the
range is never guessed from slot names or positions.

Checking follows `detail::verifyDestinationStyleOpInterface`
literally: every init operand is a tensor or a memref, the number
of tensor results equals the number of tensor init operands, and
each tensor init's tied result — at the init's offset within the
range, per `getTiedOpResult` — has the same type. A memref init
interleaved in the range therefore shifts tied indices exactly as
upstream computes them; that is recorded behavior, not repaired
here. Dynamic dimension agreement is a runtime property of tied
values and is not decided.

Type classification decides only builtin `tensor`/`memref`
constructors in the exchange encoding and known non-destination
types (builtin scalars and `vector`, which is neither a tensor
nor a memref upstream). A dialect type is `unknown`: whether it
is a tensor or memref type is not declaration data the kernel
holds. Operand types arrive as `Option Term`; a missing carried
type is `unknown`, never a guessed class.
-/

namespace Essence

namespace DestinationStyle

/-- Interface identity of the destination-style interface. -/
def interfaceId : InterfaceId :=
  ⟨.op, ⟨"mlir", "DestinationStyleOpInterface"⟩⟩

/-- Supplied init-range evidence: start operand index and count,
as the operation's `getDpsInitsMutable` would return. -/
structure InitRange where
  start : Nat
  count : Nat
deriving DecidableEq, Repr

/-- Destination class of a carried type term. -/
inductive Class where
  | tensor
  | memref
  | other
  | unknown
deriving DecidableEq, Repr

/-- Classify a carried type term. Only the exchange encoding of
builtin shaped constructors decides tensor/memref; `vector` and
known builtin scalars are definitely neither. -/
def classify : Term → Class
  | .ctor .type ⟨"builtin", name⟩
      (.ctor .type ⟨"builtin", "shape"⟩ dims :: _ :: _) =>
      if dims.all Shaped.isDimTerm then
        if name = "tensor" then .tensor
        else if name = "memref" then .memref
        else if name = "vector" then .other
        else .unknown
      else .unknown
  | t => if Shaped.isKnownScalar t then .other else .unknown

def classifyOpt : Option Term → Class
  | some t => classify t
  | none => .unknown

/-- The init operand types under supplied range evidence, or
`none` when the range falls outside the operand list — supplied
evidence inconsistent with the instance, a definite defect. -/
def inits (range : InitRange) (operands : List (Option Term)) :
    Option (List (Option Term)) :=
  if range.start + range.count ≤ operands.length then
    some ((operands.drop range.start).take range.count)
  else none

/-- One init operand: tensor or memref accepts, a definite other
class rejects, an undecided class is unknown. -/
def initVerdict (t : Option Term) : Verdict :=
  match classifyOpt t with
  | .tensor => .accept
  | .memref => .accept
  | .other => .reject
  | .unknown => .unknown

/-- Possible-count interval of a class in a type list: definite
members and undecided members bound the true count. -/
def countInterval (c : Class) (ts : List (Option Term)) : Nat × Nat :=
  (ts.countP (fun t => classifyOpt t = c),
   ts.countP (fun t => classifyOpt t = c || classifyOpt t = .unknown))

/-- Tensor-result count against tensor-init count, three-valued:
disjoint possible intervals reject, fully decided equality
accepts, anything else is unknown. -/
def countVerdict (initTypes : List (Option Term))
    (results : List Term) : Verdict :=
  let (initLo, initHi) := countInterval .tensor initTypes
  let (resLo, resHi) :=
    countInterval .tensor (results.map some)
  if initHi < resLo || resHi < initLo then .reject
  else if initLo = initHi && resLo = resHi && initLo = resLo
  then .accept
  else .unknown

/-- Tied-result obligation for the tensor init at range offset
`i`: the result at index `i` exists and has the same type.
Non-tensor inits carry no tied obligation upstream. -/
def tiedVerdict (i : Nat) (t : Option Term)
    (results : List Term) : Verdict :=
  match classifyOpt t with
  | .tensor =>
      match t, results[i]? with
      | some initType, some resultType =>
          Shaped.termEqVerdict initType resultType
      | _, _ => .reject
  | .memref => .accept
  | .other => .accept
  | .unknown => .unknown

/-- Checking judgment: the upstream verifier obligations under
supplied range evidence. No evidence is `unknown`, never accept. -/
def checkingVerdict : Option InitRange → List (Option Term) →
    List Term → Verdict
  | none, _, _ => .unknown
  | some range, operands, results =>
      match inits range operands with
      | none => .reject
      | some initTypes =>
          allVerdict
            ((initTypes.map initVerdict) ++
             [countVerdict initTypes results] ++
             (initTypes.zipIdx.map
               (fun p => tiedVerdict p.2 p.1 results)))

/-- Capability judgment: the init range is determined. Supplied
evidence within the operand list accepts; absent evidence is
unknown because the range is a per-operation C++ method;
out-of-range evidence rejects. Capability never borrows checking:
a determined range says nothing about tied types. -/
def capabilityVerdict : Option InitRange → List (Option Term) →
    Verdict
  | none, _ => .unknown
  | some range, operands =>
      if range.start + range.count ≤ operands.length
      then .accept else .reject

/-- Operand runs determined by the declaration: segment sizes
under an accepted `AttrSizedOperandSegments` claim, validated
against the declared slots and the actual count, or the unique
count binding when no segment-sized slot is involved. Ambiguous
bindings, undecidable segment claims, and inconsistent sizes
determine nothing. -/
def operandRuns (ctx : DeclarationContext) (decl : Declaration)
    (op : Operation) : Option (List (List ValueId)) :=
  if ctx.traitVerdict decl.id
      ⟨"ods", "AttrSizedOperandSegments"⟩ = .accept then
    match op.inherentAttrs.filter
        (fun p => p.1 = "operandSegmentSizes") with
    | [(_, term)] =>
        match segmentSizes? term with
        | some sizes =>
            if sizes.length = decl.schema.operands.length &&
                sizes.sum = (op.operands.length : Int) &&
                (decl.schema.operands.zip sizes).all
                  (fun p => match p.1.arity, p.2 with
                    | .single, n => n = 1
                    | .optional, n => 0 ≤ n && n ≤ 1
                    | _, n => 0 ≤ n) then
              let rec split : List Nat → List ValueId →
                  Option (List (List ValueId))
                | [], [] => some []
                | [], _ :: _ => none
                | n :: ns, items =>
                    if items.length < n then none
                    else (split ns (items.drop n)).map
                      ((items.take n) :: ·)
              split (sizes.map Int.toNat) op.operands
            else none
        | none => none
    | _ => none
  else
    match slotRunBindings PortSlot.arity decl.schema.operands
        op.operands with
    | [runs] =>
        if hasSegmentSlot (decl.schema.operands.map PortSlot.arity)
        then none else some runs
    | _ => none

/-- The init range supplied by declaration evidence for one
instance: the run of the designated operand slot under the
determined binding. No captured slot, a slot name matching no
declared slot or several, or an undetermined binding supplies
nothing. -/
def suppliedRange (ctx : DeclarationContext) (decl : Declaration)
    (op : Operation) : Option InitRange :=
  match decl.dpsInitSlot, operandRuns ctx decl op with
  | some name, some runs =>
      let named := (decl.schema.operands.zip runs).filter
        (fun p => p.1.name = name)
      match named with
      | [(slot, run)] =>
          let start := ((decl.schema.operands.zip runs).takeWhile
            (fun p => p.1.name ≠ name)).foldl
            (fun acc p => acc + p.2.length) 0
          if slot.name = name then
            some ⟨start, run.length⟩
          else none
      | _ => none
  | _, _ => none

/-- Interface membership verdict in context. Absence of a summary
or of a claim is unknown membership, never non-membership. -/
def membershipVerdict (ctx : DeclarationContext) (id : CtorId) :
    Verdict :=
  match (ctx.summary? id).bind
      (fun s => s.interfaceVerdicts interfaceId) with
  | some v => v.membership
  | none => .unknown

/-- Checking obligation for one instance, as a Kleene implication
from interface membership: a definite member is checked under the
declaration-supplied range, and without supplied evidence the
obligation is `unknown` rather than discharged. -/
def obligationVerdict (ctx : DeclarationContext)
    (types : List (ValueId × Term)) (op : Operation) : Verdict :=
  Verdict.implies (membershipVerdict ctx op.decl)
    (match ctx.environment.lookup op.decl with
     | some decl =>
         checkingVerdict (suppliedRange ctx decl op)
           (op.operands.map (Typing.typeOf? types))
           (op.results.map Prod.snd)
     | none => .unknown)

/-- Pure tensor semantics: at least one tensor operand and no
memref operand, three-valued over undecided classes. -/
def pureTensorVerdict (operands : List (Option Term)) : Verdict :=
  if operands.any (fun t => classifyOpt t = .memref) then .reject
  else if operands.any (fun t => classifyOpt t = .tensor) &&
      operands.all (fun t => classifyOpt t ≠ .unknown)
  then .accept
  else .unknown

/-- Pure buffer semantics: at least one memref operand and no
tensor operand, three-valued over undecided classes. -/
def pureBufferVerdict (operands : List (Option Term)) : Verdict :=
  if operands.any (fun t => classifyOpt t = .tensor) then .reject
  else if operands.any (fun t => classifyOpt t = .memref) &&
      operands.all (fun t => classifyOpt t ≠ .unknown)
  then .accept
  else .unknown

theorem checking_unknown_of_no_range (operands : List (Option Term))
    (results : List Term) :
    checkingVerdict none operands results = .unknown := rfl

theorem capability_unknown_of_no_range
    (operands : List (Option Term)) :
    capabilityVerdict none operands = .unknown := rfl

theorem checking_ne_accept_of_no_range
    (operands : List (Option Term)) (results : List Term) :
    checkingVerdict none operands results ≠ .accept := by
  simp [checkingVerdict]

/-- A definite scalar init rejects checking under any supplied
range covering it. -/
theorem checking_reject_of_scalar_init
    (range : InitRange) (operands : List (Option Term))
    (results : List Term) (initTypes : List (Option Term))
    (h : inits range operands = some initTypes)
    (hmem : some (.ctor .type ⟨"builtin", "index"⟩ []) ∈ initTypes) :
    checkingVerdict (some range) operands results = .reject := by
  simp only [checkingVerdict, h]
  exact allVerdict_reject_of_mem
    (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map_of_mem (f := initVerdict) hmem))) rfl

/-- Checking accept requires supplied, in-range evidence:
capability accept is necessary, not borrowed. -/
theorem capability_accept_of_checking_accept
    (range : Option InitRange) (operands : List (Option Term))
    (results : List Term)
    (h : checkingVerdict range operands results = .accept) :
    capabilityVerdict range operands = .accept := by
  cases range with
  | none => simp [checkingVerdict] at h
  | some r =>
      by_cases hle : r.start + r.count ≤ operands.length
      · simp [capabilityVerdict, hle]
      · simp [checkingVerdict, inits, hle] at h

section Examples

/-- `tensor<4xf32>` in the exchange encoding. -/
def tensor4 : Term :=
  .ctor .type ⟨"builtin", "tensor"⟩
    [.ctor .type ⟨"builtin", "shape"⟩ [.int 4],
     .ctor .type ⟨"builtin", "f32"⟩ []]

def tensor8 : Term :=
  .ctor .type ⟨"builtin", "tensor"⟩
    [.ctor .type ⟨"builtin", "shape"⟩ [.int 8],
     .ctor .type ⟨"builtin", "f32"⟩ []]

def memref4 : Term :=
  .ctor .type ⟨"builtin", "memref"⟩
    [.ctor .type ⟨"builtin", "shape"⟩ [.int 4],
     .ctor .type ⟨"builtin", "f32"⟩ []]

-- One input, one tensor init tied to the single result: accept.
#guard checkingVerdict (some ⟨1, 1⟩) [some tensor4, some tensor4]
  [tensor4] = .accept
-- Tied type mismatch: reject.
#guard checkingVerdict (some ⟨1, 1⟩) [some tensor4, some tensor4]
  [tensor8] = .reject
-- Tensor result without a tensor init: count reject.
#guard checkingVerdict (some ⟨1, 1⟩) [some tensor4, some memref4]
  [tensor4] = .reject
-- Buffer semantics: memref init, no results: accept.
#guard checkingVerdict (some ⟨0, 1⟩) [some memref4] [] = .accept
-- Scalar init: reject.
#guard checkingVerdict (some ⟨0, 1⟩)
  [some (.ctor .type ⟨"builtin", "index"⟩ [])] [] = .reject
-- Dialect init type: unknown, not guessed.
#guard checkingVerdict (some ⟨0, 1⟩)
  [some (.ctor .type ⟨"foo", "bar"⟩ [])] [] = .unknown
-- No range evidence: unknown even for a well-shaped instance.
#guard checkingVerdict none [some tensor4] [tensor4] = .unknown
#guard pureTensorVerdict [some tensor4, some tensor4] = .accept
#guard pureTensorVerdict [some tensor4, some memref4] = .reject
#guard pureBufferVerdict [some memref4] = .accept
#guard pureBufferVerdict [some tensor4] = .reject

/-- A structured-operation declaration whose captured evidence
designates the `outputs` slot, with segment-sized operands. -/
def structuredDecl : Declaration where
  id := ⟨"linalg", "generic"⟩
  schema :=
    { operands :=
        [⟨"inputs", .variadic, .top⟩, ⟨"outputs", .variadic, .top⟩]
      results := [⟨"result_tensors", .variadic, .top⟩]
      properties := []
      inherentAttrs := []
      regions := []
      successors := []
      formula := .top }
  provenance := "example"
  exactness := ⟨.exact, .unmodeled ["hook:extraClassDeclaration"]⟩
  dpsInitSlot := some "outputs"

def structuredCtx : DeclarationContext :=
  ⟨⟨[structuredDecl]⟩,
   ⟨[⟨structuredDecl.id,
      { traits := [⟨⟨"ods", "AttrSizedOperandSegments"⟩, .accept,
                    "example"⟩]
        interfaces := [⟨interfaceId, .declared, .accept, .unknown,
                        .unknown, "example"⟩]
        effects := .unknown "example"
        speculatable := .unknown },
      "example"⟩]⟩⟩

def structuredOp (resultType : Term) : Operation where
  decl := structuredDecl.id
  operands := [1, 2, 3]
  results := [(4, resultType)]
  properties := []
  inherentAttrs :=
    [("operandSegmentSizes",
      .ctor .attr denseI32ArrayId [.int 2, .int 1])]
  discardableAttrs := []
  successors := []
  regions := []

-- Segment sizes determine the binding: the designated outputs run
-- is supplied, and checking decides on the tied result type.
#guard suppliedRange structuredCtx structuredDecl
  (structuredOp tensor4) = some ⟨2, 1⟩
#guard obligationVerdict structuredCtx
  [(1, tensor4), (2, tensor4), (3, tensor4)]
  (structuredOp tensor4) = .accept
#guard obligationVerdict structuredCtx
  [(1, tensor4), (2, tensor4), (3, tensor4)]
  (structuredOp tensor8) = .reject
-- Without captured evidence the same instance is unknown, even
-- though a slot is named `outputs`: the slot name is not evidence.
#guard suppliedRange structuredCtx
  { structuredDecl with dpsInitSlot := none }
  (structuredOp tensor4) = none
#guard obligationVerdict
  { structuredCtx with
    environment :=
      ⟨[{ structuredDecl with dpsInitSlot := none }]⟩ }
  [(1, tensor4), (2, tensor4), (3, tensor4)]
  (structuredOp tensor4) = .unknown

end Examples

#print axioms checking_reject_of_scalar_init
#print axioms capability_accept_of_checking_accept

end DestinationStyle

end Essence
