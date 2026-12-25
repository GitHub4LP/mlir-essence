import Essence.Typing
import Essence.Shaped
import Essence.Mechanism
import Essence.Structured

/-!
# Linalg structured-operation semantics

A structured operation is not its slot schema alone: indexing maps
connect the iteration domain to each operand, iterator types qualify
that domain, and scalar assignments define the payload of a named
operation. This module carries that semantics as kernel data and
judges it, following `verifyStructuredOpInterface` and
`IndexingMapOpInterface::verifyImpl` at the pinned snapshot:
one indexing map per operand, no symbols in indexing maps, map
result rank equal to operand rank, map domain equal to the loop
count, pure tensor or pure buffer semantics, exactly one region
with one block whose arguments match operand element-or-self types.

Boundaries, stated rather than borrowed: shape-to-loops
invertibility and static shape agreement are not decided here
(they need affine-map inversion, not rank data), so a verdict of
`accept` is acceptance of the obligations above, not of the whole
upstream verifier. Named-operation semantics live in the declaration
(`Declaration.structured`), not in instance attributes;
`declVerdict` judges that declaration data, and an instance
without indexing-map attributes is judged against the carried
declaration semantics when present, `unknown` when absent, never
accepted from its name. Scalar assignment
expressions are judged for reference well-formedness only; the
scalar functions themselves are dialect behavior.
-/

namespace Essence

namespace Linalg

/-- Interface identity of the structured-operation interface. -/
def interfaceId : InterfaceId :=
  ⟨.op, ⟨"linalg", "LinalgStructuredInterface"⟩⟩

/-- Decode the exchange encoding of an affine map term. Any other
shape is `none`, not reinterpreted. -/
def mapView : Term → Option MapView
  | .ctor .affine ⟨"builtin", "affineMap"⟩ (.int d :: .int s :: rs) =>
      if d ≥ 0 && s ≥ 0 then some ⟨d.toNat, s.toNat, rs⟩ else none
  | _ => none

/-- Declaration judgment: one map per operand argument, iterator
count equal to every map domain, assignment targets are output
arguments, and every referenced argument exists. A reference to an
undeclared argument rejects; assignment to a non-output rejects.
Declaration maps may carry symbols bound by shape and attribute
arguments; the no-symbols rule is an instance obligation, not a
declaration one. -/
def declVerdict (d : DeclSemantics) : Verdict :=
  let names := d.args.map DeclArg.name
  let outputs := (d.args.filter
    (fun a => a.kind = .outputTensor)).map DeclArg.name
  allVerdict
    [ if d.maps.length = d.operandArgs.length then .accept
      else .reject
    , allVerdict (d.maps.map (fun m =>
        if m.dims = d.iterators.length then .accept
        else .reject))
    , allVerdict (d.assignments.map (fun a =>
        if a.target ∈ outputs &&
            a.value.refs.all (fun r => r ∈ names) then .accept
        else .reject)) ]

theorem declVerdict_reject_of_map_count {d : DeclSemantics}
    (h : d.maps.length ≠ d.operandArgs.length) :
    declVerdict d = .reject := by
  unfold declVerdict
  apply allVerdict_reject_of_mem
    (v := if d.maps.length = d.operandArgs.length then .accept
      else .reject)
  · simp
  · simp [h]

theorem declVerdict_reject_of_assignment_target {d : DeclSemantics}
    {a : Assignment} (ha : a ∈ d.assignments)
    (h : a.target ∉ (d.args.filter
      (fun x => x.kind = .outputTensor)).map DeclArg.name) :
    declVerdict d = .reject := by
  unfold declVerdict
  apply allVerdict_reject_of_mem (v :=
    allVerdict (d.assignments.map (fun x =>
      if x.target ∈ (d.args.filter
            (fun y => y.kind = .outputTensor)).map DeclArg.name &&
          x.value.refs.all
            (fun r => r ∈ d.args.map DeclArg.name)
        then .accept else .reject)))
  · simp
  · apply allVerdict_reject_of_mem
      (v := if a.target ∈ (d.args.filter
              (fun y => y.kind = .outputTensor)).map DeclArg.name &&
            a.value.refs.all
              (fun r => r ∈ d.args.map DeclArg.name)
          then .accept else .reject)
    · exact List.mem_map.mpr ⟨a, ha, rfl⟩
    · simp [h]

#print axioms declVerdict_reject_of_map_count
#print axioms declVerdict_reject_of_assignment_target

/-- Rank obligation of one indexing map against its operand type:
result count equals ranked operand rank, or zero for a scalar.
Unranked and undecided types are `unknown`: their rank is not
evidence. -/
def mapRankVerdict (m : MapView) : Option Term → Verdict
  | none => .unknown
  | some t =>
      match Shaped.view t with
      | .ranked dims _ =>
          if m.results.length = dims.length then .accept else .reject
      | .scalar =>
          if m.results.length = 0 then .accept else .reject
      | .unranked _ => .unknown
      | .unknown => .unknown

/-- Tensor/buffer classification of an operand type for the pure
semantics obligation. Scalars are neutral; dialect types are
undecided, never guessed. -/
inductive SemanticsClass where
  | tensor
  | buffer
  | neutral
  | undecided
deriving DecidableEq, Repr

def semanticsClass : Option Term → SemanticsClass
  | none => .undecided
  | some (.ctor .type ⟨"builtin", "tensor"⟩ _) => .tensor
  | some (.ctor .type ⟨"builtin", "memref"⟩ _) => .buffer
  | some t => if Shaped.isKnownScalar t then .neutral else .undecided

/-- Pure tensor or pure buffer semantics: mixing tensor and buffer
operands rejects; an undecided operand beside a decided class is
`unknown`, since it may still mix. -/
def pureVerdict (types : List (Option Term)) : Verdict :=
  let classes := types.map semanticsClass
  if .tensor ∈ classes && .buffer ∈ classes then .reject
  else if .undecided ∈ classes && types.length > 0 then .unknown
  else .accept

theorem pureVerdict_reject_of_mixed {types : List (Option Term)}
    (ht : .tensor ∈ types.map semanticsClass)
    (hb : .buffer ∈ types.map semanticsClass) :
    pureVerdict types = .reject := by
  simp [pureVerdict, ht, hb]

/-- Attribute lookup over the inherent channels. A duplicated name
is undecided, not first-match. -/
def attrOf (op : Operation) (name : String) : Option (Option Term) :=
  match (op.properties ++ op.inherentAttrs).filter
      (fun kv => kv.1 = name) with
  | [] => none
  | [kv] => some (some kv.2)
  | _ => some none

/-- Decode an array attribute term into its elements. -/
def arrayElems : Term → Option (List Term)
  | .ctor .attr ⟨"builtin", "array"⟩ elems => some elems
  | _ => none

/-- Decode indexing maps and iterator types from instance
attributes. `none` means the attributes are absent or duplicated
(named-operation semantics, or no structured claim); a present
but undecodable attribute is a definite defect of the instance
encoding and rejects at the verdict layer. -/
inductive InstanceSemantics where
  | absent
  | malformed
  | present (maps : List MapView)
      (iterators : Option (List IteratorKind))
deriving Repr

def instanceSemantics (op : Operation) : InstanceSemantics :=
  match attrOf op "indexing_maps", attrOf op "iterator_types" with
  | none, none => .absent
  | some (some mapsTerm), iters =>
      -- Handwritten structured operations (matmul and kin) carry
      -- `indexing_maps` without an `iterator_types` attribute:
      -- iterator kinds are derived interface behavior, so their
      -- absence is not malformed and their kinds are not guessed.
      -- The map domain still determines the iterator count.
      let iterators : Option (Option (List IteratorKind)) :=
        match iters with
        | none => some none
        | some (some itersTerm) =>
            match arrayElems itersTerm with
            | some iterTerms =>
                (iterTerms.mapM (fun (t : Term) => match t with
                  | .str s => IteratorKind.ofString s
                  | .ctor .attr ⟨"linalg", "iterator_type"⟩
                      [.str s] =>
                      IteratorKind.ofString s
                  | _ => none)).map some
            | none => none
        | some none => none
      match arrayElems mapsTerm, iterators with
      | some mapTerms, some iterators =>
          match mapTerms.mapM mapView with
          | some maps => .present maps iterators
          | none => .malformed
      | _, _ => .malformed
  | _, _ => .malformed

/-- Block-argument obligation: exactly one region with one block,
one argument per operand, each matching the operand
element-or-self type. Ground mismatch rejects; undecided element
types are `unknown`. -/
def regionVerdict (types : List (ValueId × Term)) (op : Operation) :
    Verdict :=
  match op.regions with
  | [⟨_, [block]⟩] =>
      if block.args.length ≠ op.operands.length then .reject
      else allVerdict ((op.operands.zip block.args).map
        (fun (v, arg) =>
          match Typing.typeOf? types v with
          | none => .unknown
          | some t =>
              match Shaped.elementOrSelf t with
              | none => .unknown
              | some e =>
                  if e.isGround && arg.2.isGround then
                    if Term.beq e arg.2 then .accept else .reject
                  else .unknown))
  | _ => .reject

/-- Instance judgment over decoded structured semantics. Absent
attributes are `unknown`: named-operation semantics are
declaration data judged by `declVerdict`, and no instance is
accepted from its name alone. -/
def instanceVerdict (types : List (ValueId × Term))
    (op : Operation) : Verdict :=
  match instanceSemantics op with
  | .absent => .unknown
  | .malformed => .reject
  | .present maps iterators =>
      let operandTypes := op.operands.map (Typing.typeOf? types)
      allVerdict
        [ if maps.length = op.operands.length then .accept
          else .reject
        , allVerdict (maps.map (fun m =>
            if m.syms = 0 && (match iterators with
                | some kinds => m.dims = kinds.length
                | none => maps.all (fun n => n.dims = m.dims))
              then .accept
            else .reject))
        , allVerdict ((maps.zip operandTypes).map
            (fun (m, t) => mapRankVerdict m t))
        , pureVerdict operandTypes
        , regionVerdict types op ]

theorem instanceVerdict_absent_unknown {types : List (ValueId × Term)}
    {op : Operation} (h : instanceSemantics op = .absent) :
    instanceVerdict types op = .unknown := by
  simp [instanceVerdict, h]

theorem instanceVerdict_malformed_reject
    {types : List (ValueId × Term)} {op : Operation}
    (h : instanceSemantics op = .malformed) :
    instanceVerdict types op = .reject := by
  simp [instanceVerdict, h]

theorem instanceVerdict_reject_of_map_count
    {types : List (ValueId × Term)} {op : Operation}
    {maps : List MapView} {iterators : Option (List IteratorKind)}
    (h : instanceSemantics op = .present maps iterators)
    (hc : maps.length ≠ op.operands.length) :
    instanceVerdict types op = .reject := by
  unfold instanceVerdict
  rw [h]
  apply allVerdict_reject_of_mem
    (v := if maps.length = op.operands.length then .accept
      else .reject)
  · simp
  · simp [hc]

/-- Type-variable agreement of a named-operation instance: arguments
sharing a declared type variable carry the same type — a scalar
argument its own type, a tensor argument its element type — so a
scalar fill value must match the output element type. A definite
ground mismatch rejects; a missing carried type or undecided
element type is `unknown` and does not mask a definite mismatch
among the types present. Arguments without a type variable, and
attribute arguments, impose no agreement here. -/
def typeVarVerdict (d : DeclSemantics)
    (operandTypes : List (Option Term)) : Verdict :=
  let projected : List (String × Option Term) :=
    (d.operandArgs.zip operandTypes).filterMap
      (fun (arg, carried) =>
        arg.typeVar.map (fun var =>
          (var, carried.bind (fun t =>
            match arg.kind with
            | .scalar => some t
            | _ => Shaped.elementOrSelf t))))
  let vars := projected.foldl
    (fun acc p => if p.1 ∈ acc then acc else acc ++ [p.1]) []
  allVerdict (vars.map (fun var =>
    let carried := (projected.filter (fun p => p.1 = var)).map Prod.snd
    let present := carried.filterMap id
    Verdict.and
      (if carried.all Option.isSome then .accept else .unknown)
      (match present with
       | [] => .accept
       | t :: rest =>
           allVerdict (rest.map (Shaped.termEqVerdict t)))))

/-- Instance judgment against declaration-carried semantics: the
declaration itself must judge accept, the instance operand count
must match the declared operand arguments, and the purity,
type-variable, and region obligations hold. The declared indexing maps are not
applied to the instance: they are declaration templates, and an
operation may derive its instance maps from operand shapes
instead (a rank-agnostic copy declares empty maps), so map rank
agreement with the instance is interface behavior, not a
declaration obligation. Manufacturing that agreement would
reject valid instances. -/
def declInstanceVerdict (d : DeclSemantics)
    (types : List (ValueId × Term)) (op : Operation) : Verdict :=
  let operandTypes := op.operands.map (Typing.typeOf? types)
  allVerdict
    [ declVerdict d
    , if d.operandArgs.length = op.operands.length then .accept
      else .reject
    , pureVerdict operandTypes
    , typeVarVerdict d operandTypes
    , regionVerdict types op ]

theorem declInstanceVerdict_reject_of_decl {d : DeclSemantics}
    {types : List (ValueId × Term)} {op : Operation}
    (h : declVerdict d = .reject) :
    declInstanceVerdict d types op = .reject := by
  unfold declInstanceVerdict
  exact allVerdict_reject_of_mem (by simp) h

/-- Discardable attribute name memoizing a named operation's
indexing maps (`LinalgDialect::kMemoizedIndexingMapsAttrName`,
pinned `LinalgBase.td`). The value is a cache of the maps derived
from the declaration and the instance's index attributes; a cache
that disagrees with the derivation is a definite defect, because
upstream accessors trust it. -/
def memoizedIndexingMapsName : String :=
  "linalg.memoized_indexing_maps"

/-- Normalize an affine term under symbol substitutions: substituted
symbols become constants, constant arithmetic folds, and the
additive/multiplicative identities simplify. Other constructors
rebuild over normalized parameters. Fuel exhaustion returns the
term unchanged, which can only fail the comparison below, never
manufacture agreement. -/
def normalizeAffine : Nat → List (Nat × Int) → Term → Term
  | 0, _, t => t
  | fuel + 1, subs, .ctor .affine ⟨"builtin", "sym"⟩ [.int n] =>
      match subs.find? (fun p => (p.1 : Int) = n) with
      | some (_, v) => .int v
      | none => .ctor .affine ⟨"builtin", "sym"⟩ [.int n]
  | fuel + 1, subs, .ctor sort id params =>
      let params' := params.map (normalizeAffine fuel subs)
      match sort, id, params' with
      | .affine, ⟨"builtin", "add"⟩, [.int a, .int b] => .int (a + b)
      | .affine, ⟨"builtin", "add"⟩, [.int 0, t] => t
      | .affine, ⟨"builtin", "add"⟩, [t, .int 0] => t
      | .affine, ⟨"builtin", "sub"⟩, [.int a, .int b] => .int (a - b)
      | .affine, ⟨"builtin", "sub"⟩, [t, .int 0] => t
      | .affine, ⟨"builtin", "mul"⟩, [.int a, .int b] => .int (a * b)
      | .affine, ⟨"builtin", "*"⟩, [.int a, .int b] => .int (a * b)
      | .affine, ⟨"builtin", "mul"⟩, [.int 0, _] => .int 0
      | .affine, ⟨"builtin", "mul"⟩, [_, .int 0] => .int 0
      | .affine, ⟨"builtin", "*"⟩, [.int 0, _] => .int 0
      | .affine, ⟨"builtin", "*"⟩, [_, .int 0] => .int 0
      | .affine, ⟨"builtin", "mul"⟩, [.int 1, t] => t
      | .affine, ⟨"builtin", "mul"⟩, [t, .int 1] => t
      | .affine, ⟨"builtin", "*"⟩, [.int 1, t] => t
      | .affine, ⟨"builtin", "*"⟩, [t, .int 1] => t
      | _, _, _ => .ctor sort id params'
  | _, _, t => t

/-- Whether an affine term still references a symbol. -/
def hasSym : Nat → Term → Bool
  | 0, _ => true
  | _ + 1, .ctor .affine ⟨"builtin", "sym"⟩ _ => true
  | fuel + 1, .ctor _ _ params => params.any (hasSym fuel)
  | _, _ => false

/-- Integer values of an index attribute instance term: a dense
splat replicates, a dense array lists, anything else is undecided. -/
def indexAttrValues (expected : Nat) : Term → Option (List Int)
  | .ctor .attr ⟨"builtin", "dense"⟩ [.int v] =>
      some (List.replicate expected v)
  | .ctor .attr ⟨"builtin", "dense"⟩ [.int v, _] =>
      some (List.replicate expected v)
  | .ctor .attr ⟨"builtin", "dense"⟩
      [.ctor .attr ⟨"builtin", "denseArray"⟩ elems] =>
      match elems.mapM (fun t => match t with
          | .int n => some n
          | _ => none) with
      | some values =>
          if values.length = expected then some values else none
      | none => none
  | .ctor .attr ⟨"builtin", "dense"⟩
      [.ctor .attr ⟨"builtin", "denseArray"⟩ elems, _] =>
      match elems.mapM (fun t => match t with
          | .int n => some n
          | _ => none) with
      | some values =>
          if values.length = expected then some values else none
      | none => none
  | _ => none

/-- Symbol substitutions one index-attribute argument contributes:
its index-attribute map names the symbols, the instance value (or
the declared default when absent) supplies them. Undecidable
values contribute nothing and make the derivation undecided. -/
def argSubstitutions (op : Operation) (arg : DeclArg) :
    Option (List (Nat × Int)) :=
  if arg.kind ≠ .indexAttr then some []
  else match arg.indexAttrMap with
    | none => none
    | some m =>
        let values := match attrOf op arg.name with
          | none =>
              if arg.defaultIndices.length = m.results.length then
                some arg.defaultIndices
              else none
          | some (some term) => indexAttrValues m.results.length term
          | some none => none
        match values with
        | none => none
        | some vs =>
            (m.results.zip vs).mapM (fun (r, v) => match r with
              | .ctor .affine ⟨"builtin", "sym"⟩ [.int n] =>
                  if n ≥ 0 then some (n.toNat, v) else none
              | _ => none)

/-- Indexing maps derived from the declaration under the instance's
index attributes, or `none` when the derivation is undecided. -/
def derivedMaps (d : DeclSemantics) (op : Operation) :
    Option (List MapView) :=
  match (d.args.mapM (argSubstitutions op)) with
  | none => none
  | some subLists =>
      let subs := subLists.flatten
      some (d.maps.map (fun m =>
        let results := m.results.map (normalizeAffine 64 subs)
        ⟨m.dims,
         if results.any (hasSym 64) then m.syms else 0,
         results⟩))

/-- Memoized-indexing-maps judgment: absent accepts (no cache, no
obligation); present without carried declaration semantics is
`unknown`; present and decodable must equal the derived maps, and
a malformed cache rejects. Map shape disagreement rejects
definitely; result-term agreement is decided only over ground
terms, since agreement between unresolved terms by name
coincidence is not evidence — a cache result mentioning a
variable that happens to share the declaration template's
variable name would accept, and renaming the instance apart
would reject, manufacturing both decisions. Unresolved result
terms are `unknown`. -/
def memoizedVerdict (structured : Option DeclSemantics)
    (op : Operation) : Verdict :=
  match op.discardableAttrs.filter
      (fun kv => kv.1 = memoizedIndexingMapsName) with
  | [] => .accept
  | [(_, term)] =>
      match structured with
      | none => .unknown
      | some d =>
          match arrayElems term with
          | none => .reject
          | some elems =>
              match elems.mapM mapView with
              | none => .reject
              | some cached =>
                  match derivedMaps d op with
                  | none => .unknown
                  | some expected =>
                      if !(cached.length = expected.length &&
                          (cached.zip expected).all (fun (a, b) =>
                            a.dims = b.dims && a.syms = b.syms &&
                            a.results.length =
                              b.results.length)) then
                        .reject
                      else if (cached.zip expected).all
                          (fun (a, b) =>
                            (a.results.zip b.results).all
                              (fun (x, y) =>
                                x.isGround && y.isGround)) then
                        if (cached.zip expected).all
                            (fun (a, b) =>
                              (a.results.zip b.results).all
                                (fun (x, y) =>
                                  Term.beq
                                    (normalizeAffine 64 [] x)
                                    y)) then
                          .accept
                        else .reject
                      else .unknown
  | _ :: _ :: _ => .reject

theorem memoizedVerdict_absent {structured : Option DeclSemantics}
    {op : Operation}
    (h : op.discardableAttrs.filter
      (fun kv => kv.1 = memoizedIndexingMapsName) = []) :
    memoizedVerdict structured op = .accept := by
  simp [memoizedVerdict, h]

/-- Discardable names this judgment checks by value, for the
conformance component: the memoized name exactly when declaration
semantics is carried to check it against. -/
def knownDiscardable (structured : Option DeclSemantics) :
    List String :=
  match structured with
  | some _ => [memoizedIndexingMapsName]
  | none => []

/-- Well-formedness component. Present or malformed structured
attributes are judged as instance semantics. Absent attributes
are judged against the declaration-carried semantics when the
declaration carries it; absent attributes with no carried
semantics impose no obligation here, because missing required
attributes are schema conformance's obligation, not this
judgment's to duplicate, and no instance is accepted from its
name alone. The memoized-indexing-maps cache is judged in every
case. -/
def obligationVerdict (structured : Option DeclSemantics)
    (types : List (ValueId × Term)) (op : Operation) : Verdict :=
  Verdict.and
    (match instanceSemantics op with
     | .absent =>
         match structured with
         | some d => declInstanceVerdict d types op
         | none => .accept
     | _ => instanceVerdict types op)
    (memoizedVerdict structured op)

theorem obligationVerdict_reject_of_malformed
    {structured : Option DeclSemantics}
    {types : List (ValueId × Term)} {op : Operation}
    (h : instanceSemantics op = .malformed) :
    obligationVerdict structured types op = .reject := by
  simp only [obligationVerdict, instanceVerdict, h]
  cases memoizedVerdict structured op <;> rfl

theorem obligationVerdict_absent_carried {d : DeclSemantics}
    {types : List (ValueId × Term)} {op : Operation}
    (h : instanceSemantics op = .absent) :
    obligationVerdict (some d) types op =
      Verdict.and (declInstanceVerdict d types op)
        (memoizedVerdict (some d) op) := by
  simp [obligationVerdict, h]

/-- Capability is per-operation behavior (indexing-map accessors,
shapes-to-loops inversion); the checking judgment above does not
borrow it. -/
def capabilityVerdict (_op : Operation) : Verdict := .unknown

theorem capability_ne_accept (op : Operation) :
    capabilityVerdict op ≠ .accept := by
  simp [capabilityVerdict]

/- Specification examples: a matmul-shaped declaration accepts; an
assignment to an input rejects; a mixed tensor/buffer instance
rejects through the pure-semantics obligation. -/
#guard declVerdict
    { args := [{ name := "A", kind := .inputTensor }, { name := "B", kind := .inputTensor },
        { name := "C", kind := .outputTensor }]
      maps := [⟨3, 0, [.int 0, .int 0]⟩, ⟨3, 0, [.int 0, .int 0]⟩,
        ⟨3, 0, [.int 0, .int 0]⟩]
      iterators := [.parallel, .parallel, .reduction]
      assignments := [⟨"C", .fn "binary" "add" none
        [.arg "C",
         .fn "binary" "mul" none [.arg "A", .arg "B"]]⟩] }
    = .accept
#guard declVerdict
    { args := [{ name := "A", kind := .inputTensor }, { name := "C", kind := .outputTensor }]
      maps := [⟨1, 0, [.int 0]⟩, ⟨1, 0, [.int 0]⟩]
      iterators := [.parallel]
      assignments := [⟨"A", .arg "C"⟩] }
    = .reject

/-- Elementwise instance data for the specification examples. -/
private def tensorType : Term :=
  .ctor .type ⟨"builtin", "tensor"⟩
    [.ctor .type ⟨"builtin", "shape"⟩ [.int 4],
     .ctor .type ⟨"builtin", "f32"⟩ []]
private def memrefType : Term :=
  .ctor .type ⟨"builtin", "memref"⟩
    [.ctor .type ⟨"builtin", "shape"⟩ [.int 4],
     .ctor .type ⟨"builtin", "f32"⟩ []]
private def idMap : Term :=
  .ctor .affine ⟨"builtin", "affineMap"⟩
    [.int 1, .int 0, .ctor .affine ⟨"builtin", "dim"⟩ [.int 0]]
private def elementwiseOp (outType : Term) : Operation where
  decl := ⟨"linalg", "generic"⟩
  operands := [0, 1]
  results := [(2, tensorType)]
  properties := []
  inherentAttrs :=
    [("indexing_maps", .ctor .attr ⟨"builtin", "array"⟩ [idMap, idMap]),
     ("iterator_types",
       .ctor .attr ⟨"builtin", "array"⟩ [.str "parallel"])]
  discardableAttrs := []
  successors := []
  regions := [⟨.ssacfg, [⟨0,
    [(3, .ctor .type ⟨"builtin", "f32"⟩ []),
     (4, .ctor .type ⟨"builtin", "f32"⟩ [])],
    [{ decl := ⟨"linalg", "yield"⟩, operands := [3], results := [],
       properties := [], inherentAttrs := [], discardableAttrs := [],
       successors := [], regions := [] } ]⟩]⟩]

#guard instanceVerdict [(0, tensorType), (1, tensorType)]
    (elementwiseOp tensorType) = .accept
#guard instanceVerdict [(0, tensorType), (1, memrefType)]
    (elementwiseOp tensorType) = .reject

/-- Indexing maps without an iterator-types attribute (the
handwritten named-operation shape) are present semantics, not
malformed; disagreeing map domains still reject. -/
private def mapsOnlyOp (second : Term) : Operation :=
  { elementwiseOp tensorType with
    inherentAttrs :=
      [("indexing_maps",
        .ctor .attr ⟨"builtin", "array"⟩ [idMap, second])] }

#guard instanceVerdict [(0, tensorType), (1, tensorType)]
    (mapsOnlyOp idMap) = .accept
#guard instanceVerdict [(0, tensorType), (1, tensorType)]
    (mapsOnlyOp (.ctor .affine ⟨"builtin", "affineMap"⟩
      [.int 2, .int 0, .ctor .affine ⟨"builtin", "dim"⟩ [.int 0]]))
    = .reject

/-- A named operation instance without structured attributes,
judged against declaration-carried semantics whose declared maps
are empty templates: acceptance does not manufacture map rank
agreement with the instance. -/
private def copyDecl : DeclSemantics where
  args := [{ name := "I", kind := .inputTensor, typeVar := some "T" },
           { name := "O", kind := .outputTensor, typeVar := some "T" }]
  maps := [⟨0, 0, []⟩, ⟨0, 0, []⟩]
  iterators := []
  assignments := [⟨"O", .arg "I"⟩]

private def copyOp : Operation where
  decl := ⟨"linalg", "copy"⟩
  operands := [0, 1]
  results := [(2, tensorType)]
  properties := []
  inherentAttrs := []
  discardableAttrs := []
  successors := []
  regions := [⟨.ssacfg, [⟨0,
    [(3, .ctor .type ⟨"builtin", "f32"⟩ []),
     (4, .ctor .type ⟨"builtin", "f32"⟩ [])],
    [{ decl := ⟨"linalg", "yield"⟩, operands := [3], results := [],
       properties := [], inherentAttrs := [], discardableAttrs := [],
       successors := [], regions := [] } ]⟩]⟩]

#guard obligationVerdict (some copyDecl)
    [(0, tensorType), (1, tensorType)] copyOp = .accept
#guard obligationVerdict (some copyDecl)
    [(0, tensorType), (1, memrefType)] copyOp = .reject
#guard obligationVerdict none
    [(0, tensorType), (1, memrefType)] copyOp = .accept

/- A scalar argument sharing the output's type variable must carry
the output element type: a mismatched scalar rejects, and a missing
carried type is unknown rather than agreement. -/
private def fillDecl : DeclSemantics where
  args := [{ name := "value", kind := .scalar, typeVar := some "T" },
           { name := "O", kind := .outputTensor, typeVar := some "T" }]
  maps := [⟨0, 0, []⟩, ⟨0, 0, []⟩]
  iterators := []
  assignments := [⟨"O", .arg "value"⟩]

#guard typeVarVerdict fillDecl
    [some (.ctor .type ⟨"builtin", "f32"⟩ []), some tensorType] =
  .accept
#guard typeVarVerdict fillDecl
    [some (.ctor .type ⟨"builtin", "i32"⟩ []), some tensorType] =
  .reject
#guard typeVarVerdict fillDecl [none, some tensorType] = .unknown

/-- Memoized maps equal to the derived maps accept; a cache that
disagrees rejects; without carried semantics the cache is unknown,
never accepted on presence. -/
private def memoizedOp (result : Term) : Operation where
  decl := ⟨"linalg", "copy"⟩
  operands := [0, 1]
  results := [(2, tensorType)]
  properties := []
  inherentAttrs := []
  discardableAttrs :=
    [(memoizedIndexingMapsName,
      .ctor .attr ⟨"builtin", "array"⟩
        [.ctor .affine ⟨"builtin", "affineMap"⟩
           [.int 0, .int 0, result],
         .ctor .affine ⟨"builtin", "affineMap"⟩
           [.int 0, .int 0, result]])]
  successors := []
  regions := []

private def memoizedDecl : DeclSemantics where
  args := copyDecl.args
  maps := [⟨0, 0, [.int 0]⟩, ⟨0, 0, [.int 0]⟩]
  iterators := []
  assignments := copyDecl.assignments

#guard memoizedVerdict (some memoizedDecl) (memoizedOp (.int 0)) =
  .accept
#guard memoizedVerdict (some memoizedDecl) (memoizedOp (.int 1)) =
  .reject
#guard memoizedVerdict none (memoizedOp (.int 0)) = .unknown
#guard memoizedVerdict (some memoizedDecl) copyOp = .accept

#print axioms instanceVerdict_reject_of_map_count
#print axioms pureVerdict_reject_of_mixed
#print axioms memoizedVerdict_absent
#print axioms obligationVerdict_absent_carried

end Linalg

end Essence
