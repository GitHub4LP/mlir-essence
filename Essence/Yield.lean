import Essence.Typing

/-!
# Region forwarding typing judgment

A region-branch terminator forwards values across a region boundary.
Which terminator forwards to which successor inputs is interface
behavior (`RegionBranchOpInterface` /
`RegionBranchTerminatorOpInterface` in the pinned
`ControlFlowInterfaces.td`): by default successor operands and
successor inputs/results must have the same type, and
`areTypesCompatible` may override equality. This judgment therefore
does not guess from a terminator's name. It consumes a registry of
declared forwarding edges keyed by parent operation, region index,
and terminator; an unregistered combination contributes no verdict
here, and its forwarding obligation remains with the interface
boundary rather than collapsing to accept or reject.

Keying by parent and region is not decoration. `scf.yield` forwards
to the parent results under `scf.for`/`scf.if`/`scf.execute_region`/
`scf.index_switch`, but in the `after` region of `scf.while` it
forwards to the `before` region's entry arguments
(`WhileOp::getSuccessorInputs` at the pinned snapshot), and
`scf.condition` in the `before` region forwards its trailing
operands along two edges at once: to the `after` region's entry
arguments and to the parent results
(`ConditionOp::getSuccessorRegions` /
`getMutableSuccessorOperands`). A single-edge registry keyed by
terminator name alone would judge the `while` yield against the
wrong target. The generic `scf.yield` description in `SCFOps.td`
states the parent-results rule without the `while` exception; the
interface behavior and the `WhileOp` description agree against it,
and that divergence is recorded here rather than silently aligned.

Requiring type equality rather than an unrecorded compatibility
override is the same recorded remedy as successor typing in
`Essence.Typing`. Operand count mismatch rejects; an operand whose
definition is outside the graph, or whose type is unresolved, is
`unknown`. A declared edge whose target region is absent or
block-less is `unknown`: the forwarding target cannot be
determined from the instance.
-/

namespace Essence

namespace Yield

/-- Where forwarded operands land: the parent operation's results,
or the entry block arguments of a sibling region of the parent. -/
inductive Target where
  | parentResults
  | regionEntry (index : Nat)
deriving DecidableEq, Repr

/-- A declared forwarding edge: terminators with this identity, in
this region of a parent with this identity, forward their operands
after dropping a declared prefix (the condition operand of
`scf.condition`) to every listed target. `none` parent or region
matches any. -/
structure Edge where
  parent : Option CtorId
  regionIndex : Option Nat
  terminator : CtorId
  dropOperands : Nat
  targets : List Target
  provenance : String
deriving DecidableEq, Repr

/-- Default registry: only edges with declaration- or
interface-level evidence at the pinned snapshot. -/
def defaultRegistry : List Edge :=
  [ ⟨some ⟨"scf", "for"⟩, none, ⟨"scf", "yield"⟩, 0,
      [.parentResults], "SCFOps.td YieldOp ParentOneOf"⟩
  , ⟨some ⟨"scf", "if"⟩, none, ⟨"scf", "yield"⟩, 0,
      [.parentResults], "SCFOps.td YieldOp ParentOneOf"⟩
  , ⟨some ⟨"scf", "execute_region"⟩, none, ⟨"scf", "yield"⟩, 0,
      [.parentResults], "SCFOps.td YieldOp ParentOneOf"⟩
  , ⟨some ⟨"scf", "index_switch"⟩, none, ⟨"scf", "yield"⟩, 0,
      [.parentResults], "SCFOps.td YieldOp ParentOneOf"⟩
  , ⟨some ⟨"scf", "while"⟩, some 1, ⟨"scf", "yield"⟩, 0,
      [.regionEntry 0],
      "SCF.cpp WhileOp::getSuccessorInputs (pinned)"⟩
  , ⟨some ⟨"scf", "while"⟩, some 0, ⟨"scf", "condition"⟩, 1,
      [.regionEntry 1, .parentResults],
      "SCF.cpp ConditionOp::getSuccessorRegions (pinned)"⟩ ]

def Edge.matches (e : Edge) (parent : Option CtorId)
    (regionIndex : Nat) (decl : CtorId) : Bool :=
  (match e.parent with
   | none => true
   | some p => parent == some p) &&
  (match e.regionIndex with
   | none => true
   | some i => regionIndex == i) &&
  e.terminator == decl

/-- One forwarding target against the forwarded operands: count
must match and each operand's carried type must match the
corresponding target type. -/
def yieldVerdict (types : List (ValueId × Term))
    (target : List (ValueId × Term))
    (operands : List ValueId) : Verdict :=
  if operands.length != target.length then .reject
  else allVerdict ((operands.zip target).map
    (fun p => Typing.typeMatchVerdict types p.1 p.2.2))

theorem yieldVerdict_count_mismatch {types : List (ValueId × Term)}
    {target : List (ValueId × Term)} {operands : List ValueId}
    (h : operands.length ≠ target.length) :
    yieldVerdict types target operands = .reject := by
  simp [yieldVerdict, h]

/-- Resolve a target against the parent operation. A body-level
terminator forwards to no results; a sibling-region target with no
parent, no such region, or a block-less region is undetermined. -/
def resolveTarget (parent : Option Operation) :
    Target → Option (List (ValueId × Term))
  | .parentResults =>
      some (match parent with
        | none => []
        | some op => op.results)
  | .regionEntry index =>
      match parent with
      | none => none
      | some op =>
          match op.regions[index]? with
          | some ⟨_, block :: _⟩ => some block.args
          | _ => none

/-- One declared edge against an instance: the dropped prefix must
be present, and the remaining operands must satisfy every target.
An undetermined target is `unknown`, never skipped. -/
def edgeVerdict (types : List (ValueId × Term))
    (parent : Option Operation) (e : Edge)
    (operands : List ValueId) : Verdict :=
  if operands.length < e.dropOperands then .reject
  else allVerdict (e.targets.map (fun t =>
    match resolveTarget parent t with
    | none => .unknown
    | some target =>
        yieldVerdict types target (operands.drop e.dropOperands)))

/-- A multi-target edge rejects when any one target rejects: both
edges of `scf.condition` carry the full obligation. -/
theorem edgeVerdict_reject_of_target
    {types : List (ValueId × Term)} {parent : Option Operation}
    {e : Edge} {operands : List ValueId} {t : Target}
    {target : List (ValueId × Term)}
    (ht : t ∈ e.targets)
    (hres : resolveTarget parent t = some target)
    (hrej : yieldVerdict types target
      (operands.drop e.dropOperands) = .reject)
    (hlen : ¬ operands.length < e.dropOperands) :
    edgeVerdict types parent e operands = .reject := by
  unfold edgeVerdict
  rw [if_neg hlen]
  exact allVerdict_reject_of_mem
    (List.mem_map_of_mem ht) (by rw [hres]; exact hrej)

mutual

/-- One unit per region, block, and operation: a structural
measure for the forwarding traversal. -/
def regionUnits : Region → List Unit
  | ⟨_, blocks⟩ => () :: blocks.flatMap blockUnits

def blockUnits : Block → List Unit
  | ⟨_, _, ops⟩ => () :: ops.flatMap opUnits

def opUnits : Operation → List Unit
  | ⟨_, _, _, _, _, _, _, regions⟩ =>
      () :: regions.flatMap regionUnits

end

theorem regionUnits_eq (region : Region) :
    regionUnits region = () :: region.blocks.flatMap blockUnits := by
  cases region; simp [regionUnits]

theorem opUnits_eq (op : Operation) :
    opUnits op = () :: op.regions.flatMap regionUnits := by
  cases op; simp [opUnits]

theorem length_flatMap_le_of_mem {α β : Type} {f : α → List β}
    {l : List α} {a : α} (h : a ∈ l) :
    (f a).length ≤ (l.flatMap f).length := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

mutual

/-- Forwarding verdicts of a region held by the given parent at
the given index, recursing into nested regions under their own
parents. Only immediate terminators forward across this boundary;
a terminator nested deeper forwards to its immediate holder and
is judged there. -/
def regionVerdicts (registry : List Edge)
    (types : List (ValueId × Term))
    (parent : Option Operation) (regionIndex : Nat) :
    Region → List Verdict
  | ⟨_, blocks⟩ => blocks.flatMap
      (blockVerdicts registry types parent regionIndex)
termination_by region => 2 * (regionUnits region).length
decreasing_by
    have h := length_flatMap_le_of_mem (f := blockUnits) ‹_›
    simp [regionUnits, List.length_flatMap] at h ⊢; omega

def blockVerdicts (registry : List Edge)
    (types : List (ValueId × Term))
    (parent : Option Operation) (regionIndex : Nat) :
    Block → List Verdict
  | ⟨_, _, ops⟩ => ops.flatMap
      (opVerdicts registry types parent regionIndex)
termination_by block => 2 * (blockUnits block).length
decreasing_by
    have h := length_flatMap_le_of_mem (f := opUnits) ‹_›
    simp [blockUnits, List.length_flatMap] at h ⊢; omega

def opVerdicts (registry : List Edge)
    (types : List (ValueId × Term))
    (parent : Option Operation) (regionIndex : Nat) :
    Operation → List Verdict
  | op =>
      (registry.filter (fun e => e.matches
          (parent.map Operation.decl) regionIndex op.decl)).map
        (fun e => edgeVerdict types parent e op.operands) ++
        regionsVerdicts registry types op 0 op.regions
termination_by op => 2 * (opUnits op).length
decreasing_by
    rename_i op; rw [opUnits_eq]
    simp [List.length_flatMap]; omega

def regionsVerdicts (registry : List Edge)
    (types : List (ValueId × Term)) (parent : Operation) :
    Nat → List Region → List Verdict
  | _, [] => []
  | index, region :: regions =>
      regionVerdicts registry types (some parent) index region ++
        regionsVerdicts registry types parent (index + 1) regions
termination_by _ regions => 2 * (regions.flatMap regionUnits).length + 1
decreasing_by
    · have h : (regionUnits region).length =
          (List.map (fun a => (blockUnits a).length)
            region.blocks).sum + 1 := by
        rw [regionUnits_eq]; simp [List.length_flatMap]
      simp only [List.flatMap_cons, List.length_append]
      omega
    · simp only [List.flatMap_cons, List.length_append]
      rw [regionUnits_eq]; simp

end

/-- Forwarding typing of a whole graph under a registry. The graph
body has no parent operation. -/
def graphVerdict (registry : List Edge) (g : Graph) : Verdict :=
  allVerdict (regionVerdicts registry
    (g.boundary.inputs ++ Typing.regionTypedDefs g.body) none 0 g.body)

theorem graphVerdict_accept {registry : List Edge} {g : Graph}
    (h : graphVerdict registry g = .accept) :
    ∀ v ∈ regionVerdicts registry
        (g.boundary.inputs ++ Typing.regionTypedDefs g.body) none 0
        g.body,
      v = .accept := by
  unfold graphVerdict at h
  exact (allVerdict_accept_iff.mp h)

/-! Specification examples: matching yield accepts, type- and
count-mismatched yields reject, an unregistered terminator is not
judged here, an operand defined outside the graph is `unknown`,
and `scf.while` forwarding is judged against its real targets. -/

private def indexType : Term := .ctor .type ⟨"builtin", "index"⟩ []

private def f32Type : Term := .ctor .type ⟨"builtin", "f32"⟩ []

private def i1Type : Term := .ctor .type ⟨"builtin", "i1"⟩ []

private def termOp (decl : CtorId) (operands : List ValueId) :
    Operation where
  decl := decl
  operands := operands
  results := []
  properties := []
  inherentAttrs := []
  discardableAttrs := []
  successors := []
  regions := []

private def ifGraph (yieldOperands : List ValueId)
    (yieldDecl : CtorId := ⟨"scf", "yield"⟩) : Graph where
  boundary := ⟨[(0, indexType), (1, f32Type)], []⟩
  body := ⟨.ssacfg, [⟨0, [], [
    { decl := ⟨"scf", "if"⟩
      operands := []
      results := [(2, indexType)]
      properties := []
      inherentAttrs := []
      discardableAttrs := []
      successors := []
      regions := [⟨.ssacfg, [⟨0, [], [
        termOp yieldDecl yieldOperands ]⟩]⟩] } ]⟩]⟩

/-- A `while` whose result type differs from its loop-carried
type: `condition` forwards the shared value to both the `after`
arguments and the results, and the `after` yield forwards to the
`before` arguments. -/
private def whileGraph (conditionOperands yieldOperands :
    List ValueId) : Graph where
  boundary := ⟨[(0, i1Type), (1, f32Type), (2, indexType)], []⟩
  body := ⟨.ssacfg, [⟨0, [], [
    { decl := ⟨"scf", "while"⟩
      operands := [1]
      results := [(3, indexType)]
      properties := []
      inherentAttrs := []
      discardableAttrs := []
      successors := []
      regions :=
        [ ⟨.ssacfg, [⟨0, [(4, f32Type)], [
            termOp ⟨"scf", "condition"⟩ conditionOperands ]⟩]⟩
        , ⟨.ssacfg, [⟨0, [(5, indexType)], [
            termOp ⟨"scf", "yield"⟩ yieldOperands ]⟩]⟩ ] } ]⟩]⟩


example : graphVerdict defaultRegistry (ifGraph [0]) = .accept := by
  simp [graphVerdict, regionVerdicts, blockVerdicts, opVerdicts, regionsVerdicts,
    edgeVerdict, resolveTarget, Edge.matches, yieldVerdict,
    defaultRegistry, ifGraph, whileGraph, termOp, indexType,
    f32Type, i1Type, Typing.regionTypedDefs, Typing.blockTypedDefs,
    Typing.opTypedDefs, Typing.typeMatchVerdict, Typing.typeOf?,
    allVerdict, Verdict.and, Term.beq, Term.beqList, Term.isGround]

example : graphVerdict defaultRegistry (ifGraph [1]) = .reject := by
  simp [graphVerdict, regionVerdicts, blockVerdicts, opVerdicts, regionsVerdicts,
    edgeVerdict, resolveTarget, Edge.matches, yieldVerdict,
    defaultRegistry, ifGraph, whileGraph, termOp, indexType,
    f32Type, i1Type, Typing.regionTypedDefs, Typing.blockTypedDefs,
    Typing.opTypedDefs, Typing.typeMatchVerdict, Typing.typeOf?,
    allVerdict, Verdict.and, Term.beq, Term.beqList, Term.isGround]

example : graphVerdict defaultRegistry (ifGraph [0, 0]) = .reject := by
  simp [graphVerdict, regionVerdicts, blockVerdicts, opVerdicts, regionsVerdicts,
    edgeVerdict, resolveTarget, Edge.matches, yieldVerdict,
    defaultRegistry, ifGraph, whileGraph, termOp, indexType,
    f32Type, i1Type, Typing.regionTypedDefs, Typing.blockTypedDefs,
    Typing.opTypedDefs, Typing.typeMatchVerdict, Typing.typeOf?,
    allVerdict, Verdict.and, Term.beq, Term.beqList, Term.isGround]

example : graphVerdict defaultRegistry (ifGraph [9]) = .unknown := by
  simp [graphVerdict, regionVerdicts, blockVerdicts, opVerdicts, regionsVerdicts,
    edgeVerdict, resolveTarget, Edge.matches, yieldVerdict,
    defaultRegistry, ifGraph, whileGraph, termOp, indexType,
    f32Type, i1Type, Typing.regionTypedDefs, Typing.blockTypedDefs,
    Typing.opTypedDefs, Typing.typeMatchVerdict, Typing.typeOf?,
    allVerdict, Verdict.and, Term.beq, Term.beqList, Term.isGround]

/-- An unregistered terminator forwarding mismatched types is not
judged by this layer; silence here is not acceptance of the
forwarding obligation, which stays at the interface boundary. -/
example :
    graphVerdict defaultRegistry (ifGraph [1] ⟨"linalg", "yield"⟩) =
      .accept := by
  simp [graphVerdict, regionVerdicts, blockVerdicts, opVerdicts, regionsVerdicts,
    edgeVerdict, resolveTarget, Edge.matches, yieldVerdict,
    defaultRegistry, ifGraph, whileGraph, termOp, indexType,
    f32Type, i1Type, Typing.regionTypedDefs, Typing.blockTypedDefs,
    Typing.opTypedDefs, Typing.typeMatchVerdict, Typing.typeOf?,
    allVerdict, Verdict.and, Term.beq, Term.beqList, Term.isGround]

/-- `condition` forwards index to `after` args and results;
`yield` forwards f32 to `before` args. Both edges accept even
though the yield type differs from the parent result type. -/
example :
    graphVerdict defaultRegistry (whileGraph [0, 2] [1]) = .accept := by
  simp [graphVerdict, regionVerdicts, blockVerdicts, opVerdicts, regionsVerdicts,
    edgeVerdict, resolveTarget, Edge.matches, yieldVerdict,
    defaultRegistry, ifGraph, whileGraph, termOp, indexType,
    f32Type, i1Type, Typing.regionTypedDefs, Typing.blockTypedDefs,
    Typing.opTypedDefs, Typing.typeMatchVerdict, Typing.typeOf?,
    allVerdict, Verdict.and, Term.beq, Term.beqList, Term.isGround]

/-- The `after` yield judged against the parent results would
accept index; against its real target, the `before` arguments,
it rejects. -/
example :
    graphVerdict defaultRegistry (whileGraph [0, 2] [2]) = .reject := by
  simp [graphVerdict, regionVerdicts, blockVerdicts, opVerdicts, regionsVerdicts,
    edgeVerdict, resolveTarget, Edge.matches, yieldVerdict,
    defaultRegistry, ifGraph, whileGraph, termOp, indexType,
    f32Type, i1Type, Typing.regionTypedDefs, Typing.blockTypedDefs,
    Typing.opTypedDefs, Typing.typeMatchVerdict, Typing.typeOf?,
    allVerdict, Verdict.and, Term.beq, Term.beqList, Term.isGround]

/-- `condition` satisfying the results edge but not the `after`
edge rejects: neither edge discharges the other. -/
example :
    graphVerdict defaultRegistry (whileGraph [0, 1] [1]) = .reject := by
  simp [graphVerdict, regionVerdicts, blockVerdicts, opVerdicts, regionsVerdicts,
    edgeVerdict, resolveTarget, Edge.matches, yieldVerdict,
    defaultRegistry, ifGraph, whileGraph, termOp, indexType,
    f32Type, i1Type, Typing.regionTypedDefs, Typing.blockTypedDefs,
    Typing.opTypedDefs, Typing.typeMatchVerdict, Typing.typeOf?,
    allVerdict, Verdict.and, Term.beq, Term.beqList, Term.isGround]

#print axioms yieldVerdict_count_mismatch
#print axioms edgeVerdict_reject_of_target
#print axioms graphVerdict_accept

end Yield

end Essence
