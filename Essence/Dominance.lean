import Essence.Conformance

/-!
# Dominance and scope judgment

Scoping composes three layers: hierarchy, region kind, and CFG dominance.
This module defines that judgment over a graph whose boundary inputs are
the initially visible values.

- In an SSACFG region, a use of a value defined in the region requires the
  definition to dominate the use: block dominance in the CFG, plus order
  within a block. Block arguments dominate their whole block.
- In a graph region, every value defined in the region is in scope
  throughout it; order is not meaningful and cycles are allowed.
- A use inside a nested region may capture exactly the values visible at
  the parent operation. A value defined inside a nested region is never
  visible outside it.
- Unknown region kind yields `unknown`. Fuel exhaustion yields `unknown`,
  never a guessed verdict.
- A boundary output must be visible at every exit of the body, where
  an exit is a block with no outgoing successor edge: structural
  conversion moves a result's definition from an entry-block
  operation to a join block argument, and entry visibility alone
  would leave that output undecided although every exit sees it.
  With no exit the output is never yielded, which is `unknown`, not
  acceptance; an exit that cannot see the output rejects, because
  that path leaves the graph without yielding it.
- Unreachable blocks are rejected rather than relaxed: dominance over an
  unreachable block is vacuous in the official verifier, and this model
  deliberately does not inherit that relaxation.

Successor edges are taken from every operation's successor slots.
Restricting successors to terminators is a declaration-level obligation
checked by conformance and mechanism summaries, not assumed here.
-/

namespace Essence

namespace Dominance

/-- Definitions at the top level of a region: block arguments and results
of operations directly in its blocks, with block and order position.
Block arguments sit at position zero, before every operation. Definitions
inside nested regions are not top-level and never leak out. -/
def topLevelDefs (r : Region) : List (ValueId × BlockId × Nat) :=
  r.blocks.flatMap (fun b =>
    b.args.map (fun v => (v.1, b.id, 0)) ++
    b.ops.zipIdx.flatMap (fun p =>
      p.1.results.map (fun v => (v.1, b.id, p.2 + 1))))

/-- CFG edges of a region from successor slots. -/
def edges (r : Region) : List (BlockId × BlockId) :=
  r.blocks.flatMap (fun b =>
    b.ops.flatMap (fun op => op.successors.map (fun s => (b.id, s.1))))

private def expand (es : List (BlockId × BlockId)) (excluded : Option BlockId)
    (visited : List BlockId) : List BlockId :=
  visited ++ (es.filter (fun e =>
    e.1 ∈ visited && !(excluded == some e.2) && e.2 ∉ visited)).map Prod.snd

private def reachableGo : Nat → List (BlockId × BlockId) → Option BlockId →
    List BlockId → List BlockId
  | 0, _, _, visited => visited
  | fuel + 1, es, excluded, visited =>
      reachableGo fuel es excluded (expand es excluded visited)

/-- Blocks reachable from the entry block, optionally with one block
removed. Removing the entry block leaves nothing reachable. -/
def reachable (r : Region) (excluded : Option BlockId) : List BlockId :=
  match r.blocks with
  | [] => []
  | b :: _ =>
      if excluded == some b.id then []
      else reachableGo (r.blocks.length + 1) (edges r) excluded [b.id]

/-- Block `a` dominates block `b` when `b` is reachable and every path
from the entry to `b` passes through `a`, checked by removal. -/
def dominates (r : Region) (a b : BlockId) : Bool :=
  a == b || (b ∈ reachable r none && b ∉ reachable r (some a))

theorem dominates_refl (r : Region) (a : BlockId) : dominates r a a = true := by
  simp [dominates]

/-- The entry block dominates every reachable block: removing it
leaves nothing reachable. An unreachable block is not dominated by
the entry under this definition unless it is the entry; unreachable
blocks reject in `regionVerdict` rather than inheriting vacuous
dominance. -/
theorem dominates_entry {entry : Block} {rest : List Block}
    {kind : RegionKind} {b : BlockId}
    (h : b ∈ reachable ⟨kind, entry :: rest⟩ none) :
    dominates ⟨kind, entry :: rest⟩ entry.id b = true := by
  have hexcluded :
      reachable ⟨kind, entry :: rest⟩ (some entry.id) = [] := by
    simp [reachable]
  unfold dominates
  simp [hexcluded, h]

/-- Values visible at a point in an SSACFG region: the outer visible set
plus top-level definitions dominating that point. -/
def visibleAt (r : Region) (outer : List ValueId) (block : BlockId)
    (pos : Nat) : List ValueId :=
  outer ++ (topLevelDefs r).filterMap (fun d =>
    if dominates r d.2.1 block && (d.2.1 != block || d.2.2 < pos)
    then some d.1 else none)

/-- Verdicts for the direct SSA uses of an operation. -/
def useVerdicts (visible : List ValueId) (op : Operation) : List Verdict :=
  (op.operands ++ op.successors.flatMap Prod.snd).map
    (fun u => if u ∈ visible then .accept else .reject)

/-- Scope verdict of one region given the values visible from above. -/
def regionVerdict : Nat → List ValueId → Region → Verdict
  | 0, _, _ => .unknown
  | fuel + 1, outer, r =>
      match r.kind with
      | .unknown => .unknown
      | .graph =>
          if r.blocks.length > 1 then .reject
          else
            let visible := outer ++ (topLevelDefs r).map Prod.fst
            allVerdict (r.blocks.flatMap (fun b =>
              b.ops.flatMap (fun op =>
                useVerdicts visible op ++
                op.regions.map (regionVerdict fuel visible))))
      | .ssacfg =>
          let reachableBlocks := reachable r none
          allVerdict (r.blocks.flatMap (fun b =>
            (if b.id ∈ reachableBlocks then .accept else .reject) ::
            b.ops.zipIdx.flatMap (fun p =>
              let visible := visibleAt r outer b.id (p.2 + 1)
              useVerdicts visible p.1 ++
              p.1.regions.map (regionVerdict fuel visible))))

theorem regionVerdict_unknown_kind {fuel : Nat} {outer : List ValueId}
    {r : Region} (h : r.kind = .unknown) :
    regionVerdict (fuel + 1) outer r = .unknown := by
  obtain ⟨kind, blocks⟩ := r
  simp only [] at h
  subst h
  rfl

/-- Exit blocks of a region: blocks with no outgoing successor
edge. A block whose terminator carries no successor is where the
region yields its boundary outputs; a region where every block
branches has no exit. -/
def exitBlocks (r : Region) : List Block :=
  r.blocks.filter (fun b => !(edges r).any (fun e => e.1 == b.id))

/-- Boundary-output scope verdict of one output. A boundary input
forwarded as output is visible everywhere; an undefined output
rejects. In a graph region a defined output is in scope
throughout. In an SSACFG body the output must be visible at the
end of every exit block: acceptance when every exit sees it,
rejection when some exit cannot, and `unknown` when the body has
no exit to yield it or its kind is unknown. -/
def outputVerdict (g : Graph) (v : ValueId) : Verdict :=
  let outer := g.boundary.inputs.map Prod.fst
  let defined := (topLevelDefs g.body).map Prod.fst
  if v ∈ outer then .accept
  else if v ∉ defined then .reject
  else match g.body.kind with
    | .graph => .accept
    | .unknown => .unknown
    | .ssacfg =>
        match (exitBlocks g.body).map
            (fun b => (b.id, b.ops.length)) with
        | [] => .unknown
        | exits =>
            if exits.all (fun p =>
                v ∈ visibleAt g.body outer p.1 (p.2 + 1))
            then .accept else .reject

theorem outputVerdict_outer {g : Graph} {v : ValueId}
    (h : v ∈ g.boundary.inputs.map Prod.fst) :
    outputVerdict g v = .accept := by
  simp [outputVerdict, h]

theorem outputVerdict_undefined {g : Graph} {v : ValueId}
    (houter : v ∉ g.boundary.inputs.map Prod.fst)
    (hdefined : v ∉ (topLevelDefs g.body).map Prod.fst) :
    outputVerdict g v = .reject := by
  simp [outputVerdict, houter, hdefined]

theorem outputVerdict_no_exit {g : Graph} {v : ValueId}
    (houter : v ∉ g.boundary.inputs.map Prod.fst)
    (hdefined : v ∈ (topLevelDefs g.body).map Prod.fst)
    (hkind : g.body.kind = .ssacfg)
    (hexits : exitBlocks g.body = []) :
    outputVerdict g v = .unknown := by
  simp [outputVerdict, houter, hdefined, hkind, hexits]

/-- Dominance/scope verdict of a whole graph: boundary inputs are
the initially visible values, conjoined with the region verdict
and one boundary-output scope verdict per output. -/
def graphVerdict (fuel : Nat) (g : Graph) : Verdict :=
  Verdict.and
    (regionVerdict fuel (g.boundary.inputs.map Prod.fst) g.body)
    (allVerdict (g.boundary.outputs.map
      (fun o => outputVerdict g o.1)))

/-! Specification examples: the same cyclic use is legal in a graph
region and illegal in an SSACFG region. -/

private def cyclicOp : Operation where
  decl := ⟨"test", "op"⟩
  operands := [1]
  results := [(1, .ctor .type ⟨"builtin", "index"⟩ [])]
  properties := []
  inherentAttrs := []
  discardableAttrs := []
  successors := []
  regions := []

example : regionVerdict 2 [] ⟨.graph, [⟨0, [], [cyclicOp]⟩]⟩ = .accept := by
  decide

example : regionVerdict 2 [] ⟨.ssacfg, [⟨0, [], [cyclicOp]⟩]⟩ = .reject := by
  decide

example : regionVerdict 2 [] ⟨.unknown, [⟨0, [], [cyclicOp]⟩]⟩ = .unknown := by
  decide

/-! A definition in one CFG branch does not dominate a use in the
join block; the same use of an entry-block definition accepts. This
isolates block dominance from intra-block order. -/

private def branchOp (succ : BlockId) : Operation where
  decl := ⟨"cf", "br"⟩
  operands := []
  results := []
  properties := []
  inherentAttrs := []
  discardableAttrs := []
  successors := [(succ, [])]
  regions := []

private def condBranchOp : Operation where
  decl := ⟨"cf", "cond_br"⟩
  operands := []
  results := []
  properties := []
  inherentAttrs := []
  discardableAttrs := []
  successors := [(1, []), (2, [])]
  regions := []

private def defOp (v : ValueId) : Operation where
  decl := ⟨"test", "def"⟩
  operands := []
  results := [(v, .ctor .type ⟨"builtin", "index"⟩ [])]
  properties := []
  inherentAttrs := []
  discardableAttrs := []
  successors := []
  regions := []

private def useOp (v : ValueId) : Operation where
  decl := ⟨"test", "use"⟩
  operands := [v]
  results := []
  properties := []
  inherentAttrs := []
  discardableAttrs := []
  successors := []
  regions := []

example :
    regionVerdict 2 [] ⟨.ssacfg,
      [⟨0, [], [condBranchOp]⟩,
       ⟨1, [], [defOp 1, branchOp 3]⟩,
       ⟨2, [], [branchOp 3]⟩,
       ⟨3, [], [useOp 1]⟩]⟩ = .reject := by
  decide

example :
    regionVerdict 2 [] ⟨.ssacfg,
      [⟨0, [], [defOp 1, condBranchOp]⟩,
       ⟨1, [], [branchOp 3]⟩,
       ⟨2, [], [branchOp 3]⟩,
       ⟨3, [], [useOp 1]⟩]⟩ = .accept := by
  decide

#print axioms dominates_refl
#print axioms regionVerdict_unknown_kind
#print axioms dominates_entry

end Dominance

end Essence
