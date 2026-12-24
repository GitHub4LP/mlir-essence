import Essence.Inline
import Essence.Engine

/-!
# Inlining splice construction

The construction half of inlining, gated by the hygienic judgment
of `Essence.Inline` and accepted only by the morphism judgment.
The destination block is split at the call site uniformly, for
single-block and multi-block bodies alike: operations before the
call stay in the original block and branch to the renamed entry
block; the renamed body blocks follow; each exit block's return
terminator is replaced by a branch to a fresh continuation block
whose arguments are the call results, carrying the operations
after the call. Uniform splitting avoids a single-block special
case whose terminator handling would differ in kind, not degree.

What the construction does not invent:

- Return terminators are recognized only by a supplied declaration
  list. A block ending in a successor-free operation outside that
  list is `unknown`: its forwarding semantics are the
  `handleTerminator` hook's question, and an accepted hook verdict
  does not tell the construction how to forward.
- The branch operation identity is supplied, not assumed; the
  morphism judgment checks it against its declaration.
- Only an `ssacfg` destination is constructed. Splitting creates
  blocks, so a graph destination is outside the construction even
  for a single-block body, and an unknown destination kind is
  `unknown`, never guessed `ssacfg`.
- Entry-block arguments are renamed fresh and supplied by the
  entry branch from the call operands; boundary inputs are
  substituted by the renaming. The two channels are distinct and
  neither substitutes for the other.
- A call carrying successors, or ending its block, is outside the
  construction: the continuation would need a terminator the
  construction does not supply.

Proposal requires both judgments to accept: the hygienic
inlining judgment for the site, and the construction judgment
for the shape above. Acceptance of the candidate graph remains
the morphism judgment's alone.
-/

namespace Essence

namespace InlineSplice

/-- Supplied identities the construction may use but not invent:
the branch operation, the return declarations it may forward,
and the continuation block identity. -/
structure Plan where
  branchDecl : CtorId
  returnDecls : List CtorId
  continuation : BlockId

/-- A branch operation with no operands or results of its own,
carrying successor operands to one target block. -/
def branchOp (plan : Plan) (target : BlockId)
    (args : List ValueId) : Operation where
  decl := plan.branchDecl
  operands := []
  results := []
  properties := []
  inherentAttrs := []
  discardableAttrs := []
  successors := [(target, args)]
  regions := []

/-- Whether a body block is an exit block the construction can
forward: its last operation is successor-free, result-free, and
declared a return. `none` marks a successor-free terminator the
construction does not recognize. -/
def exitVerdict (plan : Plan) (call : Operation) (b : Block) :
    Verdict :=
  match b.ops.getLast? with
  | none => .unknown
  | some op =>
      if !op.successors.isEmpty then .accept
      else if op.decl ∉ plan.returnDecls then .unknown
      else if !op.results.isEmpty ∨
          op.operands.length ≠ call.results.length then .reject
      else .accept

/-- Construction shape judgment on the destination region,
beside the hygienic judgment: destination kind, entry-argument
channel, exit forwarding, continuation freshness, and call
position. Definite shape violations reject; unrecognized
terminators and non-`ssacfg` destinations are `unknown`.
Nested sites recurse into the destination region, so the gate
covers exactly the sites the construction can reach. -/
def constructionVerdictRegion (plan : Plan) :
    Region → Canonicalize.Path → Definition →
    List (BlockId × BlockId) → Verdict
  | dest, .here bi oi, d, β =>
      match Canonicalize.opAtPath dest (.here bi oi),
          dest.blocks[bi]? with
      | some call, some block =>
          allVerdict
            [if dest.kind = .ssacfg then .accept else .unknown,
             if !call.successors.isEmpty then .reject
               else if oi + 1 ≥ block.ops.length then .unknown
               else .accept,
             match d.graph.body.blocks with
             | [] => .reject
             | entry :: _ =>
                 if entry.args.isEmpty ∨
                     entry.args.length = call.operands.length
                 then .accept else .reject,
             allVerdict (d.graph.body.blocks.map
               (exitVerdict plan call)),
             if plan.continuation ∈ dest.blocks.map Block.id ∨
                 plan.continuation ∈
                   d.graph.body.blocks.filterMap
                     (fun b => β.lookup b.id)
               then .reject else .accept]
      | _, _ => .unknown
  | ⟨_, blocks⟩, .descend bi oi ri rest, d, β =>
      match (blocks[bi]?).bind (fun b =>
          (b.ops[oi]?).bind (fun op => op.regions[ri]?)) with
      | some dest => constructionVerdictRegion plan dest rest d β
      | none => .unknown

/-- Construction shape judgment at a host call site. -/
def constructionVerdict (plan : Plan) (host : Graph)
    (path : Canonicalize.Path) (d : Definition)
    (β : List (BlockId × BlockId)) : Verdict :=
  constructionVerdictRegion plan host.body path d β

/-- Rename successor block identities of a top-level body
operation through `β`. Nested regions keep their own successor
identities: they name blocks of the nested region, not the body. -/
def renameSuccessors (β : List (BlockId × BlockId))
    (op : Operation) : Operation :=
  { op with successors := (op.successors.map
      (fun s => ((β.lookup s.1).getD s.1, s.2))) }

/-- Transform one body block: rename values and successor blocks,
and forward a recognized return terminator to the continuation. -/
def bodyBlock (fuel : Nat) (plan : Plan) (_call : Operation)
    (ρ : Splice.Renaming) (β : List (BlockId × BlockId))
    (b : Block) : Block :=
  let renamedOps := b.ops.map (fun op =>
    renameSuccessors β (Splice.renameOp fuel ρ op))
  let ops := match b.ops.getLast? with
    | some op =>
        if op.successors.isEmpty ∧ op.decl ∈ plan.returnDecls then
          renamedOps.dropLast ++
            [branchOp plan plan.continuation
              (op.operands.map (Splice.renameValue ρ))]
        else renamedOps
    | none => renamedOps
  ⟨(β.lookup b.id).getD b.id,
   b.args.map (fun a => (Splice.renameValue ρ a.1, a.2)), ops⟩

/-- Split the destination block at the call and merge the renamed
body blocks. Outside the construction shape the region is
returned unchanged; proposing the host is harmless because the
gate and the morphism judgment still decide. -/
def spliceRegion (fuel : Nat) (plan : Plan)
    (path : Canonicalize.Path) (d : Definition)
    (ρ : Splice.Renaming) (β : List (BlockId × BlockId)) :
    Region → Region
  | ⟨kind, blocks⟩ =>
      match path with
      | .here bi oi =>
          match blocks[bi]?, d.graph.body.blocks with
          | some block, entry :: _ =>
              match block.ops[oi]? with
              | some call =>
                  let before : Block :=
                    ⟨block.id, block.args,
                     block.ops.take oi ++
                       [branchOp plan
                         ((β.lookup entry.id).getD entry.id)
                         (if entry.args.isEmpty then []
                          else call.operands)]⟩
                  let continuation : Block :=
                    ⟨plan.continuation, call.results,
                     block.ops.drop (oi + 1)⟩
                  ⟨kind, blocks.zipIdx.flatMap (fun (b, i) =>
                    if i = bi then
                      before ::
                        d.graph.body.blocks.map
                          (bodyBlock fuel plan call ρ β) ++
                        [continuation]
                    else [b])⟩
              | none => ⟨kind, blocks⟩
          | _, _ => ⟨kind, blocks⟩
      | .descend bi oi ri rest =>
          ⟨kind, blocks.zipIdx.map (fun (block, i) =>
            if i = bi then
              ⟨block.id, block.args,
                block.ops.zipIdx.map (fun (op, j) =>
                  if j = oi then
                    { op with
                      regions := op.regions.zipIdx.map
                        (fun (r, k) =>
                          if k = ri then
                            spliceRegion fuel plan rest d ρ β r
                          else r) }
                  else op)⟩
            else block)⟩

/-- The inlining candidate graph. -/
def splice (fuel : Nat) (plan : Plan)
    (path : Canonicalize.Path) (host : Graph) (d : Definition)
    (ρ : Splice.Renaming) (β : List (BlockId × BlockId)) :
    Graph :=
  { host with body := spliceRegion fuel plan path d ρ β host.body }

/-- The full proposal gate: hygienic judgment and construction
judgment both accept. Neither alone proposes. -/
def gateVerdict (ctx : DeclarationContext) (oracle : Oracle)
    (fuel : Nat) (noTerminator : Verdict) (hooks : Inline.Hooks)
    (reg : List Inline.OpLegality) (table : SymbolTable)
    (plan : Plan) (host : Graph) (path : Canonicalize.Path)
    (d : Definition) (ρ : Splice.Renaming)
    (β : List (BlockId × BlockId)) : Verdict :=
  Verdict.and
    (Inline.verdict ctx oracle fuel noTerminator hooks reg table
      true host path d ρ β)
    (constructionVerdict plan host path d β)

/-- Inlining as an engine rule at one call site. It proposes the
splice only when the gate accepts; the morphism judgment alone
accepts the candidate. -/
def rule (ctx : DeclarationContext) (oracle : Oracle)
    (fuel : Nat) (noTerminator : Verdict) (hooks : Inline.Hooks)
    (reg : List Inline.OpLegality) (table : SymbolTable)
    (plan : Plan) (path : Canonicalize.Path) (d : Definition)
    (ρ : Splice.Renaming) (β : List (BlockId × BlockId)) :
    Engine.Rule where
  name := "inline"
  propose := fun host =>
    if gateVerdict ctx oracle fuel noTerminator hooks reg table
        plan host path d ρ β = .accept
    then [splice fuel plan path host d ρ β]
    else []

/-- Every proposal passed both the hygienic judgment and the
construction judgment. -/
theorem mem_rule_propose {ctx : DeclarationContext}
    {oracle : Oracle} {fuel : Nat} {noTerminator : Verdict}
    {hooks : Inline.Hooks} {reg : List Inline.OpLegality}
    {table : SymbolTable} {plan : Plan}
    {path : Canonicalize.Path} {d : Definition}
    {ρ : Splice.Renaming} {β : List (BlockId × BlockId)}
    {host tgt : Graph}
    (h : tgt ∈ (rule ctx oracle fuel noTerminator hooks reg table
      plan path d ρ β).propose host) :
    Inline.verdict ctx oracle fuel noTerminator hooks reg table
        true host path d ρ β = .accept ∧
      constructionVerdict plan host path d β = .accept ∧
      tgt = splice fuel plan path host d ρ β := by
  unfold rule at h
  dsimp only at h
  by_cases hg : gateVerdict ctx oracle fuel noTerminator hooks
      reg table plan host path d ρ β = .accept
  · rw [if_pos hg] at h
    simp only [List.mem_singleton] at h
    unfold gateVerdict at hg
    rw [Verdict.and_accept_iff] at hg
    exact ⟨hg.1, hg.2, h⟩
  · rw [if_neg hg] at h
    simp at h

/-- A non-`ssacfg` destination never accepts the construction
judgment: splitting creates blocks, and the construction does
not guess the destination kind. -/
theorem constructionVerdict_ne_accept_of_kind
    {plan : Plan} {host : Graph} {bi oi : Nat}
    {d : Definition} {β : List (BlockId × BlockId)}
    {call : Operation} {block : Block}
    (hcall : Canonicalize.opAtPath host.body (.here bi oi) =
      some call)
    (hblock : host.body.blocks[bi]? = some block)
    (hkind : host.body.kind ≠ .ssacfg) :
    constructionVerdict plan host (.here bi oi) d β ≠ .accept := by
  intro h
  unfold constructionVerdict constructionVerdictRegion at h
  rw [hcall, hblock] at h
  rw [allVerdict_accept_iff] at h
  have := h (if host.body.kind = .ssacfg then Verdict.accept
    else Verdict.unknown) (by simp)
  rw [if_neg hkind] at this
  exact absurd this (by simp)

/-- An unrecognized successor-free terminator blocks the
construction judgment without rejecting the site: forwarding
semantics are not the construction's to invent. -/
theorem exitVerdict_unrecognized {plan : Plan} {call : Operation}
    {b : Block} {op : Operation}
    (hlast : b.ops.getLast? = some op)
    (hsucc : op.successors = [])
    (hdecl : op.decl ∉ plan.returnDecls) :
    exitVerdict plan call b = .unknown := by
  unfold exitVerdict
  rw [hlast]
  dsimp only
  rw [if_neg (by simp [hsucc]), if_pos hdecl]

/-- A continuation identity colliding with a destination block
rejects the construction. -/
theorem constructionVerdict_reject_of_continuation
    {plan : Plan} {host : Graph} {bi oi : Nat}
    {d : Definition} {β : List (BlockId × BlockId)}
    {call : Operation} {block : Block}
    (hcall : Canonicalize.opAtPath host.body (.here bi oi) =
      some call)
    (hblock : host.body.blocks[bi]? = some block)
    (hmem : plan.continuation ∈
      host.body.blocks.map Block.id) :
    constructionVerdict plan host (.here bi oi) d β = .reject := by
  unfold constructionVerdict constructionVerdictRegion
  rw [hcall, hblock]
  apply allVerdict_reject_of_mem
    (v := if plan.continuation ∈
        host.body.blocks.map Block.id ∨
        plan.continuation ∈ d.graph.body.blocks.filterMap
          (fun b => β.lookup b.id)
      then Verdict.reject else Verdict.accept) (by simp)
  rw [if_pos (Or.inl hmem)]

/-- An applied inlining step's target is well-formed and
cast-free by morphism acceptance; the splice adds no acceptance
of its own. -/
theorem applied_wellFormed {ec : Engine.Context}
    {ctx : DeclarationContext} {oracle : Oracle} {fuel : Nat}
    {noTerminator : Verdict} {hooks : Inline.Hooks}
    {reg : List Inline.OpLegality} {table : SymbolTable}
    {plan : Plan} {path : Canonicalize.Path} {d : Definition}
    {ρ : Splice.Renaming} {β : List (BlockId × BlockId)}
    {src tgt : Graph}
    (h : Engine.candidateVerdict ec
      (rule ctx oracle fuel noTerminator hooks reg table plan
        path d ρ β) src tgt = .accept) :
    WellFormed.graphVerdict ec.declarations ec.oracle ec.wfFuel
        ec.noTerminator tgt = .accept ∧
      castResidueVerdict (Definition.regionOps tgt.body) =
        .accept :=
  Engine.applied_target_wellFormed h


/-! Specification example: a two-block body splices into split,
renamed body, and continuation blocks, in that order. -/

private def exampleOp (decl : CtorId) (operands : List ValueId)
    (results : List (ValueId × Term))
    (successors : List (BlockId × List ValueId)) : Operation where
  decl := decl
  operands := operands
  results := results
  properties := []
  inherentAttrs := []
  discardableAttrs := []
  successors := successors
  regions := []

example :
    ((splice 4 ⟨⟨"cf", "br"⟩, [⟨"func", "return"⟩], 99⟩
      (.here 0 0)
      ⟨⟨[], []⟩, ⟨.ssacfg, [⟨0, [],
        [exampleOp ⟨"func", "call"⟩ [1] [(2, .var 0)] [],
         exampleOp ⟨"example", "use"⟩ [2] [] []]⟩]⟩⟩
      ⟨⟨"example", "f"⟩,
       ⟨⟨[(1, .var 0)], [(3, .var 0)]⟩,
        ⟨.ssacfg,
         [⟨0, [(4, .var 0)],
           [exampleOp ⟨"cf", "br"⟩ [] [] [(1, [4])]]⟩,
          ⟨1, [(5, .var 0)],
           [exampleOp ⟨"func", "return"⟩ [5] [] []]⟩]⟩⟩,
       "example"⟩
      [(4, 40), (5, 50)] [(0, 10), (1, 11)]).body.blocks.map
        Block.id) = [0, 10, 11, 99] := by
  decide

#print axioms mem_rule_propose
#print axioms constructionVerdict_ne_accept_of_kind
#print axioms exitVerdict_unrecognized
#print axioms constructionVerdict_reject_of_continuation
#print axioms applied_wellFormed

end InlineSplice

end Essence
