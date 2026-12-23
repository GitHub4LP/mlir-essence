import Mathlib.Tactic
import Essence.Schema

/-!
# Graph structure and boundary

The graph is the layered MLIR structure: operations with six slot kinds,
blocks with arguments, regions with kinds. Value identity is its definition
point, and every definition — operation result, block argument, boundary
input — carries the value's type as a term, as in the generic form's
function type and the block argument list (LangRef, Operations and Blocks).
A use carries no type of its own; its type is the type of its definition.
This module defines structure and a structural well-formedness
checker whose verdict is three-valued: unregistered ops and unknown region
kinds yield `unknown`, never a guessed accept.

Dominance, isolation, symbol resolution, and schema conformance are
separate judgments layered on this structure; they are not folded into the
structural checker.
-/

namespace Essence

abbrev ValueId := Nat
abbrev BlockId := Nat

mutual

/-- An operation instance: identity by declaration reference, six slot
kinds. The three attribute channels are a semantic classification,
independent of storage: properties and inherent attributes belong to the
declaration (inherent names carry no dialect prefix), while discardable
attributes are externally defined, dialect-prefixed, and verified by
their owning dialect (LangRef, Attributes). Whether inherent attributes
are stored in properties storage or the top-level dictionary does not
change the channel. -/
structure Operation where
  decl : CtorId
  operands : List ValueId
  results : List (ValueId × Term)
  properties : List (String × Term)
  inherentAttrs : List (String × Term)
  discardableAttrs : List (String × Term)
  successors : List (BlockId × List ValueId)
  regions : List Region

structure Block where
  id : BlockId
  args : List (ValueId × Term)
  ops : List Operation

structure Region where
  kind : RegionKind
  blocks : List Block

end

/-- Graph boundary: typed inputs and outputs. Types are terms; the
boundary is what schema derivation and τ act on. -/
structure Boundary where
  inputs : List (ValueId × Term)
  outputs : List (ValueId × Term)

/-- A graph with an explicit boundary. -/
structure Graph where
  boundary : Boundary
  body : Region

namespace Graph

mutual

def regionDefs : Region → List ValueId
  | ⟨_, blocks⟩ => blocks.flatMap blockDefs

def blockDefs : Block → List ValueId
  | ⟨_, args, ops⟩ => args.map Prod.fst ++ ops.flatMap opDefs

def opDefs : Operation → List ValueId
  | ⟨_, _, results, _, _, _, _, regions⟩ =>
      results.map Prod.fst ++ regions.flatMap regionDefs

end

mutual

def regionUses : Region → List ValueId
  | ⟨_, blocks⟩ => blocks.flatMap blockUses

def blockUses : Block → List ValueId
  | ⟨_, _, ops⟩ => ops.flatMap opUses

def opUses : Operation → List ValueId
  | ⟨_, operands, _, _, _, _, successors, regions⟩ =>
      operands ++ successors.flatMap Prod.snd ++ regions.flatMap regionUses

end

/-- A definite rejection anywhere in a verdict list rejects its Kleene
conjunction, whatever the remaining verdicts are. -/
theorem foldr_and_reject_of_mem {vs : List Verdict} {init : Verdict}
    (hmem : Verdict.reject ∈ vs) :
    vs.foldr Verdict.and init = .reject := by
  induction vs with
  | nil => simp at hmem
  | cons v vs ih =>
      rw [List.mem_cons] at hmem
      cases hmem with
      | inl h => subst h; rfl
      | inr h => simp only [List.foldr_cons, ih h]; cases v <;> rfl

/-- Fuel-bounded structural shape judgment for one region and, recursively,
its nested regions. The three outcomes are kept distinct: a definite
structural violation (a graph region with more than one block, duplicate
block identities, a successor naming a block outside its region) rejects
even beside unknowns; an unknown region kind or a missing declaration is
`unknown`; and fuel exhaustion is `unknown`, never a rejection — running
out of inspection budget is not evidence of a violation. -/
def regionShapeVerdict (env : Environment) : Nat → Region → Verdict
  | 0, _ => .unknown
  | fuel + 1, ⟨kind, blocks⟩ =>
      if (kind == .graph && blocks.length > 1) ||
          decide (¬ (blocks.map Block.id).Nodup) ||
          blocks.any (fun b => b.ops.any (fun op =>
            op.successors.any (fun s => s.fst ∉ blocks.map Block.id)))
      then .reject
      else
        let localUnknown : Verdict :=
          if kind == .unknown ||
              blocks.any (fun b => b.ops.any (fun op =>
                (env.lookup op.decl).isNone))
          then .unknown else .accept
        (blocks.flatMap (fun b => b.ops.flatMap (fun op =>
          op.regions.map (regionShapeVerdict env fuel)))).foldr
          Verdict.and localUnknown

/-- Fuel exhaustion inspects nothing and therefore decides nothing. -/
theorem regionShapeVerdict_zero (env : Environment) (r : Region) :
    regionShapeVerdict env 0 r = .unknown := rfl

/-- A definite local violation rejects at any positive fuel, even when
the region kind or a declaration is unknown: unknown does not mask a
violation that needs no declaration to see. -/
theorem regionShapeVerdict_reject_of_local {env : Environment}
    {fuel : Nat} {kind : RegionKind} {blocks : List Block}
    (h : (kind == .graph && blocks.length > 1) ||
        decide (¬ (blocks.map Block.id).Nodup) ||
        blocks.any (fun b => b.ops.any (fun op =>
          op.successors.any (fun s => s.fst ∉ blocks.map Block.id))) =
        true) :
    regionShapeVerdict env (fuel + 1) ⟨kind, blocks⟩ = .reject := by
  unfold regionShapeVerdict
  split <;> simp_all

/-- A definite violation in a nested region rejects the enclosing region,
even beside unknown kinds or missing declarations at this level. -/
theorem regionShapeVerdict_reject_of_nested {env : Environment}
    {fuel : Nat} {kind : RegionKind} {blocks : List Block}
    (hmem : Verdict.reject ∈
      blocks.flatMap (fun b => b.ops.flatMap (fun op =>
        op.regions.map (regionShapeVerdict env fuel)))) :
    regionShapeVerdict env (fuel + 1) ⟨kind, blocks⟩ = .reject := by
  unfold regionShapeVerdict
  split
  · rfl
  · exact foldr_and_reject_of_mem hmem

/-- Structural verdict of a graph against an environment.

Rejects: duplicate value definitions, uses with no definition in the
graph or boundary, and the definite violations of `regionShapeVerdict`.
Unknown: any op whose declaration is missing, any region of unknown
kind, or fuel exhaustion — structure alone cannot decide their laws, and
an uninspected region is not a violated one. Duplicate definitions and
undefined uses are computed over the whole graph without fuel, so they
reject even at zero fuel; everything fuel-bounded stays three-valued. -/
def structuralVerdict (env : Environment) (fuel : Nat) (g : Graph) :
    Verdict :=
  let defs := g.boundary.inputs.map Prod.fst ++ regionDefs g.body
  let uses := regionUses g.body ++ g.boundary.outputs.map Prod.fst
  if ¬ defs.Nodup then .reject
  else if uses.any (fun u => u ∉ defs) then .reject
  else regionShapeVerdict env fuel g.body

/-- Accept implies definitions are unique: the checker never accepts a
graph with duplicate value definitions. -/
theorem structuralVerdict_accept_defs_nodup {env : Environment} {fuel : Nat}
    {g : Graph} (h : structuralVerdict env fuel g = .accept) :
    (g.boundary.inputs.map Prod.fst ++ regionDefs g.body).Nodup := by
  by_contra hnd
  unfold structuralVerdict at h
  simp [hnd] at h

/-- Acceptance is not borrowed from the unfueled checks: it also requires
the fuel-bounded shape judgment to accept. -/
theorem structuralVerdict_accept_shape {env : Environment} {fuel : Nat}
    {g : Graph} (h : structuralVerdict env fuel g = .accept) :
    regionShapeVerdict env fuel g.body = .accept := by
  unfold structuralVerdict at h
  dsimp only at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · exact h

/-! Specification examples: fuel exhaustion and unknown kind are
`unknown`, while a successor naming a foreign block rejects even in a
region of unknown kind. -/

example :
    structuralVerdict ⟨[]⟩ 0 ⟨⟨[], []⟩, ⟨.ssacfg, [⟨0, [], []⟩]⟩⟩ =
      .unknown := by
  simp [structuralVerdict, regionDefs, regionUses, blockDefs, blockUses, regionShapeVerdict]

example :
    regionShapeVerdict ⟨[]⟩ 1 ⟨.unknown, [⟨0, [], []⟩]⟩ = .unknown := rfl

example :
    regionShapeVerdict ⟨[]⟩ 1
      ⟨.unknown, [⟨0, [], [⟨⟨"test", "op"⟩, [], [], [], [], [],
        [(1, [])], []⟩]⟩]⟩ = .reject := rfl

#print axioms foldr_and_reject_of_mem
#print axioms regionShapeVerdict_zero
#print axioms regionShapeVerdict_reject_of_local
#print axioms regionShapeVerdict_reject_of_nested
#print axioms structuralVerdict_accept_defs_nodup
#print axioms structuralVerdict_accept_shape

end Graph

end Essence
