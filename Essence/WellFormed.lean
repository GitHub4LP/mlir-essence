import Essence.Dominance
import Essence.Mechanism
import Essence.Typing
import Essence.Satisfaction

/-!
# Graph well-formedness judgment

The separate M1 judgments — structural shape, dominance/scope, value
typing coherence, schema conformance, constraint-formula satisfaction,
region-kind agreement, terminator discipline, entry-block
predecessors, and the structural trait obligations registered in the
trait contract registry (`IsolatedFromAbove`, `SingleBlock`, `NoRegionArguments`,
`AttrSizedOperandSegments`, `AttrSizedResultSegments`,
`SameVariadicOperandSize`, `SameVariadicResultSize`)
— composed into one three-valued graph judgment. Composition is Kleene
conjunction: a definite violation anywhere rejects, and an unknown
anywhere (unregistered op, unknown region kind, unrecorded trait)
prevents acceptance without manufacturing a rejection. A trait obligation
is a Kleene implication from the trait verdict: a trait known present
imposes its obligation, a trait known absent imposes nothing, and an
unrecorded trait with a violated obligation is `unknown`, since the
instance may simply not carry the trait. Registering a structural trait
contract without enforcing its obligation here would let a violating
instance accept, so contract registration and obligation enforcement are
kept in step.

Terminator discipline follows the official design (see
`research/MECHANISMS.md`): the last operation of a block must be a
terminator unless the region has a single block and the enclosing operation
carries `NoTerminator`; operations with successors must terminate their
block; the entry block may not be a successor target. Trait questions are
asked of the mechanism summary registry, so an unrecorded trait is
`unknown` (`mightHaveTrait` semantics), never a guessed boolean. This is
deliberately stricter than the official verifier, which relaxes
unregistered operations.

Constraint satisfaction is composed here, so the judgment takes an
opaque-predicate oracle: verdicts for opaque leaves of these instances,
which the kernel does not verify (see `Essence/Satisfaction.lean`).
Operand types come from the graph's typed definitions; scope and
definedness remain the dominance and structural components, so a type
found in that list never by itself makes a use in scope.

Not part of this judgment, each for a stated reason: symbol resolution
(an environment judgment over symbol tables), which operands a
declaration forwards to a successor (a `BranchOpInterface` obligation;
the pairing recorded in the successor slot is checked for count and
type coherence by the typing judgment), and token producer/consumer
traits (mechanism claims, checked against summaries where a token type
is present).
-/

namespace Essence

namespace WellFormed

/-- Trait identities are ODS declaration names in the `ods` namespace,
exactly as declaration interpretation records trait claims. The C++ trait
class names (`IsTerminator`, `IsIsolatedFromAbove`) are a different
namespace: querying by them would never match an ingested claim, so every
trait question would silently stay `unknown`. -/
def terminatorTraitId : CtorId := ⟨"ods", "Terminator"⟩

/-- ODS identity of the trait exempting single-block regions from
terminator discipline. -/
def noTerminatorTraitId : CtorId := ⟨"ods", "NoTerminator"⟩

/-- ODS identity of the isolation trait. -/
def isolatedFromAboveTraitId : CtorId := ⟨"ods", "IsolatedFromAbove"⟩

/-- ODS identity of the single-block region trait. -/
def singleBlockTraitId : CtorId := ⟨"ods", "SingleBlock"⟩

/-- ODS identity of the no-region-arguments trait. -/
def noRegionArgumentsTraitId : CtorId := ⟨"ods", "NoRegionArguments"⟩

/-- ODS identity of the operand segment-size trait. -/
def attrSizedOperandSegmentsTraitId : CtorId :=
  ⟨"ods", "AttrSizedOperandSegments"⟩

/-- ODS identity of the result segment-size trait. -/
def attrSizedResultSegmentsTraitId : CtorId :=
  ⟨"ods", "AttrSizedResultSegments"⟩

/-- ODS identity of the same-variadic-operand-size trait. -/
def sameVariadicOperandSizeTraitId : CtorId :=
  ⟨"ods", "SameVariadicOperandSize"⟩

/-- ODS identity of the same-variadic-result-size trait. -/
def sameVariadicResultSizeTraitId : CtorId :=
  ⟨"ods", "SameVariadicResultSize"⟩

/-- Terminator discipline of one block. `noTerminator` is the enclosing
operation's `NoTerminator` trait verdict; exemption requires both a
single-block region and that trait. A non-final operation must not be a
terminator and must not carry successors. An empty block is accepted only
under exemption. -/
def blockVerdict (ctx : DeclarationContext) (singleBlock : Bool)
    (noTerminator : Verdict) (b : Block) : Verdict :=
  let exempt : Verdict := if singleBlock then noTerminator else .reject
  Verdict.and
    (allVerdict (b.ops.dropLast.map (fun op =>
      Verdict.and
        (if op.successors.isEmpty then .accept else .reject)
        (Verdict.not (ctx.traitVerdict op.decl terminatorTraitId)))))
    (match b.ops.getLast? with
     | none => exempt
     | some op =>
         Verdict.or exempt (ctx.traitVerdict op.decl terminatorTraitId))

/-- In a multi-block region with no exemption, a lone operation's block
verdict is exactly its terminator trait verdict: unknown trait, unknown
block. -/
theorem blockVerdict_singleton (ctx : DeclarationContext) (id : BlockId)
    (args : List (ValueId × Term)) (op : Operation) :
    blockVerdict ctx false .reject ⟨id, args, [op]⟩ =
      ctx.traitVerdict op.decl terminatorTraitId := by
  cases h : ctx.traitVerdict op.decl terminatorTraitId <;>
    simp [blockVerdict, allVerdict, Verdict.and, Verdict.or, h]

/-- Successors on a non-final operation reject the block outright,
whatever the trait registry says. -/
theorem blockVerdict_middle_successor_reject {ctx : DeclarationContext}
    {singleBlock : Bool} {noTerminator : Verdict} {b : Block}
    {op : Operation} (hmem : op ∈ b.ops.dropLast)
    (hsucc : op.successors ≠ []) :
    blockVerdict ctx singleBlock noTerminator b = .reject := by
  unfold blockVerdict
  have hmid : allVerdict (b.ops.dropLast.map (fun op =>
      Verdict.and
        (if op.successors.isEmpty then .accept else .reject)
        (Verdict.not (ctx.traitVerdict op.decl terminatorTraitId)))) =
      .reject := by
    exact allVerdict_reject_of_mem
      (List.mem_map.mpr ⟨op, hmem, rfl⟩)
      (by cases hsucc' : op.successors with
        | nil => exact absurd hsucc' hsucc
        | cons s ss => simp [Verdict.and])
  rw [hmid]
  rfl

/-- The entry block may not be listed as a successor target. -/
def entryPredecessorVerdict (r : Region) : Verdict :=
  match r.blocks with
  | [] => .accept
  | entry :: _ =>
      if (Dominance.edges r).any (fun e => e.2 == entry.id)
      then .reject else .accept

/-- `SingleBlock` obligation for one region, following the official trait
verifier (`OpDefinition.h`): an empty region is fine, a non-empty region
has exactly one block, and that block is non-empty unless the operation
also carries `NoTerminator` — whose verdict is therefore part of the
obligation, not assumed either way. -/
def singleBlockRegionVerdict (noTerminator : Verdict) (r : Region) :
    Verdict :=
  match r.blocks with
  | [] => .accept
  | [b] => if b.ops.isEmpty then noTerminator else .accept
  | _ :: _ :: _ => .reject

/-- `NoRegionArguments` obligation for one region: the entry block takes
no arguments. An empty region has no entry block and is fine; non-entry
block arguments are successor-bound and are not region arguments. -/
def noRegionArgumentsVerdict (r : Region) : Verdict :=
  match r.blocks with
  | [] => .accept
  | entry :: _ => if entry.args.isEmpty then .accept else .reject

/-- Structural trait obligations of an operation instance, each as a
Kleene implication from the corresponding trait verdict. Isolation is
checked per region over SSA captures; a nested isolated operation is
checked by its own obligation when the recursion reaches it, matching the
official verifier's refusal to recurse into nested isolated operations.
Segment-size and same-variadic obligations need the declared slots, so
they take the schema when a declaration is known; without one, the
slot-dependent part is `unknown` while a segment attribute that is
missing or sums wrongly still rejects. -/
def traitObligations (ctx : DeclarationContext)
    (schema : Option OpSchema) (op : Operation) : List Verdict :=
  [Verdict.implies (ctx.traitVerdict op.decl isolatedFromAboveTraitId)
     (allVerdict (op.regions.map isolatedVerdict)),
   Verdict.implies (ctx.traitVerdict op.decl singleBlockTraitId)
     (allVerdict (op.regions.map (singleBlockRegionVerdict
       (ctx.traitVerdict op.decl noTerminatorTraitId)))),
   Verdict.implies (ctx.traitVerdict op.decl noRegionArgumentsTraitId)
     (allVerdict (op.regions.map noRegionArgumentsVerdict)),
   Verdict.implies
     (ctx.traitVerdict op.decl attrSizedOperandSegmentsTraitId)
     (segmentSizesVerdict op.inherentAttrs "operandSegmentSizes"
       (schema.map (fun s => s.operands.length)) op.operands.length),
   Verdict.implies
     (ctx.traitVerdict op.decl attrSizedResultSegmentsTraitId)
     (segmentSizesVerdict op.inherentAttrs "resultSegmentSizes"
       (schema.map (fun s => s.results.length)) op.results.length),
   Verdict.implies
     (ctx.traitVerdict op.decl sameVariadicOperandSizeTraitId)
     (match schema with
      | none => .unknown
      | some s => sameVariadicVerdict (s.operands.map PortSlot.arity)
          op.operands.length),
   Verdict.implies
     (ctx.traitVerdict op.decl sameVariadicResultSizeTraitId)
     (match schema with
      | none => .unknown
      | some s => sameVariadicVerdict (s.results.map PortSlot.arity)
          op.results.length)]

/-- Conjunction of the structural trait obligations. -/
def traitObligationsVerdict (ctx : DeclarationContext)
    (schema : Option OpSchema) (op : Operation) : Verdict :=
  allVerdict (traitObligations ctx schema op)

/-- A known-present trait with a violated obligation rejects the
obligation conjunction, whichever component carries the violation. -/
theorem traitObligationsVerdict_reject_of_mem {ctx : DeclarationContext}
    {schema : Option OpSchema} {op : Operation} {v : Verdict}
    (hmem : v ∈ traitObligations ctx schema op) (h : v = .reject) :
    traitObligationsVerdict ctx schema op = .reject :=
  allVerdict_reject_of_mem hmem h

mutual

/-- Per-operation verdict: declaration conformance, region-kind
agreement, and constraint satisfaction when a declaration is present,
`unknown` when it is missing, conjoined with structural trait
obligations and the verdicts of nested regions. A missing declaration
does not suppress a definite violation nested inside the operation. -/
def opVerdict (ctx : DeclarationContext) (oracle : Oracle)
    (types : List (ValueId × Term)) : Nat → Operation → Verdict
  | 0, _ => .unknown
  | fuel + 1, op =>
      let declared : Verdict :=
        match ctx.environment.lookup op.decl with
        | none => .unknown
        | some d => Satisfaction.instanceVerdict oracle types d.schema op
      Verdict.and declared
        (Verdict.and
          (traitObligationsVerdict ctx
            ((ctx.environment.lookup op.decl).map Declaration.schema) op)
          (allVerdict (op.regions.map (fun r =>
            regionVerdict ctx oracle types fuel
              (ctx.traitVerdict op.decl noTerminatorTraitId) r))))

/-- Per-region verdict: entry-predecessor discipline, terminator
discipline of every block, and the verdict of every operation directly in
the region. Fuel exhaustion is `unknown`, never a guessed verdict. -/
def regionVerdict (ctx : DeclarationContext) (oracle : Oracle)
    (types : List (ValueId × Term)) :
    Nat → Verdict → Region → Verdict
  | 0, _, _ => .unknown
  | fuel + 1, noTerminator, r =>
      allVerdict
        (entryPredecessorVerdict r ::
          (r.blocks.map (fun b =>
            blockVerdict ctx (r.blocks.length == 1) noTerminator b)) ++
          (r.blocks.flatMap (fun b =>
            b.ops.map (opVerdict ctx oracle types fuel))))

end

/-- An operation with no declaration is never accepted, however clean its
nested regions are. -/
theorem opVerdict_missing_ne_accept {ctx : DeclarationContext}
    {oracle : Oracle} {types : List (ValueId × Term)}
    {fuel : Nat} {op : Operation}
    (h : ctx.environment.lookup op.decl = none) :
    opVerdict ctx oracle types (fuel + 1) op ≠ .accept := by
  intro hacc
  unfold opVerdict at hacc
  rw [h] at hacc
  have hdeclared := (Verdict.and_accept_iff.mp hacc).1
  simp at hdeclared

/-- Rejected trait obligations reject the operation: Kleene conjunction
does not let declaration conformance or nested regions outvote them. -/
theorem opVerdict_reject_of_obligations {ctx : DeclarationContext}
    {oracle : Oracle} {types : List (ValueId × Term)}
    {fuel : Nat} {op : Operation}
    (h : traitObligationsVerdict ctx
      ((ctx.environment.lookup op.decl).map Declaration.schema) op =
      .reject) :
    opVerdict ctx oracle types (fuel + 1) op = .reject := by
  have hand : ∀ a b : Verdict,
      Verdict.and a (Verdict.and .reject b) = .reject := by
    intro a b
    cases a <;> cases b <;> rfl
  unfold opVerdict
  rw [h]
  exact hand _ _

/-- A known-present isolation trait with a capturing region rejects the
operation, whatever its declaration conformance says. -/
theorem opVerdict_isolated_capture_reject {ctx : DeclarationContext}
    {oracle : Oracle} {types : List (ValueId × Term)}
    {fuel : Nat} {op : Operation} {r : Region}
    (htrait : ctx.traitVerdict op.decl isolatedFromAboveTraitId = .accept)
    (hr : r ∈ op.regions) (hcapture : regionCaptures r ≠ []) :
    opVerdict ctx oracle types (fuel + 1) op = .reject := by
  have hobligation : traitObligationsVerdict ctx
        ((ctx.environment.lookup op.decl).map Declaration.schema) op =
        .reject := by
    apply traitObligationsVerdict_reject_of_mem (v :=
      Verdict.implies (ctx.traitVerdict op.decl isolatedFromAboveTraitId)
        (allVerdict (op.regions.map isolatedVerdict)))
      (by simp [traitObligations])
    rw [Verdict.implies_reject_iff]
    refine ⟨htrait, allVerdict_reject_of_mem
      (List.mem_map.mpr ⟨r, hr, rfl⟩) ?_⟩
    simp [isolatedVerdict, hcapture]
  exact opVerdict_reject_of_obligations hobligation

/-- A known-present `SingleBlock` trait with a multi-block region rejects
the operation. An empty region does not: it is fine under the official
trait verifier. -/
theorem opVerdict_singleBlock_multi_reject {ctx : DeclarationContext}
    {oracle : Oracle} {types : List (ValueId × Term)}
    {fuel : Nat} {op : Operation} {r : Region} {b₁ b₂ : Block}
    {rest : List Block}
    (htrait : ctx.traitVerdict op.decl singleBlockTraitId = .accept)
    (hr : r ∈ op.regions) (hblocks : r.blocks = b₁ :: b₂ :: rest) :
    opVerdict ctx oracle types (fuel + 1) op = .reject := by
  have hobligation : traitObligationsVerdict ctx
        ((ctx.environment.lookup op.decl).map Declaration.schema) op =
        .reject := by
    apply traitObligationsVerdict_reject_of_mem (v :=
      Verdict.implies (ctx.traitVerdict op.decl singleBlockTraitId)
        (allVerdict (op.regions.map (singleBlockRegionVerdict
          (ctx.traitVerdict op.decl noTerminatorTraitId)))))
      (by simp [traitObligations])
    rw [Verdict.implies_reject_iff]
    refine ⟨htrait, allVerdict_reject_of_mem
      (List.mem_map.mpr ⟨r, hr, rfl⟩) ?_⟩
    simp [singleBlockRegionVerdict, hblocks]
  exact opVerdict_reject_of_obligations hobligation

/-- A known-present `NoRegionArguments` trait with entry-block arguments
rejects the operation. -/
theorem opVerdict_noRegionArguments_reject {ctx : DeclarationContext}
    {oracle : Oracle} {types : List (ValueId × Term)}
    {fuel : Nat} {op : Operation} {r : Region} {entry : Block}
    {rest : List Block}
    (htrait :
      ctx.traitVerdict op.decl noRegionArgumentsTraitId = .accept)
    (hr : r ∈ op.regions) (hblocks : r.blocks = entry :: rest)
    (hargs : entry.args ≠ []) :
    opVerdict ctx oracle types (fuel + 1) op = .reject := by
  have hobligation : traitObligationsVerdict ctx
        ((ctx.environment.lookup op.decl).map Declaration.schema) op =
        .reject := by
    apply traitObligationsVerdict_reject_of_mem (v :=
      Verdict.implies (ctx.traitVerdict op.decl noRegionArgumentsTraitId)
        (allVerdict (op.regions.map noRegionArgumentsVerdict)))
      (by simp [traitObligations])
    rw [Verdict.implies_reject_iff]
    refine ⟨htrait, allVerdict_reject_of_mem
      (List.mem_map.mpr ⟨r, hr, rfl⟩) ?_⟩
    simp [noRegionArgumentsVerdict, hblocks, hargs]
  exact opVerdict_reject_of_obligations hobligation

/-- A known-present segment-size trait whose sizes do not cover the
actual operands rejects the operation, even when slot counts alone bind
uniquely. -/
theorem opVerdict_segmentSizes_reject {ctx : DeclarationContext}
    {oracle : Oracle} {types : List (ValueId × Term)}
    {fuel : Nat} {op : Operation} {schema : OpSchema}
    (hlookup : (ctx.environment.lookup op.decl).map Declaration.schema =
      some schema)
    (htrait :
      ctx.traitVerdict op.decl attrSizedOperandSegmentsTraitId = .accept)
    (hsizes : segmentSizesVerdict op.inherentAttrs "operandSegmentSizes"
      (some schema.operands.length) op.operands.length = .reject) :
    opVerdict ctx oracle types (fuel + 1) op = .reject := by
  have hobligation : traitObligationsVerdict ctx
        ((ctx.environment.lookup op.decl).map Declaration.schema) op =
        .reject := by
    rw [hlookup]
    apply traitObligationsVerdict_reject_of_mem (v :=
      Verdict.implies
        (ctx.traitVerdict op.decl attrSizedOperandSegmentsTraitId)
        (segmentSizesVerdict op.inherentAttrs "operandSegmentSizes"
          (some schema.operands.length) op.operands.length))
      (by simp [traitObligations])
    rw [Verdict.implies_reject_iff]
    exact ⟨htrait, hsizes⟩
  exact opVerdict_reject_of_obligations hobligation

/-- A known-present same-variadic trait with no equal-size operand
binding rejects the operation, where counts alone would stay unknown. -/
theorem opVerdict_sameVariadicOperand_reject {ctx : DeclarationContext}
    {oracle : Oracle} {types : List (ValueId × Term)}
    {fuel : Nat} {op : Operation} {schema : OpSchema}
    (hlookup : (ctx.environment.lookup op.decl).map Declaration.schema =
      some schema)
    (htrait :
      ctx.traitVerdict op.decl sameVariadicOperandSizeTraitId = .accept)
    (hbinding : sameVariadicVerdict (schema.operands.map PortSlot.arity)
      op.operands.length = .reject) :
    opVerdict ctx oracle types (fuel + 1) op = .reject := by
  have hobligation : traitObligationsVerdict ctx
        ((ctx.environment.lookup op.decl).map Declaration.schema) op =
        .reject := by
    rw [hlookup]
    apply traitObligationsVerdict_reject_of_mem (v :=
      Verdict.implies
        (ctx.traitVerdict op.decl sameVariadicOperandSizeTraitId)
        (sameVariadicVerdict (schema.operands.map PortSlot.arity)
          op.operands.length))
      (by simp [traitObligations])
    rw [Verdict.implies_reject_iff]
    exact ⟨htrait, hbinding⟩
  exact opVerdict_reject_of_obligations hobligation

/-- Rejected constraint satisfaction rejects the operation: conformance
of counts and presence does not outvote a violated slot constraint. -/
theorem opVerdict_reject_of_satisfaction {ctx : DeclarationContext}
    {oracle : Oracle} {types : List (ValueId × Term)}
    {fuel : Nat} {op : Operation} {d : Declaration}
    (hlookup : ctx.environment.lookup op.decl = some d)
    (h : Satisfaction.opVerdict oracle types d.schema op =
      .reject) :
    opVerdict ctx oracle types (fuel + 1) op = .reject := by
  have hinstance : Satisfaction.instanceVerdict oracle types d.schema
      op = .reject :=
    Satisfaction.instanceVerdict_reject_iff.mpr (Or.inr (Or.inr h))
  unfold opVerdict
  rw [hlookup]
  dsimp only
  rw [hinstance]
  rfl

/-- A successor edge into the entry block rejects the region. -/
theorem regionVerdict_entry_predecessor_reject {ctx : DeclarationContext}
    {oracle : Oracle} {types : List (ValueId × Term)}
    {fuel : Nat} {noTerminator : Verdict} {entry : Block}
    {rest : List Block} {kind : RegionKind} {e : BlockId × BlockId}
    (he : e ∈ Dominance.edges ⟨kind, entry :: rest⟩)
    (htarget : e.2 = entry.id) :
    regionVerdict ctx oracle types (fuel + 1) noTerminator
        ⟨kind, entry :: rest⟩ =
      .reject := by
  have hentry :
      entryPredecessorVerdict ⟨kind, entry :: rest⟩ = .reject := by
    have hany : (Dominance.edges ⟨kind, entry :: rest⟩).any
        (fun e => e.2 == entry.id) = true :=
      List.any_eq_true.mpr ⟨e, he, by simp [htarget]⟩
    simp [entryPredecessorVerdict, hany]
  simp [regionVerdict, hentry, allVerdict, Verdict.and]

/-- Whole-graph well-formedness: context uniqueness, structural shape,
dominance/scope, value typing coherence, and the recursive per-region
judgment, conjoined.
`noTerminator` is the trait verdict of whatever encloses the graph body
(a module-like container accepts; a function-like container rejects; an
unmodeled container is unknown), stated explicitly rather than assumed. -/
def graphVerdict (ctx : DeclarationContext) (oracle : Oracle)
    (fuel : Nat) (noTerminator : Verdict) (g : Graph) : Verdict :=
  allVerdict
    [ctx.wellFormedVerdict,
     Graph.structuralVerdict ctx.environment fuel g,
     Dominance.graphVerdict fuel g,
     Typing.graphVerdict g,
     regionVerdict ctx oracle
       (g.boundary.inputs ++ Typing.regionTypedDefs g.body)
       fuel noTerminator g.body]

/-- Acceptance decomposes: every component judgment accepts. No component
borrows acceptance from another. -/
theorem graphVerdict_accept {ctx : DeclarationContext}
    {oracle : Oracle} {fuel : Nat}
    {noTerminator : Verdict} {g : Graph}
    (h : graphVerdict ctx oracle fuel noTerminator g = .accept) :
    ctx.wellFormedVerdict = .accept ∧
    Graph.structuralVerdict ctx.environment fuel g = .accept ∧
    Dominance.graphVerdict fuel g = .accept ∧
    Typing.graphVerdict g = .accept ∧
    regionVerdict ctx oracle
        (g.boundary.inputs ++ Typing.regionTypedDefs g.body)
        fuel noTerminator g.body = .accept := by
  unfold graphVerdict at h
  rw [allVerdict_accept_iff] at h
  exact ⟨h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp),
    h _ (by simp)⟩

/-! Specification examples: unknown traits and exemption. -/

private def exampleOp : Operation where
  decl := ⟨"example", "op"⟩
  operands := []
  results := []
  properties := []
  inherentAttrs := []
  discardableAttrs := []
  successors := []
  regions := []

private def emptyContext : DeclarationContext :=
  ⟨⟨[]⟩, ⟨[]⟩⟩

/-- With nothing declared or recorded, a lone operation's terminator
status is unknown, so its block is unknown — not accepted, not rejected. -/
example : blockVerdict emptyContext false .reject ⟨0, [], [exampleOp]⟩ =
    .unknown := by
  rw [blockVerdict_singleton]
  simp [DeclarationContext.traitVerdict, DeclarationContext.summary?,
    Environment.lookup, SummaryRegistry.lookup, emptyContext]

/-- Under a known `NoTerminator` exemption in a single-block region, the
same block needs no terminator. -/
example : blockVerdict emptyContext true .accept ⟨0, [], [exampleOp]⟩ =
    .accept := by
  simp [blockVerdict, allVerdict, Verdict.and, Verdict.or]

/-- A capturing region with no recorded isolation trait is `unknown`, not
rejected: the operation may simply not carry `IsolatedFromAbove`. The
same region under a known isolation trait rejects, by
`opVerdict_isolated_capture_reject`. -/
example :
    traitObligationsVerdict emptyContext none
      { exampleOp with
        regions := [⟨.ssacfg, [⟨0, [], [{ exampleOp with
          operands := [7] } ]⟩]⟩] } = .unknown := by
  simp [traitObligationsVerdict, traitObligations, allVerdict,
    Verdict.implies, Verdict.or, segmentSizesVerdict,
    Verdict.not, Verdict.and, DeclarationContext.traitVerdict,
    DeclarationContext.summary?, Environment.lookup,
    SummaryRegistry.lookup, emptyContext, isolatedVerdict, regionCaptures,
    Graph.regionUses, Graph.regionDefs, Graph.blockUses, Graph.blockDefs,
    Graph.opUses, Graph.opDefs, singleBlockRegionVerdict,
    noRegionArgumentsVerdict, exampleOp]

/-- Trait identity is the ODS declaration name as interpretation records
it, so a recorded `Terminator` claim answers the terminator question. -/
example :
    let ctx : DeclarationContext :=
      ⟨⟨[⟨exampleOp.decl, ⟨[], [], [], [], [], [], .top⟩, "example",
          .exact⟩]⟩,
       ⟨[⟨exampleOp.decl,
          ⟨[⟨terminatorTraitId, .accept, "OpBase.td"⟩], [],
            .unknown "example", .unknown⟩, "example"⟩]⟩⟩
    ctx.traitVerdict exampleOp.decl terminatorTraitId = .accept := by
  simp [DeclarationContext.traitVerdict, DeclarationContext.summary?,
    Environment.lookup, SummaryRegistry.lookup,
    MechanismSummary.traitVerdict, Verdict.consensus_singleton,
    terminatorTraitId, exampleOp]

#print axioms blockVerdict_singleton
#print axioms blockVerdict_middle_successor_reject
#print axioms opVerdict_missing_ne_accept
#print axioms opVerdict_isolated_capture_reject
#print axioms opVerdict_singleBlock_multi_reject
#print axioms opVerdict_noRegionArguments_reject
#print axioms opVerdict_segmentSizes_reject
#print axioms opVerdict_sameVariadicOperand_reject
#print axioms opVerdict_reject_of_satisfaction
#print axioms regionVerdict_entry_predecessor_reject
#print axioms graphVerdict_accept

end WellFormed

end Essence
