import Essence.WellFormed

/-!
# Graph-composed definitions and derivation

A definition is a graph with a boundary, named so it can be used where
a declared operation is used. It is not a declaration: a declaration's
schema is trusted from its provenance, while a definition's schema is
justified only by derivation from its graph, and the derivation result
keeps the three outputs apart, as `spec/ARCHITECTURE.md` requires:

- the port projection: boundary inputs and outputs as single slots
  whose constraint fixes the bound type term to the boundary type;
- the mechanism summary: effects and speculatability synthesized from
  the summaries of the operations in the graph;
- the derivation verdict: the graph well-formedness judgment itself.

The port projection is not the principal formula. Internal operation
constraints are not eliminated into a boundary formula here, so the
projection's whole-operation formula is `Formula.top` and claims no
exactness: what the internal constraints impose remains an obligation
recorded by the verdict, not a fact the projection asserts. A
definition whose graph is `unknown` derives an `unknown` verdict,
never an accepted schema, and a definition containing an operation
with no recorded summary synthesizes unknown effects, never empty
ones. No trait or interface claim is synthesized: absence of a claim
in the derived summary is `unknown`, not rejection, so a composite
never acquires a trait by construction that its graph did not prove.

A use of a definition is judged against all of identity, the unfolded
graph, and the port projection. The projection alone would accept any
boundary-shaped instance, since its whole-operation formula claims no
internal constraint; composing the graph verdict into the use judgment
is what keeps abstraction from borrowing exactness the derivation did
not establish. Hygienic inlining is an engine over this judgment, not
part of it.
-/

namespace Essence

/-- A graph-composed definition: identity, graph, and provenance. It
carries no schema and no import classification, because neither is
trusted input for a definition; both would have to be derived. -/
structure Definition where
  id : CtorId
  graph : Graph
  provenance : String

namespace Definition

/-- Boundary ports as declared slots, in boundary order. Each port is
a single slot named by its boundary value identity, constrained to
the boundary type term. Variadic and optional boundary ports are not
expressible in this projection; a boundary is a fixed list of typed
values, as in a function signature. -/
def boundaryPorts (ports : List (ValueId × Term)) : List PortSlot :=
  ports.map (fun p =>
    ⟨toString p.1, .single, .eq (.var Satisfaction.selfVar) p.2⟩)

theorem boundaryPorts_length (ports : List (ValueId × Term)) :
    (boundaryPorts ports).length = ports.length := by
  simp [boundaryPorts]

/-- Every projected port is single and fixes its bound term to a
boundary type: the projection invents no arity and no constraint
beyond the boundary itself. -/
theorem boundaryPorts_mem {ports : List (ValueId × Term)}
    {slot : PortSlot} (h : slot ∈ boundaryPorts ports) :
    slot.arity = .single ∧
      ∃ t, slot.constraint = .eq (.var Satisfaction.selfVar) t := by
  rw [boundaryPorts, List.mem_map] at h
  obtain ⟨p, _, rfl⟩ := h
  exact ⟨rfl, p.2, rfl⟩

/-- The port projection of a definition's boundary. Attribute,
region, and successor slots are empty: a composite boundary exposes
values only, and any attribute-like parameter of a definition would
be a separate declaration decision, not a derivation. -/
def portProjection (d : Definition) : OpSchema where
  operands := boundaryPorts d.graph.boundary.inputs
  results := boundaryPorts d.graph.boundary.outputs
  properties := []
  inherentAttrs := []
  regions := []
  successors := []
  formula := .top

mutual

/-- Every operation in a region, including nested regions: mechanism
synthesis must account for operations at every depth, since an
effectful operation inside a nested region is still an effect of the
composite. -/
def regionOps : Region → List Operation
  | ⟨_, blocks⟩ => blocks.flatMap blockOps

def blockOps : Block → List Operation
  | ⟨_, _, ops⟩ => ops.flatMap opOps

def opOps : Operation → List Operation
  | ⟨decl, operands, results, properties, inherentAttrs,
      discardableAttrs, successors, regions⟩ =>
      ⟨decl, operands, results, properties, inherentAttrs,
        discardableAttrs, successors, regions⟩ ::
        regions.flatMap regionOps

end

/-- The effect contribution of one operation in context. A missing
declaration or summary is unknown effects with a stated reason, never
the empty list. -/
def effectOf (ctx : DeclarationContext) (op : Operation) :
    EffectSummary :=
  match ctx.summary? op.decl with
  | some s => s.effects
  | none => .unknown "no recorded summary for operation in definition"

/-- The speculatability contribution of one operation in context,
under the same missing-summary discipline. -/
def speculatableOf (ctx : DeclarationContext) (op : Operation) :
    Verdict :=
  match ctx.summary? op.decl with
  | some s => s.speculatable
  | none => .unknown

/-- Mechanism synthesis for a graph: effects merge over every
operation at every depth, speculatability conjoins, and no trait or
interface claim is synthesized. Synthesis is conservative by
construction; exactness of the summary is a separate claim this
derivation does not make. -/
def mechanismOf (ctx : DeclarationContext) (g : Graph) :
    MechanismSummary where
  traits := []
  interfaces := []
  effects := (regionOps g.body |>.map (effectOf ctx)).foldr
    EffectSummary.merge (.known [])
  speculatable :=
    allVerdict ((regionOps g.body).map (speculatableOf ctx))

/-- The result of deriving a definition: port projection, mechanism
summary, and verdict as separate results with separate exactness.
The verdict is the graph well-formedness judgment under the stated
container exemption; it is not folded into the projection, so an
unknown graph cannot present as an accepted schema. -/
structure Derivation where
  definition : Definition
  portProjection : OpSchema
  mechanism : MechanismSummary
  verdict : Verdict

/-- Derive a definition in context. The oracle decides opaque leaves
of the graph's instances, as in the well-formedness judgment; the
derivation neither verifies nor localizes those verdicts. -/
def derive (ctx : DeclarationContext) (oracle : Oracle)
    (fuel : Nat) (noTerminator : Verdict) (d : Definition) :
    Derivation where
  definition := d
  portProjection := d.portProjection
  mechanism := mechanismOf ctx d.graph
  verdict := WellFormed.graphVerdict ctx oracle fuel noTerminator d.graph

/-- The derivation verdict is exactly the graph judgment: derivation
adds no acceptance of its own. -/
theorem derive_verdict (ctx : DeclarationContext) (oracle : Oracle)
    (fuel : Nat) (noTerminator : Verdict) (d : Definition) :
    (derive ctx oracle fuel noTerminator d).verdict =
      WellFormed.graphVerdict ctx oracle fuel noTerminator d.graph :=
  rfl

/-- An unknown graph derives no acceptance, whatever its boundary
projection looks like. -/
theorem derive_unknown_ne_accept {ctx : DeclarationContext}
    {oracle : Oracle} {fuel : Nat} {noTerminator : Verdict}
    {d : Definition}
    (h : WellFormed.graphVerdict ctx oracle fuel noTerminator
      d.graph = .unknown) :
    (derive ctx oracle fuel noTerminator d).verdict ≠ .accept := by
  rw [derive_verdict, h]
  simp

/-- No trait claim is synthesized, so every trait question about a
derived summary is unknown — including traits the graph's operations
carry, whose transfer to the composite is a law to prove, not a
construction step. -/
theorem derive_trait_unknown (ctx : DeclarationContext)
    (oracle : Oracle) (fuel : Nat) (noTerminator : Verdict)
    (d : Definition) (trait : CtorId) :
    (derive ctx oracle fuel noTerminator d).mechanism.traitVerdict
        trait = .unknown := by
  simp [derive, mechanismOf, MechanismSummary.traitVerdict,
    Verdict.consensus]

private theorem merge_unknown_right (a : EffectSummary)
    (r : String) :
    ∃ r', EffectSummary.merge a (.unknown r) = .unknown r' := by
  cases a with
  | known effects => exact ⟨r, rfl⟩
  | unknown reason => exact ⟨reason, rfl⟩

private theorem foldr_merge_unknown_of_mem
    {es : List EffectSummary} {init : EffectSummary} {r : String}
    (h : EffectSummary.unknown r ∈ es) :
    ∃ r', es.foldr EffectSummary.merge init = .unknown r' := by
  induction es with
  | nil => simp at h
  | cons e es ih =>
      rw [List.mem_cons] at h
      cases h with
      | inl h =>
          subst h
          exact ⟨r, rfl⟩
      | inr h =>
          obtain ⟨r', hr'⟩ := ih h
          rw [List.foldr_cons, hr']
          exact merge_unknown_right e r'

/-- One operation with no recorded summary makes the synthesized
effects unknown, at any depth and in any position: unknown effects
absorb under merge and are never diluted by known neighbors. -/
theorem derive_effects_unknown_of_missing
    {ctx : DeclarationContext} {oracle : Oracle} {fuel : Nat}
    {noTerminator : Verdict} {d : Definition} {op : Operation}
    (hmem : op ∈ regionOps d.graph.body)
    (hmissing : ctx.summary? op.decl = none) :
    ∃ r, (derive ctx oracle fuel noTerminator d).mechanism.effects =
      .unknown r := by
  show ∃ r, ((regionOps d.graph.body |>.map (effectOf ctx)).foldr
    EffectSummary.merge (.known [])) = .unknown r
  apply foldr_merge_unknown_of_mem
    (r := "no recorded summary for operation in definition")
  rw [List.mem_map]
  exact ⟨op, hmem, by simp [effectOf, hmissing]⟩

/-- A definition containing an unrecorded operation is never derived
pure: purity would require known empty effects, and the missing
summary blocks exactly that. -/
theorem derive_pure_ne_accept_of_missing
    {ctx : DeclarationContext} {oracle : Oracle} {fuel : Nat}
    {noTerminator : Verdict} {d : Definition} {op : Operation}
    (hmem : op ∈ regionOps d.graph.body)
    (hmissing : ctx.summary? op.decl = none) :
    (derive ctx oracle fuel noTerminator d).mechanism.pureVerdict ≠
      .accept := by
  obtain ⟨r, hr⟩ :=
    derive_effects_unknown_of_missing hmem hmissing
  exact MechanismSummary.pureVerdict_unknown_effects_ne_accept hr

/-- Identity of a use: an instance naming a different operation is a
definite mismatch, not an unknown. A definition is not a declaration,
so no environment lookup can rescue or condemn the name; the use
either names this definition or it does not. -/
def identityVerdict (d : Definition) (op : Operation) : Verdict :=
  if op.decl = d.id then .accept else .reject

/-- Use-site judgment for a graph-composed definition: identity, the
unfolded graph's well-formedness, and the schema-instance judgment
against the port projection, conjoined three-valuedly.
The graph component is the derivation verdict itself, so a rejected
graph rejects every use however boundary-shaped the instance is, and
an unknown graph blocks acceptance without manufacturing rejection.
Operand types come from the outer context's typed definitions, as in
`Satisfaction.opVerdict`; outer scope, dominance, and result-identity
uniqueness remain the enclosing graph's judgments. The mechanism
summary is not a component: effects govern what may be done with a
use, not whether the use is well-formed, and folding them in would
let a purity question masquerade as a formation question. -/
def useVerdict (ctx : DeclarationContext) (oracle : Oracle)
    (fuel : Nat) (noTerminator : Verdict) (d : Definition)
    (types : List (ValueId × Term)) (op : Operation) : Verdict :=
  allVerdict
    [identityVerdict d op,
     (derive ctx oracle fuel noTerminator d).verdict,
     Satisfaction.instanceVerdict oracle types d.portProjection op]

/-- Acceptance decomposes: identity, unfolded graph, and the
projection instance each accept. No component borrows acceptance
from another, and in particular the projection cannot substitute
for the graph. -/
theorem useVerdict_accept_iff {ctx : DeclarationContext}
    {oracle : Oracle} {fuel : Nat} {noTerminator : Verdict}
    {d : Definition} {types : List (ValueId × Term)}
    {op : Operation} :
    useVerdict ctx oracle fuel noTerminator d types op = .accept ↔
      identityVerdict d op = .accept ∧
      WellFormed.graphVerdict ctx oracle fuel noTerminator d.graph =
        .accept ∧
      Satisfaction.instanceVerdict oracle types d.portProjection op =
        .accept := by
  unfold useVerdict
  rw [allVerdict_accept_iff]
  constructor
  · intro h
    refine ⟨h _ (by simp), ?_, h _ (by simp)⟩
    have hgraph := h ((derive ctx oracle fuel noTerminator d).verdict)
      (by simp)
    rwa [derive_verdict] at hgraph
  · rintro ⟨h1, h2, h3⟩ v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact h1
    · rw [derive_verdict]; exact h2
    · exact h3

private theorem use_reject_of_mem {ctx : DeclarationContext}
    {oracle : Oracle} {fuel : Nat} {noTerminator : Verdict}
    {d : Definition} {types : List (ValueId × Term)}
    {op : Operation} {v : Verdict}
    (hmem : v ∈ [identityVerdict d op,
      (derive ctx oracle fuel noTerminator d).verdict,
      Satisfaction.instanceVerdict oracle types d.portProjection op])
    (h : v = .reject) :
    useVerdict ctx oracle fuel noTerminator d types op = .reject :=
  allVerdict_reject_of_mem hmem h

/-- A use naming another operation rejects outright, whatever the
graph and boundary say. -/
theorem use_reject_of_decl_mismatch {ctx : DeclarationContext}
    {oracle : Oracle} {fuel : Nat} {noTerminator : Verdict}
    {d : Definition} {types : List (ValueId × Term)}
    {op : Operation} (h : op.decl ≠ d.id) :
    useVerdict ctx oracle fuel noTerminator d types op = .reject :=
  use_reject_of_mem (v := identityVerdict d op) (by simp)
    (by simp [identityVerdict, h])

/-- A rejected unfolded graph rejects the use: abstraction does not
launder an ill-formed body through a well-shaped boundary. -/
theorem use_reject_of_graph_reject {ctx : DeclarationContext}
    {oracle : Oracle} {fuel : Nat} {noTerminator : Verdict}
    {d : Definition} {types : List (ValueId × Term)}
    {op : Operation}
    (h : WellFormed.graphVerdict ctx oracle fuel noTerminator
      d.graph = .reject) :
    useVerdict ctx oracle fuel noTerminator d types op = .reject :=
  use_reject_of_mem
    (v := (derive ctx oracle fuel noTerminator d).verdict) (by simp)
    (by rw [derive_verdict]; exact h)

/-- An unknown unfolded graph blocks acceptance of every use, without
deciding it: the use may still reject on identity or boundary, but it
never accepts on the projection's say-so. -/
theorem use_unknown_graph_ne_accept {ctx : DeclarationContext}
    {oracle : Oracle} {fuel : Nat} {noTerminator : Verdict}
    {d : Definition} {types : List (ValueId × Term)}
    {op : Operation}
    (h : WellFormed.graphVerdict ctx oracle fuel noTerminator
      d.graph = .unknown) :
    useVerdict ctx oracle fuel noTerminator d types op ≠ .accept := by
  intro hacc
  rw [useVerdict_accept_iff] at hacc
  rw [h] at hacc
  exact absurd hacc.2.1 (by simp)

private theorem countAssignments_boundaryPorts
    (ports : List (ValueId × Term)) (n : Nat) :
    countAssignments ((boundaryPorts ports).map PortSlot.arity) n =
      if n = ports.length then 1 else 0 := by
  induction ports generalizing n with
  | nil =>
      cases n with
      | zero => rfl
      | succ n => rfl
  | cons p ports ih =>
      cases n with
      | zero => rfl
      | succ n =>
          simp only [boundaryPorts, List.map_cons, List.length_cons]
          show countAssignments
              ((boundaryPorts ports).map PortSlot.arity) n = _
          rw [ih]
          by_cases hn : n = ports.length <;> simp [hn]

private theorem boundary_count_eq_of_accept
    {ports : List (ValueId × Term)} {n : Nat}
    (h : countVerdict ((boundaryPorts ports).map PortSlot.arity) n =
      .accept) :
    n = ports.length := by
  rw [countVerdict_accept_iff] at h
  rw [countAssignments_boundaryPorts] at h
  by_cases hn : n = ports.length
  · exact hn
  · simp [hn] at h

/-- An accepted use binds exactly the boundary: operand and result
counts equal the boundary lengths, and no region, successor, or
discardable attribute is smuggled past a projection that declares
none. -/
theorem use_accept_counts {ctx : DeclarationContext}
    {oracle : Oracle} {fuel : Nat} {noTerminator : Verdict}
    {d : Definition} {types : List (ValueId × Term)}
    {op : Operation}
    (h : useVerdict ctx oracle fuel noTerminator d types op =
      .accept) :
    op.operands.length = d.graph.boundary.inputs.length ∧
      op.results.length = d.graph.boundary.outputs.length ∧
      op.regions = [] ∧ op.successors = [] ∧
      op.discardableAttrs = [] := by
  rw [useVerdict_accept_iff] at h
  have hconformance :=
    (Satisfaction.instanceVerdict_accept_iff.mp h.2.2).1
  obtain ⟨hoperands, hresults, hregions, hsuccessors⟩ :=
    conformanceVerdict_accept_counts hconformance
  -- The projection declares no segment slot, so its segmented
  -- count verdicts are the count verdicts.
  rw [segmentedCountVerdict_of_undeclared (by
    simp [portProjection])] at hoperands
  rw [segmentedCountVerdict_of_undeclared (by
    simp [portProjection])] at hresults
  refine ⟨boundary_count_eq_of_accept hoperands,
    boundary_count_eq_of_accept hresults, ?_, ?_,
    (conformanceVerdict_accept_attrs hconformance).2.2.2.2.2.2⟩
  · have : op.regions.length = 0 := by
      have hcount := (countVerdict_accept_iff.mp hregions).1
      cases hr : op.regions.length with
      | zero => rfl
      | succ n =>
          rw [hr] at hcount
          change countAssignments ([] : List SlotArity) (n + 1) = 1
            at hcount
          simp [countAssignments] at hcount
    exact List.length_eq_zero_iff.mp this
  · have : op.successors.length = 0 := by
      have hcount := (countVerdict_accept_iff.mp hsuccessors).1
      cases hs : op.successors.length with
      | zero => rfl
      | succ n =>
          rw [hs] at hcount
          change countAssignments ([] : List SlotArity) (n + 1) = 1
            at hcount
          simp [countAssignments] at hcount
    exact List.length_eq_zero_iff.mp this

/-- Capture accounting at an accepted use: every value the body
captures is a boundary input. A capture from the enclosing context
beyond the boundary would be an undefined use in the unfolded graph,
which the graph component already rejects; abstraction therefore
needs no separate capture list that could drift from the graph. -/
theorem use_accept_captures_subset {ctx : DeclarationContext}
    {oracle : Oracle} {fuel : Nat} {noTerminator : Verdict}
    {d : Definition} {types : List (ValueId × Term)}
    {op : Operation}
    (h : useVerdict ctx oracle fuel noTerminator d types op =
      .accept) :
    ∀ v ∈ regionCaptures d.graph.body,
      v ∈ d.graph.boundary.inputs.map Prod.fst := by
  rw [useVerdict_accept_iff] at h
  have hstructural :=
    (WellFormed.graphVerdict_accept h.2.1).2.1
  intro v hv
  by_contra hnot
  obtain ⟨huse, hndef⟩ := mem_regionCaptures hv
  have hvdefs : v ∉ d.graph.boundary.inputs.map Prod.fst ++
      Graph.regionDefs d.graph.body := by
    simp [hnot, hndef]
  have hany : (Graph.regionUses d.graph.body ++
      d.graph.boundary.outputs.map Prod.fst).any
      (fun u => u ∉ d.graph.boundary.inputs.map Prod.fst ++
        Graph.regionDefs d.graph.body) = true :=
    List.any_eq_true.mpr
      ⟨v, List.mem_append_left _ huse, by simp [hvdefs]⟩
  have hreject : Graph.structuralVerdict ctx.environment fuel
      d.graph = .reject := by
    unfold Graph.structuralVerdict
    dsimp only
    split <;> simp
  rw [hreject] at hstructural
  simp at hstructural

/-- An operand count differing from the boundary rejects the use:
the projection's single slots admit no optional or variadic reading
of a fixed boundary. -/
theorem use_reject_of_operand_count_ne {ctx : DeclarationContext}
    {oracle : Oracle} {fuel : Nat} {noTerminator : Verdict}
    {d : Definition} {types : List (ValueId × Term)}
    {op : Operation}
    (h : op.operands.length ≠ d.graph.boundary.inputs.length) :
    useVerdict ctx oracle fuel noTerminator d types op = .reject := by
  apply use_reject_of_mem (v :=
    Satisfaction.instanceVerdict oracle types d.portProjection op)
    (by simp)
  apply Satisfaction.instanceVerdict_reject_iff.mpr
  apply Or.inl
  unfold conformanceVerdict conformanceVerdictWith
  apply allVerdict_reject_of_mem (v :=
    segmentedCountVerdict d.portProjection "operandSegmentSizes"
      (d.portProjection.operands.map PortSlot.arity)
      op.operands.length op) (by simp)
  rw [segmentedCountVerdict_of_undeclared (by simp [portProjection])]
  rw [countVerdict_reject_iff]
  show countAssignments
      ((boundaryPorts d.graph.boundary.inputs).map PortSlot.arity)
      op.operands.length = 0
  rw [countAssignments_boundaryPorts]
  simp [h]

/-! Specification examples: synthesis over a nested operation. -/

private def exampleOp : Operation where
  decl := ⟨"example", "op"⟩
  operands := []
  results := []
  properties := []
  inherentAttrs := []
  discardableAttrs := []
  successors := []
  regions := []

/-- An unrecorded operation nested inside a region still blocks
derived purity; synthesis does not stop at the top level. -/
example :
    let d : Definition :=
      ⟨⟨"example", "composite"⟩,
       ⟨⟨[], []⟩,
        ⟨.ssacfg, [⟨0, [],
          [{ exampleOp with
             regions := [⟨.ssacfg, [⟨0, [], [exampleOp]⟩]⟩] }]⟩]⟩⟩,
       "example"⟩
    MechanismSummary.pureVerdict
        (derive ⟨⟨[]⟩, ⟨[]⟩⟩ (fun _ => .unknown) 4 .accept d).mechanism ≠
      .accept := by
  apply derive_pure_ne_accept_of_missing
    (op := exampleOp)
  · simp [regionOps, blockOps, opOps, exampleOp]
  · rfl

#print axioms boundaryPorts_length
#print axioms boundaryPorts_mem
#print axioms derive_verdict
#print axioms derive_unknown_ne_accept
#print axioms derive_trait_unknown
#print axioms derive_effects_unknown_of_missing
/-- A use naming a different operation rejects even when it is
otherwise empty and boundary-shaped. -/
example :
    let d : Definition :=
      ⟨⟨"example", "composite"⟩,
       ⟨⟨[], []⟩, ⟨.ssacfg, [⟨0, [], []⟩]⟩⟩, "example"⟩
    useVerdict ⟨⟨[]⟩, ⟨[]⟩⟩ (fun _ => .unknown) 4 .accept d []
        exampleOp = .reject := by
  apply use_reject_of_decl_mismatch
  simp [exampleOp]

#print axioms derive_pure_ne_accept_of_missing
#print axioms useVerdict_accept_iff
#print axioms use_reject_of_decl_mismatch
#print axioms use_reject_of_graph_reject
#print axioms use_unknown_graph_ne_accept
#print axioms use_accept_counts
#print axioms use_accept_captures_subset
#print axioms use_reject_of_operand_count_ne

end Definition

end Essence
