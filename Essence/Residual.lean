import Essence.Refinement

/-!
# Principal residual formula

The port projection of a definition carries no internal constraint:
its whole-operation formula is `Formula.top`. The residual formula
carries the internal whole-operation schema formulas, conjoined over
every operation at every depth, so a boundary instance is judged
against what the body actually declares. An operation with no
declaration contributes a named opaque predicate, never `top`:
missing is unknown, and deciding that predicate is the oracle's
recorded responsibility, not the derivation's.

This is not yet the exact principal formula, and the gap is stated
rather than papered over. Graph well-formedness also imposes slot
constraint satisfaction, structural shape, dominance, typing
coherence, region yield typing, and trait obligations; none of
those is a whole-operation formula, and encoding the graph verdict
itself as a formula leaf would manufacture equivalence by fiat.
What is proved here is the honest intermediate position: under a
fuel-adequacy hypothesis the use judgment refines the residual
projection, the residual projection refines the port projection,
and both refinements are strict in general. Equivalence waits on
the remaining obligation kinds acquiring formula form, or on the
residual becoming a structured obligation record rather than a
formula; either is a modeling decision, not a proof trick.

Fuel adequacy is part of the statement because the use judgment is
fuel-indexed and the residual is not: with fuel too small to reach
an internal operation, the graph verdict is `unknown` while the
residual may already reject, and no refinement between a decided
and an undecided judgment in that direction is claimed.
-/

namespace Essence

/-- The residual contribution of one operation's declaration: its
whole-operation schema formula when declared, a named opaque
predicate when not. -/
def declaredFormula (ctx : DeclarationContext) (op : Operation) :
    Formula :=
  match ctx.environment.lookup op.decl with
  | some d => d.schema.formula
  | none =>
      .opaque
        ⟨"missing-declaration:" ++ op.decl.dialect ++ "." ++
            op.decl.name,
         [.wholeOp], "residual derivation"⟩

mutual

/-- Residual formula of a region: the conjunction of its blocks'
residuals. -/
def regionResidual (ctx : DeclarationContext) : Region → Formula
  | ⟨_, blocks⟩ =>
      (blocks.map (blockResidual ctx)).foldr Formula.and .top

/-- Residual formula of a block: the conjunction of its operations'
residuals. -/
def blockResidual (ctx : DeclarationContext) : Block → Formula
  | ⟨_, _, ops⟩ =>
      (ops.map (opResidual ctx)).foldr Formula.and .top

/-- Residual formula of an operation: its declared whole-operation
formula conjoined with the residuals of its nested regions. Slot
constraints are not included; they bind carried terms and belong
to satisfaction, which the residual does not claim to replace. -/
def opResidual (ctx : DeclarationContext) : Operation → Formula
  | ⟨decl, operands, results, properties, inherentAttrs,
      discardableAttrs, successors, regions⟩ =>
      .and
        (declaredFormula ctx
          ⟨decl, operands, results, properties, inherentAttrs,
            discardableAttrs, successors, regions⟩)
        ((regions.map (regionResidual ctx)).foldr Formula.and .top)

end

namespace Definition

/-- The residual formula of a definition: internal whole-operation
constraints of the unfolded graph, as one formula. -/
def residualFormula (ctx : DeclarationContext) (d : Definition) :
    Formula :=
  regionResidual ctx d.graph.body

/-- The residual projection: the port projection with the residual
formula in place of `top`. Boundary slots are unchanged; what
changes is that internal declared constraints now judge the
instance. -/
def residualProjection (ctx : DeclarationContext)
    (d : Definition) : OpSchema :=
  { d.portProjection with formula := residualFormula ctx d }

end Definition

theorem eval_foldr_and_accept {env : Nat → Option Term}
    {oracle : Oracle} {fs : List Formula} :
    (fs.foldr Formula.and .top).eval env oracle = .accept ↔
      ∀ f ∈ fs, f.eval env oracle = .accept := by
  induction fs with
  | nil => simp [Formula.eval]
  | cons f fs ih =>
      simp only [List.foldr_cons, Formula.eval,
        Verdict.and_accept_iff, ih, List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩ g (rfl | hg)
        · exact h1
        · exact h2 g hg
      · intro h
        exact ⟨h f (Or.inl rfl), fun g hg => h g (Or.inr hg)⟩

theorem eval_foldr_and_reject {env : Nat → Option Term}
    {oracle : Oracle} {fs : List Formula} :
    (fs.foldr Formula.and .top).eval env oracle = .reject ↔
      ∃ f ∈ fs, f.eval env oracle = .reject := by
  induction fs with
  | nil => simp [Formula.eval]
  | cons f fs ih =>
      simp only [List.foldr_cons, Formula.eval,
        Verdict.and_reject_iff, ih, List.mem_cons]
      constructor
      · rintro (h | ⟨g, hg, hrej⟩)
        · exact ⟨f, Or.inl rfl, h⟩
        · exact ⟨g, Or.inr hg, hrej⟩
      · rintro ⟨g, (rfl | hg), hrej⟩
        · exact Or.inl hrej
        · exact Or.inr ⟨g, hg, hrej⟩

/-- An accepted region verdict accepts the region residual: every
internal operation's declared formula accepts, at every depth.
Acceptance of the region judgment is what licenses reading the
internal formulas as satisfied; the residual alone claims nothing
about structure, dominance, typing, or trait obligations. -/
theorem regionResidual_eval_accept_of_regionVerdict
    {ctx : DeclarationContext} {oracle : Oracle} :
    ∀ (fuel : Nat) (noTerminator : Verdict)
      (types : List (ValueId × Term))
      (ancestors : WellFormed.Ancestors) (r : Region),
      WellFormed.regionVerdict ctx oracle types ancestors fuel
        noTerminator r =
        .accept →
      (regionResidual ctx r).eval (fun _ => none) oracle =
        .accept := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
      intro noTerminator types ancestors r h
      cases fuel with
      | zero => simp [WellFormed.regionVerdict] at h
      | succ fuel =>
          have hall := allVerdict_accept_iff.mp h
          obtain ⟨kind, blocks⟩ := r
          simp only [regionResidual]
          rw [eval_foldr_and_accept]
          intro f hf
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hf
          obtain ⟨bid, args, ops⟩ := b
          simp only [blockResidual]
          rw [eval_foldr_and_accept]
          intro f hf
          obtain ⟨op, hop, rfl⟩ := List.mem_map.mp hf
          have hopv : WellFormed.opVerdict ctx oracle types ancestors
              fuel op = .accept := by
            apply hall
            simp only [List.mem_append, List.mem_cons]
            exact Or.inr (List.mem_flatMap.mpr
              ⟨(⟨bid, args, ops⟩ : Block), hb,
               List.mem_map.mpr ⟨op, hop, rfl⟩⟩)
          cases fuel with
          | zero => simp [WellFormed.opVerdict] at hopv
          | succ fuel =>
              unfold WellFormed.opVerdict at hopv
              have hdeclared :=
                (Verdict.and_accept_iff.mp hopv).1
              have hregions :=
                (Verdict.and_accept_iff.mp
                  (Verdict.and_accept_iff.mp hopv).2).2
              obtain ⟨decl, operands, results, properties,
                inherentAttrs, discardableAttrs, successors,
                regions⟩ := op
              simp only [opResidual]
              rw [Formula.eval, Verdict.and_accept_iff]
              constructor
              · unfold declaredFormula
                cases hlookup :
                    ctx.environment.lookup
                      (⟨decl, operands, results, properties,
                        inherentAttrs, discardableAttrs, successors,
                        regions⟩ : Operation).decl with
                | none =>
                    simp [hlookup] at hdeclared
                | some d =>
                    simp only []
                    have hinstance :=
                      (Satisfaction.instanceVerdictWith_accept_iff.mp
                        (by simpa [hlookup] using hdeclared)).2.2
                    exact (Satisfaction.opVerdict_accept_iff.mp
                      hinstance).2.2.2.2.2.2
              · rw [eval_foldr_and_accept]
                intro f hf
                obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hf
                have hrVerdict :
                    WellFormed.regionVerdict ctx oracle types
                      (decl :: ancestors.1, ancestors.2) fuel
                      (ctx.traitVerdict decl
                        WellFormed.noTerminatorTraitId) r =
                      .accept :=
                  allVerdict_accept_iff.mp hregions _
                    (List.mem_map.mpr ⟨r, hr, rfl⟩)
                exact ih fuel (by omega) _ types _ r hrVerdict

/-- The residual projection refines the port projection: carrying
internal constraints only shrinks acceptance and grows rejection. -/
theorem Definition.residualProjection_refines_projection
    (ctx : DeclarationContext) (d : Definition) :
    SchemaRefines (d.residualProjection ctx) d.portProjection := by
  show SchemaRefines
    { d.portProjection with formula := d.residualFormula ctx }
    { d.portProjection with formula := .top }
  apply SchemaRefines.of_formulaRefines
  intro env oracle
  exact ⟨fun _ => rfl, fun h => by simp [Formula.eval] at h⟩

/-- Under fuel adequacy, the use judgment refines the residual
projection. Acceptance of a use accepts the residual, because the
unfolded graph accepted; rejection by the residual projection
rejects the use, either through the shared boundary components or
through a rejected internal formula, which the adequate graph
judgment cannot accept or leave undecided. -/
theorem Definition.use_refines_residualProjection
    {ctx : DeclarationContext} {fuel : Nat}
    {noTerminator : Verdict} {d : Definition}
    (hadequate : ∀ oracle,
      WellFormed.regionVerdict ctx oracle
        (d.graph.boundary.inputs ++
          Typing.regionTypedDefs d.graph.body)
        ([], false) fuel noTerminator d.graph.body ≠ .unknown) :
    VerdictRefines
      (fun oracle types op =>
        d.useVerdict ctx oracle fuel noTerminator types op)
      (fun oracle types op =>
        Satisfaction.instanceVerdict oracle types
          (d.residualProjection ctx) op) := by
  intro oracle types op
  constructor
  · intro huse
    obtain ⟨-, hgraph, hprojection⟩ :=
      Definition.useVerdict_accept_iff.mp huse
    have hresidual :
        (d.residualFormula ctx).eval (fun _ => none) oracle =
          .accept :=
      regionResidual_eval_accept_of_regionVerdict fuel noTerminator
        _ ([], false) d.graph.body
        (WellFormed.graphVerdict_accept hgraph).2.2.2.2.2
    obtain ⟨hconf, hkind, hsat⟩ :=
      Satisfaction.instanceVerdict_accept_iff.mp hprojection
    obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ :=
      Satisfaction.opVerdict_accept_iff.mp hsat
    apply Satisfaction.instanceVerdict_accept_iff.mpr
    refine ⟨hconf, hkind, ?_⟩
    apply Satisfaction.opVerdict_accept_iff.mpr
    exact ⟨h1, h2, h3, h4, h5, h6, hresidual⟩
  · intro hresidualInstance
    have hprojectionReject :
        Satisfaction.instanceVerdict oracle types
            d.portProjection op = .reject →
          d.useVerdict ctx oracle fuel noTerminator types op =
            .reject :=
      (Definition.use_refines_projection ctx fuel noTerminator
        d oracle types op).2
    rcases Satisfaction.instanceVerdict_reject_iff.mp
        hresidualInstance with hconf | hkind | hsat
    · apply hprojectionReject
      exact Satisfaction.instanceVerdict_reject_iff.mpr (Or.inl hconf)
    · apply hprojectionReject
      exact Satisfaction.instanceVerdict_reject_iff.mpr
        (Or.inr (Or.inl hkind))
    · rcases Satisfaction.opVerdict_reject_iff.mp hsat with
        h1 | h2 | h3 | h4 | h5 | h6 | h7
      · apply hprojectionReject
        exact Satisfaction.instanceVerdict_reject_iff.mpr
          (Or.inr (Or.inr
            (Satisfaction.opVerdict_reject_iff.mpr (Or.inl h1))))
      · apply hprojectionReject
        exact Satisfaction.instanceVerdict_reject_iff.mpr
          (Or.inr (Or.inr
            (Satisfaction.opVerdict_reject_iff.mpr
              (Or.inr (Or.inl h2)))))
      · apply hprojectionReject
        exact Satisfaction.instanceVerdict_reject_iff.mpr
          (Or.inr (Or.inr
            (Satisfaction.opVerdict_reject_iff.mpr
              (Or.inr (Or.inr (Or.inl h3))))))
      · apply hprojectionReject
        exact Satisfaction.instanceVerdict_reject_iff.mpr
          (Or.inr (Or.inr
            (Satisfaction.opVerdict_reject_iff.mpr
              (Or.inr (Or.inr (Or.inr (Or.inl h4)))))))
      · apply hprojectionReject
        exact Satisfaction.instanceVerdict_reject_iff.mpr
          (Or.inr (Or.inr
            (Satisfaction.opVerdict_reject_iff.mpr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))))))
      · apply hprojectionReject
        exact Satisfaction.instanceVerdict_reject_iff.mpr
          (Or.inr (Or.inr
            (Satisfaction.opVerdict_reject_iff.mpr
              (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inr (Or.inl h6)))))))))
      · -- The residual formula itself rejects: the graph judgment
        -- cannot accept, and adequacy excludes unknown.
        have hregionNeAccept :
            WellFormed.regionVerdict ctx oracle
              (d.graph.boundary.inputs ++
                Typing.regionTypedDefs d.graph.body)
              ([], false) fuel noTerminator d.graph.body ≠ .accept := by
          intro haccept
          have := regionResidual_eval_accept_of_regionVerdict
            fuel noTerminator _ ([], false) d.graph.body haccept
          have h7' : (d.residualFormula ctx).eval (fun _ => none)
              oracle = .reject := h7
          have this' : (d.residualFormula ctx).eval (fun _ => none)
              oracle = .accept := this
          rw [this'] at h7'
          simp at h7'
        have hregionReject :
            WellFormed.regionVerdict ctx oracle
              (d.graph.boundary.inputs ++
                Typing.regionTypedDefs d.graph.body)
              ([], false) fuel noTerminator d.graph.body = .reject := by
          cases hv : WellFormed.regionVerdict ctx oracle
              (d.graph.boundary.inputs ++
                Typing.regionTypedDefs d.graph.body)
              ([], false) fuel noTerminator d.graph.body with
          | accept => exact absurd hv hregionNeAccept
          | reject => rfl
          | unknown => exact absurd hv (hadequate oracle)
        apply Definition.use_reject_of_graph_reject
        unfold WellFormed.graphVerdict
        exact allVerdict_reject_of_mem (by simp) hregionReject

/-! Specification examples: both refinements are strict. -/

private def residualExampleOp (decl : CtorId) : Operation where
  decl := decl
  operands := []
  results := []
  properties := []
  inherentAttrs := []
  discardableAttrs := []
  successors := []
  regions := []

private def residualExampleContext (formula : Formula) :
    DeclarationContext :=
  ⟨⟨[⟨⟨"example", "inner"⟩, ⟨[], [], [], [], [], [], formula⟩,
      "example", ⟨.exact, .modeled⟩, none, none, none⟩]⟩, ⟨[]⟩⟩

private def residualExampleDefinition : Definition :=
  ⟨⟨"example", "composite"⟩,
   ⟨⟨[], []⟩,
    ⟨.ssacfg, [⟨0, [], [residualExampleOp ⟨"example", "inner"⟩]⟩]⟩⟩,
   "example"⟩

/-- The residual projection is strictly stronger than the port
projection: an internal declared formula that rejects is invisible
to the projection and decisive for the residual. -/
example :
    ¬ SchemaRefines residualExampleDefinition.portProjection
        (residualExampleDefinition.residualProjection
          (residualExampleContext .bot)) := by
  intro h
  have hprojection : Satisfaction.instanceVerdict
      (fun _ => .unknown) []
      residualExampleDefinition.portProjection
      (residualExampleOp ⟨"example", "composite"⟩) = .accept := by
    decide
  have hresidual := (h (fun _ => .unknown) []
    (residualExampleOp ⟨"example", "composite"⟩)).1 hprojection
  have hreject : Satisfaction.instanceVerdict
      (fun _ => .unknown) []
      (residualExampleDefinition.residualProjection
        (residualExampleContext .bot))
      (residualExampleOp ⟨"example", "composite"⟩) = .reject := by
    apply Satisfaction.instanceVerdict_reject_iff.mpr
    apply Or.inr; apply Or.inr
    apply Satisfaction.opVerdict_reject_iff.mpr
    apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
    apply Or.inr; apply Or.inr
    show (residualExampleDefinition.residualFormula
      (residualExampleContext .bot)).eval (fun _ => none)
        (fun _ => .unknown) = .reject
    simp [Definition.residualFormula, residualExampleDefinition,
      residualExampleContext, regionResidual, blockResidual,
      opResidual, declaredFormula, Environment.lookup,
      residualExampleOp, Formula.eval, Verdict.and]
  change Satisfaction.instanceVerdict (fun _ => .unknown) []
      (residualExampleDefinition.residualProjection
        (residualExampleContext .bot))
      (residualExampleOp ⟨"example", "composite"⟩) = .accept
    at hresidual
  rw [hreject] at hresidual
  simp at hresidual

private def residualSuccessorDefinition : Definition :=
  ⟨⟨"example", "composite"⟩,
   ⟨⟨[], []⟩,
    ⟨.ssacfg, [⟨0, [],
      [{ residualExampleOp ⟨"example", "inner"⟩ with
         successors := [(1, [])] }]⟩]⟩⟩,
   "example"⟩

/-- The use judgment is strictly stronger than the residual
projection: a structurally ill-formed body whose declared formulas
all accept is accepted by the residual and rejected at the use
site. Structural, dominance, typing, yield, slot-satisfaction, and
trait obligations remain outside the residual formula, which is
why the residual is not yet exact. -/
example :
    ¬ VerdictRefines
      (fun oracle types op =>
        Satisfaction.instanceVerdict oracle types
          (residualSuccessorDefinition.residualProjection
            (residualExampleContext .top)) op)
      (fun oracle types op =>
        residualSuccessorDefinition.useVerdict
          (residualExampleContext .top) oracle 4 .accept types op) := by
  intro h
  have hresidual : Satisfaction.instanceVerdict
      (fun _ => .unknown) []
      (residualSuccessorDefinition.residualProjection
        (residualExampleContext .top))
      (residualExampleOp ⟨"example", "composite"⟩) = .accept := by
    apply Satisfaction.instanceVerdict_accept_iff.mpr
    refine ⟨by decide, by decide, ?_⟩
    apply Satisfaction.opVerdict_accept_iff.mpr
    refine ⟨by decide, by decide, by decide, by decide, by decide,
      by decide, ?_⟩
    show (residualSuccessorDefinition.residualFormula
      (residualExampleContext .top)).eval (fun _ => none)
        (fun _ => .unknown) = .accept
    simp [Definition.residualFormula, residualSuccessorDefinition,
      residualExampleContext, regionResidual, blockResidual,
      opResidual, declaredFormula, Environment.lookup,
      residualExampleOp, Formula.eval, Verdict.and]
  have huse := (h (fun _ => .unknown) []
    (residualExampleOp ⟨"example", "composite"⟩)).1 hresidual
  have hgraph : WellFormed.graphVerdict
      (residualExampleContext .top) (fun _ => .unknown) 4 .accept
      residualSuccessorDefinition.graph = .reject := by
    unfold WellFormed.graphVerdict
    apply allVerdict_reject_of_mem (v :=
      Graph.structuralVerdict
        (residualExampleContext .top).environment 4
        residualSuccessorDefinition.graph) (by simp)
    simp [Graph.structuralVerdict, Graph.regionDefs, Graph.blockDefs,
      Graph.opDefs, Graph.regionUses, Graph.blockUses, Graph.opUses,
      Graph.regionShapeVerdict, residualSuccessorDefinition,
      residualExampleOp]
  have hreject : residualSuccessorDefinition.useVerdict
      (residualExampleContext .top) (fun _ => .unknown) 4 .accept []
      (residualExampleOp ⟨"example", "composite"⟩) = .reject :=
    Definition.use_reject_of_graph_reject hgraph
  change residualSuccessorDefinition.useVerdict
      (residualExampleContext .top) (fun _ => .unknown) 4 .accept []
      (residualExampleOp ⟨"example", "composite"⟩) = .accept at huse
  rw [hreject] at huse
  simp at huse


#print axioms eval_foldr_and_accept
#print axioms eval_foldr_and_reject
#print axioms regionResidual_eval_accept_of_regionVerdict
#print axioms Definition.residualProjection_refines_projection
#print axioms Definition.use_refines_residualProjection

end Essence
