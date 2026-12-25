import Essence.Residual

/-!
# Fuel adequacy

The graph judgments are fuel-indexed so their recursion over nested
regions is structural; the residual obligations are fuel-free. Fuel
is an inspection budget, not a semantic parameter: past the nesting
depth of the graph, more fuel decides nothing further. This module
makes that precise. `regionDepth` is the nesting depth of a region,
and each fuel-indexed judgment — structural shape, dominance, and
the well-formedness region judgment — is stable at every fuel at or
past a bound computed from the depth. `adequateFuel` is that bound
for a definition's body. Adequacy is therefore a computable property
of the graph, not a hypothesis about verdicts: a verdict that stays
`unknown` at adequate fuel is unknown because the graph or the
declarations leave it undecided, never because the budget ran out.
-/

namespace Essence

mutual

/-- Nesting depth of a region: one plus the deepest operation
depth among its blocks. -/
def regionDepth : Region → Nat
  | ⟨_, blocks⟩ => 1 + (blocks.map blockDepth).foldr max 0

/-- Nesting depth of a block: the deepest operation depth among
its operations. -/
def blockDepth : Block → Nat
  | ⟨_, _, ops⟩ => (ops.map opDepth).foldr max 0

/-- Nesting depth of an operation: the deepest region depth among
its regions, zero when it carries none. -/
def opDepth : Operation → Nat
  | ⟨_, _, _, _, _, _, _, regions⟩ =>
      (regions.map regionDepth).foldr max 0

end

theorem mem_le_foldr_max {xs : List Nat} {x : Nat} (hx : x ∈ xs) :
    x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
      simp only [List.foldr_cons]
      rw [List.mem_cons] at hx
      cases hx with
      | inl h => subst h; exact Nat.le_max_left _ _
      | inr h => exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem regionDepth_pos (r : Region) : 1 ≤ regionDepth r := by
  obtain ⟨kind, blocks⟩ := r
  simp [regionDepth]

theorem opDepth_le_blockDepth {b : Block} {op : Operation}
    (hop : op ∈ b.ops) : opDepth op ≤ blockDepth b := by
  obtain ⟨bid, args, ops⟩ := b
  rw [blockDepth]
  exact mem_le_foldr_max (List.mem_map.mpr ⟨op, hop, rfl⟩)

theorem blockDepth_le_regionDepth {r : Region} {b : Block}
    (hb : b ∈ r.blocks) : blockDepth b + 1 ≤ regionDepth r := by
  obtain ⟨kind, blocks⟩ := r
  have h : blockDepth b ≤ (blocks.map blockDepth).foldr max 0 :=
    mem_le_foldr_max (List.mem_map.mpr ⟨b, hb, rfl⟩)
  rw [regionDepth]
  omega

theorem regionDepth_le_opDepth {op : Operation} {r : Region}
    (hr : r ∈ op.regions) : regionDepth r ≤ opDepth op := by
  obtain ⟨decl, operands, results, properties, inherentAttrs,
    discardableAttrs, successors, regions⟩ := op
  rw [opDepth]
  exact mem_le_foldr_max (List.mem_map.mpr ⟨r, hr, rfl⟩)

/-- A region nested in an operation of a block of a region is
strictly shallower than the enclosing region. -/
theorem regionDepth_nested_lt {r r' : Region} {b : Block}
    {op : Operation} (hb : b ∈ r.blocks) (hop : op ∈ b.ops)
    (hr : r' ∈ op.regions) : regionDepth r' < regionDepth r := by
  have h1 := regionDepth_le_opDepth hr
  have h2 := opDepth_le_blockDepth hop
  have h3 := blockDepth_le_regionDepth hb
  omega

/-- Structural shape is stable past the region depth: every nested
region is reached, so the remaining fuel decides nothing. -/
theorem regionShapeVerdict_stable (env : Environment) :
    ∀ (fuel : Nat) (r : Region), regionDepth r ≤ fuel →
      ∀ (fuel' : Nat), regionDepth r ≤ fuel' →
        Graph.regionShapeVerdict env fuel r =
          Graph.regionShapeVerdict env fuel' r := by
  intro fuel
  induction fuel with
  | zero =>
      intro r hdepth
      have := regionDepth_pos r
      omega
  | succ fuel ih =>
      intro r hdepth fuel' hdepth'
      obtain ⟨kind, blocks⟩ := r
      cases fuel' with
      | zero =>
          have := regionDepth_pos (⟨kind, blocks⟩ : Region)
          omega
      | succ fuel' =>
          unfold Graph.regionShapeVerdict
          dsimp only
          split
          · rfl
          · have hlist :
                (blocks.flatMap (fun b => b.ops.flatMap (fun op =>
                  op.regions.map
                    (Graph.regionShapeVerdict env fuel)))) =
                (blocks.flatMap (fun b => b.ops.flatMap (fun op =>
                  op.regions.map
                    (Graph.regionShapeVerdict env fuel')))) := by
              apply List.flatMap_congr
              intro b hb
              apply List.flatMap_congr
              intro op hop
              apply List.map_congr_left
              intro r' hr'
              have hlt := regionDepth_nested_lt
                (r := (⟨kind, blocks⟩ : Region)) hb hop hr'
              have h1 : regionDepth r' ≤ fuel := by omega
              have h2 : regionDepth r' ≤ fuel' := by omega
              exact ih r' h1 fuel' h2
            rw [hlist]

/-- Dominance is stable past the region depth. -/
theorem dominanceRegionVerdict_stable :
    ∀ (fuel : Nat) (outer : List ValueId) (r : Region),
      regionDepth r ≤ fuel →
      ∀ (fuel' : Nat), regionDepth r ≤ fuel' →
        Dominance.regionVerdict fuel outer r =
          Dominance.regionVerdict fuel' outer r := by
  intro fuel
  induction fuel with
  | zero =>
      intro outer r hdepth
      have := regionDepth_pos r
      omega
  | succ fuel ih =>
      intro outer r hdepth fuel' hdepth'
      obtain ⟨kind, blocks⟩ := r
      cases fuel' with
      | zero =>
          have := regionDepth_pos (⟨kind, blocks⟩ : Region)
          omega
      | succ fuel' =>
          have hnested : ∀ (b : Block) (op : Operation)
              (r' : Region) (visible : List ValueId),
              b ∈ blocks → op ∈ b.ops → r' ∈ op.regions →
              Dominance.regionVerdict fuel visible r' =
                Dominance.regionVerdict fuel' visible r' := by
            intro b op r' visible hb hop hr'
            have hlt := regionDepth_nested_lt (r := (⟨kind, blocks⟩ : Region)) hb hop hr'
            have h1 : regionDepth r' ≤ fuel := by omega
            have h2 : regionDepth r' ≤ fuel' := by omega
            exact ih visible r' h1 fuel' h2
          cases kind with
          | unknown => rfl
          | graph =>
              unfold Dominance.regionVerdict
              dsimp only
              split
              · rfl
              · congr 1
                apply List.flatMap_congr
                intro b hb
                apply List.flatMap_congr
                intro op hop
                congr 1
                apply List.map_congr_left
                intro r' hr'
                exact hnested b op r' _ hb hop hr'
          | ssacfg =>
              unfold Dominance.regionVerdict
              dsimp only
              congr 1
              apply List.flatMap_congr
              intro b hb
              congr 1
              apply List.flatMap_congr
              intro p hp
              have hop : p.1 ∈ b.ops := by
                have hmem : p.1 ∈ (b.ops.zipIdx).map Prod.fst :=
                  List.mem_map.mpr ⟨p, hp, rfl⟩
                simpa using hmem
              congr 1
              apply List.map_congr_left
              intro r' hr'
              exact hnested b p.1 r' _ hb hop hr'

/-- The well-formedness region and operation judgments are stable
past twice the depth: each nesting level spends one fuel step on
the region and one on the operation carrying it. -/
theorem wellFormedVerdict_stable (ctx : DeclarationContext)
    (oracle : Oracle) (types : List (ValueId × Term)) :
    ∀ (fuel : Nat),
      (∀ (ancestors : WellFormed.Ancestors)
          (noTerminator : Verdict) (r : Region),
        2 * regionDepth r ≤ fuel →
        ∀ (fuel' : Nat), 2 * regionDepth r ≤ fuel' →
          WellFormed.regionVerdict ctx oracle types ancestors fuel
              noTerminator r =
            WellFormed.regionVerdict ctx oracle types ancestors
              fuel' noTerminator r) ∧
      (∀ (ancestors : WellFormed.Ancestors) (op : Operation),
        2 * opDepth op + 1 ≤ fuel →
        ∀ (fuel' : Nat), 2 * opDepth op + 1 ≤ fuel' →
          WellFormed.opVerdict ctx oracle types ancestors fuel op =
            WellFormed.opVerdict ctx oracle types ancestors fuel'
              op) := by
  intro fuel
  induction fuel with
  | zero =>
      constructor
      · intro ancestors noTerminator r hdepth
        have := regionDepth_pos r
        omega
      · intro ancestors op hdepth
        omega
  | succ fuel ih =>
      constructor
      · intro ancestors noTerminator r hdepth fuel' hdepth'
        obtain ⟨kind, blocks⟩ := r
        cases fuel' with
        | zero =>
            have := regionDepth_pos (⟨kind, blocks⟩ : Region)
            omega
        | succ fuel' =>
            unfold WellFormed.regionVerdict
            congr 1
            congr 1
            apply List.flatMap_congr
            intro b hb
            apply List.map_congr_left
            intro op hop
            have hle : 2 * opDepth op + 1 ≤ fuel := by
              have h1 := opDepth_le_blockDepth hop
              have h2 := blockDepth_le_regionDepth hb
              omega
            have hle' : 2 * opDepth op + 1 ≤ fuel' := by
              have h1 := opDepth_le_blockDepth hop
              have h2 := blockDepth_le_regionDepth hb
              omega
            exact ih.2 ancestors op hle fuel' hle'
      · intro ancestors op hdepth fuel' hdepth'
        cases fuel' with
        | zero => omega
        | succ fuel' =>
            unfold WellFormed.opVerdict
            dsimp only
            congr 1
            congr 1
            congr 1
            apply List.map_congr_left
            intro r hr
            have hle : 2 * regionDepth r ≤ fuel := by
              have h1 := regionDepth_le_opDepth hr
              omega
            have hle' : 2 * regionDepth r ≤ fuel' := by
              have h1 := regionDepth_le_opDepth hr
              omega
            exact ih.1 _ _ r hle fuel' hle'

/-- Adequate fuel for a definition: twice the body depth reaches
every nested region of every fuel-indexed judgment. -/
def Definition.adequateFuel (d : Definition) : Nat :=
  2 * regionDepth d.graph.body

theorem Definition.adequateFuel_pos (d : Definition) :
    1 ≤ d.adequateFuel := by
  unfold Definition.adequateFuel
  have := regionDepth_pos d.graph.body
  omega

/-- At adequate fuel the structural verdict is the verdict at any
larger fuel, and likewise for dominance and the region judgment:
adequacy is a property of the graph, computed from its depth. -/
theorem Definition.structuralVerdict_adequate
    (ctx : DeclarationContext) (d : Definition) (fuel : Nat)
    (hfuel : d.adequateFuel ≤ fuel) :
    Graph.structuralVerdict ctx.environment fuel d.graph =
      Graph.structuralVerdict ctx.environment d.adequateFuel
        d.graph := by
  unfold Graph.structuralVerdict
  dsimp only
  by_cases hnodup :
      (d.graph.boundary.inputs.map Prod.fst ++
        Graph.regionDefs d.graph.body).Nodup
  · rw [if_neg (not_not_intro hnodup),
      if_neg (not_not_intro hnodup)]
    by_cases hundefined :
        ((Graph.regionUses d.graph.body ++
            d.graph.boundary.outputs.map Prod.fst).any
            (fun u => u ∉ d.graph.boundary.inputs.map Prod.fst ++
              Graph.regionDefs d.graph.body)) = true
    · rw [if_pos hundefined, if_pos hundefined]
    · rw [if_neg hundefined, if_neg hundefined]
      exact regionShapeVerdict_stable ctx.environment fuel _
        (by unfold Definition.adequateFuel at hfuel; omega)
        d.adequateFuel
        (by unfold Definition.adequateFuel; omega)
  · rw [if_pos hnodup, if_pos hnodup]

theorem Definition.dominanceVerdict_adequate (d : Definition)
    (fuel : Nat) (hfuel : d.adequateFuel ≤ fuel) :
    Dominance.graphVerdict fuel d.graph =
      Dominance.graphVerdict d.adequateFuel d.graph := by
  unfold Dominance.graphVerdict
  congr 1
  exact dominanceRegionVerdict_stable fuel _ _
    (by unfold Definition.adequateFuel at hfuel; omega)
    d.adequateFuel
    (by unfold Definition.adequateFuel; omega)

theorem Definition.regionVerdict_adequate
    (ctx : DeclarationContext) (oracle : Oracle)
    (types : List (ValueId × Term))
    (ancestors : WellFormed.Ancestors) (noTerminator : Verdict)
    (d : Definition) (fuel : Nat)
    (hfuel : d.adequateFuel ≤ fuel) :
    WellFormed.regionVerdict ctx oracle types ancestors fuel
        noTerminator d.graph.body =
      WellFormed.regionVerdict ctx oracle types ancestors
        d.adequateFuel noTerminator d.graph.body :=
  (wellFormedVerdict_stable ctx oracle types fuel).1 ancestors
    noTerminator d.graph.body hfuel d.adequateFuel (le_refl _)

/-- A rejected shape obligation rejects the structural shape
judgment at every fuel past the region depth: the violation the
obligation names is reached, and a definite violation rejects
beside any unknowns. -/
theorem regionShapeVerdict_reject_of_obligation
    {env : Environment} {oracle : Oracle} :
    ∀ (fuel : Nat) (owner : CtorId) (r : Region),
      regionDepth r ≤ fuel →
      ∀ obligation ∈ regionShapeObligations env owner r,
        obligation.formula.eval (fun _ => none) oracle = .reject →
        Graph.regionShapeVerdict env fuel r = .reject := by
  intro fuel
  induction fuel with
  | zero =>
      intro owner r hdepth
      have := regionDepth_pos r
      omega
  | succ fuel ih =>
      intro owner r hdepth obligation hobligation hreject
      obtain ⟨kind, blocks⟩ := r
      simp only [regionShapeObligations, List.mem_cons,
        List.mem_flatMap] at hobligation
      unfold Graph.regionShapeVerdict
      dsimp only
      cases hobligation with
      | inl hobligation =>
          subst hobligation
          rw [eval_verdictFormula] at hreject
          unfold localShapeVerdict at hreject
          split at hreject
          · rename_i hviolation
            rw [if_pos hviolation]
          · split at hreject <;> simp at hreject
      | inr hobligation =>
          obtain ⟨b, hb, hobligation⟩ := hobligation
          obtain ⟨bid, args, ops⟩ := b
          simp only [blockShapeObligations, List.mem_flatMap]
            at hobligation
          obtain ⟨op, hop, hobligation⟩ := hobligation
          obtain ⟨decl, operands, results, properties,
            inherentAttrs, discardableAttrs, successors,
            regions⟩ := op
          simp only [opShapeObligations, List.mem_flatMap]
            at hobligation
          obtain ⟨r', hr', hobligation⟩ := hobligation
          have hlt := regionDepth_nested_lt
            (r := (⟨kind, blocks⟩ : Region)) hb hop hr'
          have hnested : Graph.regionShapeVerdict env fuel r' =
              .reject :=
            ih decl r' (by omega) obligation hobligation hreject
          split
          · rfl
          · exact Graph.foldr_and_reject_of_mem
              (List.mem_flatMap.mpr
                ⟨(⟨bid, args, ops⟩ : Block), hb,
                 List.mem_flatMap.mpr
                   ⟨(⟨decl, operands, results, properties,
                       inherentAttrs, discardableAttrs, successors,
                       regions⟩ : Operation), hop,
                    List.mem_map.mpr ⟨r', hr', hnested⟩⟩⟩)

/-- A rejected structural obligation rejects the structural
judgment at adequate fuel, with no decidedness hypothesis: the
duplicate-definition and undefined-use components are unfueled,
and the shape component is reached past the body depth. -/
theorem structuralVerdict_reject_of_obligation
    {env : Environment} {oracle : Oracle} {fuel : Nat}
    {d : Definition} (hfuel : regionDepth d.graph.body ≤ fuel)
    {obligation : ResidualObligation}
    (hobligation : obligation ∈ structuralObligations env d)
    (hreject : obligation.formula.eval (fun _ => none) oracle =
      .reject) :
    Graph.structuralVerdict env fuel d.graph = .reject := by
  unfold structuralObligations at hobligation
  dsimp only at hobligation
  unfold Graph.structuralVerdict
  dsimp only
  obtain hobligation | hobligation :=
    List.mem_append.mp hobligation
  · obtain rfl | hobligation := List.mem_cons.mp hobligation
    · rw [eval_verdictFormula] at hreject
      split at hreject
      · simp at hreject
      · rename_i hnodup
        rw [if_pos hnodup]
    · obtain rfl | hobligation := List.mem_cons.mp hobligation
      · rw [eval_verdictFormula] at hreject
        split at hreject
        · rename_i hundefined
          by_cases hnodup :
              (d.graph.boundary.inputs.map Prod.fst ++
                Graph.regionDefs d.graph.body).Nodup
          · rw [if_neg (not_not_intro hnodup), if_pos hundefined]
          · rw [if_pos hnodup]
        · simp at hreject
      · simp at hobligation
  · by_cases hnodup :
        (d.graph.boundary.inputs.map Prod.fst ++
          Graph.regionDefs d.graph.body).Nodup
    · rw [if_neg (not_not_intro hnodup)]
      by_cases hundefined :
          ((Graph.regionUses d.graph.body ++
              d.graph.boundary.outputs.map Prod.fst).any
              (fun u => u ∉ d.graph.boundary.inputs.map Prod.fst ++
                Graph.regionDefs d.graph.body)) = true
      · rw [if_pos hundefined]
      · rw [if_neg hundefined]
        exact regionShapeVerdict_reject_of_obligation fuel d.id
          d.graph.body hfuel obligation hobligation hreject
    · rw [if_pos hnodup]

/-- A rejected dominance obligation rejects the dominance region
judgment at every fuel past the region depth. -/
theorem dominanceRegionVerdict_reject_of_obligation
    {oracle : Oracle} :
    ∀ (fuel : Nat) (owner : CtorId) (outer : List ValueId)
      (r : Region), regionDepth r ≤ fuel →
      ∀ obligation ∈ dominanceRegionObligations r owner outer,
        obligation.formula.eval (fun _ => none) oracle = .reject →
        Dominance.regionVerdict fuel outer r = .reject := by
  intro fuel
  induction fuel with
  | zero =>
      intro owner outer r hdepth
      have := regionDepth_pos r
      omega
  | succ fuel ih =>
      intro owner outer r hdepth obligation hobligation hreject
      obtain ⟨kind, blocks⟩ := r
      cases kind with
      | unknown =>
          simp only [dominanceRegionObligations, List.mem_cons,
            List.not_mem_nil, or_false] at hobligation
          subst hobligation
          rw [eval_verdictFormula] at hreject
          simp at hreject
      | graph =>
          by_cases hblocks : blocks.length > 1
          · simp only [dominanceRegionObligations, hblocks,
              if_true, List.mem_cons, List.not_mem_nil,
              or_false] at hobligation
            unfold Dominance.regionVerdict
            dsimp only
            rw [if_pos hblocks]
          · have hblocks' : ¬ blocks.length > 1 := hblocks
            simp only [dominanceRegionObligations, hblocks',
              if_false, List.mem_flatMap] at hobligation
            obtain ⟨b, hb, hobligation⟩ := hobligation
            obtain ⟨bid, args, ops⟩ := b
            simp only [dominanceBlockObligations,
              List.mem_flatMap] at hobligation
            obtain ⟨op, hop, hobligation⟩ := hobligation
            obtain ⟨decl, operands, results, properties,
              inherentAttrs, discardableAttrs, successors,
              regions⟩ := op
            simp only [dominanceOpObligations, List.mem_cons,
              List.mem_flatMap] at hobligation
            unfold Dominance.regionVerdict
            dsimp only
            rw [if_neg hblocks']
            refine allVerdict_reject_of_mem (v := .reject) ?_ rfl
            refine List.mem_flatMap.mpr
              ⟨(⟨bid, args, ops⟩ : Block), hb,
               List.mem_flatMap.mpr
                 ⟨(⟨decl, operands, results, properties,
                     inherentAttrs, discardableAttrs, successors,
                     regions⟩ : Operation), hop, ?_⟩⟩
            cases hobligation with
              | inl hobligation =>
                  subst hobligation
                  rw [eval_verdictFormula,
                    allVerdict_reject_iff] at hreject
                  exact List.mem_append_left _ hreject
              | inr hobligation =>
                  obtain ⟨r', hr', hobligation⟩ := hobligation
                  have hlt := regionDepth_nested_lt
                    (r := (⟨.graph, blocks⟩ : Region)) hb hop hr'
                  have hnested :
                      Dominance.regionVerdict fuel
                          (outer ++
                            (Dominance.topLevelDefs
                              ⟨.graph, blocks⟩).map Prod.fst)
                          r' = .reject :=
                    ih decl _ r' (by omega) obligation
                      hobligation hreject
                  exact List.mem_append_right _
                    (List.mem_map.mpr ⟨r', hr', hnested⟩)
      | ssacfg =>
          simp only [dominanceRegionObligations,
            List.mem_flatMap] at hobligation
          obtain ⟨b, hb, hobligation⟩ := hobligation
          obtain ⟨bid, args, ops⟩ := b
          rw [dominanceSsaBlockObligations] at hobligation
          unfold Dominance.regionVerdict
          dsimp only
          refine allVerdict_reject_of_mem (v := .reject) ?_ rfl
          refine List.mem_flatMap.mpr
              ⟨(⟨bid, args, ops⟩ : Block), hb, ?_⟩
          obtain hobligation | hobligation :=
            List.mem_cons.mp hobligation
          · subst hobligation
            rw [eval_verdictFormula] at hreject
            exact List.mem_cons.mpr (Or.inl hreject.symm)
          · obtain ⟨p, hp, hobligation⟩ :=
              (mem_dominanceSsaOpsObligations ops owner
                ⟨.ssacfg, blocks⟩ outer bid 0 obligation).mp
                hobligation
            refine List.mem_cons_of_mem _ ?_
            refine List.mem_flatMap.mpr ⟨p, hp, ?_⟩
            obtain ⟨pop, pidx⟩ := p
            obtain ⟨decl, operands, results, properties,
              inherentAttrs, discardableAttrs, successors,
              regions⟩ := pop
            simp only [dominanceOpObligations, List.mem_cons,
              List.mem_flatMap] at hobligation
            cases hobligation with
            | inl hobligation =>
                subst hobligation
                rw [eval_verdictFormula,
                  allVerdict_reject_iff] at hreject
                exact List.mem_append_left _ hreject
            | inr hobligation =>
                obtain ⟨r', hr', hobligation⟩ := hobligation
                have hop : (⟨decl, operands, results, properties,
                    inherentAttrs, discardableAttrs, successors,
                    regions⟩ : Operation) ∈
                    (⟨bid, args, ops⟩ : Block).ops := by
                  have hmem :
                      (⟨decl, operands, results, properties,
                        inherentAttrs, discardableAttrs,
                        successors, regions⟩ : Operation) ∈
                      ((⟨bid, args, ops⟩ : Block).ops.zipIdx).map
                        Prod.fst :=
                    List.mem_map.mpr
                      ⟨(⟨decl, operands, results, properties,
                          inherentAttrs, discardableAttrs,
                          successors, regions⟩, pidx), hp, rfl⟩
                  simpa using hmem
                have hlt := regionDepth_nested_lt
                  (r := (⟨.ssacfg, blocks⟩ : Region)) hb hop hr'
                have hnested :
                    Dominance.regionVerdict fuel
                        (Dominance.visibleAt ⟨.ssacfg, blocks⟩
                          outer bid (pidx + 1)) r' = .reject :=
                  ih decl _ r' (by omega) obligation
                    hobligation hreject
                exact List.mem_append_right _
                  (List.mem_map.mpr ⟨r', hr', hnested⟩)

/-- A rejected dominance obligation rejects the dominance graph
judgment at adequate fuel, with no decidedness hypothesis. -/
theorem dominanceVerdict_reject_of_obligation
    {oracle : Oracle} {fuel : Nat} {d : Definition}
    (hfuel : regionDepth d.graph.body ≤ fuel)
    {obligation : ResidualObligation}
    (hobligation : obligation ∈ dominanceObligations d)
    (hreject : obligation.formula.eval (fun _ => none) oracle =
      .reject) :
    Dominance.graphVerdict fuel d.graph = .reject := by
  unfold dominanceObligations at hobligation
  obtain hobligation | hobligation :=
    List.mem_append.mp hobligation
  · have hregion := dominanceRegionVerdict_reject_of_obligation
      fuel d.id _ d.graph.body hfuel obligation hobligation
      hreject
    unfold Dominance.graphVerdict
    rw [hregion]
    cases allVerdict (d.graph.boundary.outputs.map
        (fun o => Dominance.outputVerdict d.graph o.1)) <;> rfl
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hobligation
    rw [eval_verdictFormula] at hreject
    unfold Dominance.graphVerdict
    have houtput : Dominance.outputVerdict d.graph o.1 =
        .reject := hreject
    have hall : allVerdict (d.graph.boundary.outputs.map
        (fun o => Dominance.outputVerdict d.graph o.1)) =
        .reject :=
      allVerdict_reject_of_mem
        (List.mem_map.mpr ⟨o, ho, houtput⟩) rfl
    rw [hall]
    cases Dominance.regionVerdict fuel
        (d.graph.boundary.inputs.map Prod.fst) d.graph.body <;>
      rfl


/-- At adequate fuel the use judgment refines the residual
projection under one remaining decidedness hypothesis: the region
judgment itself is decided. Structural and dominance decidedness
are no longer hypothesized — at fuel past the body depth a rejected
structural or dominance obligation rejects its judgment directly,
unknowns beside it notwithstanding. The region hypothesis cannot
be discharged by fuel: a missing declaration contributes a named
opaque obligation an oracle may reject while the region judgment
stays `unknown`, and that asymmetry is genuine unknown, not a
budget artifact. -/
theorem Definition.use_refines_residualProjection_adequate
    {ctx : DeclarationContext} {fuel : Nat}
    {noTerminator : Verdict} {d : Definition}
    (hfuel : d.adequateFuel ≤ fuel)
    (hregionDecided : ∀ oracle,
      WellFormed.regionVerdict ctx oracle
          (d.graph.boundary.inputs ++
            Typing.regionTypedDefs d.graph.body)
          ([], false) fuel noTerminator d.graph.body ≠
        .unknown) :
    VerdictRefines
      (fun oracle types op =>
        d.useVerdict ctx oracle fuel noTerminator types op)
      (fun oracle types op =>
        Satisfaction.instanceVerdict oracle types
          (d.residualProjection ctx noTerminator) op) := by
  intro oracle types op
  constructor
  · intro huse
    obtain ⟨-, hgraph, hprojection⟩ :=
      Definition.useVerdict_accept_iff.mp huse
    have hresidual :
        (d.residualFormula ctx noTerminator).eval
            (fun _ => none) oracle = .accept :=
      residualFormula_eval_accept_of_regionVerdict
        (WellFormed.graphVerdict_accept hgraph).2.2.2.2.2
        (WellFormed.graphVerdict_accept hgraph).2.2.2.1
        (WellFormed.graphVerdict_accept hgraph).2.1
        (WellFormed.graphVerdict_accept hgraph).2.2.1
        (WellFormed.graphVerdict_accept hgraph).2.2.2.2.1
        (WellFormed.graphVerdict_accept hgraph).1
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
      · -- The residual formula itself rejects, so a named
        -- obligation rejects. Each obligation family turns that
        -- rejection into rejection of its graph component: slot
        -- obligations through the region judgment (adequacy
        -- excludes its unknown), typing and context obligations
        -- through exact carriage, and structural and dominance
        -- obligations through exact carriage at decided
        -- verdicts (adequacy excludes their fuel unknowns).
        apply Definition.use_reject_of_graph_reject
        have h7' : (andFormula
            ((d.residualObligations ctx noTerminator).map
            ResidualObligation.formula)).eval (fun _ => none)
            oracle = .reject := h7
        obtain ⟨obligation, hobligation, hreject⟩ :=
          obligations_reject_iff.mp h7'
        unfold Definition.residualObligations at hobligation
        obtain hobligation | hobligation :=
          List.mem_append.mp hobligation
        · obtain hobligation | hobligation :=
            List.mem_append.mp hobligation
          · obtain hobligation | hobligation :=
              List.mem_append.mp hobligation
            · obtain hobligation | hobligation :=
                List.mem_append.mp hobligation
              · obtain hobligation | hobligation :=
                  List.mem_append.mp hobligation
                · by_cases hregion :
                      WellFormed.regionVerdict ctx oracle
                        (d.graph.boundary.inputs ++
                          Typing.regionTypedDefs d.graph.body)
                        ([], false) fuel noTerminator d.graph.body =
                        .accept
                  · have haccept :=
                      regionObligations_eval_accept_of_regionVerdict
                        fuel noTerminator _ ([], false) d.id
                        d.graph.body hregion obligation hobligation
                    rw [hreject] at haccept
                    simp at haccept
                  · have hregionReject :
                        WellFormed.regionVerdict ctx oracle
                          (d.graph.boundary.inputs ++
                            Typing.regionTypedDefs d.graph.body)
                          ([], false) fuel noTerminator d.graph.body =
                          .reject := by
                      cases hv : WellFormed.regionVerdict ctx oracle
                          (d.graph.boundary.inputs ++
                            Typing.regionTypedDefs d.graph.body)
                          ([], false) fuel noTerminator d.graph.body with
                      | accept => exact absurd hv hregion
                      | reject => rfl
                      | unknown =>
                          exact absurd hv (hregionDecided oracle)
                    unfold WellFormed.graphVerdict
                    exact allVerdict_reject_of_mem (by simp)
                      hregionReject
                · have htypingReject :
                      Typing.graphVerdict d.graph = .reject := by
                    have hconj := obligations_reject_iff.mpr
                      ⟨obligation, hobligation, hreject⟩
                    rw [typingObligations_eval] at hconj
                    exact hconj
                  unfold WellFormed.graphVerdict
                  exact allVerdict_reject_of_mem (by simp)
                    htypingReject
              · have hstructuralReject :
                  Graph.structuralVerdict ctx.environment fuel
                      d.graph = .reject :=
                structuralVerdict_reject_of_obligation
                  (by
                    unfold Definition.adequateFuel at hfuel
                    omega)
                  hobligation hreject
                unfold WellFormed.graphVerdict
                exact allVerdict_reject_of_mem (by simp)
                  hstructuralReject
            · have hdominanceReject :
                Dominance.graphVerdict fuel d.graph = .reject :=
              dominanceVerdict_reject_of_obligation
                (by
                  unfold Definition.adequateFuel at hfuel
                  omega)
                hobligation hreject
              unfold WellFormed.graphVerdict
              exact allVerdict_reject_of_mem (by simp)
                hdominanceReject
          · have hyieldReject :
                Yield.graphVerdict Yield.defaultRegistry
                    d.graph = .reject := by
              have hconj := obligations_reject_iff.mpr
                ⟨obligation, hobligation, hreject⟩
              rw [yieldObligations_eval] at hconj
              exact hconj
            unfold WellFormed.graphVerdict
            exact allVerdict_reject_of_mem (by simp)
              hyieldReject

        · simp only [List.mem_cons, List.not_mem_nil, or_false]
            at hobligation
          subst hobligation
          rw [eval_verdictFormula] at hreject
          unfold WellFormed.graphVerdict
          exact allVerdict_reject_of_mem (by simp) hreject

#print axioms Definition.use_refines_residualProjection_adequate
#print axioms regionShapeVerdict_stable

end Essence
