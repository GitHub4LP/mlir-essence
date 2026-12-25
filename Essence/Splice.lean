import Essence.Matcher

/-!
# Local replacement construction and dead-code elimination

A matched occurrence is replaced by splicing a replacement graph's
operations at the occurrence position, rewiring the matched results
to the replacement outputs. Construction lives in the certified
layer: it proposes a candidate, and the candidate is applied only
when the morphism judgment accepts it, exactly as for any engine
rule. Hygiene is a judgment stated before the construction is
trusted:

- replacement-internal definitions must be fresh against the host
  graph, or capture silently changes which definition a use names;
- the replacement boundary must account for the matched operands
  and results, in count and in type; an unresolved type is
  `unknown`, never an assumed match;
- a replacement with regions, successors, or a multi-block body is
  outside this construction and is `unknown`, not silently flattened.

Dead-code elimination is a morphism special case in the same
engine, not a separate trusted pass. It proposes removing a
top-level operation only when the operation is definitely pure
(`pureVerdict = accept`: known empty effects and speculatable),
its results are unused in the graph and boundary outputs, and it
carries no regions or successors. Purity `unknown` — missing
summary, unknown effects, undecided speculatability — never
proposes deletion: unknown effect is not no effect. The proposal
still faces the morphism judgment; DCE claims no acceptance of
its own.
-/

namespace Essence

namespace Splice

/-- Value renaming as an association list. Lookup is first match;
hygiene below requires the domain to be duplicate-free, so first
match is never a silent choice between two renamings. -/
abbrev Renaming := List (ValueId × ValueId)

def renameValue (ρ : Renaming) (v : ValueId) : ValueId :=
  match ρ.lookup v with
  | some w => w
  | none => v

/-- Rename every value occurrence in an operation, fuel-bounded
through nested regions. Fuel exhaustion leaves the operation
unchanged; the hygiene judgment, not the construction, decides
whether a candidate may be trusted, and the morphism judgment
re-checks the result regardless. -/
def renameOp : Nat → Renaming → Operation → Operation
  | 0, _, op => op
  | fuel + 1, ρ, op =>
      { op with
        operands := op.operands.map (renameValue ρ)
        results := op.results.map (fun r => (renameValue ρ r.1, r.2))
        successors := op.successors.map
          (fun s => (s.1, s.2.map (renameValue ρ)))
        regions := op.regions.map (fun r =>
          ⟨r.kind, r.blocks.map (fun b =>
            ⟨b.id,
             b.args.map (fun a => (renameValue ρ a.1, a.2)),
             b.ops.map (renameOp fuel ρ)⟩)⟩) }

/-- Host value identities: boundary inputs and every definition. -/
def hostValues (g : Graph) : List ValueId :=
  g.boundary.inputs.map Prod.fst ++ Graph.regionDefs g.body

/-- Type agreement between two port lists: count mismatch rejects,
a definitely different ground type rejects, an unresolved type is
unknown. -/
def portTypesVerdict : List Term → List Term → Verdict
  | [], [] => .accept
  | [], _ :: _ => .reject
  | _ :: _, [] => .reject
  | t :: ts, u :: us =>
      Verdict.and
        (if t.isGround && u.isGround then
           if t.beq u then .accept else .reject
         else .unknown)
        (portTypesVerdict ts us)

theorem portTypesVerdict_length_ne {ts us : List Term}
    (h : ts.length ≠ us.length) :
    portTypesVerdict ts us = .reject := by
  induction ts generalizing us with
  | nil => cases us with
    | nil => simp at h
    | cons u us => rfl
  | cons t ts ih => cases us with
    | nil => rfl
    | cons u us =>
        unfold portTypesVerdict
        have hlen : ts.length ≠ us.length := by
          intro heq; apply h; simp [heq]
        rw [ih hlen]
        cases (if t.isGround && u.isGround then
            if t.beq u then Verdict.accept else Verdict.reject
          else Verdict.unknown) <;> rfl

/-- Hygiene judgment for splicing `repl` at matched occurrence
`op` of host `g`, under renaming `ρ` for replacement-internal
definitions. Capture is a definite rejection; shape outside the
construction and unresolved types are unknown. -/
def hygieneVerdict (g : Graph) (op : Operation) (repl : Graph)
    (ρ : Renaming) : Verdict :=
  let internal := Graph.regionDefs repl.body
  let fresh : Verdict :=
    if ¬ (ρ.map Prod.fst).Nodup then .reject
    else if internal.any (fun v =>
        renameValue ρ v ∈ hostValues g ∧
        renameValue ρ v ∉ op.results.map Prod.fst) then .reject
    else if ¬ (internal.map (renameValue ρ)).Nodup then .reject
    else .accept
  let shape : Verdict :=
    match repl.body with
    | ⟨.ssacfg, [_]⟩ => .accept
    | _ => .unknown
  Verdict.and fresh
    (Verdict.and shape
      (Verdict.and
        (portTypesVerdict (repl.boundary.inputs.map Prod.snd)
          (op.operands.map (fun v =>
            (Typing.typeOf? (g.boundary.inputs ++
              Typing.regionTypedDefs g.body) v).getD (Term.var 0))))
        (portTypesVerdict (repl.boundary.outputs.map Prod.snd)
          (op.results.map Prod.snd))))

/-- Capture rejects: a renamed internal definition colliding with
a host value that is not a matched result is a definite hygiene
failure, whatever the other components say. -/
theorem hygieneVerdict_capture_reject {g : Graph} {op : Operation}
    {repl : Graph} {ρ : Renaming} {v : ValueId}
    (hmem : v ∈ Graph.regionDefs repl.body)
    (hhost : renameValue ρ v ∈ hostValues g)
    (hnot : renameValue ρ v ∉ op.results.map Prod.fst)
    (hnodup : (ρ.map Prod.fst).Nodup) :
    hygieneVerdict g op repl ρ = .reject := by
  unfold hygieneVerdict
  dsimp only
  rw [if_neg (by simpa using hnodup), if_pos]
  · rfl
  · rw [List.any_eq_true]
    exact ⟨v, hmem, by simp [hhost, hnot]⟩

/-- The splice construction: replace the operation at `index` in
the host body's first block by the replacement's operations,
renamed by `ρ`, and rewire uses of the matched results to the
renamed replacement outputs, in the operations after the splice
point and in the host boundary outputs. The renaming applies
to the outputs as it does to every inserted definition:
rewiring to the unrenamed output name would leave downstream
uses naming a value the inserted body does not define.
Replacement boundary inputs are substituted by the matched
operands, in order: a boundary input is the replacement's name
for the operand it consumes, not a host value that happens to
share the name — without the substitution, splicing into a host
whose operand values differ from the replacement's boundary
names would silently rewire the body to unrelated host values.
Outside the construction's shape the host is returned unchanged;
proposing the host is harmless because acceptance is still the
morphism judgment's. -/
def splice (fuel index : Nat) (g repl : Graph) (ρ : Renaming) :
    Graph :=
  match g.body, repl.body with
  | ⟨kind, block :: rest⟩, ⟨.ssacfg, [rblock]⟩ =>
      match block.ops[index]? with
      | some op =>
          let rewire : Renaming :=
            (op.results.map Prod.fst).zip
              (repl.boundary.outputs.map
                (fun output => renameValue ρ output.1))
          let before := block.ops.take index
          let after := (block.ops.drop (index + 1)).map
            (renameOp fuel rewire)
          let inserted := rblock.ops.map (renameOp fuel
            ((repl.boundary.inputs.map Prod.fst).zip
              op.operands ++ ρ))
          { g with
            boundary := ⟨g.boundary.inputs,
              g.boundary.outputs.map
                (fun output =>
                  (renameValue rewire output.1, output.2))⟩
            body := ⟨kind,
              ⟨block.id, block.args,
                before ++ inserted ++ after⟩ :: rest⟩ }
      | none => g
  | _, _ => g

/-- A splice candidate as an engine rule: proposals are splices at
every top-level occurrence matching the pattern. The rule proposes;
the morphism judgment disposes. -/
def spliceRule (fuel : Nat) (p : Matcher.Pattern) (repl : Graph)
    (ρ : Renaming) : Engine.Rule where
  name := p.name
  propose := fun g =>
    match g.body with
    | ⟨_, block :: _⟩ =>
        (List.range block.ops.length).filterMap (fun i =>
          match block.ops[i]? with
          | some op =>
              if Matcher.matchOp fuel p op &&
                  hygieneVerdict g op repl ρ = .accept then
                some (splice fuel i g repl ρ)
              else none
          | none => none)
    | _ => []

/-- Every splice proposal passed the hygiene judgment at a matched
occurrence. Hygiene gates proposal; it does not replace morphism
acceptance. -/
theorem mem_spliceRule_propose {fuel : Nat} {p : Matcher.Pattern}
    {repl : Graph} {ρ : Renaming} {g tgt : Graph}
    (h : tgt ∈ (spliceRule fuel p repl ρ).propose g) :
    ∃ (block : Block) (rest : List Block) (i : Nat) (op : Operation),
      g.body = ⟨g.body.kind, block :: rest⟩ ∧
      block.ops[i]? = some op ∧
      Matcher.matchOp fuel p op = true ∧
      hygieneVerdict g op repl ρ = .accept ∧
      tgt = splice fuel i g repl ρ := by
  unfold spliceRule at h
  dsimp only at h
  cases hb : g.body with
  | mk kind blocks =>
      cases blocks with
      | nil => simp [hb] at h
      | cons block rest =>
          rw [hb] at h
          dsimp only at h
          rw [List.mem_filterMap] at h
          obtain ⟨i, _, hi⟩ := h
          cases hop : block.ops[i]? with
          | none => simp [hop] at hi
          | some op =>
              rw [hop] at hi
              by_cases hcond : (Matcher.matchOp fuel p op &&
                  decide (hygieneVerdict g op repl ρ =
                    .accept)) = true
              · simp [hcond] at hi
                simp only [Bool.and_eq_true, decide_eq_true_eq]
                  at hcond
                exact ⟨block, rest, i, op, rfl, hop, hcond.1,
                  hcond.2, hi.symm⟩
              · simp [hcond] at hi

/-! ## Dead-code elimination as a morphism special case -/

/-- An operation is definitely dead and removable: definitely pure,
no regions or successors, and no result used in the graph or its
boundary outputs. Every component is definite; anything undecided
is not dead. -/
def removable (ctx : DeclarationContext) (g : Graph)
    (op : Operation) : Bool :=
  ctx.pureVerdict op.decl = .accept &&
  op.regions.isEmpty && op.successors.isEmpty &&
  op.results.all (fun r =>
    r.1 ∉ Graph.regionUses g.body &&
    r.1 ∉ g.boundary.outputs.map Prod.fst)

/-- Removable implies definitely pure. In particular, purity
`unknown` or `reject` is never removable: unknown effect does not
propose deletion. -/
theorem removable_pure {ctx : DeclarationContext} {g : Graph}
    {op : Operation} (h : removable ctx g op = true) :
    ctx.pureVerdict op.decl = .accept := by
  unfold removable at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1

theorem not_removable_of_pure_ne_accept
    {ctx : DeclarationContext} {g : Graph} {op : Operation}
    (h : ctx.pureVerdict op.decl ≠ .accept) :
    removable ctx g op = false := by
  cases hr : removable ctx g op with
  | false => rfl
  | true => exact absurd (removable_pure hr) h

/-- Removable implies every result is unused in the graph and
boundary outputs. -/
theorem removable_unused {ctx : DeclarationContext} {g : Graph}
    {op : Operation} (h : removable ctx g op = true)
    {r : ValueId × Term} (hr : r ∈ op.results) :
    r.1 ∉ Graph.regionUses g.body ∧
      r.1 ∉ g.boundary.outputs.map Prod.fst := by
  unfold removable at h
  simp only [Bool.and_eq_true] at h
  have hall := List.all_eq_true.mp h.2 r hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  exact hall

/-- Remove the operation at `index` in the body's first block. -/
def removeAt (index : Nat) (g : Graph) : Graph :=
  match g.body with
  | ⟨kind, block :: rest⟩ =>
      { g with body := ⟨kind,
          ⟨block.id, block.args,
            block.ops.eraseIdx index⟩ :: rest⟩ }
  | _ => g

/-- DCE as an engine rule over the same morphism judgment as
rewrite and conversion. It proposes one removal per removable
top-level operation; acceptance, report taxonomy, and the
blocked-never-converged discipline are the engine's. -/
def dceRule (ctx : DeclarationContext) : Engine.Rule where
  name := "dce"
  propose := fun g =>
    match g.body with
    | ⟨_, block :: _⟩ =>
        (List.range block.ops.length).filterMap (fun i =>
          match block.ops[i]? with
          | some op =>
              if removable ctx g op then some (removeAt i g)
              else none
          | none => none)
    | _ => []

/-- Every DCE proposal removes a definitely pure, definitely
unused operation. -/
theorem mem_dceRule_propose {ctx : DeclarationContext}
    {g tgt : Graph} (h : tgt ∈ (dceRule ctx).propose g) :
    ∃ (block : Block) (rest : List Block) (i : Nat)
      (op : Operation),
      g.body = ⟨g.body.kind, block :: rest⟩ ∧
      block.ops[i]? = some op ∧
      ctx.pureVerdict op.decl = .accept ∧
      tgt = removeAt i g := by
  unfold dceRule at h
  dsimp only at h
  cases hb : g.body with
  | mk kind blocks =>
      cases blocks with
      | nil => simp [hb] at h
      | cons block rest =>
          rw [hb] at h
          dsimp only at h
          rw [List.mem_filterMap] at h
          obtain ⟨i, _, hi⟩ := h
          cases hop : block.ops[i]? with
          | none => simp [hop] at hi
          | some op =>
              rw [hop] at hi
              by_cases hrem : removable ctx g op = true
              · simp [hrem] at hi
                exact ⟨block, rest, i, op, rfl, hop,
                  removable_pure hrem, hi.symm⟩
              · simp [hrem] at hi

/-- DCE runs through the greedy engine unchanged: a removal is
applied only when the morphism judgment accepts it, and an
unknown candidate blocks convergence rather than being deleted
or ignored. -/
def runDce (ec : Engine.Context) (fuel : Nat) (g : Graph) :
    Engine.Outcome :=
  Engine.run ec [dceRule ec.declarations] fuel g

/-- An applied DCE step's target is well-formed and cast-free, by
morphism acceptance — DCE adds no acceptance of its own. -/
theorem dce_applied_wellFormed {ec : Engine.Context}
    {src tgt : Graph}
    (h : Engine.candidateVerdict ec (dceRule ec.declarations)
      src tgt = .accept) :
    WellFormed.graphVerdict ec.declarations ec.oracle ec.wfFuel
        ec.noTerminator tgt = .accept ∧
      castResidueVerdict (Definition.regionOps tgt.body) =
        .accept :=
  Engine.applied_target_wellFormed h

#print axioms hygieneVerdict_capture_reject
#print axioms mem_spliceRule_propose
#print axioms removable_pure
#print axioms not_removable_of_pure_ne_accept
#print axioms mem_dceRule_propose
#print axioms dce_applied_wellFormed

end Splice

end Essence
