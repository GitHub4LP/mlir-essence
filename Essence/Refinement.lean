import Essence.Definition

/-!
# Refinement and connectability judgments

Refinement is a judgment between three-valued instance judgments,
stated before any solver or checker that might decide it. One
judgment refines another when every instance it accepts is accepted
by the other, and every instance the other rejects is rejected by
it: the accepted set shrinks and the rejected set grows. The two
clauses are not redundant under three values. Acceptance inclusion
alone would let a refinement turn a definite rejection into
`unknown`, and rejection inclusion alone would let it turn a
definite acceptance into `unknown`; either would let unknown absorb
a decided verdict, which the unknown standard forbids. What
refinement does not require is that `unknown` be preserved: a
refinement may decide instances the other leaves undecided, in
either direction the clauses permit.

The oracle and the typed-definition list are quantified, not fixed:
refinement must hold however opaque leaves are decided and whatever
types the outer context carries, so no favorable oracle can
manufacture it. The same opaque predicate occurring on both sides
receives the same oracle verdict, which is what makes formula
refinement below a statement about the formulas rather than about
two unrelated decisions.

Schema refinement is refinement of schema-instance judgments
(`Satisfaction.instanceVerdict`). Identity and environment
resolution are not components of that judgment, so schema refinement
says nothing about operation names: two schemas for differently
named operations may refine one another, and using one where the
other is expected still owes the identity and environment
judgments. Mechanism summaries are likewise separate: refining a
schema does not refine effects, traits, or interfaces.

Connectability is directional, as a producer connects to a
consumer: no instance accepted by the source schema is rejected by
the target schema. It is not symmetric — a constant-false schema
connects to a constant-true one, not conversely — and it is weaker
than refinement, which additionally requires accepted instances to
stay accepted rather than merely not rejected, and rejected target
instances to stay rejected. Connectability also does not claim a
common accepted instance exists; constructing one is a separate
obligation. An undecided instance connects to anything, which is
exactly the unknown discipline: connection is withheld only by a
definite conflict.

A definition's use judgment refines its port projection, and the
converse fails in general: the projection accepts boundary-shaped
instances of definitions whose unfolded graph rejects, so abstraction
is a strict refinement, not an equivalence, until a residual formula
carries the internal constraints. That strictness is the reason the
use judgment composes the graph verdict instead of trusting the
projection.
-/

namespace Essence

/-- Refinement between instance judgments over the same instances:
acceptance is preserved forward, rejection is preserved backward,
for every oracle and typed-definition list. -/
def VerdictRefines
    (f g : Oracle → List (ValueId × Term) → Operation → Verdict) :
    Prop :=
  ∀ oracle types op,
    (f oracle types op = .accept → g oracle types op = .accept) ∧
      (g oracle types op = .reject → f oracle types op = .reject)

theorem VerdictRefines.refl
    (f : Oracle → List (ValueId × Term) → Operation → Verdict) :
    VerdictRefines f f :=
  fun _ _ _ => ⟨id, id⟩

theorem VerdictRefines.trans
    {f g h : Oracle → List (ValueId × Term) → Operation → Verdict}
    (hfg : VerdictRefines f g) (hgh : VerdictRefines g h) :
    VerdictRefines f h :=
  fun oracle types op =>
    ⟨fun hacc => (hgh oracle types op).1 ((hfg oracle types op).1 hacc),
     fun hrej => (hfg oracle types op).2 ((hgh oracle types op).2 hrej)⟩

/-- Equivalence of instance judgments: refinement in both
directions. -/
def VerdictEquiv
    (f g : Oracle → List (ValueId × Term) → Operation → Verdict) :
    Prop :=
  VerdictRefines f g ∧ VerdictRefines g f

/-- Equivalent judgments decide every instance identically,
`unknown` included: mutual refinement leaves no verdict free to
differ. -/
theorem VerdictEquiv.verdict_eq
    {f g : Oracle → List (ValueId × Term) → Operation → Verdict}
    (h : VerdictEquiv f g) (oracle : Oracle)
    (types : List (ValueId × Term)) (op : Operation) :
    f oracle types op = g oracle types op := by
  obtain ⟨hfg, hgf⟩ := h
  cases hf : f oracle types op <;> cases hg : g oracle types op
  · rfl
  · exact absurd ((hfg oracle types op).1 hf) (by simp [hg])
  · exact absurd ((hfg oracle types op).1 hf) (by simp [hg])
  · exact absurd ((hgf oracle types op).1 hg) (by simp [hf])
  · rfl
  · exact absurd ((hgf oracle types op).2 hf) (by simp [hg])
  · exact absurd ((hgf oracle types op).1 hg) (by simp [hf])
  · exact absurd ((hfg oracle types op).2 hg) (by simp [hf])
  · rfl

/-- Judgments that agree on every instance are equivalent. -/
theorem VerdictEquiv.of_verdict_eq
    {f g : Oracle → List (ValueId × Term) → Operation → Verdict}
    (h : ∀ oracle types op, f oracle types op = g oracle types op) :
    VerdictEquiv f g :=
  ⟨fun oracle types op => by rw [h oracle types op]; exact ⟨id, id⟩,
   fun oracle types op => by rw [h oracle types op]; exact ⟨id, id⟩⟩

theorem VerdictEquiv.refl
    (f : Oracle → List (ValueId × Term) → Operation → Verdict) :
    VerdictEquiv f f :=
  ⟨VerdictRefines.refl f, VerdictRefines.refl f⟩

theorem VerdictEquiv.symm
    {f g : Oracle → List (ValueId × Term) → Operation → Verdict}
    (h : VerdictEquiv f g) : VerdictEquiv g f :=
  ⟨h.2, h.1⟩

theorem VerdictEquiv.trans
    {f g h : Oracle → List (ValueId × Term) → Operation → Verdict}
    (hfg : VerdictEquiv f g) (hgh : VerdictEquiv g h) :
    VerdictEquiv f h :=
  ⟨hfg.1.trans hgh.1, hgh.2.trans hfg.2⟩

/-- Schema refinement: refinement of the two schema-instance
judgments. -/
def SchemaRefines (a b : OpSchema) : Prop :=
  VerdictRefines
    (fun oracle types op =>
      Satisfaction.instanceVerdict oracle types a op)
    (fun oracle types op =>
      Satisfaction.instanceVerdict oracle types b op)

theorem SchemaRefines.refl (a : OpSchema) : SchemaRefines a a :=
  VerdictRefines.refl _

theorem SchemaRefines.trans {a b c : OpSchema}
    (hab : SchemaRefines a b) (hbc : SchemaRefines b c) :
    SchemaRefines a c :=
  VerdictRefines.trans hab hbc

/-- Directional connectability from a source schema to a target
schema: no instance accepted by the source is rejected by the
target, under any oracle or typed definitions. An accepted source
instance may still be undecided at the target; connectability is
compatibility of a connection, not a guarantee of acceptance, and
a common accepted instance is not claimed. -/
def SchemaConnectable (a b : OpSchema) : Prop :=
  ∀ oracle types op,
    ¬ (Satisfaction.instanceVerdict oracle types a op = .accept ∧
        Satisfaction.instanceVerdict oracle types b op = .reject)

theorem SchemaConnectable.refl (a : OpSchema) :
    SchemaConnectable a a := by
  intro oracle types op
  rintro ⟨h1, h2⟩
  rw [h1] at h2
  simp at h2

/-- Refinement implies connectability in the refinement direction:
an accepted instance of the refinement is accepted, hence not
rejected, by the refined schema. The converse direction does not
follow: the refinement may reject instances the refined schema
accepts, which is what makes it a refinement. -/
theorem SchemaConnectable.of_refines {a b : OpSchema}
    (h : SchemaRefines a b) : SchemaConnectable a b := by
  intro oracle types op
  rintro ⟨ha, hb⟩
  have hacc : Satisfaction.instanceVerdict oracle types b op =
      .accept := (h oracle types op).1 ha
  rw [hacc] at hb
  simp at hb

/-- Formula refinement: the same two clauses over constraint
formulas, for every variable environment and oracle. This is the
judgment a principal residual formula must satisfy against the
constraint it replaces, and the judgment under which a produced
value may connect to a consuming slot. -/
def FormulaRefines (f g : Formula) : Prop :=
  ∀ env oracle,
    (f.eval env oracle = .accept → g.eval env oracle = .accept) ∧
      (g.eval env oracle = .reject → f.eval env oracle = .reject)

theorem FormulaRefines.refl (f : Formula) : FormulaRefines f f :=
  fun _ _ => ⟨id, id⟩

theorem FormulaRefines.trans {f g h : Formula}
    (hfg : FormulaRefines f g) (hgh : FormulaRefines g h) :
    FormulaRefines f h :=
  fun env oracle =>
    ⟨fun hacc => (hgh env oracle).1 ((hfg env oracle).1 hacc),
     fun hrej => (hfg env oracle).2 ((hgh env oracle).2 hrej)⟩

/-- A conjunction refines each conjunct: adding a constraint only
shrinks acceptance and grows rejection. -/
theorem FormulaRefines.and_left (f g : Formula) :
    FormulaRefines (.and f g) f := by
  intro env oracle
  constructor
  · intro h
    exact (Formula.eval_and_accept_iff.mp h).1
  · intro h
    show Verdict.and (f.eval env oracle) (g.eval env oracle) = .reject
    rw [h]
    rfl

/-- Each disjunct refines the disjunction: weakening a constraint
only grows acceptance and shrinks rejection. -/
theorem FormulaRefines.or_left (f g : Formula) :
    FormulaRefines f (.or f g) := by
  intro env oracle
  constructor
  · intro h
    show Verdict.or (f.eval env oracle) (g.eval env oracle) = .accept
    rw [h]
    cases g.eval env oracle <;> rfl
  · intro h
    exact (Formula.eval_or_reject_iff.mp h).1

/-- Negation reverses refinement. -/
theorem FormulaRefines.not {f g : Formula}
    (h : FormulaRefines f g) : FormulaRefines (.not g) (.not f) := by
  intro env oracle
  obtain ⟨hacc, hrej⟩ := h env oracle
  constructor
  · intro hnot
    show Verdict.not (f.eval env oracle) = .accept
    have hg : g.eval env oracle = .reject := by
      cases hg : g.eval env oracle <;> simp [Formula.eval, hg,
        Verdict.not] at hnot ⊢
    rw [hrej hg]
    rfl
  · intro hnot
    show Verdict.not (g.eval env oracle) = .reject
    have hf : f.eval env oracle = .accept := by
      cases hf : f.eval env oracle <;> simp [Formula.eval, hf,
        Verdict.not] at hnot ⊢
    rw [hacc hf]
    rfl

/-- Schema refinement is monotone in the whole-operation formula:
refining the formula refines the schema, with every slot unchanged.
The slot components are shared, so only the formula component of
satisfaction can differ, and formula refinement governs exactly
that component. -/
theorem SchemaRefines.of_formulaRefines {s : OpSchema}
    {f g : Formula} (h : FormulaRefines f g) :
    SchemaRefines { s with formula := f } { s with formula := g } := by
  intro oracle types op
  obtain ⟨hacc, hrej⟩ := h (fun _ => none) oracle
  constructor
  · intro hinstance
    rw [Satisfaction.instanceVerdict_accept_iff] at hinstance ⊢
    obtain ⟨hconf, hkind, hsat⟩ := hinstance
    refine ⟨hconf, hkind, ?_⟩
    rw [Satisfaction.opVerdict_accept_iff] at hsat ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hsat
    exact ⟨h1, h2, h3, h4, h5, h6, hacc h7⟩
  · intro hinstance
    rw [Satisfaction.instanceVerdict_reject_iff] at hinstance ⊢
    rcases hinstance with hconf | hkind | hsat
    · exact Or.inl hconf
    · exact Or.inr (Or.inl hkind)
    · apply Or.inr
      apply Or.inr
      rw [Satisfaction.opVerdict_reject_iff] at hsat ⊢
      rcases hsat with h1 | h2 | h3 | h4 | h5 | h6 | h7
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (hrej h7))))))

/-- A definition's use judgment refines its port projection: every
accepted use is an accepted projection instance, and every rejected
projection instance is a rejected use. The graph and identity
components only shrink acceptance and grow rejection relative to
the projection. -/
theorem Definition.use_refines_projection
    (ctx : DeclarationContext) (fuel : Nat) (noTerminator : Verdict)
    (d : Definition) :
    VerdictRefines
      (fun oracle types op =>
        d.useVerdict ctx oracle fuel noTerminator types op)
      (fun oracle types op =>
        Satisfaction.instanceVerdict oracle types d.portProjection
          op) := by
  intro oracle types op
  constructor
  · intro h
    exact (Definition.useVerdict_accept_iff.mp h).2.2
  · intro h
    unfold Definition.useVerdict
    exact allVerdict_reject_of_mem (by simp) h

/-! Specification examples: strictness and incompatibility. -/

private def emptySchema (formula : Formula) : OpSchema :=
  ⟨[], [], [], [], [], [], formula⟩

private def emptyOp : Operation where
  decl := ⟨"example", "op"⟩
  operands := []
  results := []
  properties := []
  inherentAttrs := []
  discardableAttrs := []
  successors := []
  regions := []

/-- A constant-false formula refines a constant-true one over the
same empty slots: it accepts nothing and rejects everything. -/
example : SchemaRefines (emptySchema .bot) (emptySchema .top) := by
  intro oracle types op
  have hbot : Satisfaction.instanceVerdict oracle types
      (emptySchema .bot) op = .reject :=
    Satisfaction.instanceVerdict_reject_of_formula_bot rfl
  exact ⟨fun h => absurd h (by simp [hbot]), fun _ => hbot⟩

/-- Connectability is directional: a constant-true schema does not
connect to a constant-false one over the same empty slots, since
the empty instance is accepted by the source and rejected by the
target, while the constant-false schema connects to the
constant-true one, since it accepts nothing that could conflict. -/
example : ¬ SchemaConnectable (emptySchema .top) (emptySchema .bot) := by
  intro h
  have htop : Satisfaction.instanceVerdict (fun _ => .unknown) []
      (emptySchema .top) emptyOp = .accept := by decide
  have hbot : Satisfaction.instanceVerdict (fun _ => .unknown) []
      (emptySchema .bot) emptyOp = .reject :=
    Satisfaction.instanceVerdict_reject_of_formula_bot rfl
  exact h (fun _ => .unknown) [] emptyOp ⟨htop, hbot⟩

example : SchemaConnectable (emptySchema .bot) (emptySchema .top) := by
  intro oracle types op
  rintro ⟨hbot, -⟩
  have hreject : Satisfaction.instanceVerdict oracle types
      (emptySchema .bot) op = .reject :=
    Satisfaction.instanceVerdict_reject_of_formula_bot rfl
  rw [hreject] at hbot
  simp at hbot

/-- The port projection does not refine the use judgment in general:
a boundary-shaped instance of a definition whose graph rejects is
accepted by the projection and rejected at the use site, so
abstraction is strict until a residual formula carries the internal
constraints. -/
example :
    ∃ (ctx : DeclarationContext) (fuel : Nat)
      (noTerminator : Verdict) (d : Definition),
      ¬ VerdictRefines
        (fun oracle types op =>
          Satisfaction.instanceVerdict oracle types d.portProjection
            op)
        (fun oracle types op =>
          d.useVerdict ctx oracle fuel noTerminator types op) := by
  refine ⟨⟨⟨[]⟩, ⟨[]⟩⟩, 4, .accept,
    ⟨⟨"example", "composite"⟩,
     ⟨⟨[], []⟩,
      ⟨.ssacfg, [⟨0, [], [{ emptyOp with successors := [(1, [])] }]⟩]⟩⟩,
     "example"⟩, ?_⟩
  intro h
  have hprojection : Satisfaction.instanceVerdict
      (fun _ => .unknown) []
      (⟨⟨"example", "composite"⟩,
        ⟨⟨[], []⟩,
         ⟨.ssacfg,
          [⟨0, [], [{ emptyOp with successors := [(1, [])] }]⟩]⟩⟩,
        "example"⟩ : Definition).portProjection
      { emptyOp with decl := ⟨"example", "composite"⟩ } =
      .accept := by decide
  have hgraph : WellFormed.graphVerdict ⟨⟨[]⟩, ⟨[]⟩⟩
      (fun _ => .unknown) 4 .accept
      ⟨⟨[], []⟩,
       ⟨.ssacfg, [⟨0, [], [{ emptyOp with successors := [(1, [])] }]⟩]⟩⟩ =
      .reject := by
    unfold WellFormed.graphVerdict
    apply allVerdict_reject_of_mem (v :=
      Graph.structuralVerdict (⟨⟨[]⟩, ⟨[]⟩⟩ :
        DeclarationContext).environment 4
        ⟨⟨[], []⟩,
         ⟨.ssacfg,
          [⟨0, [], [{ emptyOp with successors := [(1, [])] }]⟩]⟩⟩)
      (by simp)
    simp [Graph.structuralVerdict, Graph.regionDefs, Graph.blockDefs,
      Graph.opDefs, Graph.regionUses, Graph.blockUses, Graph.opUses,
      Graph.regionShapeVerdict, emptyOp]
  have huse : Definition.useVerdict ⟨⟨[]⟩, ⟨[]⟩⟩ (fun _ => .unknown) 4
      .accept
      ⟨⟨"example", "composite"⟩,
       ⟨⟨[], []⟩,
        ⟨.ssacfg,
         [⟨0, [], [{ emptyOp with successors := [(1, [])] }]⟩]⟩⟩,
       "example"⟩ []
      { emptyOp with decl := ⟨"example", "composite"⟩ } =
      .reject :=
    Definition.use_reject_of_graph_reject hgraph
  have haccepted := (h (fun _ => .unknown) []
    { emptyOp with decl := ⟨"example", "composite"⟩ }).1 hprojection
  have hcontra : Verdict.reject = Verdict.accept := by
    rw [← huse]
    exact haccepted
  simp at hcontra

#print axioms VerdictRefines.trans
#print axioms VerdictEquiv.verdict_eq
#print axioms VerdictEquiv.of_verdict_eq
#print axioms SchemaConnectable.of_refines
#print axioms FormulaRefines.and_left
#print axioms FormulaRefines.or_left
#print axioms FormulaRefines.not
#print axioms SchemaRefines.of_formulaRefines
#print axioms Definition.use_refines_projection

end Essence
