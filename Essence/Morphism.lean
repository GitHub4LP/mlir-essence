import Essence.Legality
import Essence.Definition
import Essence.Refinement

/-!
# Graph morphism judgment

A morphism is a source graph, a target graph, and a boundary
correspondence τ, classified by kind. The kinds are distinct
judgments, not driver modes:

- `abstraction`: the target is the source under a composite
  boundary. τ is diagonal (identity content); no legality
  registry is consulted, because nothing is converted.
- `rewrite`: same-boundary transformation (canonicalization,
  local lowering within a dialect). τ is diagonal; legality is
  not an obligation, but cast residue still rejects.
- `conversion`: τ may drop, create, and retype ports. Target
  legality against a registry and materialization obligations
  are part of the judgment, defined here without driver cases.

The morphism verdict conjoins source well-formedness, target
well-formedness, the τ grouped boundary verdict — materialization
is owed per source port group, as upstream materialization
rebuilds a list of values together, so a 1:N link group is
discharged by one covering materialization and not link by
link — kind obligations, and
cast residue. No component borrows acceptance from another, and
`unknown` in any component blocks acceptance without collapsing
to rejection. An engine may search for morphisms; it may not
redefine what acceptance means.
-/

namespace Essence

/-- Morphism kind: which obligations the judgment carries. -/
inductive MorphismKind where
  | abstraction
  | rewrite
  | conversion
deriving DecidableEq, Repr

/-- A graph morphism: source, target, boundary correspondence,
kind, and provenance. -/
structure Morphism (src tgt : Graph) where
  kind : MorphismKind
  tau : Tau src.boundary tgt.boundary
  provenance : String

namespace Morphism

/-- Diagonal correspondence: every link joins a port to itself,
and nothing is dropped or created. This is identity content
stated without requiring the two boundaries to be the same term. -/
def diagonalVerdict {src tgt : Graph} (m : Morphism src tgt) : Verdict :=
  if m.tau.dropped = [] ∧ m.tau.created = [] ∧
      ∀ l ∈ m.tau.links, l.1 = l.2 then .accept else .reject

theorem diagonalVerdict_reject_of_dropped {src tgt : Graph}
    {m : Morphism src tgt} {p : PortRef}
    (h : p ∈ m.tau.dropped) : m.diagonalVerdict = .reject := by
  unfold diagonalVerdict
  split
  · rename_i hc
    rw [hc.1] at h
    simp at h
  · rfl

/-- Legality of every operation instance in the target graph, at
every depth, against the registry. Dynamic legality reads the
instance, with operand types from the target's boundary inputs and
typed definitions. Unregistered operations are `unknown`, so an
unaccounted target blocks conversion acceptance. -/
def targetLegalityVerdict {src tgt : Graph}
    (reg : LegalityRegistry) (oracle : Oracle)
    (_m : Morphism src tgt) : Verdict :=
  allVerdict ((Definition.regionOps tgt.body).map
    (fun op => reg.instanceVerdict oracle
      (tgt.boundary.inputs ++ Typing.regionTypedDefs tgt.body)
      op))

/-- Kind obligations: diagonal τ for abstraction and rewrite;
registry legality plus registry well-formedness for conversion. -/
def kindVerdict {src tgt : Graph}
    (reg : LegalityRegistry) (oracle : Oracle)
    (m : Morphism src tgt) : Verdict :=
  match m.kind with
  | .abstraction => m.diagonalVerdict
  | .rewrite => m.diagonalVerdict
  | .conversion =>
      Verdict.and reg.registryVerdict
        (m.targetLegalityVerdict reg oracle)

/-- The morphism judgment. Source and target well-formedness, τ
correspondence and materialization, kind obligations, and cast
residue, conjoined. -/
def verdict {src tgt : Graph}
    (ctx : DeclarationContext) (oracle : Oracle) (fuel : Nat)
    (noTerminator : Verdict) (legality : LegalityRegistry)
    (materialization : MaterializationRegistry)
    (m : Morphism src tgt) : Verdict :=
  allVerdict
    [WellFormed.graphVerdict ctx oracle fuel noTerminator src,
     WellFormed.graphVerdict ctx oracle fuel noTerminator tgt,
     m.tau.groupedBoundaryVerdict materialization,
     m.kindVerdict legality oracle,
     castResidueVerdict (Definition.regionOps tgt.body)]

/-- Acceptance decomposes into every component. -/
theorem verdict_accept {src tgt : Graph}
    {ctx : DeclarationContext} {oracle : Oracle} {fuel : Nat}
    {noTerminator : Verdict} {legality : LegalityRegistry}
    {materialization : MaterializationRegistry}
    {m : Morphism src tgt}
    (h : m.verdict ctx oracle fuel noTerminator legality
      materialization = .accept) :
    WellFormed.graphVerdict ctx oracle fuel noTerminator src =
        .accept ∧
      WellFormed.graphVerdict ctx oracle fuel noTerminator tgt =
        .accept ∧
      m.tau.groupedBoundaryVerdict materialization = .accept ∧
      m.kindVerdict legality oracle = .accept ∧
      castResidueVerdict (Definition.regionOps tgt.body) = .accept := by
  unfold verdict at h
  rw [allVerdict_accept_iff] at h
  exact ⟨h _ (by simp), h _ (by simp), h _ (by simp),
    h _ (by simp), h _ (by simp)⟩

/-- Cast residue in the target rejects every kind: a rewrite or
abstraction may no more leave an unrealized cast than a
conversion may. -/
theorem verdict_reject_of_cast {src tgt : Graph}
    {ctx : DeclarationContext} {oracle : Oracle} {fuel : Nat}
    {noTerminator : Verdict} {legality : LegalityRegistry}
    {materialization : MaterializationRegistry}
    {m : Morphism src tgt} {op : Operation}
    (hmem : op ∈ Definition.regionOps tgt.body)
    (hdecl : op.decl = unrealizedCastId) :
    m.verdict ctx oracle fuel noTerminator legality
      materialization = .reject := by
  unfold verdict
  apply allVerdict_reject_of_mem (v := castResidueVerdict
    (Definition.regionOps tgt.body)) (by simp)
  exact castResidueVerdict_reject hmem hdecl

/-- Rewrite acceptance does not consult the legality registry:
the verdict is the same for every registry. Legality is a
conversion obligation, not a rewrite one. -/
theorem rewrite_verdict_registry_irrelevant {src tgt : Graph}
    {ctx : DeclarationContext} {oracle : Oracle} {fuel : Nat}
    {noTerminator : Verdict}
    {materialization : MaterializationRegistry}
    {m : Morphism src tgt} (hkind : m.kind = .rewrite)
    (reg₁ reg₂ : LegalityRegistry) :
    m.verdict ctx oracle fuel noTerminator reg₁ materialization =
      m.verdict ctx oracle fuel noTerminator reg₂ materialization := by
  unfold verdict kindVerdict
  rw [hkind]

/-- A conversion whose target contains an unregistered operation
never accepts: legality `unknown` blocks acceptance without
becoming rejection. -/
theorem conversion_ne_accept_of_unregistered {src tgt : Graph}
    {ctx : DeclarationContext} {oracle : Oracle} {fuel : Nat}
    {noTerminator : Verdict} {legality : LegalityRegistry}
    {materialization : MaterializationRegistry}
    {m : Morphism src tgt} {op : Operation}
    (hkind : m.kind = .conversion)
    (hmem : op ∈ Definition.regionOps tgt.body)
    (hunreg : legality.chosenEntries op.decl = []) :
    m.verdict ctx oracle fuel noTerminator legality
      materialization ≠ .accept := by
  intro h
  have hk := (verdict_accept h).2.2.2.1
  unfold kindVerdict at hk
  rw [hkind] at hk
  rw [Verdict.and_accept_iff] at hk
  unfold targetLegalityVerdict at hk
  rw [allVerdict_accept_iff] at hk
  have := hk.2 (legality.instanceVerdict oracle
      (tgt.boundary.inputs ++ Typing.regionTypedDefs tgt.body) op)
    (List.mem_map.mpr ⟨op, hmem, rfl⟩)
  rw [legality.instanceVerdict_unregistered hunreg] at this
  exact absurd this (by decide)

/-- Refinement square: an accepted morphism relates a well-formed
source to a well-formed target under an accepted boundary
correspondence. Derivation on the source side and derivation on
the target side agree through τ; neither side's acceptance is
inferred from the other's alone. -/
def Square {src tgt : Graph}
    (ctx : DeclarationContext) (oracle : Oracle) (fuel : Nat)
    (noTerminator : Verdict) (legality : LegalityRegistry)
    (materialization : MaterializationRegistry)
    (m : Morphism src tgt) : Prop :=
  m.verdict ctx oracle fuel noTerminator legality
      materialization = .accept →
    WellFormed.graphVerdict ctx oracle fuel noTerminator src =
        .accept ∧
      WellFormed.graphVerdict ctx oracle fuel noTerminator tgt =
        .accept ∧
      m.tau.groupedBoundaryVerdict materialization = .accept

theorem square {src tgt : Graph}
    {ctx : DeclarationContext} {oracle : Oracle} {fuel : Nat}
    {noTerminator : Verdict} {legality : LegalityRegistry}
    {materialization : MaterializationRegistry}
    (m : Morphism src tgt) :
    m.Square ctx oracle fuel noTerminator legality
      materialization := by
  intro h
  have hd := verdict_accept h
  exact ⟨hd.1, hd.2.1, hd.2.2.1⟩

/-- Identity rewrite on a well-formed, cast-free graph accepts,
for every legality registry: ordinary rewrite is the identity-τ
special case of the morphism judgment. -/
theorem id_rewrite_accept {g : Graph}
    {ctx : DeclarationContext} {oracle : Oracle} {fuel : Nat}
    {noTerminator : Verdict} {legality : LegalityRegistry}
    {materialization : MaterializationRegistry}
    (hwf : WellFormed.graphVerdict ctx oracle fuel noTerminator g =
      .accept)
    (hcast : castResidueVerdict (Definition.regionOps g.body) = .accept)
    (htypes : ∀ p ∈ g.boundary.ports, ∃ t,
      g.boundary.portType p = some t ∧
        Typing.typeTermVerdict t = .accept) :
    (Morphism.mk .rewrite (Tau.id g.boundary) "identity").verdict
        ctx oracle fuel noTerminator legality materialization =
      .accept := by
  unfold verdict
  rw [allVerdict_accept_iff]
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact hwf
  · exact hwf
  · exact Tau.id_groupedBoundaryVerdict htypes
  · unfold kindVerdict diagonalVerdict
    simp [Tau.id]
  · exact hcast

#print axioms verdict_accept
#print axioms verdict_reject_of_cast
#print axioms conversion_ne_accept_of_unregistered
#print axioms id_rewrite_accept

end Morphism

end Essence
