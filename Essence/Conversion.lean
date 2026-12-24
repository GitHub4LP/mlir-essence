import Essence.Morphism

/-!
# Conversion rule declarations

Upstream dialect conversion is declared at the header surface — a
pattern-population entry point, a conversion target, a type
converter — while the rules themselves are C++ pattern bodies
(DialectConversion.md, pinned snapshot). Ingestion therefore
captures the declaration faithfully and records the rule bodies as
unmodeled on the body axis: declaration-exact never implies a rule
can fire, and applicability of an ingested conversion to a source
operation is `unknown`, never acceptance. A conversion morphism is
accepted only by `Essence.Morphism` judgment over an explicit
source graph, target graph, and τ; this registry supplies
accounting, not rules.
-/

namespace Essence

/-- One ingested conversion declaration: identity, source and
target dialect names as declared, the pattern-population entry
point when the header declares one, provenance, and two-axis
exactness. -/
structure ConversionDecl where
  id : String
  sourceDialect : String
  targetDialect : String
  patternEntry : Option String
  provenance : String
  exactness : Exactness
deriving DecidableEq, Repr

/-- A conversion registry is a list of declarations; identity
uniqueness is a judgment, not a representation invariant. -/
abbrev ConversionRegistry := List ConversionDecl

namespace ConversionRegistry

/-- Duplicate identities reject: two declarations under one
identity would make applicability depend on list order. -/
def verdict (reg : ConversionRegistry) : Verdict :=
  if reg.Pairwise (fun a b => a.id ≠ b.id) then .accept else .reject

theorem verdict_reject_of_duplicate {reg : ConversionRegistry}
    {d e : ConversionDecl} (hd : d ∈ reg) (he : e ∈ reg)
    (hne : d ≠ e) (hid : d.id = e.id) :
    reg.verdict = .reject := by
  unfold verdict
  split
  · rename_i hpair
    exfalso
    induction reg with
    | nil => simp at hd
    | cons a reg ih =>
      cases hpair with
      | cons hrel hpair' =>
        rcases List.mem_cons.mp hd with rfl | hd'
        · rcases List.mem_cons.mp he with rfl | he'
          · exact hne rfl
          · exact hrel e he' hid
        · rcases List.mem_cons.mp he with rfl | he'
          · exact hrel d hd' hid.symm
          · exact ih hd' he' hpair'
  · rfl

/-- Applicability of a named conversion to a source dialect.
Missing declaration and unmodeled rule bodies are `unknown`;
a dialect mismatch rejects. Applicability never accepts while
the body axis is unmodeled. -/
def applicabilityVerdict (reg : ConversionRegistry)
    (id sourceDialect : String) : Verdict :=
  match reg.find? (fun d => d.id = id) with
  | none => .unknown
  | some d =>
      if d.sourceDialect ≠ sourceDialect then .reject
      else match d.exactness.body with
        | .modeled => .accept
        | .unmodeled _ => .unknown

theorem applicability_ne_accept_of_body_unmodeled
    {reg : ConversionRegistry} {id sourceDialect : String}
    {d : ConversionDecl} {rs : List String}
    (hfind : reg.find? (fun d => d.id = id) = some d)
    (hbody : d.exactness.body = .unmodeled rs) :
    reg.applicabilityVerdict id sourceDialect ≠ .accept := by
  unfold applicabilityVerdict
  rw [hfind]
  simp only []
  split
  · simp
  · simp [hbody]

theorem applicability_unknown_of_missing
    {reg : ConversionRegistry} {id sourceDialect : String}
    (hfind : reg.find? (fun d => d.id = id) = none) :
    reg.applicabilityVerdict id sourceDialect = .unknown := by
  unfold applicabilityVerdict
  rw [hfind]

/-- Reconciliation against a source inventory of conversion
identities: silent drops and phantoms are computed differences.
Accounting relative to the supplied inventory only; it does not
prove the inventory complete. -/
def reconciliationVerdict (reg : ConversionRegistry)
    (inventory : List String) : Verdict :=
  let ids := reg.map ConversionDecl.id
  if ids.Nodup ∧ (∀ i ∈ inventory, i ∈ ids) ∧
      (∀ i ∈ ids, i ∈ inventory) then .accept else .reject

theorem reconciliation_reject_of_silent_drop
    {reg : ConversionRegistry} {inventory : List String}
    {i : String} (hi : i ∈ inventory)
    (hdrop : i ∉ reg.map ConversionDecl.id) :
    reg.reconciliationVerdict inventory = .reject := by
  unfold reconciliationVerdict
  simp only []
  split
  · rename_i h
    exact absurd (h.2.1 i hi) hdrop
  · rfl

end ConversionRegistry

end Essence
