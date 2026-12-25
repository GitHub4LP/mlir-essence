import Essence.Engine

/-!
# Pattern matcher and conversion driver

Matching is candidate generation, not judgment. A pattern states
structural facts about an operation occurrence — declaration identity,
operand/result/successor/region counts, and nested patterns inside its
regions — and matching enumerates the occurrences that satisfy them.
Whether a proposed target may replace the source graph is decided
only by the morphism judgment, exactly as for untrusted rules in the
greedy engine. A pattern therefore cannot smuggle legality, purity,
or well-formedness past the judgment by matching.

The conversion driver reuses the greedy engine's report semantics
verbatim: candidates are judged as conversion morphisms under a
supplied τ, enumeration examines every candidate, and classification
is the engine's `classify`. Blocked work — an unknown candidate with
no accepted one — is never reported as converged, for conversion
exactly as for rewrite.
-/

namespace Essence

namespace Matcher

/-- A structural pattern over one operation occurrence. Count fields
are optional constraints: `none` leaves that slot count unconstrained,
which is a statement about the pattern, not an unknown about the
operation. Nested patterns must each match some operation inside the
root's regions, at any depth below the root. -/
structure Pattern where
  name : String
  root : CtorId
  operandCount : Option Nat := none
  resultCount : Option Nat := none
  successorCount : Option Nat := none
  regionCount : Option Nat := none
  nested : List Pattern := []

/-- Does an optional count constraint hold of an actual count? -/
def countMatches : Option Nat → Nat → Bool
  | none, _ => true
  | some n, m => n == m

/-- Structural match of a pattern against an operation occurrence,
bounded by fuel for nested patterns. Fuel exhaustion is no match:
an uninspected nesting claim generates no candidate, and generating
no candidate is not a verdict about the graph. -/
def matchOp : Nat → Pattern → Operation → Bool
  | 0, _, _ => false
  | fuel + 1, p, op =>
      op.decl == p.root &&
      countMatches p.operandCount op.operands.length &&
      countMatches p.resultCount op.results.length &&
      countMatches p.successorCount op.successors.length &&
      countMatches p.regionCount op.regions.length &&
      p.nested.all (fun sub =>
        (op.regions.flatMap Definition.regionOps).any
          (matchOp fuel sub))

/-- A match certifies the root identity: patterns match by
declaration, never by name resemblance. -/
theorem matchOp_decl {fuel : Nat} {p : Pattern} {op : Operation}
    (h : matchOp (fuel + 1) p op = true) : op.decl = p.root := by
  unfold matchOp at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1

/-- A match certifies every stated count constraint. -/
theorem matchOp_counts {fuel : Nat} {p : Pattern} {op : Operation}
    (h : matchOp (fuel + 1) p op = true) :
    countMatches p.operandCount op.operands.length = true ∧
    countMatches p.resultCount op.results.length = true ∧
    countMatches p.successorCount op.successors.length = true ∧
    countMatches p.regionCount op.regions.length = true := by
  unfold matchOp at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2⟩

/-- A nested pattern in a matching root is witnessed by an operation
inside the root's regions matching it at lower fuel. -/
theorem matchOp_nested {fuel : Nat} {p sub : Pattern}
    {op : Operation}
    (h : matchOp (fuel + 1) p op = true) (hsub : sub ∈ p.nested) :
    ∃ inner ∈ op.regions.flatMap Definition.regionOps,
      matchOp fuel sub inner = true := by
  unfold matchOp at h
  simp only [Bool.and_eq_true] at h
  have hall := List.all_eq_true.mp h.2 sub hsub
  rw [List.any_eq_true] at hall
  exact hall

/-- Every occurrence in the graph matching the pattern, at every
region depth. -/
def occurrences (fuel : Nat) (p : Pattern) (g : Graph) :
    List Operation :=
  (Definition.regionOps g.body).filter (matchOp fuel p)

/-- A matched occurrence is an operation of the graph satisfying the
pattern; matching invents no operations. -/
theorem mem_matches {fuel : Nat} {p : Pattern} {g : Graph}
    {op : Operation} (h : op ∈ occurrences fuel p g) :
    op ∈ Definition.regionOps g.body ∧
      matchOp fuel p op = true := by
  unfold occurrences at h
  rw [List.mem_filter] at h
  exact h

/-- A pattern rule: a pattern plus an untrusted builder proposing
candidate targets from a matched occurrence. Building is proposing,
not judging. -/
structure PatternRule where
  pattern : Pattern
  build : Operation → List Graph

/-- A pattern rule as an engine rule: proposals are the builder's
targets over every matched occurrence. -/
def PatternRule.toRule (fuel : Nat) (pr : PatternRule) :
    Engine.Rule where
  name := pr.pattern.name
  propose := fun g =>
    (occurrences fuel pr.pattern g).flatMap pr.build

/-- Every proposal of a pattern rule comes from a matched occurrence
of the source graph. -/
theorem mem_propose {fuel : Nat} {pr : PatternRule} {g tgt : Graph}
    (h : tgt ∈ (pr.toRule fuel).propose g) :
    ∃ op, op ∈ occurrences fuel pr.pattern g ∧ tgt ∈ pr.build op := by
  unfold PatternRule.toRule at h
  dsimp only at h
  rw [List.mem_flatMap] at h
  exact h

/-- Pattern rules run through the greedy engine unchanged: candidate
acceptance is morphism acceptance, and the report taxonomy —
including blocked never reading as converged — is the engine's. -/
def runPatterns (ec : Engine.Context) (fuel matchFuel : Nat)
    (rules : List PatternRule) (g : Graph) : Engine.Outcome :=
  Engine.run ec (rules.map (PatternRule.toRule matchFuel)) fuel g

/-- The τ a conversion candidate is judged under, supplied per
source/target pair by the caller. The driver does not invent a
correspondence; an unaccounted port stays unaccounted and the τ
judgment leaves the candidate unknown or rejected. -/
abbrev TauOf := (src tgt : Graph) → Tau src.boundary tgt.boundary

/-- Conversion candidate acceptance is conversion morphism
acceptance, verbatim. -/
def conversionVerdict (ec : Engine.Context) (tauOf : TauOf)
    (rule : Engine.Rule) (src tgt : Graph) : Verdict :=
  (Morphism.mk .conversion (tauOf src tgt) rule.name).verdict
    ec.declarations ec.oracle ec.wfFuel ec.noTerminator
    ec.legality ec.materialization

/-- Exhaustive conversion candidate enumeration over the supplied
rules, each judged as a conversion morphism. -/
def enumerateConversion (ec : Engine.Context) (tauOf : TauOf)
    (rules : List Engine.Rule) (g : Graph) :
    List Engine.Candidate :=
  rules.flatMap (fun rule =>
    (rule.propose g).map (fun tgt =>
      ⟨rule, tgt, conversionVerdict ec tauOf rule g tgt⟩))

/-- Conversion run bounded by fuel, with the greedy engine's report
semantics: first accepted candidate applies, classification of a
completed enumeration is `Engine.classify`, empty rules skip. -/
def runConversionAux (ec : Engine.Context) (tauOf : TauOf)
    (rules : List Engine.Rule) :
    Nat → Nat → Graph → Engine.Outcome
  | 0, applied, g =>
      let cs := enumerateConversion ec tauOf rules g
      if rules.isEmpty then ⟨g, .skipped, applied⟩
      else if cs.any (fun c => c.verdict = .accept) then
        ⟨g, if applied = 0 then .fuelExhausted
          else .partialProgress, applied⟩
      else ⟨g, Engine.classify cs, applied⟩
  | fuel + 1, applied, g =>
      if rules.isEmpty then ⟨g, .skipped, applied⟩
      else
        match Engine.firstAcceptedBy Engine.Candidate.verdict
            (enumerateConversion ec tauOf rules g) with
        | some c => runConversionAux ec tauOf rules fuel
            (applied + 1) c.target
        | none => ⟨g, Engine.classify
            (enumerateConversion ec tauOf rules g), applied⟩

/-- Run the conversion driver with a fuel bound. -/
def runConversion (ec : Engine.Context) (tauOf : TauOf)
    (rules : List Engine.Rule) (fuel : Nat) (g : Graph) :
    Engine.Outcome :=
  runConversionAux ec tauOf rules fuel 0 g

/-- An accepted conversion candidate decomposes through the morphism
judgment: source and target well-formed, τ boundary accepted, kind
obligations (registry legality) accepted, cast-free. The driver
adds no acceptance of its own. -/
theorem conversion_accept_decomposes {ec : Engine.Context}
    {tauOf : TauOf} {rule : Engine.Rule} {src tgt : Graph}
    (h : conversionVerdict ec tauOf rule src tgt = .accept) :
    WellFormed.graphVerdict ec.declarations ec.oracle ec.wfFuel
        ec.noTerminator tgt = .accept ∧
      (tauOf src tgt).groupedBoundaryVerdict
        ec.materialization = .accept ∧
      castResidueVerdict (Definition.regionOps tgt.body) =
        .accept := by
  have hd := Morphism.verdict_accept h
  exact ⟨hd.2.1, hd.2.2.1, hd.2.2.2.2⟩

/-- Enumeration does not stop at the first failure, for conversion
exactly as for rewrite: if any candidate accepts, one is found. -/
theorem conversion_firstAccepted_complete
    {ec : Engine.Context} {tauOf : TauOf}
    {rules : List Engine.Rule} {g : Graph}
    {c : Engine.Candidate}
    (hmem : c ∈ enumerateConversion ec tauOf rules g)
    (hacc : c.verdict = .accept) :
    ∃ b, Engine.firstAcceptedBy Engine.Candidate.verdict
      (enumerateConversion ec tauOf rules g) = some b :=
  Engine.firstAcceptedBy_complete hmem hacc

/-- Blocked conversion is not converged: an unknown candidate with
no accepted candidate and no cast residue classifies as blocked
under the shared report semantics. -/
theorem conversion_blocked_of_unknown
    {cs : List Engine.Candidate} {c : Engine.Candidate}
    (hmem : c ∈ cs) (hunk : c.verdict = .unknown)
    (hcast : ∀ d ∈ cs, castResidueVerdict
      (Definition.regionOps d.target.body) ≠ .reject) :
    Engine.classify cs = .blocked :=
  Engine.classify_blocked_of_unknown hmem hunk hcast

/-- Applied conversion steps are bounded by the fuel supplied. -/
theorem runConversionAux_applied_le (ec : Engine.Context)
    (tauOf : TauOf) (rules : List Engine.Rule) :
    ∀ (fuel applied : Nat) (g : Graph),
      (runConversionAux ec tauOf rules fuel applied g).applied ≤
        applied + fuel := by
  intro fuel
  induction fuel with
  | zero =>
      intro applied g
      unfold runConversionAux
      dsimp only
      split <;> simp
      split <;> simp
  | succ fuel ih =>
      intro applied g
      unfold runConversionAux
      split
      · simp
      · split
        · rename_i c _
          have := ih (applied + 1) c.target
          omega
        · simp

/-! Specification examples: identity and counts gate matching, nested
patterns reach inside regions, and empty conversion rules skip
rather than converge. -/

private def exampleOp (decl : CtorId) (regions : List Region) :
    Operation where
  decl := decl
  operands := [0]
  results := []
  properties := []
  inherentAttrs := []
  discardableAttrs := []
  successors := []
  regions := regions

example :
    matchOp 2 { name := "p", root := ⟨"arith", "addi"⟩, operandCount := some 1 }
      (exampleOp ⟨"arith", "addi"⟩ []) = true := rfl

example :
    matchOp 2 { name := "p", root := ⟨"arith", "addi"⟩, operandCount := some 2 }
      (exampleOp ⟨"arith", "addi"⟩ []) = false := rfl

example :
    matchOp 2 { name := "p", root := ⟨"arith", "muli"⟩ }
      (exampleOp ⟨"arith", "addi"⟩ []) = false := rfl

example :
    matchOp 3
      { name := "outer", root := ⟨"scf", "if"⟩, regionCount := some 1,
        nested := [{ name := "inner", root := ⟨"arith", "addi"⟩ }] }
      (exampleOp ⟨"scf", "if"⟩
        [⟨.ssacfg, [⟨0, [], [exampleOp ⟨"arith", "addi"⟩ []]⟩]⟩]) =
      true := by
        simp [matchOp, countMatches, exampleOp, Definition.regionOps,
          Definition.blockOps, Definition.opOps]

example (ec : Engine.Context) (tauOf : TauOf) (g : Graph) :
    (runConversion ec tauOf [] 3 g).report = .skipped := rfl

#print axioms matchOp_decl
#print axioms matchOp_nested
#print axioms mem_propose
#print axioms conversion_accept_decomposes
#print axioms runConversionAux_applied_le

end Matcher

end Essence
