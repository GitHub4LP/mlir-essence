import Essence.Splice

/-!
# Canonicalization rules and nested splicing

Canonicalization is a morphism special case, not a separate trusted
pass. Upstream, an operation may declare a folder and canonicalization
patterns as hooks; the hooks propose, and acceptance here is still the
morphism judgment, exactly as for rewrite and DCE. A fold forwards
existing values, so its replacement body carries no operations; a
canonicalization pattern splices a replacement graph. Both are
declared rules in one family, gated by a hook registry: a rule whose
hook is unregistered or undecided is not in the family, and the family
verdict records that incompleteness as `unknown` rather than silently
dropping the rule.

Canonicalization is best-effort. A `converged` report from the engine
is a fixpoint certificate relative to the supplied family — no
candidate in the final enumeration accepts or is unknown — and is
never a claim that the result is a canonical form. No canonical-form
predicate is defined here, because upstream defines none.

Occurrences may be nested inside regions. Splicing at a nested
occurrence carries a hygiene judgment beyond the top-level one: a
replacement capture, after rename, must name a value visible at the
splice point — a boundary input, an enclosing block argument, or a
definition preceding the occurrence on the path. A capture naming a
value defined in a sibling region or after the occurrence is a
definite rejection, even though the value exists somewhere in the
host graph.
-/

namespace Essence

namespace Canonicalize

/-- Address of an operation occurrence: block and operation indices at
each region level on the path. -/
inductive Path where
  | here (blockIdx opIdx : Nat)
  | descend (blockIdx opIdx regionIdx : Nat) (rest : Path)
deriving DecidableEq, Repr

/-- The operation at a path in a region, if the path resolves. -/
def opAtPath : Region → Path → Option Operation
  | ⟨_, blocks⟩, .here bi oi =>
      (blocks[bi]?).bind (fun b => b.ops[oi]?)
  | ⟨_, blocks⟩, .descend bi oi ri rest =>
      (blocks[bi]?).bind (fun b =>
        (b.ops[oi]?).bind (fun op =>
          (op.regions[ri]?).bind (fun r => opAtPath r rest)))

/-- Values visible at a splice point, with whether the set is
definite: the outer values, the enclosing block arguments, and
results of operations preceding the occurrence at each level. In a
graph region every definition in the region is visible regardless
of order. In a region of unknown kind the visible set is not
definite, so a capture outside it is `unknown`, not a rejection.
The enclosing operation's own results are not visible inside its
regions. `none` when the path does not resolve. -/
def visibleAt : List ValueId → Region → Path →
    Option (List ValueId × Bool)
  | outer, ⟨kind, blocks⟩, .here bi oi =>
      (blocks[bi]?).map (fun b =>
        match kind with
        | .graph =>
            (outer ++ Graph.regionDefs ⟨kind, blocks⟩, true)
        | .ssacfg =>
            (outer ++ b.args.map Prod.fst ++
              (b.ops.take oi).flatMap (fun op =>
                op.results.map Prod.fst), true)
        | .unknown =>
            (outer ++ b.args.map Prod.fst ++
              (b.ops.take oi).flatMap (fun op =>
                op.results.map Prod.fst), false))
  | outer, ⟨kind, blocks⟩, .descend bi oi ri rest =>
      (blocks[bi]?).bind (fun b =>
        (b.ops[oi]?).bind (fun op =>
          (op.regions[ri]?).bind (fun r =>
            (visibleAt
              (outer ++
                (match kind with
                 | .graph => Graph.regionDefs ⟨kind, blocks⟩
                 | _ => b.args.map Prod.fst ++
                     (b.ops.take oi).flatMap (fun o =>
                       o.results.map Prod.fst)))
              r rest).map (fun (visible, definite) =>
                (visible, definite && kind != .unknown)))))

/-- Replacement captures after rename: uses in the replacement body
that are not replacement-internal definitions, renamed. Boundary
inputs are placeholders the rename maps to matched operands, so
they are captures of the host values they name. -/
def renamedCaptures (repl : Graph) (ρ : Splice.Renaming) :
    List ValueId :=
  ((Graph.regionUses repl.body).filter
    (fun u => u ∉ Graph.regionDefs repl.body)).map
    (Splice.renameValue ρ)

/-- Nested hygiene: the top-level hygiene judgment, plus every renamed
capture visible at the splice point. An unresolvable path is
`unknown`; a capture outside the visible set rejects. -/
def nestedHygieneVerdict (g : Graph) (path : Path) (repl : Graph)
    (ρ : Splice.Renaming) : Verdict :=
  match opAtPath g.body path,
      visibleAt (g.boundary.inputs.map Prod.fst) g.body path with
  | some op, some (visible, definite) =>
      Verdict.and (Splice.hygieneVerdict g op repl ρ)
        (if (renamedCaptures repl ρ).all
            (fun v => v ∈ visible) then .accept
         else if definite then .reject else .unknown)
  | _, _ => .unknown

/-- A capture naming a host value that is not visible at the nested
splice point rejects, however well-formed the host graph is
elsewhere. -/
theorem nestedHygieneVerdict_capture_reject {g : Graph}
    {path : Path} {repl : Graph} {ρ : Splice.Renaming}
    {op : Operation} {visible : List ValueId} {v : ValueId}
    (hop : opAtPath g.body path = some op)
    (hvis : visibleAt (g.boundary.inputs.map Prod.fst) g.body path =
      some (visible, true))
    (hmem : v ∈ renamedCaptures repl ρ)
    (hnot : v ∉ visible) :
    nestedHygieneVerdict g path repl ρ = .reject := by
  unfold nestedHygieneVerdict
  rw [hop, hvis]
  dsimp only
  rw [if_neg, if_pos rfl]
  · cases Splice.hygieneVerdict g op repl ρ <;> rfl
  · intro hall
    exact hnot (by simpa using List.all_eq_true.mp hall v hmem)

theorem nestedHygieneVerdict_unresolved {g : Graph} {path : Path}
    {repl : Graph} {ρ : Splice.Renaming}
    (h : opAtPath g.body path = none) :
    nestedHygieneVerdict g path repl ρ = .unknown := by
  unfold nestedHygieneVerdict
  rw [h]

/-- Splice a replacement at a nested occurrence. Construction only
proposes; outside the replacement shape or at an unresolvable path
the region is returned unchanged, and acceptance remains the
morphism judgment's. -/
def spliceRegion (fuel : Nat) (path : Path) (repl : Graph)
    (ρ : Splice.Renaming) : Region → Region
  | ⟨kind, blocks⟩ =>
      match path, repl.body with
      | .here bi oi, ⟨.ssacfg, [rblock]⟩ =>
          ⟨kind, blocks.zipIdx.map (fun (block, i) =>
            if i = bi then
              match block.ops[oi]? with
              | some op =>
                  let rewire : Splice.Renaming :=
                    (op.results.map Prod.fst).zip
                      (repl.boundary.outputs.map
                        (fun output =>
                          Splice.renameValue ρ output.1))
                  ⟨block.id, block.args,
                    block.ops.take oi ++
                      rblock.ops.map (Splice.renameOp fuel ρ) ++
                      (block.ops.drop (oi + 1)).map
                        (Splice.renameOp fuel rewire)⟩
              | none => block
            else block)⟩
      | .descend bi oi ri rest, _ =>
          ⟨kind, blocks.zipIdx.map (fun (block, i) =>
            if i = bi then
              ⟨block.id, block.args,
                block.ops.zipIdx.map (fun (op, j) =>
                  if j = oi then
                    { op with
                      regions := op.regions.zipIdx.map
                        (fun (r, k) =>
                          if k = ri then
                            spliceRegion fuel rest repl ρ r
                          else r) }
                  else op)⟩
            else block)⟩
      | _, _ => ⟨kind, blocks⟩

/-- Splice at a nested occurrence of a host graph. -/
def spliceAt (fuel : Nat) (path : Path) (g repl : Graph)
    (ρ : Splice.Renaming) : Graph :=
  { g with body := spliceRegion fuel path repl ρ g.body }

/-- Every occurrence path in a region, fuel-bounded in depth. Fuel
exhaustion enumerates no deeper paths; generating no candidate is
not a verdict about the graph. -/
def allPaths : Nat → Region → List Path
  | 0, _ => []
  | fuel + 1, ⟨_, blocks⟩ =>
      blocks.zipIdx.flatMap (fun (block, bi) =>
        block.ops.zipIdx.flatMap (fun (op, oi) =>
          Path.here bi oi ::
            op.regions.zipIdx.flatMap (fun (r, ri) =>
              (allPaths fuel r).map
                (Path.descend bi oi ri))))

/-! ## The canonicalization rule family -/

/-- Which upstream hook a declared rule comes from. A fold forwards
existing values; a canonicalization pattern splices a graph. -/
inductive HookKind where
  | fold
  | canonicalize
deriving DecidableEq, Repr

/-- A hook declaration: an operation, a hook kind, the ODS bit it
was read from, a three-valued registration verdict, and provenance.
The bit is part of the evidence: upstream declares the
canonicalize hook through two bits (`hasCanonicalizer` for
patterns, `hasCanonicalizeMethod` for a `canonicalize` method,
either of which provides the hook), and the fold hook through
`hasFolder` (pinned `OpBase.td`). Unregistered is `unknown`,
never assumed absent or present. -/
structure HookDecl where
  decl : CtorId
  kind : HookKind
  bit : String
  verdict : Verdict
  provenance : String

/-- Hook registry. Conflicting declarations for one bit combine by
consensus; distinct bits of one kind combine by Kleene
disjunction, since either bit provides the hook. No declaration
is `unknown`; absence is definite only when every declared bit
definitely rejects. -/
abbrev HookRegistry := List HookDecl

/-- Consensus verdict for one bit of one operation's hook. -/
def bitVerdict (reg : HookRegistry) (decl : CtorId)
    (kind : HookKind) (bit : String) : Verdict :=
  Verdict.consensus ((reg.filter
    (fun d => d.decl = decl ∧ d.kind = kind ∧ d.bit = bit)).map
    HookDecl.verdict)

def hookVerdict (reg : HookRegistry) (decl : CtorId)
    (kind : HookKind) : Verdict :=
  ((reg.filter (fun d => d.decl = decl ∧ d.kind = kind)).map
    HookDecl.bit).foldr
    (fun bit acc => Verdict.or (bitVerdict reg decl kind bit) acc)
    .unknown

theorem hookVerdict_unregistered {reg : HookRegistry}
    {decl : CtorId} {kind : HookKind}
    (h : reg.filter (fun d => d.decl = decl ∧ d.kind = kind) = []) :
    hookVerdict reg decl kind = .unknown := by
  unfold hookVerdict
  rw [h]
  rfl

private theorem foldr_or_accept_of_mem {reg : HookRegistry}
    {decl : CtorId} {kind : HookKind} {bit : String}
    (hbit : bitVerdict reg decl kind bit = .accept) :
    ∀ bs : List String, bit ∈ bs →
      bs.foldr
        (fun b acc => Verdict.or (bitVerdict reg decl kind b) acc)
        .unknown = .accept
  | [], hmem => absurd hmem (by simp)
  | b :: bs, hmem => by
      simp only [List.foldr_cons]
      by_cases hb : b = bit
      · subst hb; rw [hbit]; rfl
      · have hmem' : bit ∈ bs := by
          cases List.mem_cons.mp hmem with
          | inl h => exact absurd h.symm hb
          | inr h => exact h
        rw [foldr_or_accept_of_mem hbit bs hmem']
        cases bitVerdict reg decl kind b <;> rfl

private theorem foldr_or_ne_accept {reg : HookRegistry}
    {decl : CtorId} {kind : HookKind} :
    ∀ bs : List String,
      (∀ bit ∈ bs, bitVerdict reg decl kind bit ≠ .accept) →
      bs.foldr
        (fun b acc => Verdict.or (bitVerdict reg decl kind b) acc)
        .unknown ≠ .accept
  | [], _ => by simp
  | b :: bs, h => by
      simp only [List.foldr_cons]
      have hb := h b (by simp)
      have hbs := foldr_or_ne_accept bs
        (fun bit hmem => h bit (List.mem_cons_of_mem b hmem))
      cases hv : bitVerdict reg decl kind b <;>
        cases hw : bs.foldr
          (fun bit acc => Verdict.or (bitVerdict reg decl kind bit) acc)
          Verdict.unknown <;> simp_all [Verdict.or]

/-- One definitely registered bit registers the hook, whatever the
sibling bits say: `hasCanonicalizeMethod = 1` provides the
canonicalize hook even when `hasCanonicalizer = 0`. -/
theorem hookVerdict_accept_of_bit {reg : HookRegistry}
    {decl : CtorId} {kind : HookKind} {bit : String}
    (hmem : bit ∈ (reg.filter
      (fun d => d.decl = decl ∧ d.kind = kind)).map HookDecl.bit)
    (hbit : bitVerdict reg decl kind bit = .accept) :
    hookVerdict reg decl kind = .accept :=
  foldr_or_accept_of_mem hbit _ hmem

/-- Conflicting declarations for one bit do not register the hook:
consensus makes the bit `unknown`, and disjunction over unknown
bits stays `unknown`, never accept. -/
theorem hookVerdict_ne_accept_of_conflict {reg : HookRegistry}
    {decl : CtorId} {kind : HookKind}
    (h : ∀ bit ∈ (reg.filter
        (fun d => d.decl = decl ∧ d.kind = kind)).map HookDecl.bit,
      bitVerdict reg decl kind bit ≠ .accept) :
    hookVerdict reg decl kind ≠ .accept :=
  foldr_or_ne_accept _ h

/-! ## Hook ingestion from ODS declaration bits

Ingestion compiles declaration bits to registry data; it does not
solve. A resolved bit value is definite evidence: `1` registers
the hook, `0` definitely does not provide it through that bit.
An unresolved bit — the record could not be read, or the bit is
not a fold/canonicalize bit of the pinned declaration — is
`unknown` with a named reason, never silently absent. -/

/-- Raw hook evidence for one operation: an ODS bit name and its
resolved value, `none` when ingestion could not resolve it. -/
structure RawHookBit where
  decl : CtorId
  bit : String
  value : Option Bool
  provenance : String

/-- Which hook kind an ODS bit provides, when it is a
fold/canonicalize bit of the pinned declaration. Other hook bits
(verifier, assembly format, and the like) belong to other
mechanisms and are not reinterpreted here. -/
def hookKindOfBit : String → Option HookKind
  | "hasFolder" => some .fold
  | "hasCanonicalizer" => some .canonicalize
  | "hasCanonicalizeMethod" => some .canonicalize
  | _ => none

/-- Compile raw bit evidence to a registry entry, or a named
downgrade reason when the bit provides no fold/canonicalize hook
here. An unresolved value registers as `unknown`. -/
def interpretHookBit (raw : RawHookBit) :
    HookDecl ⊕ String :=
  match hookKindOfBit raw.bit with
  | some kind =>
      .inl ⟨raw.decl, kind, raw.bit,
        match raw.value with
        | some true => .accept
        | some false => .reject
        | none => .unknown,
        raw.provenance⟩
  | none => .inr s!"hook-bit-not-fold-or-canonicalize:{raw.bit}"

/-- Compile a batch of raw bit evidence: registry entries plus
every downgrade reason, in order. Nothing is dropped silently. -/
def interpretHookBits : List RawHookBit →
    HookRegistry × List String
  | [] => ([], [])
  | raw :: raws =>
      let (reg, reasons) := interpretHookBits raws
      match interpretHookBit raw with
      | .inl d => (d :: reg, reasons)
      | .inr reason => (reg, reason :: reasons)

theorem interpretHookBits_length {raws : List RawHookBit} :
    (interpretHookBits raws).1.length +
      (interpretHookBits raws).2.length = raws.length := by
  induction raws with
  | nil => rfl
  | cons raw raws ih =>
      unfold interpretHookBits
      cases interpretHookBit raw <;> simp_all <;> omega

/-- An unresolved bit is `unknown` in the registry, not absent. -/
theorem interpretHookBit_unresolved {decl : CtorId}
    {provenance : String} :
    interpretHookBit ⟨decl, "hasFolder", none, provenance⟩ =
      .inl ⟨decl, .fold, "hasFolder", .unknown, provenance⟩ := rfl

/-- A bit outside the fold/canonicalize family downgrades by name
instead of entering the registry under a guessed kind. -/
theorem interpretHookBit_unrecognized {decl : CtorId}
    {provenance : String} :
    interpretHookBit ⟨decl, "hasVerifier", some true, provenance⟩ =
      .inr "hook-bit-not-fold-or-canonicalize:hasVerifier" := rfl

/-- The two canonicalize bits together: method bit set,
patterns bit clear, still registers the hook. -/
example :
    hookVerdict
      (interpretHookBits
        [⟨⟨"example", "op"⟩, "hasCanonicalizer", some false,
           "example"⟩,
         ⟨⟨"example", "op"⟩, "hasCanonicalizeMethod", some true,
           "example"⟩]).1
      ⟨"example", "op"⟩ .canonicalize = .accept := by decide

/-- A declared canonicalization rule: pattern, replacement graph, and
rename, under a named hook. The declaration proposes; it does not
judge. -/
structure CanonRule where
  name : String
  kind : HookKind
  pattern : Matcher.Pattern
  replacement : Graph
  rename : Splice.Renaming
  provenance : String

/-- A fold forwards existing values: its replacement body has no
operations. A fold declaration carrying operations is a definite
declaration defect; a canonicalization pattern has no such shape
obligation here. -/
def shapeVerdict (rule : CanonRule) : Verdict :=
  match rule.kind, rule.replacement.body with
  | .fold, ⟨.ssacfg, [block]⟩ =>
      if block.ops.isEmpty then .accept else .reject
  | .fold, _ => .reject
  | .canonicalize, _ => .accept

/-- A rule is in the family only when its hook is definitely
registered and its shape is definitely acceptable. -/
def inFamily (reg : HookRegistry) (rule : CanonRule) : Bool :=
  hookVerdict reg rule.pattern.root rule.kind = .accept &&
    shapeVerdict rule = .accept

/-- Family completeness: every declared rule's hook and shape,
conjoined. An undecided hook makes the family `unknown` — best-effort
over a known-incomplete family, never silently complete. -/
def familyVerdict (reg : HookRegistry)
    (rules : List CanonRule) : Verdict :=
  allVerdict (rules.map (fun rule =>
    Verdict.and (hookVerdict reg rule.pattern.root rule.kind)
      (shapeVerdict rule)))

theorem familyVerdict_unknown_of_hook {reg : HookRegistry}
    {rules : List CanonRule} {rule : CanonRule}
    (hmem : rule ∈ rules)
    (hhook : hookVerdict reg rule.pattern.root rule.kind =
      .unknown) :
    familyVerdict reg rules ≠ .accept := by
  intro h
  unfold familyVerdict at h
  rw [allVerdict_accept_iff] at h
  have := h _ (List.mem_map.mpr ⟨rule, hmem, rfl⟩)
  rw [Verdict.and_accept_iff, hhook] at this
  exact absurd this.1 (by decide)

/-- One canonicalization rule as an engine rule over nested
occurrences: proposals are splices at every matching occurrence
passing nested hygiene. -/
def CanonRule.toRule (fuel : Nat) (rule : CanonRule) :
    Engine.Rule where
  name := rule.name
  propose := fun g =>
    (allPaths fuel g.body).filterMap (fun path =>
      match opAtPath g.body path with
      | some op =>
          if Matcher.matchOp fuel rule.pattern op &&
              nestedHygieneVerdict g path rule.replacement
                rule.rename = .accept then
            some (spliceAt fuel path g rule.replacement
              rule.rename)
          else none
      | none => none)

/-- Every proposal of a canonicalization rule splices at a matching
occurrence that passed nested hygiene. -/
theorem mem_canonRule_propose {fuel : Nat} {rule : CanonRule}
    {g tgt : Graph}
    (h : tgt ∈ (rule.toRule fuel).propose g) :
    ∃ (path : Path) (op : Operation),
      opAtPath g.body path = some op ∧
      Matcher.matchOp fuel rule.pattern op = true ∧
      nestedHygieneVerdict g path rule.replacement
        rule.rename = .accept ∧
      tgt = spliceAt fuel path g rule.replacement
        rule.rename := by
  unfold CanonRule.toRule at h
  dsimp only at h
  rw [List.mem_filterMap] at h
  obtain ⟨path, _, hpath⟩ := h
  cases hop : opAtPath g.body path with
  | none => simp [hop] at hpath
  | some op =>
      rw [hop] at hpath
      by_cases hcond : (Matcher.matchOp fuel rule.pattern op &&
          decide (nestedHygieneVerdict g path rule.replacement
            rule.rename = .accept)) = true
      · simp [hcond] at hpath
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact ⟨path, op, hop, hcond.1, hcond.2, hpath.symm⟩
      · simp [hcond] at hpath

/-- The family as engine rules: only definitely registered,
definitely shaped rules propose. -/
def familyRules (reg : HookRegistry) (fuel : Nat)
    (rules : List CanonRule) : List Engine.Rule :=
  (rules.filter (inFamily reg)).map (CanonRule.toRule fuel)

/-- Every rule in the family has a definitely registered hook. -/
theorem mem_familyRules_hook {reg : HookRegistry} {fuel : Nat}
    {rules : List CanonRule} {erule : Engine.Rule}
    (h : erule ∈ familyRules reg fuel rules) :
    ∃ rule ∈ rules,
      hookVerdict reg rule.pattern.root rule.kind = .accept ∧
      erule = rule.toRule fuel := by
  unfold familyRules at h
  rw [List.mem_map] at h
  obtain ⟨rule, hmem, herule⟩ := h
  rw [List.mem_filter] at hmem
  unfold inFamily at hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
  exact ⟨rule, hmem.1, hmem.2.1, herule.symm⟩

/-- Canonicalization through the greedy engine unchanged: same
morphism judgment, same report taxonomy, blocked never converged. -/
def runCanon (ec : Engine.Context) (reg : HookRegistry)
    (fuel : Nat) (rules : List CanonRule) (g : Graph) :
    Engine.Outcome :=
  Engine.run ec (familyRules reg fuel rules) fuel g

/-- An applied canonicalization step's target is well-formed and
cast-free, by morphism acceptance. Canonicalization adds no
acceptance of its own. -/
theorem canon_applied_wellFormed {ec : Engine.Context}
    {fuel : Nat} {rule : CanonRule} {src tgt : Graph}
    (h : Engine.candidateVerdict ec (rule.toRule fuel) src tgt =
      .accept) :
    WellFormed.graphVerdict ec.declarations ec.oracle ec.wfFuel
        ec.noTerminator tgt = .accept ∧
      castResidueVerdict (Definition.regionOps tgt.body) =
        .accept :=
  Engine.applied_target_wellFormed h

/-- A converged canonicalization run certifies a fixpoint relative
to the supplied family only: no candidate in the final enumeration
accepts or is unknown. It does not certify a canonical form, and
with no family rules the run is skipped, not converged. -/
theorem runCanon_converged_fixpoint {ec : Engine.Context}
    {reg : HookRegistry} {fuel : Nat} {rules : List CanonRule}
    {g : Graph}
    (h : (runCanon ec reg fuel rules g).report = .converged) :
    ∀ c ∈ Engine.enumerate ec (familyRules reg fuel rules)
        (runCanon ec reg fuel rules g).graph,
      c.verdict ≠ .accept ∧ c.verdict ≠ .unknown ∧
        castResidueVerdict
          (Definition.regionOps c.target.body) ≠ .reject :=
  Engine.runAux_converged ec (familyRules reg fuel rules) fuel 0 g h

example (ec : Engine.Context) (reg : HookRegistry) (g : Graph) :
    (runCanon ec reg 3 [] g).report = .skipped := rfl

#print axioms hookVerdict_accept_of_bit
#print axioms hookVerdict_ne_accept_of_conflict
#print axioms interpretHookBits_length
#print axioms nestedHygieneVerdict_capture_reject
#print axioms mem_canonRule_propose
#print axioms mem_familyRules_hook
#print axioms familyVerdict_unknown_of_hook
#print axioms runCanon_converged_fixpoint

end Canonicalize

end Essence
