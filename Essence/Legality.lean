import Essence.Tau

/-!
# Conversion legality and materialization judgments

Upstream dialect conversion (`ConversionTarget` and `TypeConverter`
in `DialectConversion.h`, pinned snapshot in
`research/PROVENANCE.md`) registers legality per operation or per
dialect, with dynamic legality and materialization as C++ callbacks.
An unregistered operation, or a dynamic callback returning no
answer, is neither legal nor illegal upstream: the header records
that this unknown state is treated as legal or illegal depending on
context. Essence keeps it `unknown` in the judgment itself; which
contexts may proceed despite unknown legality is a driver decision,
stated there, never folded into the verdict.

This module is the judgment layer over the boundary correspondence
τ (`Essence/Tau.lean`), before any conversion driver:

- legality resolution: an operation entry takes precedence over a
  dialect entry, and both take precedence over the unknown-operation
  entry (`markUnknownOpDynamicallyLegal`), as upstream `getOpInfo`
  checks the operation map, then the dialect map, and only then the
  unknown-operation callback. The unknown-operation entry is dynamic
  by construction upstream — a callback deciding per instance, never
  a blanket legal or illegal marking and never recursively legal —
  so a static action or a recursive claim at that scope is a
  registry defect here. Duplicate entries at the winning level
  resolve by consensus, not by registration order: upstream maps
  overwrite, so a conflicting duplicate silently wins by position;
  here an accept/reject conflict is `unknown`. Dynamic legality is
  a per-instance judgment, as upstream: the callback receives the
  operation instance and returns legal, illegal, or no answer
  (`ConversionTarget::isLegal` / `isIllegal`,
  `DialectConversion.cpp`, pinned snapshot), so two instances of
  one operation can differ. A structured dynamic check names the
  instance component it reads — a result type, an operand type, an
  attribute value — and evaluates a formula over that term; an
  opaque dynamic check is decided by the oracle, with provenance
  and dependency scope recorded instead of hidden in a callback.
  Identity-level legality of a dynamic entry is therefore
  `unknown`: no instance, no verdict. Callback composition
  upstream chains a newer callback before an older one; here
  duplicate dynamic entries resolve by consensus like every other
  duplicate, a recorded remedy.
- recursive legality is a separate claim on an entry, optionally
  conditioned on a formula, matching upstream
  `markOpRecursivelyLegal`. It is not implied by legality, and a
  recursive claim on an illegal entry is a definite registry
  defect. Whether nested operations are exempted is judged where
  the graph is traversed; this module judges the claim.
- materialization obligations of τ: a link between equal ground
  types needs no cast; a link between different types needs a
  registered target materialization covering exactly those types,
  and a created target port needs one covering no inputs. A missing
  materialization is `unknown` while the registry may be incomplete
  and `reject` only when the registry is declared complete, because
  absence from an incomplete registry is not evidence that no
  materialization exists. Source materializations discharge
  obligations at persisting source-typed uses inside a graph, a
  separate judgment; they never discharge a boundary obligation.
  Dropped source ports impose no materialization obligation;
  whether dropping is legal is not decided here. Obligations come
  in two forms that do not substitute for each other: per link,
  and grouped by source port — the 1:N range form upstream, where
  one materialization rebuilds every target port linked from a
  source port at once. A grouped obligation is discharged only by
  a materialization covering the whole group; covering a proper
  part of the group discharges nothing, and per-link coverage
  does not discharge the grouped obligation either. Which form a
  conversion owes is stated by the judgment it is checked
  against, never inferred from whichever coverage happens to
  exist.
- cast residue: a `builtin.unrealized_conversion_cast` remaining in
  a converted graph is a definite residue, not a legal result.
  Upstream conversion fails on unreconciled casts in full mode and
  leaves them in partial mode; the residue verdict records the
  fact, and the mode decision belongs to the driver.

Accepting every verdict here still does not license a conversion:
region, successor, and symbol correspondence, graph
well-formedness, and morphism refinement are separate obligations.
-/

namespace Essence

/-- Scope of a legality registration: one operation, every
operation of a dialect, or every operation with no operation or
dialect registration (the unknown-operation callback). Specificity
wins in that order. -/
inductive LegalityScope where
  | op (id : CtorId)
  | dialect (name : String)
  | unknownOp
deriving DecidableEq, Repr

/-- A dynamic legality check: the instance component it reads and
the formula over that component's term, with variable `0` denoting
the term as in slot satisfaction, or an opaque predicate the
oracle decides for this instance. A component the instance does
not carry — a missing result or operand, an operand with no
carried type, an absent attribute — is `unknown`, never a guessed
legal or illegal: presence-sensitive callbacks need a presence
check this judgment does not yet carry. -/
inductive DynamicCheck where
  | resultType (index : Nat) (check : Formula)
  | operandType (index : Nat) (check : Formula)
  | attribute (name : String) (check : Formula)
  | opaque (pred : OpaquePred)
  /-- A callback that answers the same verdict for every instance,
  as in `markUnknownOpDynamicallyLegal([](Operation *) { return
  true; })`. The constant is the registered callback's stated
  answer, not a default: without this entry the same operation is
  `unknown`. -/
  | constant (verdict : Verdict)
deriving Repr

namespace DynamicCheck

/-- Evaluate a check formula over one carried term. -/
def evalTerm (oracle : Oracle) (check : Formula)
    (term : Term) : Verdict :=
  check.eval (fun v => if v = 0 then some term else none) oracle

/-- Instance verdict of a dynamic check. Operand types come from
the supplied typed definitions, as in satisfaction; conflicting
duplicate typed definitions are a typing-coherence obligation, and
the first carried type is read here exactly as there. Attribute
values are read across all three channels by consensus, so a name
carried twice with disagreeing verdicts is `unknown`. -/
def instanceVerdict (oracle : Oracle)
    (typed : List (ValueId × Term)) (op : Operation) :
    DynamicCheck → Verdict
  | .resultType index check =>
      match op.results[index]? with
      | some (_, term) => evalTerm oracle check term
      | none => .unknown
  | .operandType index check =>
      match op.operands[index]? with
      | some value =>
          match Typing.typeOf? typed value with
          | some term => evalTerm oracle check term
          | none => .unknown
      | none => .unknown
  | .attribute name check =>
      let values :=
        (op.properties ++ op.inherentAttrs ++
          op.discardableAttrs).filterMap (fun entry =>
            if entry.1 = name then some entry.2 else none)
      if values.isEmpty then .unknown
      else Verdict.consensus
        (values.map (evalTerm oracle check))
  | .opaque pred => oracle pred
  | .constant verdict => verdict

theorem instanceVerdict_constant (oracle : Oracle)
    (typed : List (ValueId × Term)) (op : Operation)
    (verdict : Verdict) :
    (DynamicCheck.constant verdict).instanceVerdict oracle typed
        op = verdict := rfl

theorem instanceVerdict_opaque (oracle : Oracle)
    (typed : List (ValueId × Term)) (op : Operation)
    (pred : OpaquePred) :
    (DynamicCheck.opaque pred).instanceVerdict oracle typed op =
      oracle pred := rfl

theorem instanceVerdict_resultType_missing (oracle : Oracle)
    (typed : List (ValueId × Term)) (op : Operation)
    (index : Nat) (check : Formula)
    (h : op.results[index]? = none) :
    (DynamicCheck.resultType index check).instanceVerdict
        oracle typed op = .unknown := by
  simp [instanceVerdict, h]

theorem instanceVerdict_attribute_absent (oracle : Oracle)
    (typed : List (ValueId × Term)) (op : Operation)
    (name : String) (check : Formula)
    (h : (op.properties ++ op.inherentAttrs ++
        op.discardableAttrs).all
          (fun entry => !(entry.1 == name)) = true) :
    (DynamicCheck.attribute name check).instanceVerdict
        oracle typed op = .unknown := by
  unfold instanceVerdict
  have hempty : ((op.properties ++ op.inherentAttrs ++
        op.discardableAttrs).filterMap (fun entry =>
          if entry.1 = name then some entry.2 else none)) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro entry hmem
    rw [List.all_eq_true] at h
    have hne := h entry hmem
    have hne' : entry.1 ≠ name := by simpa using hne
    exact if_neg hne'
  show (if ((op.properties ++ op.inherentAttrs ++
        op.discardableAttrs).filterMap (fun entry =>
          if entry.1 = name then some entry.2 else none)).isEmpty
      then Verdict.unknown
      else Verdict.consensus
        (((op.properties ++ op.inherentAttrs ++
          op.discardableAttrs).filterMap (fun entry =>
            if entry.1 = name then some entry.2 else none)).map
          (evalTerm oracle check))) = .unknown
  rw [hempty]
  rfl

end DynamicCheck

/-- Registered legality action. `dynamic` carries the check that
decides legality per instance, instead of an unrecorded callback. -/
inductive LegalityAction where
  | legal
  | illegal
  | dynamic (check : DynamicCheck)
deriving Repr

namespace LegalityAction

/-- Identity-level verdict of one action: a dynamic action has no
identity verdict, because the instance decides. Deciding it here
from an oracle alone would let one instance's answer stand for
every instance of the operation. -/
def verdict (_oracle : Oracle) : LegalityAction → Verdict
  | .legal => .accept
  | .illegal => .reject
  | .dynamic _ => .unknown

theorem verdict_dynamic (oracle : Oracle)
    (check : DynamicCheck) :
    (LegalityAction.dynamic check).verdict oracle =
      .unknown := rfl

/-- Instance verdict of one action. -/
def instanceVerdict (oracle : Oracle)
    (typed : List (ValueId × Term)) (op : Operation) :
    LegalityAction → Verdict
  | .legal => .accept
  | .illegal => .reject
  | .dynamic check => check.instanceVerdict oracle typed op

/-- A non-dynamic action decides every instance as it decides the
identity; only dynamic legality is instance-sensitive. -/
theorem instanceVerdict_of_ne_dynamic {action : LegalityAction}
    (oracle : Oracle) (typed : List (ValueId × Term))
    (op : Operation)
    (h : ∀ check, action ≠ .dynamic check) :
    action.instanceVerdict oracle typed op =
      action.verdict oracle := by
  cases action with
  | legal => rfl
  | illegal => rfl
  | dynamic check => exact absurd rfl (h check)

end LegalityAction

/-- One legality registration. `recursiveClaim` is the separate
recursive-legality claim: absent means nested operations are judged
individually, present means they are exempt subject to the formula
(`Formula.top` for an unconditional claim). -/
structure LegalityEntry where
  scope : LegalityScope
  action : LegalityAction
  recursiveClaim : Option Formula
deriving Repr

/-- A legality registry: the environment fact against which
operation legality is resolved, with provenance. -/
structure LegalityRegistry where
  entries : List LegalityEntry
  provenance : String
deriving Repr

namespace LegalityRegistry

/-- Entries registered for exactly this operation. -/
def opEntries (reg : LegalityRegistry) (id : CtorId) :
    List LegalityEntry :=
  reg.entries.filter (fun e => e.scope == .op id)

/-- Entries registered for this operation's dialect. -/
def dialectEntries (reg : LegalityRegistry) (id : CtorId) :
    List LegalityEntry :=
  reg.entries.filter (fun e => e.scope == .dialect id.dialect)

/-- Entries registered for operations with no operation or dialect
registration: the unknown-operation callback, as data. -/
def unknownEntries (reg : LegalityRegistry) :
    List LegalityEntry :=
  reg.entries.filter (fun e => e.scope == .unknownOp)

/-- Entries that decide this operation's legality: operation
entries if any exist, otherwise dialect entries, otherwise the
unknown-operation entries. Precedence is by specificity, never by
registration order, matching upstream `getOpInfo`. -/
def chosenEntries (reg : LegalityRegistry) (id : CtorId) :
    List LegalityEntry :=
  if (reg.opEntries id).isEmpty then
    if (reg.dialectEntries id).isEmpty then reg.unknownEntries
    else reg.dialectEntries id
  else reg.opEntries id

/-- Legality verdict of an operation: consensus of the chosen
entries' actions. No chosen entry is `unknown` — unregistered is
not legal and not illegal — and conflicting chosen entries are
`unknown` by consensus, whichever was registered first. -/
def legalityVerdict (reg : LegalityRegistry) (oracle : Oracle)
    (id : CtorId) : Verdict :=
  Verdict.consensus
    ((reg.chosenEntries id).map
      (fun e => e.action.verdict oracle))

theorem legalityVerdict_unregistered {reg : LegalityRegistry}
    {oracle : Oracle} {id : CtorId}
    (h : reg.chosenEntries id = []) :
    reg.legalityVerdict oracle id = .unknown := by
  simp [legalityVerdict, h, Verdict.consensus_nil]

/-- Operation entries decide legality even when a dialect entry
says the opposite: specificity precedence, as upstream. -/
theorem legalityVerdict_op_precedence {reg : LegalityRegistry}
    {oracle : Oracle} {id : CtorId} {e : LegalityEntry}
    (h : reg.opEntries id = [e]) :
    reg.legalityVerdict oracle id =
      e.action.verdict oracle := by
  unfold legalityVerdict chosenEntries
  rw [h]
  simp [Verdict.consensus_singleton]

theorem legalityVerdict_dialect_fallback {reg : LegalityRegistry}
    {oracle : Oracle} {id : CtorId} {e : LegalityEntry}
    (hop : reg.opEntries id = [])
    (hdialect : reg.dialectEntries id = [e]) :
    reg.legalityVerdict oracle id =
      e.action.verdict oracle := by
  unfold legalityVerdict chosenEntries
  rw [hop, hdialect]
  simp [Verdict.consensus_singleton]

/-- The unknown-operation entry decides only an operation with no
operation or dialect registration. -/
theorem legalityVerdict_unknown_fallback
    {reg : LegalityRegistry} {oracle : Oracle} {id : CtorId}
    {e : LegalityEntry}
    (hop : reg.opEntries id = [])
    (hdialect : reg.dialectEntries id = [])
    (hunknown : reg.unknownEntries = [e]) :
    reg.legalityVerdict oracle id =
      e.action.verdict oracle := by
  unfold legalityVerdict chosenEntries
  rw [hop, hdialect, hunknown]
  simp [Verdict.consensus_singleton]

/-- Conflicting chosen entries are `unknown`: neither registration
wins by position. -/
theorem legalityVerdict_conflict {reg : LegalityRegistry}
    {oracle : Oracle} {id : CtorId}
    (haccept : ∃ e ∈ reg.chosenEntries id,
      e.action.verdict oracle = .accept)
    (hreject : ∃ e ∈ reg.chosenEntries id,
      e.action.verdict oracle = .reject) :
    reg.legalityVerdict oracle id = .unknown := by
  unfold legalityVerdict
  apply Verdict.consensus_conflict
  · obtain ⟨e, he, hv⟩ := haccept
    rw [← hv]
    exact List.mem_map_of_mem he
  · obtain ⟨e, he, hv⟩ := hreject
    rw [← hv]
    exact List.mem_map_of_mem he

/-- A dynamic entry leaves identity legality `unknown` whatever
the oracle says: the instance decides, and there is no instance
here. It does not collapse to legal or illegal by context. -/
theorem legalityVerdict_dynamic_unknown {reg : LegalityRegistry}
    {oracle : Oracle} {id : CtorId} {check : DynamicCheck}
    (h : reg.opEntries id =
      [⟨.op id, .dynamic check, none⟩]) :
    reg.legalityVerdict oracle id = .unknown := by
  rw [legalityVerdict_op_precedence h]
  rfl

/-- Instance legality verdict: consensus of the chosen entries'
instance verdicts. This is the judgment upstream `isLegal` /
`isIllegal` pair decides per instance: accept is legal, reject is
illegal, and `unknown` is neither — an unregistered operation, a
dynamic check the instance does not decide, and conflicting
registrations all stay `unknown`. -/
def instanceVerdict (reg : LegalityRegistry) (oracle : Oracle)
    (typed : List (ValueId × Term)) (op : Operation) : Verdict :=
  Verdict.consensus
    ((reg.chosenEntries op.decl).map
      (fun e => e.action.instanceVerdict oracle typed op))

theorem instanceVerdict_unregistered {reg : LegalityRegistry}
    {oracle : Oracle} {typed : List (ValueId × Term)}
    {op : Operation}
    (h : reg.chosenEntries op.decl = []) :
    reg.instanceVerdict oracle typed op = .unknown := by
  simp [instanceVerdict, h, Verdict.consensus_nil]

theorem instanceVerdict_op_precedence {reg : LegalityRegistry}
    {oracle : Oracle} {typed : List (ValueId × Term)}
    {op : Operation} {e : LegalityEntry}
    (h : reg.opEntries op.decl = [e]) :
    reg.instanceVerdict oracle typed op =
      e.action.instanceVerdict oracle typed op := by
  unfold instanceVerdict chosenEntries
  rw [h]
  simp [Verdict.consensus_singleton]

/-- Instance legality refines identity legality only through
dynamic entries: with no dynamic chosen entry the two verdicts
agree on every instance. -/
theorem instanceVerdict_eq_legalityVerdict_of_no_dynamic
    {reg : LegalityRegistry} {oracle : Oracle}
    {typed : List (ValueId × Term)} {op : Operation}
    (h : ∀ e ∈ reg.chosenEntries op.decl,
      ∀ check, e.action ≠ .dynamic check) :
    reg.instanceVerdict oracle typed op =
      reg.legalityVerdict oracle op.decl := by
  unfold instanceVerdict legalityVerdict
  congr 1
  apply List.map_congr_left
  intro e he
  exact LegalityAction.instanceVerdict_of_ne_dynamic oracle
    typed op (h e he)

/-- Registry well-formedness of one entry: a recursive-legality
claim on an illegal entry is a definite defect, since upstream
requires the operation to be legal or dynamically legal before it
can be recursively legal. An unknown-operation entry is likewise
defective unless it is dynamic with no recursive claim: upstream
registers only a callback there, with recursive legality fixed
false, so a static action or a recursive claim at that scope
states a registration upstream cannot express. -/
def entryVerdict (e : LegalityEntry) : Verdict :=
  match e.scope, e.action, e.recursiveClaim with
  | .unknownOp, .dynamic _, none => .accept
  | .unknownOp, _, _ => .reject
  | _, .illegal, some _ => .reject
  | _, _, _ => .accept

/-- Well-formedness of the whole registry. -/
def registryVerdict (reg : LegalityRegistry) : Verdict :=
  allVerdict (reg.entries.map entryVerdict)

theorem registryVerdict_reject_of_illegal_recursive
    {reg : LegalityRegistry} {e : LegalityEntry} {f : Formula}
    (hmem : e ∈ reg.entries)
    (haction : e.action = .illegal)
    (hclaim : e.recursiveClaim = some f) :
    reg.registryVerdict = .reject := by
  unfold registryVerdict
  apply allVerdict_reject_of_mem (List.mem_map_of_mem hmem)
  unfold entryVerdict
  rw [haction, hclaim]
  cases e.scope <;> rfl

/-- A static unknown-operation entry is a registry defect,
however it would decide instances. -/
theorem registryVerdict_reject_of_unknown_static
    {reg : LegalityRegistry} {e : LegalityEntry}
    (hmem : e ∈ reg.entries)
    (hscope : e.scope = .unknownOp)
    (hstatic : ∀ check, e.action ≠ .dynamic check) :
    reg.registryVerdict = .reject := by
  unfold registryVerdict
  apply allVerdict_reject_of_mem (List.mem_map_of_mem hmem)
  unfold entryVerdict
  rw [hscope]
  cases haction : e.action with
  | legal => rfl
  | illegal => cases e.recursiveClaim <;> rfl
  | dynamic check => exact absurd haction (hstatic check)

/-- Recursive-legality verdict of an operation: legality conjoined
with the chosen entries' recursive claims, where an absent claim
definitely does not exempt nested operations. An unregistered
operation is `unknown`, and an undecided claim formula leaves the
verdict at best `unknown`. -/
def recursiveVerdict (reg : LegalityRegistry) (oracle : Oracle)
    (id : CtorId) : Verdict :=
  if (reg.chosenEntries id).isEmpty then .unknown
  else
    Verdict.and (reg.legalityVerdict oracle id)
      (Verdict.consensus
        ((reg.chosenEntries id).map (fun e =>
          match e.recursiveClaim with
          | none => Verdict.reject
          | some f => f.eval (fun _ => none) oracle)))

theorem recursiveVerdict_unregistered {reg : LegalityRegistry}
    {oracle : Oracle} {id : CtorId}
    (h : reg.chosenEntries id = []) :
    reg.recursiveVerdict oracle id = .unknown := by
  simp [recursiveVerdict, h]

/-- Legality alone does not exempt nested operations: a legal
entry with no recursive claim rejects recursive legality. -/
theorem recursiveVerdict_no_claim {reg : LegalityRegistry}
    {oracle : Oracle} {id : CtorId}
    (h : reg.opEntries id = [⟨.op id, .legal, none⟩]) :
    reg.recursiveVerdict oracle id = .reject := by
  have hchosen : reg.chosenEntries id =
      [⟨.op id, .legal, none⟩] := by
    unfold chosenEntries
    rw [h]
    simp
  simp [recursiveVerdict, hchosen, legalityVerdict,
    Verdict.consensus_singleton, LegalityAction.verdict,
    Verdict.and]

/-- An unconditional recursive claim on a legal entry accepts. -/
theorem recursiveVerdict_unconditional {reg : LegalityRegistry}
    {oracle : Oracle} {id : CtorId}
    (h : reg.opEntries id =
      [⟨.op id, .legal, some .top⟩]) :
    reg.recursiveVerdict oracle id = .accept := by
  have hchosen : reg.chosenEntries id =
      [⟨.op id, .legal, some .top⟩] := by
    unfold chosenEntries
    rw [h]
    simp
  simp [recursiveVerdict, hchosen, legalityVerdict,
    Verdict.consensus_singleton, LegalityAction.verdict,
    Formula.eval, Verdict.and]

/-- Instance recursive-legality verdict: instance legality
conjoined with the chosen entries' recursive claims. A
dynamically legal instance can be recursively legal, as upstream
allows; the identity-level `recursiveVerdict` never accepts a
dynamic entry, because no instance decides it there. The claim
formula itself still evaluates unbound: an instance-sensitive
recursive callback is a separate check this judgment does not yet
carry. -/
def instanceRecursiveVerdict (reg : LegalityRegistry)
    (oracle : Oracle) (typed : List (ValueId × Term))
    (op : Operation) : Verdict :=
  if (reg.chosenEntries op.decl).isEmpty then .unknown
  else
    Verdict.and (reg.instanceVerdict oracle typed op)
      (Verdict.consensus
        ((reg.chosenEntries op.decl).map (fun e =>
          match e.recursiveClaim with
          | none => Verdict.reject
          | some f => f.eval (fun _ => none) oracle)))

end LegalityRegistry

/-- Direction of a materialization. Target materialization rebuilds
a value at the type conversion expects; source materialization
rebuilds it at the original source type for persisting uses. The
two discharge different obligations and never substitute. -/
inductive MaterializationKind where
  | source
  | target
deriving DecidableEq, Repr

/-- A registered materialization: it rebuilds values of the output
types from values of the input types. Registration is the
declaration; the rebuilding body is opaque and its correctness is
not judged here. -/
structure Materialization where
  kind : MaterializationKind
  inputs : List Term
  outputs : List Term
  provenance : String
deriving Repr

/-- A materialization registry. `complete` declares that absence of
a covering entry is evidence no materialization exists; without
that declaration absence is only missing information. -/
structure MaterializationRegistry where
  entries : List Materialization
  complete : Bool
  provenance : String
deriving Repr

namespace MaterializationRegistry

/-- Whether a registered materialization of this kind covers
exactly these input and output types. -/
def covers (reg : MaterializationRegistry)
    (kind : MaterializationKind)
    (inputs outputs : List Term) : Bool :=
  reg.entries.any (fun m =>
    m.kind == kind && Term.beqList m.inputs inputs &&
      Term.beqList m.outputs outputs)

/-- Coverage verdict: covered accepts; uncovered rejects only
under a declared-complete registry, and is `unknown` — missing
materialization, a named unknown kind — otherwise. -/
def coverageVerdict (reg : MaterializationRegistry)
    (kind : MaterializationKind)
    (inputs outputs : List Term) : Verdict :=
  if reg.covers kind inputs outputs then .accept
  else if reg.complete then .reject
  else .unknown

theorem coverageVerdict_covered {reg : MaterializationRegistry}
    {kind : MaterializationKind} {inputs outputs : List Term}
    (h : reg.covers kind inputs outputs = true) :
    reg.coverageVerdict kind inputs outputs = .accept := by
  simp [coverageVerdict, h]

theorem coverageVerdict_missing_incomplete
    {reg : MaterializationRegistry}
    {kind : MaterializationKind} {inputs outputs : List Term}
    (hcover : reg.covers kind inputs outputs = false)
    (hcomplete : reg.complete = false) :
    reg.coverageVerdict kind inputs outputs = .unknown := by
  simp [coverageVerdict, hcover, hcomplete]

theorem coverageVerdict_missing_complete
    {reg : MaterializationRegistry}
    {kind : MaterializationKind} {inputs outputs : List Term}
    (hcover : reg.covers kind inputs outputs = false)
    (hcomplete : reg.complete = true) :
    reg.coverageVerdict kind inputs outputs = .reject := by
  simp [coverageVerdict, hcover, hcomplete]

/-- A source materialization does not discharge a target
obligation: kind is part of coverage identity. -/
theorem covers_source_ne_target {m : Materialization}
    {inputs outputs : List Term}
    (hkind : m.kind = .source) :
    (⟨[m], false, "example"⟩ :
      MaterializationRegistry).covers .target inputs outputs =
        false := by
  simp [covers, hkind]

end MaterializationRegistry

namespace Boundary

/-- The type a boundary port carries, if the port exists. -/
def portType (b : Boundary) (p : PortRef) : Option Term :=
  match p.side with
  | .input => (b.inputs[p.index]?).map Prod.snd
  | .output => (b.outputs[p.index]?).map Prod.snd

theorem portType_input {b : Boundary} {i : Nat}
    {v : ValueId} {t : Term}
    (h : b.inputs[i]? = some (v, t)) :
    b.portType ⟨.input, i⟩ = some t := by
  simp [portType, h]

theorem portType_output {b : Boundary} {i : Nat}
    {v : ValueId} {t : Term}
    (h : b.outputs[i]? = some (v, t)) :
    b.portType ⟨.output, i⟩ = some t := by
  simp [portType, h]

end Boundary

namespace Tau

/-- Materialization obligation of one link: equal ground types
need no cast; different types need a covering target
materialization; a type term that is not a ground type constructor
keeps its typing verdict, so an unresolved type is `unknown`, never
cast-free by syntactic coincidence. A link naming a port outside
its boundary rejects, as in correspondence accounting. -/
def linkMaterializationVerdict {src tgt : Boundary}
    (reg : MaterializationRegistry) (_τ : Tau src tgt)
    (l : PortRef × PortRef) : Verdict :=
  match src.portType l.1, tgt.portType l.2 with
  | some s, some t =>
      Verdict.and (Typing.typeTermVerdict s)
        (Verdict.and (Typing.typeTermVerdict t)
          (if Term.beq s t then .accept
           else reg.coverageVerdict .target [s] [t]))
  | _, _ => .reject

/-- Materialization obligation of one created target port: its
value must be rebuilt from no inputs by a target materialization,
unless the port does not exist, which rejects. -/
def createdMaterializationVerdict {src tgt : Boundary}
    (reg : MaterializationRegistry) (_τ : Tau src tgt)
    (p : PortRef) : Verdict :=
  match tgt.portType p with
  | some t =>
      Verdict.and (Typing.typeTermVerdict t)
        (reg.coverageVerdict .target [] [t])
  | none => .reject

/-- Materialization verdict of a correspondence: every link and
every created port discharged. Dropped ports impose no obligation
here; their legality is a separate judgment. -/
def materializationVerdict {src tgt : Boundary}
    (reg : MaterializationRegistry) (τ : Tau src tgt) :
    Verdict :=
  allVerdict
    (τ.links.map (τ.linkMaterializationVerdict reg) ++
      τ.created.map (τ.createdMaterializationVerdict reg))

theorem materializationVerdict_accept_iff {src tgt : Boundary}
    {reg : MaterializationRegistry} {τ : Tau src tgt} :
    τ.materializationVerdict reg = .accept ↔
      (∀ l ∈ τ.links,
        τ.linkMaterializationVerdict reg l = .accept) ∧
      (∀ p ∈ τ.created,
        τ.createdMaterializationVerdict reg p = .accept) := by
  unfold materializationVerdict
  rw [allVerdict_accept_iff]
  constructor
  · intro h
    refine ⟨fun l hl => h _ ?_, fun p hp => h _ ?_⟩
    · exact List.mem_append_left _ (List.mem_map_of_mem hl)
    · exact List.mem_append_right _ (List.mem_map_of_mem hp)
  · rintro ⟨hlinks, hcreated⟩ v hv
    rw [List.mem_append] at hv
    rcases hv with hv | hv
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv
      exact hlinks l hl
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
      exact hcreated p hp

/-- Boundary conversion verdict: correspondence accounting and
materialization obligations together. Neither accepts on the
other's behalf. -/
def boundaryVerdict {src tgt : Boundary}
    (reg : MaterializationRegistry) (τ : Tau src tgt) :
    Verdict :=
  Verdict.and τ.correspondenceVerdict
    (τ.materializationVerdict reg)

theorem boundaryVerdict_accept_iff {src tgt : Boundary}
    {reg : MaterializationRegistry} {τ : Tau src tgt} :
    τ.boundaryVerdict reg = .accept ↔
      τ.correspondenceVerdict = .accept ∧
        τ.materializationVerdict reg = .accept :=
  Verdict.and_accept_iff

/-- Identity correspondence needs no materialization, whatever the
registry contains, provided every boundary type is a ground type
constructor: equal types are cast-free by judgment, not by a
driver eliding casts it inserted. -/
theorem id_materializationVerdict {b : Boundary}
    {reg : MaterializationRegistry}
    (htypes : ∀ p ∈ b.ports, ∃ t, b.portType p = some t ∧
      Typing.typeTermVerdict t = .accept) :
    (id b).materializationVerdict reg = .accept := by
  rw [materializationVerdict_accept_iff]
  refine ⟨?_, by simp [id]⟩
  intro l hl
  obtain ⟨p, q⟩ := l
  rw [mem_id_links] at hl
  obtain ⟨rfl, hp⟩ := hl
  obtain ⟨t, ht, htv⟩ := htypes p hp
  unfold linkMaterializationVerdict
  rw [ht]
  simp [htv, Term.beq_refl, Verdict.and]

theorem id_boundaryVerdict {b : Boundary}
    {reg : MaterializationRegistry}
    (htypes : ∀ p ∈ b.ports, ∃ t, b.portType p = some t ∧
      Typing.typeTermVerdict t = .accept) :
    (id b).boundaryVerdict reg = .accept := by
  rw [boundaryVerdict_accept_iff]
  exact ⟨id_correspondenceVerdict b,
    id_materializationVerdict htypes⟩

/-- Target ports linked from one source port, in link order: the
group a 1:N materialization must rebuild together. -/
def groupTargets {src tgt : Boundary} (τ : Tau src tgt)
    (p : PortRef) : List PortRef :=
  (τ.links.filter (fun l => l.1 == p)).map Prod.snd

theorem mem_groupTargets_iff {src tgt : Boundary}
    {τ : Tau src tgt} {p q : PortRef} :
    q ∈ τ.groupTargets p ↔ (p, q) ∈ τ.links := by
  simp only [groupTargets, List.mem_map, List.mem_filter,
    beq_iff_eq]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨hmem, rfl⟩, rfl⟩
    exact hmem
  · intro hmem
    exact ⟨(p, q), ⟨hmem, rfl⟩, rfl⟩

/-- Grouped materialization obligation of one source port: every
target port linked from it is rebuilt together. If all target
types equal the source type no cast is needed; otherwise one
registered target materialization must cover the source type to
the whole list of target types, in link order. Covering a proper
part of the group, or each link separately, does not discharge
this obligation. A source port with no links owes no group, but
that is `unknown`, not acceptance: whether it is dropped is
correspondence accounting, decided there. A port outside its
boundary rejects, as in correspondence accounting. Unresolved
types keep their typing verdict and never become cast-free by
syntactic coincidence. -/
def groupMaterializationVerdict {src tgt : Boundary}
    (reg : MaterializationRegistry) (τ : Tau src tgt)
    (p : PortRef) : Verdict :=
  match src.portType p,
      (τ.groupTargets p).mapM tgt.portType with
  | some s, some ts =>
      if ts.isEmpty then .unknown
      else
        Verdict.and (Typing.typeTermVerdict s)
          (Verdict.and
            (allVerdict (ts.map Typing.typeTermVerdict))
            (if ts.all (Term.beq s) then .accept
             else reg.coverageVerdict .target [s] ts))
  | _, _ => .reject

/-- A group whose target types all equal the source type, all of
them ground type constructors, needs no materialization. -/
theorem groupMaterializationVerdict_castFree
    {src tgt : Boundary} {reg : MaterializationRegistry}
    {τ : Tau src tgt} {p : PortRef} {s : Term} {ts : List Term}
    (hs : src.portType p = some s)
    (hts : (τ.groupTargets p).mapM tgt.portType = some ts)
    (hne : ts ≠ [])
    (htyping : Typing.typeTermVerdict s = .accept ∧
      ∀ t ∈ ts, Typing.typeTermVerdict t = .accept)
    (heq : ts.all (Term.beq s) = true) :
    τ.groupMaterializationVerdict reg p = .accept := by
  unfold groupMaterializationVerdict
  rw [hs, hts]
  simp only [List.isEmpty_iff, hne, ↓reduceIte]
  rw [heq]
  simp [Verdict.and, htyping.1,
    allVerdict_accept_iff.mpr (fun v hv => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
      exact htyping.2 t ht)]

/-- Acceptance of a group that is not cast-free requires coverage
of the whole group: no proper part of the target list, and no
collection of per-link coverages, substitutes. -/
theorem groupMaterializationVerdict_accept_covers
    {src tgt : Boundary} {reg : MaterializationRegistry}
    {τ : Tau src tgt} {p : PortRef} {s : Term} {ts : List Term}
    (hs : src.portType p = some s)
    (hts : (τ.groupTargets p).mapM tgt.portType = some ts)
    (hne : ts.all (Term.beq s) = false)
    (haccept : τ.groupMaterializationVerdict reg p = .accept) :
    reg.covers .target [s] ts = true := by
  unfold groupMaterializationVerdict at haccept
  rw [hs, hts] at haccept
  by_cases hempty : ts.isEmpty
  · simp [hempty] at haccept
  · simp only [hempty, hne, Bool.false_eq_true, ↓reduceIte] at haccept
    rw [Verdict.and_accept_iff, Verdict.and_accept_iff] at haccept
    unfold MaterializationRegistry.coverageVerdict at haccept
    split at haccept
    · assumption
    · split at haccept <;> simp at haccept

/-- An uncovered group is `unknown` under an incomplete registry
and `reject` under a declared-complete one, once the types
themselves are decided: missing grouped materialization is a
named unknown kind, not a silent per-link fallback. -/
theorem groupMaterializationVerdict_uncovered
    {src tgt : Boundary} {reg : MaterializationRegistry}
    {τ : Tau src tgt} {p : PortRef} {s : Term} {ts : List Term}
    (hs : src.portType p = some s)
    (hts : (τ.groupTargets p).mapM tgt.portType = some ts)
    (hne : ts ≠ [])
    (htyping : Typing.typeTermVerdict s = .accept ∧
      ∀ t ∈ ts, Typing.typeTermVerdict t = .accept)
    (hnotEq : ts.all (Term.beq s) = false)
    (hcover : reg.covers .target [s] ts = false) :
    τ.groupMaterializationVerdict reg p =
      if reg.complete then .reject else .unknown := by
  unfold groupMaterializationVerdict
  rw [hs, hts]
  simp only [List.isEmpty_iff, hne, ↓reduceIte, hnotEq]
  have hts' : allVerdict (ts.map Typing.typeTermVerdict) =
      .accept :=
    allVerdict_accept_iff.mpr (fun v hv => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
      exact htyping.2 t ht)
  rw [htyping.1, hts']
  unfold MaterializationRegistry.coverageVerdict
  rw [hcover]
  cases reg.complete <;> rfl

/-- A source port with no outgoing link does not accept the
grouped obligation: absence of a group is not discharge. -/
theorem groupMaterializationVerdict_no_links
    {src tgt : Boundary} {reg : MaterializationRegistry}
    {τ : Tau src tgt} {p : PortRef} {s : Term}
    (hs : src.portType p = some s)
    (hl : τ.groupTargets p = []) :
    τ.groupMaterializationVerdict reg p = .unknown := by
  unfold groupMaterializationVerdict
  rw [hs, hl]
  rfl

/-- Grouped materialization verdict of a correspondence: every
linked source port's group discharged together, and every
created port discharged as before. Dropped ports impose no
obligation here. This is a different obligation from the
per-link `materializationVerdict`; neither implies the other. -/
def groupedMaterializationVerdict {src tgt : Boundary}
    (reg : MaterializationRegistry) (τ : Tau src tgt) :
    Verdict :=
  allVerdict
    (((τ.links.map Prod.fst).dedup).map
        (τ.groupMaterializationVerdict reg) ++
      τ.created.map (τ.createdMaterializationVerdict reg))

theorem groupedMaterializationVerdict_accept_iff
    {src tgt : Boundary} {reg : MaterializationRegistry}
    {τ : Tau src tgt} :
    τ.groupedMaterializationVerdict reg = .accept ↔
      (∀ p, (∃ q, (p, q) ∈ τ.links) →
        τ.groupMaterializationVerdict reg p = .accept) ∧
      (∀ p ∈ τ.created,
        τ.createdMaterializationVerdict reg p = .accept) := by
  unfold groupedMaterializationVerdict
  rw [allVerdict_accept_iff]
  constructor
  · intro h
    refine ⟨fun p hp => h _ ?_, fun p hp => h _ ?_⟩
    · apply List.mem_append_left
      apply List.mem_map_of_mem
      rw [List.mem_dedup, List.mem_map]
      obtain ⟨q, hq⟩ := hp
      exact ⟨(p, q), hq, rfl⟩
    · exact List.mem_append_right _ (List.mem_map_of_mem hp)
  · rintro ⟨hgroups, hcreated⟩ v hv
    rw [List.mem_append] at hv
    rcases hv with hv | hv
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
      rw [List.mem_dedup, List.mem_map] at hp
      obtain ⟨⟨a, q⟩, hq, rfl⟩ := hp
      exact hgroups a ⟨q, hq⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
      exact hcreated p hp

/-- Boundary conversion verdict under the grouped obligation:
correspondence accounting and grouped materialization together. -/
def groupedBoundaryVerdict {src tgt : Boundary}
    (reg : MaterializationRegistry) (τ : Tau src tgt) :
    Verdict :=
  Verdict.and τ.correspondenceVerdict
    (τ.groupedMaterializationVerdict reg)

theorem groupedBoundaryVerdict_accept_iff
    {src tgt : Boundary} {reg : MaterializationRegistry}
    {τ : Tau src tgt} :
    τ.groupedBoundaryVerdict reg = .accept ↔
      τ.correspondenceVerdict = .accept ∧
        τ.groupedMaterializationVerdict reg = .accept :=
  Verdict.and_accept_iff

private theorem eq_singleton_of_nodup_mem {α : Type}
    {l : List α} {p : α} (hnd : l.Nodup) (hmem : p ∈ l)
    (hall : ∀ x ∈ l, x = p) : l = [p] := by
  cases l with
  | nil => simp at hmem
  | cons a l =>
    have ha : a = p := hall a (by simp)
    subst ha
    cases l with
    | nil => rfl
    | cons b l =>
      exfalso
      have hb : b = a := hall b (by simp)
      subst hb
      simp at hnd

/-- The identity correspondence groups each port with itself
alone, so the grouped obligation on identity is the per-link
one. -/
theorem groupTargets_id {b : Boundary} {p : PortRef}
    (hp : p ∈ b.ports) : (id b).groupTargets p = [p] := by
  apply eq_singleton_of_nodup_mem
  · unfold groupTargets id
    apply List.Nodup.map_on
    · intro x hx y hy _
      simp only [List.mem_filter, List.mem_dedup,
        List.mem_map] at hx hy
      obtain ⟨⟨a, -, rfl⟩, hxp⟩ := hx
      obtain ⟨⟨c, -, rfl⟩, hyp⟩ := hy
      simp at hxp hyp
      rw [hxp, hyp]
    · exact List.Nodup.filter _ (List.nodup_dedup _)
  · rw [mem_groupTargets_iff, mem_id_links]
    exact ⟨rfl, hp⟩
  · intro q hq
    rw [mem_groupTargets_iff, mem_id_links] at hq
    exact hq.1.symm

/-- Identity correspondence needs no materialization under the
grouped obligation either, provided every boundary type is a
ground type constructor. -/
theorem id_groupedBoundaryVerdict {b : Boundary}
    {reg : MaterializationRegistry}
    (htypes : ∀ p ∈ b.ports, ∃ t, b.portType p = some t ∧
      Typing.typeTermVerdict t = .accept) :
    (id b).groupedBoundaryVerdict reg = .accept := by
  rw [groupedBoundaryVerdict_accept_iff]
  refine ⟨id_correspondenceVerdict b, ?_⟩
  rw [groupedMaterializationVerdict_accept_iff]
  constructor
  · intro p hp
    obtain ⟨q, hq⟩ := hp
    rw [mem_id_links] at hq
    obtain ⟨rfl, hpports⟩ := hq
    obtain ⟨t, ht, htype⟩ := htypes p hpports
    refine groupMaterializationVerdict_castFree ht
      (ts := [t]) ?_ (by simp) ⟨htype, by simp [htype]⟩ ?_
    · rw [groupTargets_id hpports]
      simp [ht]
    · simp [Term.beq_refl]
  · intro p hp
    simp [id] at hp

end Tau

/-- Identity of the upstream unrealized conversion cast
(`BuiltinOps.td`): the cast a conversion inserts when no
materialization rebuilds the value. -/
def unrealizedCastId : CtorId :=
  ⟨"builtin", "unrealized_conversion_cast"⟩

/-- Cast-residue verdict of an operation list: any remaining
unrealized conversion cast rejects. Absence accepts only the
residue claim, not legality or well-formedness of the graph. -/
def castResidueVerdict (ops : List Operation) : Verdict :=
  if ops.any (fun op => op.decl == unrealizedCastId) then .reject
  else .accept

theorem castResidueVerdict_reject {ops : List Operation}
    {op : Operation} (hmem : op ∈ ops)
    (hdecl : op.decl = unrealizedCastId) :
    castResidueVerdict ops = .reject := by
  unfold castResidueVerdict
  have h : ops.any (fun op => op.decl == unrealizedCastId) =
      true :=
    List.any_eq_true.mpr ⟨op, hmem, by simp [hdecl]⟩
  simp [h]

theorem castResidueVerdict_accept_iff {ops : List Operation} :
    castResidueVerdict ops = .accept ↔
      ∀ op ∈ ops, op.decl ≠ unrealizedCastId := by
  unfold castResidueVerdict
  by_cases h : ops.any (fun op => op.decl == unrealizedCastId)
  · simp [h]
    rw [List.any_eq_true] at h
    obtain ⟨op, hmem, hdecl⟩ := h
    exact ⟨op, hmem, by simpa using hdecl⟩
  · simp only [Bool.not_eq_true] at h
    simp [h]
    intro op hmem hdecl
    have : ops.any (fun op => op.decl == unrealizedCastId) =
        true :=
      List.any_eq_true.mpr ⟨op, hmem, by simp [hdecl]⟩
    rw [h] at this
    simp at this

/-! Specification examples: precedence, unknown legality,
materialization coverage by registry completeness, and residue.
Boundaries carry placeholder ground type terms. -/

private def typeA : Term :=
  .ctor .type ⟨"example", "a"⟩ []

private def typeB : Term :=
  .ctor .type ⟨"example", "b"⟩ []

private def boundaryA : Boundary := ⟨[(0, typeA)], []⟩

private def boundaryB : Boundary := ⟨[(0, typeB)], []⟩

/-- An illegal dialect entry does not override a legal operation
entry, and an unregistered operation stays `unknown`. -/
example :
    (⟨[⟨.dialect "example", .illegal, none⟩,
        ⟨.op ⟨"example", "op"⟩, .legal, none⟩],
      "example"⟩ : LegalityRegistry).legalityVerdict
        (fun _ => .unknown) ⟨"example", "op"⟩ = .accept := by
  decide

example :
    (⟨[], "example"⟩ : LegalityRegistry).legalityVerdict
        (fun _ => .unknown) ⟨"example", "op"⟩ = .unknown := by
  decide

/-- A type-changing link with no registered materialization is
`unknown` under an incomplete registry and `reject` under a
complete one; a covering target materialization accepts. -/
example :
    (⟨[(⟨.input, 0⟩, ⟨.input, 0⟩)], [], [],
      "example"⟩ : Tau boundaryA boundaryB).boundaryVerdict
        ⟨[], false, "example"⟩ = .unknown := by
  simp [Tau.boundaryVerdict, Tau.correspondenceVerdict,
    Tau.materializationVerdict, Tau.linkMaterializationVerdict,
    Tau.createdMaterializationVerdict, Boundary.portType,
    boundaryA, boundaryB, typeA, typeB, Typing.typeTermVerdict,
    Term.isGround, allVerdict, Verdict.and,
    MaterializationRegistry.coverageVerdict,
    MaterializationRegistry.covers, Tau.linkVerdict,
    Tau.sourceVerdict, Tau.targetVerdict, Tau.sourceLinked,
    Tau.targetLinked, Boundary.ports, Term.beq, Term.beqList]

example :
    (⟨[(⟨.input, 0⟩, ⟨.input, 0⟩)], [], [],
      "example"⟩ : Tau boundaryA boundaryB).boundaryVerdict
        ⟨[], true, "example"⟩ = .reject := by
  simp [Tau.boundaryVerdict, Tau.correspondenceVerdict,
    Tau.materializationVerdict, Tau.linkMaterializationVerdict,
    Tau.createdMaterializationVerdict, Boundary.portType,
    boundaryA, boundaryB, typeA, typeB, Typing.typeTermVerdict,
    Term.isGround, allVerdict, Verdict.and,
    MaterializationRegistry.coverageVerdict,
    MaterializationRegistry.covers, Tau.linkVerdict,
    Tau.sourceVerdict, Tau.targetVerdict, Tau.sourceLinked,
    Tau.targetLinked, Boundary.ports, Term.beq, Term.beqList]

example :
    (⟨[(⟨.input, 0⟩, ⟨.input, 0⟩)], [], [],
      "example"⟩ : Tau boundaryA boundaryB).boundaryVerdict
        ⟨[⟨.target, [typeA], [typeB], "example"⟩], false,
          "example"⟩ = .accept := by
  simp [Tau.boundaryVerdict, Tau.correspondenceVerdict,
    Tau.materializationVerdict, Tau.linkMaterializationVerdict,
    Tau.createdMaterializationVerdict, Boundary.portType,
    boundaryA, boundaryB, typeA, typeB, Typing.typeTermVerdict,
    Term.isGround, allVerdict, Verdict.and,
    MaterializationRegistry.coverageVerdict,
    MaterializationRegistry.covers, Tau.linkVerdict,
    Tau.sourceVerdict, Tau.targetVerdict, Tau.sourceLinked,
    Tau.targetLinked, Boundary.ports, Term.beq, Term.beqList]

/-- A created port without a covering materialization does not
accept, even though correspondence accounting accepts it. -/
example :
    (⟨[], [], [⟨.input, 0⟩], "example"⟩ :
      Tau ⟨[], []⟩ boundaryA).boundaryVerdict
        ⟨[], false, "example"⟩ = .unknown := by
  simp [Tau.boundaryVerdict, Tau.correspondenceVerdict,
    Tau.materializationVerdict, Tau.linkMaterializationVerdict,
    Tau.createdMaterializationVerdict, Boundary.portType,
    boundaryA, boundaryB, typeA, typeB, Typing.typeTermVerdict,
    Term.isGround, allVerdict, Verdict.and,
    MaterializationRegistry.coverageVerdict,
    MaterializationRegistry.covers, Tau.linkVerdict,
    Tau.sourceVerdict, Tau.targetVerdict, Tau.sourceLinked,
    Tau.targetLinked, Boundary.ports, Term.beq, Term.beqList]

private def typeC : Term :=
  .ctor .type ⟨"example", "c"⟩ []

private def boundaryBC : Boundary :=
  ⟨[(0, typeB), (1, typeC)], []⟩

private def tauOneToTwo : Tau boundaryA boundaryBC :=
  ⟨[(⟨.input, 0⟩, ⟨.input, 0⟩),
    (⟨.input, 0⟩, ⟨.input, 1⟩)], [], [], "example"⟩

/-- A 1:N group is discharged by one materialization covering
the whole group. -/
example :
    tauOneToTwo.groupedBoundaryVerdict
        ⟨[⟨.target, [typeA], [typeB, typeC], "example"⟩],
          false, "example"⟩ = .accept := by
  simp [Tau.groupedBoundaryVerdict, Tau.boundaryVerdict,
    Tau.correspondenceVerdict, Tau.groupedMaterializationVerdict,
    Tau.materializationVerdict, Tau.groupMaterializationVerdict,
    Tau.groupTargets, Tau.linkMaterializationVerdict,
    Tau.createdMaterializationVerdict, Boundary.portType,
    boundaryA, boundaryBC, typeA, typeB, typeC,
    Typing.typeTermVerdict, Term.isGround, allVerdict,
    Verdict.and, MaterializationRegistry.coverageVerdict,
    MaterializationRegistry.covers, Tau.linkVerdict,
    Tau.sourceVerdict, Tau.targetVerdict, Tau.sourceLinked,
    Tau.targetLinked, Boundary.ports, Term.beq, Term.beqList,
    tauOneToTwo, List.range_succ]

/-- Per-link coverages discharge the per-link obligation but not
the grouped one: the two forms do not substitute. -/
example :
    tauOneToTwo.boundaryVerdict
        ⟨[⟨.target, [typeA], [typeB], "example"⟩,
          ⟨.target, [typeA], [typeC], "example"⟩],
          false, "example"⟩ = .accept ∧
    tauOneToTwo.groupedBoundaryVerdict
        ⟨[⟨.target, [typeA], [typeB], "example"⟩,
          ⟨.target, [typeA], [typeC], "example"⟩],
          false, "example"⟩ = .unknown := by
  simp [Tau.groupedBoundaryVerdict, Tau.boundaryVerdict,
    Tau.correspondenceVerdict, Tau.groupedMaterializationVerdict,
    Tau.materializationVerdict, Tau.groupMaterializationVerdict,
    Tau.groupTargets, Tau.linkMaterializationVerdict,
    Tau.createdMaterializationVerdict, Boundary.portType,
    boundaryA, boundaryBC, typeA, typeB, typeC,
    Typing.typeTermVerdict, Term.isGround, allVerdict,
    Verdict.and, MaterializationRegistry.coverageVerdict,
    MaterializationRegistry.covers, Tau.linkVerdict,
    Tau.sourceVerdict, Tau.targetVerdict, Tau.sourceLinked,
    Tau.targetLinked, Boundary.ports, Term.beq, Term.beqList,
    tauOneToTwo, List.range_succ]

/-- Covering a proper part of the group discharges nothing:
`unknown` while the registry may be incomplete, `reject` once
it is declared complete. -/
example :
    tauOneToTwo.groupedBoundaryVerdict
        ⟨[⟨.target, [typeA], [typeB], "example"⟩],
          false, "example"⟩ = .unknown ∧
    tauOneToTwo.groupedBoundaryVerdict
        ⟨[⟨.target, [typeA], [typeB], "example"⟩],
          true, "example"⟩ = .reject := by
  simp [Tau.groupedBoundaryVerdict, Tau.boundaryVerdict,
    Tau.correspondenceVerdict, Tau.groupedMaterializationVerdict,
    Tau.materializationVerdict, Tau.groupMaterializationVerdict,
    Tau.groupTargets, Tau.linkMaterializationVerdict,
    Tau.createdMaterializationVerdict, Boundary.portType,
    boundaryA, boundaryBC, typeA, typeB, typeC,
    Typing.typeTermVerdict, Term.isGround, allVerdict,
    Verdict.and, MaterializationRegistry.coverageVerdict,
    MaterializationRegistry.covers, Tau.linkVerdict,
    Tau.sourceVerdict, Tau.targetVerdict, Tau.sourceLinked,
    Tau.targetLinked, Boundary.ports, Term.beq, Term.beqList,
    tauOneToTwo, List.range_succ]

#print axioms Tau.groupMaterializationVerdict_accept_covers
#print axioms Tau.groupMaterializationVerdict_uncovered
#print axioms Tau.groupedMaterializationVerdict_accept_iff
#print axioms LegalityRegistry.legalityVerdict_unregistered
#print axioms LegalityRegistry.legalityVerdict_op_precedence
#print axioms LegalityRegistry.legalityVerdict_conflict
#print axioms LegalityRegistry.recursiveVerdict_no_claim
#print axioms MaterializationRegistry.coverageVerdict_missing_incomplete
#print axioms Tau.materializationVerdict_accept_iff
#print axioms Tau.id_boundaryVerdict
#print axioms castResidueVerdict_accept_iff

end Essence
