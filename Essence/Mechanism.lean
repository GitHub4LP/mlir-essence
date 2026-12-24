import Essence.Schema

/-!
# Mechanism summaries

A mechanism summary records trait, interface, effect, and speculatability
claims about a declaration. It is a separate result from the principal
formula in `OpSchema`: neither borrows exactness from the other, and a
summary is never a schema field.

Upstream declarations are axiomatic inputs here (see `spec/REQUIREMENTS.md`):
claims carry provenance and a three-valued verdict, and the kernel proves
only how verdicts compose. Interface structure follows the official
taxonomy cited in `research/MECHANISMS.md`; method bodies remain opaque.
-/

namespace Essence

/-- The four official interface kinds. -/
inductive InterfaceKind where
  | op
  | type
  | attr
  | dialect
deriving DecidableEq, Repr

/-- Interface identity is dialect-qualified: bare names collide across
dialects and are never identities. -/
structure InterfaceId where
  kind : InterfaceKind
  id : CtorId
deriving DecidableEq, Repr

/-- How an interface implementation reaches an entity. Registration is an
environment fact, so the source is part of the claim. -/
inductive RegistrationSource where
  | declared
  | attached
  | promised
  | dialectFallback
deriving DecidableEq, Repr

/-- An interface claim separates three questions that upstream tooling
often conflates: membership (the entity implements the interface),
capability (the method is usable for this instance), and checking (the
interface verifier applies). Each is independently three-valued. -/
structure InterfaceClaim where
  interface : InterfaceId
  source : RegistrationSource
  membership : Verdict
  capability : Verdict
  checking : Verdict
  provenance : String
deriving Repr

namespace InterfaceClaim

/-- Normalize a claim to what its registration source can support.
Externally attached and dialect-fallback implementations do not bring
interface verification, and their method bodies are not declaration
data, so checking and capability are at best unknown for them; a
promised interface is unfulfilled until registered, so membership and
capability are at best unknown. Only a declared implementation with a
registered contract can support accepted capability or checking.
Normalization only weakens verdicts, never strengthens. -/
def normalize (c : InterfaceClaim) : InterfaceClaim :=
  match c.source with
  | .attached | .dialectFallback =>
      { c with
        checking := if c.checking = .accept then .unknown else c.checking
        capability :=
          if c.capability = .accept then .unknown else c.capability }
  | .promised =>
      { c with
        membership :=
          if c.membership = .accept then .unknown else c.membership
        capability :=
          if c.capability = .accept then .unknown else c.capability }
  | .declared => c

theorem normalize_attached_checking_ne_accept {c : InterfaceClaim}
    (h : c.source = .attached) : (normalize c).checking ≠ .accept := by
  unfold normalize
  rw [h]
  by_cases hc : c.checking = .accept <;> simp [hc]

theorem normalize_attached_capability_ne_accept {c : InterfaceClaim}
    (h : c.source = .attached) : (normalize c).capability ≠ .accept := by
  unfold normalize
  rw [h]
  by_cases hc : c.capability = .accept <;> simp [hc]

theorem normalize_promised_capability_ne_accept {c : InterfaceClaim}
    (h : c.source = .promised) : (normalize c).capability ≠ .accept := by
  unfold normalize
  rw [h]
  by_cases hc : c.capability = .accept <;> simp [hc]

theorem normalize_fallback_checking_ne_accept {c : InterfaceClaim}
    (h : c.source = .dialectFallback) : (normalize c).checking ≠ .accept := by
  unfold normalize
  rw [h]
  by_cases hc : c.checking = .accept <;> simp [hc]

theorem normalize_promised_membership_ne_accept {c : InterfaceClaim}
    (h : c.source = .promised) : (normalize c).membership ≠ .accept := by
  unfold normalize
  rw [h]
  by_cases hc : c.membership = .accept <;> simp [hc]

end InterfaceClaim

/-- A trait claim: static, instance-independent marking. Per-instance or
cross-entity queries belong to interface claims, not traits. -/
structure TraitClaim where
  id : CtorId
  verdict : Verdict
  provenance : String
deriving DecidableEq, Repr

/-- Memory-effect kinds. Speculatability is orthogonal and recorded
separately; absence of memory effects does not imply absence of UB. -/
inductive EffectKind where
  | allocate
  | free
  | read
  | write
deriving DecidableEq, Repr

inductive EffectRange where
  | partialEffect
  | fullEffect
deriving DecidableEq, Repr

structure Effect where
  kind : EffectKind
  resource : CtorId
  stage : Int
  effectRange : EffectRange
deriving DecidableEq, Repr

/-- An effect summary is either a known list (possibly empty) or unknown.
Unknown effects are distinct from no effects and never collapse to the
empty list. -/
inductive EffectSummary where
  | known (effects : List Effect)
  | unknown (reason : String)
deriving DecidableEq, Repr

namespace EffectSummary

/-- Verdict for "no memory effect": only a known empty list accepts. -/
def noMemoryEffect : EffectSummary → Verdict
  | .known [] => .accept
  | .known (_ :: _) => .reject
  | .unknown _ => .unknown

theorem noMemoryEffect_unknown {reason : String} :
    noMemoryEffect (.unknown reason) = .unknown := rfl

theorem noMemoryEffect_accept_iff {s : EffectSummary} :
    noMemoryEffect s = .accept ↔ s = .known [] := by
  cases s with
  | known effects => cases effects <;> simp [noMemoryEffect]
  | unknown reason => simp [noMemoryEffect]

/-- Merge two effect contributions. Known lists concatenate; an unknown
contribution absorbs, because the union with an unmodeled effect set is
unmodeled. -/
def merge : EffectSummary → EffectSummary → EffectSummary
  | .known a, .known b => .known (a ++ b)
  | .unknown r, _ => .unknown r
  | _, .unknown r => .unknown r

theorem merge_unknown_left {r : String} {s : EffectSummary} :
    merge (.unknown r) s = .unknown r := by cases s <;> rfl

theorem merge_known_nil {effects : List Effect} :
    merge (.known []) (.known effects) = .known effects := rfl

/-- Merged effects accept no-memory-effect only when both contributions
are known empty: one unknown contribution is enough to block purity. -/
theorem merge_noMemoryEffect_accept_iff {a b : EffectSummary} :
    (merge a b).noMemoryEffect = .accept ↔
      a = .known [] ∧ b = .known [] := by
  cases a with
  | unknown r => simp [merge, noMemoryEffect]
  | known ea =>
      cases b with
      | unknown r => cases ea <;> simp [merge, noMemoryEffect]
      | known eb =>
          cases ea with
          | nil => cases eb <;> simp [merge, noMemoryEffect]
          | cons e ea => simp [merge, noMemoryEffect]

end EffectSummary

/-- A per-value effect: an effect attached by an ODS argument/result
decorator (`Arg<..., [MemRead]>`, `SideEffectInterfaceBase.td` at the
pinned snapshot) to one declared slot. `channel` distinguishes operand, result, and attribute slots;
`slot` is the declared slot
index within that channel, so a variadic slot's effect covers the
slot, not one instance element. Declared slot channel a decorator attaches to. Attribute
arguments carry decorators too (`Arg<SymbolRefAttr, "", [MemRead]>`
in `MLProgramOps.td` at the pinned snapshot): the effect is on the
referenced value, recorded against the attribute slot. -/
inductive SlotChannel where
  | operand
  | result
  | attribute
deriving DecidableEq, Repr

structure ValueEffect where
  channel : SlotChannel
  slot : Nat
  effect : Effect
deriving DecidableEq, Repr

/-- The mechanism summary of a declaration: trait and interface claims,
effect summary, per-value decorator effects, and speculatability. Kept
apart from `OpSchema` so that principal-formula exactness and mechanism
exactness are judged separately. `valueEffects` records definite
per-slot contributions; it does not by itself determine the total
`effects`, which may stay unknown when no declaration bounds the
remaining effect channels. -/
structure MechanismSummary where
  traits : List TraitClaim
  interfaces : List InterfaceClaim
  effects : EffectSummary
  speculatable : Verdict
  valueEffects : List ValueEffect := []
deriving Repr

namespace MechanismSummary

/-- Trait verdict by identity: the consensus of every claim recorded
for that identity. Several declaration channels can claim the same
trait (directly, through a trait list, or through a contract), so a
first-match query would let list order decide between an `accept` and
a `reject`. Absence from the summary is unknown, not rejection:
registration state may add claims the summary does not record. -/
def traitVerdict (s : MechanismSummary) (id : CtorId) : Verdict :=
  Verdict.consensus
    ((s.traits.filter (fun t => t.id == id)).map TraitClaim.verdict)

theorem traitVerdict_accept_iff {s : MechanismSummary} {id : CtorId} :
    s.traitVerdict id = .accept ↔
      (∃ t ∈ s.traits, t.id = id ∧ t.verdict = .accept) ∧
      ∀ t ∈ s.traits, t.id = id → t.verdict ≠ .reject := by
  unfold traitVerdict
  rw [Verdict.consensus_accept_iff]
  constructor
  · rintro ⟨hmem, hno⟩
    rw [List.mem_map] at hmem
    obtain ⟨t, ht, hv⟩ := hmem
    rw [List.mem_filter] at ht
    refine ⟨⟨t, ht.1, by simpa using ht.2, hv⟩, ?_⟩
    intro t ht hid hv
    apply hno
    rw [List.mem_map]
    exact ⟨t, List.mem_filter.mpr ⟨ht, by simp [hid]⟩, hv⟩
  · rintro ⟨⟨t, ht, hid, hv⟩, hno⟩
    constructor
    · rw [List.mem_map]
      exact ⟨t, List.mem_filter.mpr ⟨ht, by simp [hid]⟩, hv⟩
    · intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨t, ht, hv⟩ := hmem
      rw [List.mem_filter] at ht
      exact hno t ht.1 (by simpa using ht.2) hv

theorem traitVerdict_reject_iff {s : MechanismSummary} {id : CtorId} :
    s.traitVerdict id = .reject ↔
      (∃ t ∈ s.traits, t.id = id ∧ t.verdict = .reject) ∧
      ∀ t ∈ s.traits, t.id = id → t.verdict ≠ .accept := by
  unfold traitVerdict
  rw [Verdict.consensus_reject_iff]
  constructor
  · rintro ⟨hmem, hno⟩
    rw [List.mem_map] at hmem
    obtain ⟨t, ht, hv⟩ := hmem
    rw [List.mem_filter] at ht
    refine ⟨⟨t, ht.1, by simpa using ht.2, hv⟩, ?_⟩
    intro t ht hid hv
    apply hno
    rw [List.mem_map]
    exact ⟨t, List.mem_filter.mpr ⟨ht, by simp [hid]⟩, hv⟩
  · rintro ⟨⟨t, ht, hid, hv⟩, hno⟩
    constructor
    · rw [List.mem_map]
      exact ⟨t, List.mem_filter.mpr ⟨ht, by simp [hid]⟩, hv⟩
    · intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨t, ht, hv⟩ := hmem
      rw [List.mem_filter] at ht
      exact hno t ht.1 (by simpa using ht.2) hv

/-- The three interface questions for one identity, each the consensus
of the corresponding component over every claim for that identity,
after each claim is normalized to its registration source. Source and
provenance stay with the individual claims in the summary; a combined
verdict asserts no single source. -/
structure InterfaceVerdicts where
  membership : Verdict
  capability : Verdict
  checking : Verdict
deriving DecidableEq, Repr

/-- Interface verdicts by identity. Absence is `none`, which callers
must read as unknown membership. Duplicate claims arise when several
channels declare the same interface (a static effect list and an
interface trait, say); consensus keeps a component decided by one
channel from being erased by another channel's `unknown`, and a
component claimed both ways is `unknown`, never first-match. -/
def interfaceVerdicts (s : MechanismSummary) (id : InterfaceId) :
    Option InterfaceVerdicts :=
  match s.interfaces.filter (fun c => c.interface == id) with
  | [] => none
  | claims => some
      { membership := Verdict.consensus
          (claims.map (fun c => c.normalize.membership))
        capability := Verdict.consensus
          (claims.map (fun c => c.normalize.capability))
        checking := Verdict.consensus
          (claims.map (fun c => c.normalize.checking)) }

/-- Accepted checking is established by some normalized claim and
contradicted by none: normalization is applied before consensus, so an
attached or fallback claim cannot supply it. -/
theorem interfaceVerdicts_checking_accept {s : MechanismSummary}
    {id : InterfaceId} {v : InterfaceVerdicts}
    (h : s.interfaceVerdicts id = some v) (hc : v.checking = .accept) :
    (∃ c ∈ s.interfaces, c.interface = id ∧
      c.normalize.checking = .accept) ∧
    ∀ c ∈ s.interfaces, c.interface = id →
      c.normalize.checking ≠ .reject := by
  unfold interfaceVerdicts at h
  cases hclaims : s.interfaces.filter (fun c => c.interface == id) with
  | nil => simp [hclaims] at h
  | cons c₀ claims =>
      simp only [hclaims, Option.some.injEq] at h
      subst h
      rw [Verdict.consensus_accept_iff] at hc
      simp only [List.mem_map] at hc
      obtain ⟨⟨c, hc_mem, hc_acc⟩, hc_no⟩ := hc
      have hmem : ∀ c ∈ c₀ :: claims,
          c ∈ s.interfaces ∧ c.interface = id := by
        intro c hc
        have : c ∈ s.interfaces.filter (fun c => c.interface == id) := by
          rw [hclaims]; exact hc
        simp only [List.mem_filter] at this
        exact ⟨this.1, by simpa using this.2⟩
      refine ⟨⟨c, (hmem c hc_mem).1, (hmem c hc_mem).2, hc_acc⟩,
        fun c hc hid hrej => hc_no ?_⟩
      refine ⟨c, ?_, hrej⟩
      have : c ∈ s.interfaces.filter (fun c => c.interface == id) :=
        List.mem_filter.mpr ⟨hc, by simp [hid]⟩
      rw [hclaims] at this
      exact this

/-- Purity is a conjunction: speculatable and no memory effect. Either
conjunct unknown makes purity at best unknown; neither is implied by the
other. -/
def pureVerdict (s : MechanismSummary) : Verdict :=
  Verdict.and s.speculatable s.effects.noMemoryEffect

theorem pureVerdict_accept_iff {s : MechanismSummary} :
    pureVerdict s = .accept ↔
      s.speculatable = .accept ∧ s.effects = .known [] := by
  unfold pureVerdict
  rw [Verdict.and_accept_iff, EffectSummary.noMemoryEffect_accept_iff]

/-- Unknown effects can never yield accepted purity, however speculatable
the op is declared to be. -/
theorem pureVerdict_unknown_effects_ne_accept {s : MechanismSummary}
    {reason : String} (h : s.effects = .unknown reason) :
    pureVerdict s ≠ .accept := by
  intro hacc
  rw [pureVerdict_accept_iff, h] at hacc
  cases hacc.2

/-- Recorded per-slot decorator effects for one declared slot. -/
def slotEffects (s : MechanismSummary) (channel : SlotChannel)
    (slot : Nat) : List Effect :=
  (s.valueEffects.filter
    (fun ve => ve.channel == channel && ve.slot == slot)).map
    ValueEffect.effect

/-- Verdict for "this slot carries an effect of this kind". A recorded
decorator effect accepts even when the total effect summary is
unknown: presence is definite. Absence rejects only when the total
summary is known and no decorator records the kind on the slot;
otherwise absence is unknown, never inferred from an unbounded
summary. -/
def slotEffectVerdict (s : MechanismSummary) (channel : SlotChannel)
    (slot : Nat) (kind : EffectKind) : Verdict :=
  if (s.slotEffects channel slot).any (fun e => e.kind == kind) then
    .accept
  else
    match s.effects with
    | .known _ => .reject
    | .unknown _ => .unknown

theorem slotEffectVerdict_accept_of_mem {s : MechanismSummary}
    {channel : SlotChannel} {slot : Nat} {e : Effect}
    (h : ⟨channel, slot, e⟩ ∈ s.valueEffects) :
    s.slotEffectVerdict channel slot e.kind = .accept := by
  unfold slotEffectVerdict
  have hmem : e ∈ s.slotEffects channel slot := by
    unfold slotEffects
    exact List.mem_map.mpr ⟨⟨channel, slot, e⟩,
      List.mem_filter.mpr ⟨h, by simp⟩, rfl⟩
  have : (s.slotEffects channel slot).any
      (fun x => x.kind == e.kind) = true :=
    List.any_eq_true.mpr ⟨e, hmem, by simp⟩
  rw [if_pos this]

theorem slotEffectVerdict_unknown_of_unknown_effects
    {s : MechanismSummary} {channel : SlotChannel} {slot : Nat}
    {kind : EffectKind} {reason : String}
    (h : s.effects = .unknown reason)
    (habs : ¬ (s.slotEffects channel slot).any
      (fun e => e.kind == kind)) :
    s.slotEffectVerdict channel slot kind = .unknown := by
  unfold slotEffectVerdict
  rw [if_neg (by simpa using habs), h]

/-- A recorded decorator effect blocks accepted purity through the
total summary only when interpretation merged it there; the per-slot
record alone does not manufacture a total. The merge obligation is
stated in `Essence.Interpret`. -/
theorem slotEffectVerdict_reject_of_known_absent
    {s : MechanismSummary} {channel : SlotChannel} {slot : Nat}
    {kind : EffectKind} {effects : List Effect}
    (h : s.effects = .known effects)
    (habs : ¬ (s.slotEffects channel slot).any
      (fun e => e.kind == kind)) :
    s.slotEffectVerdict channel slot kind = .reject := by
  unfold slotEffectVerdict
  rw [if_neg (by simpa using habs), h]

end MechanismSummary

/-- Membership does not imply capability or checking: a claim can accept
membership while both other questions remain unknown. -/
example : ∃ c : InterfaceClaim,
    c.membership = .accept ∧ c.capability = .unknown ∧
    c.checking = .unknown :=
  ⟨{ interface := ⟨.op, ⟨"example", "ExampleInterface"⟩⟩
     source := .declared
     membership := .accept
     capability := .unknown
     checking := .unknown
     provenance := "example" }, rfl, rfl, rfl⟩

/-! Specification examples: duplicate claims combine by consensus. -/

private def duplicateTraitSummary (a b : Verdict) : MechanismSummary where
  traits := [⟨⟨"ods", "Terminator"⟩, a, "channel-a"⟩,
    ⟨⟨"ods", "Terminator"⟩, b, "channel-b"⟩]
  interfaces := []
  effects := .unknown "example"
  speculatable := .unknown

/-- A decided claim is not erased by an undecided duplicate, in either
order. -/
example : (duplicateTraitSummary .accept .unknown).traitVerdict
    ⟨"ods", "Terminator"⟩ = .accept := by
  simp [MechanismSummary.traitVerdict, Verdict.consensus,
    duplicateTraitSummary]
example : (duplicateTraitSummary .unknown .reject).traitVerdict
    ⟨"ods", "Terminator"⟩ = .reject := by
  simp [MechanismSummary.traitVerdict, Verdict.consensus,
    duplicateTraitSummary]

/-- Conflicting duplicates are unknown in either order: list position
never decides a trait question. -/
example : (duplicateTraitSummary .accept .reject).traitVerdict
    ⟨"ods", "Terminator"⟩ = .unknown := by
  simp [MechanismSummary.traitVerdict, Verdict.consensus,
    duplicateTraitSummary]
example : (duplicateTraitSummary .reject .accept).traitVerdict
    ⟨"ods", "Terminator"⟩ = .unknown := by
  simp [MechanismSummary.traitVerdict, Verdict.consensus,
    duplicateTraitSummary]

/-- Interface components decided by different channels combine, while
a component no channel decides stays unknown. -/
example :
    let s : MechanismSummary :=
      { traits := []
        interfaces :=
          [⟨⟨.op, ⟨"mlir", "MemoryEffectOpInterface"⟩⟩, .declared,
            .accept, .accept, .unknown, "static-effects"⟩,
           ⟨⟨.op, ⟨"mlir", "MemoryEffectOpInterface"⟩⟩, .declared,
            .accept, .unknown, .accept, "interface-trait"⟩]
        effects := .unknown "example"
        speculatable := .unknown }
    s.interfaceVerdicts ⟨.op, ⟨"mlir", "MemoryEffectOpInterface"⟩⟩ =
      some ⟨.accept, .accept, .accept⟩ := by
  simp [MechanismSummary.interfaceVerdicts, Verdict.consensus,
    InterfaceClaim.normalize]

#print axioms InterfaceClaim.normalize_fallback_checking_ne_accept
#print axioms MechanismSummary.traitVerdict_accept_iff
#print axioms MechanismSummary.traitVerdict_reject_iff
#print axioms MechanismSummary.interfaceVerdicts_checking_accept
#print axioms EffectSummary.noMemoryEffect_accept_iff
#print axioms MechanismSummary.pureVerdict_accept_iff
#print axioms MechanismSummary.pureVerdict_unknown_effects_ne_accept

/-- A mechanism summary bound to a declaration identity. The binding is by
identity, not by embedding the summary in the schema: the two results keep
separate exactness and separate provenance. -/
structure SummaryEntry where
  declaration : CtorId
  summary : MechanismSummary
  provenance : String
deriving Repr

/-- Registry of mechanism summaries, indexed by declaration identity.
Registration state is an environment fact; absence of an entry is a
structural unknown, never evidence that a trait, interface, or effect is
absent. -/
structure SummaryRegistry where
  entries : List SummaryEntry
deriving Repr

namespace SummaryRegistry

def lookup (reg : SummaryRegistry) (id : CtorId) : Option SummaryEntry :=
  reg.entries.find? (fun e => e.declaration == id)

theorem lookup_sound {reg : SummaryRegistry} {id : CtorId} {e : SummaryEntry}
    (h : reg.lookup id = some e) :
    e.declaration = id ∧ e ∈ reg.entries := by
  unfold lookup at h
  exact ⟨by simpa using List.find?_some h, List.mem_of_find?_eq_some h⟩

theorem lookup_none_not_mem {reg : SummaryRegistry} {id : CtorId}
    (h : reg.lookup id = none) :
    ∀ e ∈ reg.entries, e.declaration ≠ id := by
  intro e he hid
  unfold lookup at h
  rw [List.find?_eq_none] at h
  exact h e he (by simp [hid])

/-- Duplicate identities make the registry ambiguous: lookup would silently
prefer one summary over another, so uniqueness is a stated judgment. -/
def uniqueVerdict (reg : SummaryRegistry) : Verdict :=
  if (reg.entries.map SummaryEntry.declaration).Nodup then .accept else .reject

theorem uniqueVerdict_accept_iff {reg : SummaryRegistry} :
    reg.uniqueVerdict = .accept ↔
      (reg.entries.map SummaryEntry.declaration).Nodup := by
  unfold uniqueVerdict
  split <;> simp_all

end SummaryRegistry

/-- Declaration environment together with its mechanism summaries. A query
needs both: a summary without its declaration, or a declaration without
its summary, decides nothing. -/
structure DeclarationContext where
  environment : Environment
  summaries : SummaryRegistry
deriving Repr

namespace DeclarationContext

/-- The summary for a declared identity, when both the declaration and a
summary entry are present. -/
def summary? (ctx : DeclarationContext) (id : CtorId) :
    Option MechanismSummary :=
  match ctx.environment.lookup id, ctx.summaries.lookup id with
  | some _, some e => some e.summary
  | _, _ => none

theorem summary?_some {ctx : DeclarationContext} {id : CtorId}
    {s : MechanismSummary} (h : ctx.summary? id = some s) :
    (∃ d, ctx.environment.lookup id = some d) ∧
    ∃ e, ctx.summaries.lookup id = some e ∧ e.summary = s := by
  unfold summary? at h
  cases hd : ctx.environment.lookup id with
  | none => simp [hd] at h
  | some d =>
      cases he : ctx.summaries.lookup id with
      | none => simp [hd, he] at h
      | some e =>
          simp [hd, he] at h
          exact ⟨⟨d, rfl⟩, e, rfl, h⟩

/-- Trait query in context. Missing declaration or missing summary is
unknown, not rejection. -/
def traitVerdict (ctx : DeclarationContext) (id trait : CtorId) : Verdict :=
  match ctx.summary? id with
  | some s => s.traitVerdict trait
  | none => .unknown

/-- Purity query in context, with the same missing-summary discipline. -/
def pureVerdict (ctx : DeclarationContext) (id : CtorId) : Verdict :=
  match ctx.summary? id with
  | some s => s.pureVerdict
  | none => .unknown

theorem traitVerdict_missing_summary {ctx : DeclarationContext}
    {id trait : CtorId} (h : ctx.summary? id = none) :
    ctx.traitVerdict id trait = .unknown := by
  unfold traitVerdict
  rw [h]

theorem pureVerdict_missing_summary {ctx : DeclarationContext}
    {id : CtorId} (h : ctx.summary? id = none) :
    ctx.pureVerdict id = .unknown := by
  unfold pureVerdict
  rw [h]

/-- Accepted purity in context requires a present declaration, a present
summary, speculatability, and a known empty effect list. -/
theorem pureVerdict_accept {ctx : DeclarationContext} {id : CtorId}
    (h : ctx.pureVerdict id = .accept) :
    (∃ d, ctx.environment.lookup id = some d) ∧
    ∃ s, ctx.summary? id = some s ∧ s.speculatable = .accept ∧
      s.effects = .known [] := by
  unfold pureVerdict at h
  cases hs : ctx.summary? id with
  | none => simp [hs] at h
  | some s =>
      rw [hs] at h
      rw [MechanismSummary.pureVerdict_accept_iff] at h
      exact ⟨(summary?_some hs).1, s, rfl, h.1, h.2⟩

/-- Well-formedness of the context itself: declaration and summary
identities are each unique. Queries above resolve by first match, so a
context that fails this judgment must not be queried for conclusions. -/
def wellFormedVerdict (ctx : DeclarationContext) : Verdict :=
  Verdict.and
    (if (ctx.environment.declarations.map Declaration.id).Nodup
     then .accept else .reject)
    ctx.summaries.uniqueVerdict

theorem wellFormedVerdict_accept_iff {ctx : DeclarationContext} :
    ctx.wellFormedVerdict = .accept ↔
      (ctx.environment.declarations.map Declaration.id).Nodup ∧
      (ctx.summaries.entries.map SummaryEntry.declaration).Nodup := by
  unfold wellFormedVerdict SummaryRegistry.uniqueVerdict
  rw [Verdict.and_accept_iff]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · split at h1 <;> simp_all
    · split at h2 <;> simp_all
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

end DeclarationContext

#print axioms SummaryRegistry.lookup_sound
#print axioms DeclarationContext.summary?_some
#print axioms DeclarationContext.pureVerdict_accept
#print axioms DeclarationContext.wellFormedVerdict_accept_iff

end Essence
