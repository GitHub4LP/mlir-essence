import Essence.Mechanism

/-!
# External-model registration laws

Upstream, an interface implementation can be attached to an
entity outside its defining dialect, a dialect can provide a
fallback model queried only when an operation does not provide
the interface itself, and a promised interface declares that an
external model must eventually be provided (`Interfaces.md`,
pinned snapshot in `research/PROVENANCE.md`). Registration is
per context: other contexts do not see the interface unless it
is registered there. Upstream also records that externally
applying an interface one does not own risks diverging
implementations; that ownership question is judged separately
here and never folded into membership.

This module is the registration judgment layer over
`InterfaceClaim` (`Essence/Mechanism.lean`), before any query
engine:

- a registration binds a claim to an entity, a context, and a
  registrant. Resolution for one entity, interface, and context
  considers only registrations for exactly that triple:
  registering elsewhere — another entity, another interface,
  another context — does not change the verdicts. That is the
  non-interference law open registration owes.
- tiers resolve by specificity, as upstream fallback is queried
  only when the entity does not provide the interface: declared
  claims decide before attached ones, attached before dialect
  fallback, and a promise decides nothing by itself. Within the
  deciding tier, claims combine by consensus, so conflicting
  registrations are `unknown` in either order and registration
  order never wins.
- normalization still applies within every tier: attached and
  fallback claims cannot supply accepted capability or checking,
  however many of them are registered. External registration
  therefore cannot borrow the checking a declared implementation
  with a registered contract would bring, and cannot manufacture
  capability for an instance.
- a promise is an obligation, not a claim: unfulfilled, it is
  `unknown` — neither satisfied nor violated — and it is
  discharged only by a declared or attached registration whose
  membership accepts. A fallback registration does not discharge
  a promise, since fallback is what applies when no model was
  provided for the entity.
- ownership is a separate verdict: a registration by a party
  owning neither the entity's dialect nor the interface's
  dialect is `unknown`, recorded rather than silently accepted
  or used to reject membership upstream would grant.
- absence of any registration is `unknown` membership, never
  rejection: the interface may be registered in a context this
  judgment does not see.
-/

namespace Essence

/-- One external-model registration: a claim bound to the entity
it is attached to, the context it is visible in, and the party
registering it. The claim carries its own source, so declared,
attached, fallback, and promised registrations share one
environment form while keeping distinct resolution tiers. -/
structure Registration where
  entity : CtorId
  context : String
  registrant : String
  claim : InterfaceClaim
deriving Repr

/-- A registration environment: the environment fact against
which interface queries resolve. -/
structure RegistrationEnv where
  registrations : List Registration
  provenance : String
deriving Repr

namespace RegistrationEnv

/-- Registrations for exactly this entity, interface, and
context. Anything else is invisible to the query. -/
def matching (env : RegistrationEnv) (entity : CtorId)
    (interface : InterfaceId) (context : String) :
    List Registration :=
  env.registrations.filter (fun r =>
    r.entity == entity && r.claim.interface == interface &&
      r.context == context)

/-- Registrations in the deciding tier for a query: declared
claims if any match, else attached, else dialect fallback.
Promises never decide. Empty when nothing but promises (or
nothing at all) matches. -/
def deciding (env : RegistrationEnv) (entity : CtorId)
    (interface : InterfaceId) (context : String) :
    List Registration :=
  let ms := (env.matching entity interface context).filter
    (fun r => r.claim.source != .promised)
  if ms.any (fun r => r.claim.source == .declared) then
    ms.filter (fun r => r.claim.source == .declared)
  else if ms.any (fun r => r.claim.source == .attached) then
    ms.filter (fun r => r.claim.source == .attached)
  else
    ms.filter (fun r => r.claim.source == .dialectFallback)

theorem mem_deciding {env : RegistrationEnv} {entity : CtorId}
    {interface : InterfaceId} {context : String}
    {r : Registration}
    (h : r ∈ env.deciding entity interface context) :
    r ∈ env.matching entity interface context ∧
      r.claim.source ≠ .promised := by
  unfold deciding at h
  by_cases h1 : ((env.matching entity interface context).filter
      (fun r => r.claim.source != .promised)).any
      (fun r => r.claim.source == .declared) = true
  · rw [ite_eq_left h1, List.mem_filter, List.mem_filter] at h
    exact ⟨h.1.1, by simpa using h.1.2⟩
  · rw [ite_eq_right h1] at h
    by_cases h2 : ((env.matching entity interface context).filter
        (fun r => r.claim.source != .promised)).any
        (fun r => r.claim.source == .attached) = true
    · rw [ite_eq_left h2, List.mem_filter, List.mem_filter] at h
      exact ⟨h.1.1, by simpa using h.1.2⟩
    · rw [ite_eq_right h2, List.mem_filter, List.mem_filter] at h
      exact ⟨h.1.1, by simpa using h.1.2⟩

/-- Interface verdicts resolved from the registration
environment. `none` means no deciding registration matches:
membership is unknown, not rejected. Components are consensus
over normalized claims in the deciding tier. -/
def verdicts (env : RegistrationEnv) (entity : CtorId)
    (interface : InterfaceId) (context : String) :
    Option MechanismSummary.InterfaceVerdicts :=
  match env.deciding entity interface context with
  | [] => none
  | rs => some
      { membership := Verdict.consensus
          (rs.map (fun r => r.claim.normalize.membership))
        capability := Verdict.consensus
          (rs.map (fun r => r.claim.normalize.capability))
        checking := Verdict.consensus
          (rs.map (fun r => r.claim.normalize.checking)) }

theorem verdicts_none_of_no_deciding {env : RegistrationEnv}
    {entity : CtorId} {interface : InterfaceId}
    {context : String}
    (h : env.deciding entity interface context = []) :
    env.verdicts entity interface context = none := by
  simp [verdicts, h]

/-- Non-interference: registering a claim for a different
entity, a different interface, or a different context does not
change the verdicts of a query. Open registration cannot reach
across its binding. -/
theorem verdicts_register_elsewhere {env : RegistrationEnv}
    {entity entity' : CtorId} {interface interface' : InterfaceId}
    {context context' : String} {r : Registration}
    (hentity : r.entity = entity')
    (hinterface : r.claim.interface = interface')
    (hcontext : r.context = context')
    (h : entity' ≠ entity ∨ interface' ≠ interface ∨
      context' ≠ context) :
    (⟨r :: env.registrations, env.provenance⟩ :
      RegistrationEnv).verdicts entity interface context =
      env.verdicts entity interface context := by
  have hmatch :
      (⟨r :: env.registrations, env.provenance⟩ :
        RegistrationEnv).matching entity interface context =
        env.matching entity interface context := by
    unfold matching
    simp only [List.filter_cons]
    have hne : ¬ (r.entity == entity &&
        r.claim.interface == interface &&
        r.context == context) = true := by
      rw [hentity, hinterface, hcontext]
      rcases h with h | h | h <;> simp [h]
    simp [hne]
  unfold verdicts deciding
  rw [hmatch]

/-- External registration cannot supply checking: when every
deciding registration is attached or fallback, checking never
accepts, however the claims are written. -/
theorem verdicts_checking_ne_accept_of_external
    {env : RegistrationEnv} {entity : CtorId}
    {interface : InterfaceId} {context : String}
    {v : MechanismSummary.InterfaceVerdicts}
    (h : env.verdicts entity interface context = some v)
    (hext : ∀ r ∈ env.deciding entity interface context,
      r.claim.source = .attached ∨
        r.claim.source = .dialectFallback) :
    v.checking ≠ .accept := by
  unfold verdicts at h
  cases hd : env.deciding entity interface context with
  | nil => simp [hd] at h
  | cons r₀ rs =>
      simp only [hd, Option.some.injEq] at h
      subst h
      intro hacc
      rw [Verdict.consensus_accept_iff] at hacc
      obtain ⟨hmem, -⟩ := hacc
      rw [List.mem_map] at hmem
      obtain ⟨r, hr, hcheck⟩ := hmem
      have hr' : r ∈ env.deciding entity interface context := by
        rw [hd]; exact hr
      rcases hext r hr' with hsrc | hsrc
      · exact InterfaceClaim.normalize_attached_checking_ne_accept
          hsrc hcheck
      · exact InterfaceClaim.normalize_fallback_checking_ne_accept
          hsrc hcheck

/-- The same cap on capability: attached and fallback models
bring no accepted capability for an instance. -/
theorem verdicts_capability_ne_accept_of_external
    {env : RegistrationEnv} {entity : CtorId}
    {interface : InterfaceId} {context : String}
    {v : MechanismSummary.InterfaceVerdicts}
    (h : env.verdicts entity interface context = some v)
    (hext : ∀ r ∈ env.deciding entity interface context,
      r.claim.source = .attached ∨
        r.claim.source = .dialectFallback) :
    v.capability ≠ .accept := by
  unfold verdicts at h
  cases hd : env.deciding entity interface context with
  | nil => simp [hd] at h
  | cons r₀ rs =>
      simp only [hd, Option.some.injEq] at h
      subst h
      intro hacc
      rw [Verdict.consensus_accept_iff] at hacc
      obtain ⟨hmem, -⟩ := hacc
      rw [List.mem_map] at hmem
      obtain ⟨r, hr, hcap⟩ := hmem
      have hr' : r ∈ env.deciding entity interface context := by
        rw [hd]; exact hr
      rcases hext r hr' with hsrc | hsrc
      · exact
          InterfaceClaim.normalize_attached_capability_ne_accept
            hsrc hcap
      · unfold InterfaceClaim.normalize at hcap
        rw [hsrc] at hcap
        by_cases hc : r.claim.capability = .accept <;>
          simp [hc] at hcap

/-- Fallback non-interference: adding a dialect-fallback
registration where a declared or attached registration already
decides does not change the verdicts. Fallback is queried only
when the entity does not provide the interface. -/
theorem verdicts_add_fallback_of_deciding
    {env : RegistrationEnv} {entity : CtorId}
    {interface : InterfaceId} {context : String}
    {r : Registration}
    (hr : r.entity = entity ∧ r.claim.interface = interface ∧
      r.context = context ∧ r.claim.source = .dialectFallback)
    (hdec : ∃ r₀ ∈ env.matching entity interface context,
      r₀.claim.source = .declared ∨
        r₀.claim.source = .attached) :
    (⟨r :: env.registrations, env.provenance⟩ :
      RegistrationEnv).verdicts entity interface context =
      env.verdicts entity interface context := by
  obtain ⟨r₀, hr₀, hsrc₀⟩ := hdec
  have hmatching :
      (⟨r :: env.registrations, env.provenance⟩ :
        RegistrationEnv).matching entity interface context =
        r :: env.matching entity interface context := by
    simp [matching, hr.1, hr.2.1, hr.2.2.1]
  have hr₀ms : r₀ ∈ (env.matching entity interface context).filter
      (fun r => r.claim.source != .promised) := by
    rw [List.mem_filter]
    refine ⟨hr₀, ?_⟩
    rcases hsrc₀ with h | h <;> simp [h]
  unfold verdicts deciding
  rw [hmatching]
  simp only [List.filter_cons]
  have hrpromised : (r.claim.source != .promised) = true := by
    simp [hr.2.2.2]
  rw [ite_eq_left hrpromised]
  rcases hsrc₀ with h | h
  · have hany : ((env.matching entity interface context).filter
        (fun r => r.claim.source != .promised)).any
        (fun r => r.claim.source == .declared) = true :=
      List.any_eq_true.mpr ⟨r₀, hr₀ms, by simp [h]⟩
    simp [hr.2.2.2, hany]
  · by_cases hany : ((env.matching entity interface context).filter
        (fun r => r.claim.source != .promised)).any
        (fun r => r.claim.source == .declared) = true
    · simp [hr.2.2.2, hany]
    · have hany' : ((env.matching entity interface context).filter
          (fun r => r.claim.source != .promised)).any
          (fun r => r.claim.source == .attached) = true :=
        List.any_eq_true.mpr ⟨r₀, hr₀ms, by simp [h]⟩
      simp [hr.2.2.2, hany, hany']

/-- Promise verdict for a query: no promise accepts vacuously;
a promise is discharged only by a declared or attached
registration with accepted membership, and is otherwise
`unknown` — unfulfilled is not violated, and a fallback
registration does not discharge it. -/
def promiseVerdict (env : RegistrationEnv) (entity : CtorId)
    (interface : InterfaceId) (context : String) : Verdict :=
  let ms := env.matching entity interface context
  if ¬ ms.any (fun r => r.claim.source == .promised) then .accept
  else if ms.any (fun r =>
      (r.claim.source == .declared ||
        r.claim.source == .attached) &&
      r.claim.normalize.membership == .accept) then .accept
  else .unknown

theorem promiseVerdict_unfulfilled {env : RegistrationEnv}
    {entity : CtorId} {interface : InterfaceId}
    {context : String}
    (hpromised : (env.matching entity interface context).any
      (fun r => r.claim.source == .promised) = true)
    (hnone : ¬ (env.matching entity interface context).any
      (fun r =>
        (r.claim.source == .declared ||
          r.claim.source == .attached) &&
        r.claim.normalize.membership == .accept) = true) :
    env.promiseVerdict entity interface context = .unknown := by
  simp [promiseVerdict, hpromised, hnone]

theorem promiseVerdict_discharged {env : RegistrationEnv}
    {entity : CtorId} {interface : InterfaceId}
    {context : String} {r : Registration}
    (hr : r ∈ env.matching entity interface context)
    (hsrc : r.claim.source = .declared ∨
      r.claim.source = .attached)
    (hmem : r.claim.normalize.membership = .accept) :
    env.promiseVerdict entity interface context = .accept := by
  unfold promiseVerdict
  by_cases hp : (env.matching entity interface context).any
      (fun r => r.claim.source == .promised) = true
  · rw [ite_eq_right (by simp [hp])]
    apply ite_eq_left
    apply List.any_eq_true.mpr
    exact ⟨r, hr, by rcases hsrc with h | h <;> simp [h, hmem]⟩
  · rw [ite_eq_left (by simpa using hp)]

/-- Ownership verdict of one registration: registering an
interface for an entity of another dialect, when the registrant
owns neither dialect, is `unknown` — recorded, neither silently
accepted nor folded into membership. -/
def ownershipVerdict (r : Registration) : Verdict :=
  if r.registrant = r.entity.dialect ∨
      r.registrant = r.claim.interface.id.dialect then .accept
  else .unknown

theorem ownershipVerdict_third_party {r : Registration}
    (h1 : r.registrant ≠ r.entity.dialect)
    (h2 : r.registrant ≠ r.claim.interface.id.dialect) :
    ownershipVerdict r = .unknown := by
  simp [ownershipVerdict, h1, h2]

end RegistrationEnv

/-! Specification examples: conflicting attached registrations
are unknown in either order, and an attached registration alone
accepts membership while capability and checking stay unknown. -/

private def exampleInterface : InterfaceId :=
  ⟨.op, ⟨"example", "ExampleInterface"⟩⟩

private def attachedClaim (membership : Verdict) : Registration :=
  ⟨⟨"example", "op"⟩, "ctx", "example",
    ⟨exampleInterface, .attached, membership, .accept, .accept,
      "example"⟩⟩

example :
    (⟨[attachedClaim .accept, attachedClaim .reject],
      "example"⟩ : RegistrationEnv).verdicts
        ⟨"example", "op"⟩ exampleInterface "ctx" =
      some ⟨.unknown, .unknown, .unknown⟩ := by
  simp [RegistrationEnv.verdicts, RegistrationEnv.deciding,
    RegistrationEnv.matching, attachedClaim, exampleInterface,
    InterfaceClaim.normalize, Verdict.consensus]

example :
    (⟨[attachedClaim .reject, attachedClaim .accept],
      "example"⟩ : RegistrationEnv).verdicts
        ⟨"example", "op"⟩ exampleInterface "ctx" =
      some ⟨.unknown, .unknown, .unknown⟩ := by
  simp [RegistrationEnv.verdicts, RegistrationEnv.deciding,
    RegistrationEnv.matching, attachedClaim, exampleInterface,
    InterfaceClaim.normalize, Verdict.consensus]

example :
    (⟨[attachedClaim .accept], "example"⟩ :
      RegistrationEnv).verdicts
        ⟨"example", "op"⟩ exampleInterface "ctx" =
      some ⟨.accept, .unknown, .unknown⟩ := by
  simp [RegistrationEnv.verdicts, RegistrationEnv.deciding,
    RegistrationEnv.matching, attachedClaim, exampleInterface,
    InterfaceClaim.normalize, Verdict.consensus]

/-- A registration in another context is invisible here. -/
example :
    (⟨[attachedClaim .accept], "example"⟩ :
      RegistrationEnv).verdicts
        ⟨"example", "op"⟩ exampleInterface "other" = none := by
  simp [RegistrationEnv.verdicts, RegistrationEnv.deciding,
    RegistrationEnv.matching, attachedClaim, exampleInterface]

#print axioms RegistrationEnv.verdicts_register_elsewhere
#print axioms RegistrationEnv.verdicts_checking_ne_accept_of_external
#print axioms RegistrationEnv.verdicts_capability_ne_accept_of_external
#print axioms RegistrationEnv.verdicts_add_fallback_of_deciding
#print axioms RegistrationEnv.promiseVerdict_unfulfilled
#print axioms RegistrationEnv.promiseVerdict_discharged

end Essence
