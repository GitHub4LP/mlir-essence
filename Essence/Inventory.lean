import Mathlib.Tactic
import Essence.Mechanism

/-!
# Source-side inventory and reconciliation

Coverage is accountable only against a source-side inventory: the set of
upstream declarations and hooks enumerated independently of the model.
Reconciliation is the bidirectional difference between that inventory and
the model ledger. Silent drops are computed as that difference, never
reported by the ingestion path itself.

Reconciliation proves accounting relative to the inventory supplied. It
does not prove the inventory complete; inventory completeness is separate
evidence, recorded per source snapshot.
-/

namespace Essence

/-- Ledger categories, following the inventory entry format in
`research/INVENTORY.md`. -/
inductive LedgerCategory where
  | structure
  | constraint
  | trait
  | interface
  | effect
  | symbol
  | region
  | conversion
  | syntax
  | diagnostic
  | registry
deriving DecidableEq, Repr

/-- Identity of an inventoried upstream entity. Category is part of the
identity: an op, its verifier hook, and its trait claims are distinct
entries even when they share a name. -/
structure EntryId where
  category : LedgerCategory
  id : CtorId
deriving DecidableEq, Repr

/-- Where an entry sits relative to project scope. `decisionNeeded` is an
explicit unresolved state, not a silent inclusion or exclusion. -/
inductive ScopeStatus where
  | inScope
  | outOfScope
  | decisionNeeded
deriving DecidableEq, Repr

/-- How an inventoried entry is accounted for in the model. -/
inductive LedgerClass where
  | exact
  | opaque
  | fallback
  | outOfScope
deriving DecidableEq, Repr

/-- Evidence tier behind a ledger claim. Tiers do not substitute for one
another; a reconciliation result is not a theorem about semantics. -/
inductive GuaranteeTier where
  | theorem
  | reconciliation
  | differentialTest
  | manualRecord
  | unverified
deriving DecidableEq, Repr

/-- One source-inventory entry with its ledger disposition. `source` names
the upstream snapshot and declaration site; `counterpart` names the model
definition when one exists; `unknownSource` records why an entry is not
exact. -/
structure LedgerEntry where
  entry : EntryId
  source : String
  scope : ScopeStatus
  classification : LedgerClass
  tier : GuaranteeTier
  counterpart : Option String
  unknownSource : Option String
deriving Repr

/-- Internal consistency of a single entry. An `exact` claim without a
model counterpart, an opaque/fallback claim without a recorded unknown
source, and a scope/classification mismatch are ledger errors, rejected
rather than downgraded silently. Unresolved scope is unknown. -/
def LedgerEntry.verdict (e : LedgerEntry) : Verdict :=
  match e.scope, e.classification with
  | .decisionNeeded, _ => .unknown
  | .outOfScope, .outOfScope => .accept
  | .outOfScope, _ => .reject
  | .inScope, .outOfScope => .reject
  | .inScope, .exact =>
      match e.counterpart with
      | some _ => if e.tier = .unverified then .unknown else .accept
      | none => .reject
  | .inScope, .opaque => if e.unknownSource.isSome then .accept else .reject
  | .inScope, .fallback => if e.unknownSource.isSome then .accept else .reject

theorem LedgerEntry.verdict_exact_no_counterpart {e : LedgerEntry}
    (hs : e.scope = .inScope) (hc : e.classification = .exact)
    (hm : e.counterpart = none) : e.verdict = .reject := by
  unfold LedgerEntry.verdict
  rw [hs, hc, hm]

theorem LedgerEntry.verdict_opaque_no_source {e : LedgerEntry}
    (hs : e.scope = .inScope) (hc : e.classification = .opaque)
    (hm : e.unknownSource = none) : e.verdict = .reject := by
  unfold LedgerEntry.verdict
  rw [hs, hc, hm]
  simp

/-- Silent drops: inventoried identities with no ledger entry. This is a
computed difference between the source inventory and the ledger, so an
ingestion path cannot report its own drops away. -/
def silentDrops (inventory : List EntryId) (ledger : List LedgerEntry) :
    List EntryId :=
  inventory.filter (fun i => i ∉ ledger.map LedgerEntry.entry)

/-- Phantom entries: ledger identities with no source-inventory entry.
The reverse difference matters: a ledger entry for something upstream
does not declare is a modeling error or a stale snapshot, not coverage. -/
def phantomEntries (inventory : List EntryId) (ledger : List LedgerEntry) :
    List EntryId :=
  (ledger.map LedgerEntry.entry).filter (fun i => i ∉ inventory)

theorem mem_silentDrops {inventory : List EntryId}
    {ledger : List LedgerEntry} {i : EntryId} :
    i ∈ silentDrops inventory ledger ↔
      i ∈ inventory ∧ i ∉ ledger.map LedgerEntry.entry := by
  unfold silentDrops
  rw [List.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by simpa using h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by simpa using h2⟩

theorem mem_phantomEntries {inventory : List EntryId}
    {ledger : List LedgerEntry} {i : EntryId} :
    i ∈ phantomEntries inventory ledger ↔
      i ∈ ledger.map LedgerEntry.entry ∧ i ∉ inventory := by
  unfold phantomEntries
  rw [List.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by simpa using h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by simpa using h2⟩

/-- No silent drops exactly when every inventoried identity is accounted
for in the ledger. -/
theorem silentDrops_eq_nil_iff {inventory : List EntryId}
    {ledger : List LedgerEntry} :
    silentDrops inventory ledger = [] ↔
      ∀ i ∈ inventory, i ∈ ledger.map LedgerEntry.entry := by
  constructor
  · intro h i hi
    by_contra hnot
    have : i ∈ silentDrops inventory ledger :=
      mem_silentDrops.mpr ⟨hi, hnot⟩
    rw [h] at this
    simp at this
  · intro h
    unfold silentDrops
    rw [List.filter_eq_nil_iff]
    intro i hi
    simp [h i hi]

/-- The computed reconciliation report. Counts are derived from the
difference lists at check time; they are outputs, not stored claims. -/
structure Reconciliation where
  silentDrops : List EntryId
  phantomEntries : List EntryId
  duplicateInventory : Bool
  duplicateLedger : Bool
deriving Repr

def reconcile (inventory : List EntryId) (ledger : List LedgerEntry) :
    Reconciliation where
  silentDrops := silentDrops inventory ledger
  phantomEntries := phantomEntries inventory ledger
  duplicateInventory := !inventory.Nodup
  duplicateLedger := !(ledger.map LedgerEntry.entry).Nodup

/-- Reconciliation verdict: duplicate identities, silent drops, and
phantom entries reject; any entry-level reject rejects; unresolved scope
or unverified exactness leaves the result unknown. Acceptance is
accounting relative to the supplied inventory only. -/
def reconciliationVerdict (inventory : List EntryId)
    (ledger : List LedgerEntry) : Verdict :=
  let r := reconcile inventory ledger
  if r.duplicateInventory || r.duplicateLedger ||
      !r.silentDrops.isEmpty || !r.phantomEntries.isEmpty then
    .reject
  else
    ledger.foldl (fun acc e => Verdict.and acc e.verdict) .accept

/-- Accepted reconciliation has no silent drops and no phantom entries,
by construction of the verdict. -/
theorem reconciliationVerdict_accept {inventory : List EntryId}
    {ledger : List LedgerEntry}
    (h : reconciliationVerdict inventory ledger = .accept) :
    silentDrops inventory ledger = [] ∧
    phantomEntries inventory ledger = [] ∧
    inventory.Nodup ∧ (ledger.map LedgerEntry.entry).Nodup := by
  unfold reconciliationVerdict reconcile at h
  by_cases hc : (!inventory.Nodup || !(ledger.map LedgerEntry.entry).Nodup ||
      !(silentDrops inventory ledger).isEmpty ||
      !(phantomEntries inventory ledger).isEmpty) = true
  · rw [if_pos hc] at h
    cases h
  · have hsd : silentDrops inventory ledger = [] := by
      cases hs : silentDrops inventory ledger with
      | nil => rfl
      | cons _ _ => exact absurd (by simp [hs]) hc
    have hpe : phantomEntries inventory ledger = [] := by
      cases hp : phantomEntries inventory ledger with
      | nil => rfl
      | cons _ _ => exact absurd (by simp [hp]) hc
    have hni : inventory.Nodup := by
      by_contra hn
      exact hc (by simp [hn])
    have hnl : (ledger.map LedgerEntry.entry).Nodup := by
      by_contra hn
      exact hc (by simp [hn])
    exact ⟨hsd, hpe, hni, hnl⟩

/-- An inventoried identity missing from the ledger forces rejection:
silent drops cannot hide inside an accepted reconciliation. -/
theorem reconciliationVerdict_reject_of_silent_drop
    {inventory : List EntryId} {ledger : List LedgerEntry} {i : EntryId}
    (hi : i ∈ inventory) (hm : i ∉ ledger.map LedgerEntry.entry) :
    reconciliationVerdict inventory ledger = .reject := by
  unfold reconciliationVerdict reconcile
  have hmem : i ∈ silentDrops inventory ledger :=
    mem_silentDrops.mpr ⟨hi, hm⟩
  have hcond : (!inventory.Nodup || !(ledger.map LedgerEntry.entry).Nodup ||
      !(silentDrops inventory ledger).isEmpty ||
      !(phantomEntries inventory ledger).isEmpty) = true := by
    cases hs : silentDrops inventory ledger with
    | nil => rw [hs] at hmem; simp at hmem
    | cons _ _ => simp [hs]
  rw [if_pos hcond]

/-- Accepted reconciliation also accepts every entry individually:
unresolved scope or an inconsistent entry cannot hide in the fold. -/
theorem reconciliationVerdict_accept_entries {inventory : List EntryId}
    {ledger : List LedgerEntry}
    (h : reconciliationVerdict inventory ledger = .accept) :
    ∀ e ∈ ledger, e.verdict = .accept := by
  have hfold : ledger.foldl (fun acc e => Verdict.and acc e.verdict)
      .accept = .accept := by
    unfold reconciliationVerdict reconcile at h
    by_cases hc : (!inventory.Nodup ||
        !(ledger.map LedgerEntry.entry).Nodup ||
        !(silentDrops inventory ledger).isEmpty ||
        !(phantomEntries inventory ledger).isEmpty) = true
    · rw [if_pos hc] at h
      cases h
    · rwa [if_neg hc] at h
  exact (foldl_accept_entries hfold).2
where
  foldl_accept_entries :
      ∀ {l : List LedgerEntry} {a : Verdict},
        l.foldl (fun acc e => Verdict.and acc e.verdict) a = .accept →
        a = .accept ∧ ∀ e ∈ l, e.verdict = .accept
    | [], _, h => ⟨h, by simp⟩
    | e :: es, a, h =>
        let ih := foldl_accept_entries (l := es) h
        ⟨(Verdict.and_accept_iff.mp ih.1).1, by
          intro x hx
          rw [List.mem_cons] at hx
          cases hx with
          | inl hx => subst hx; exact (Verdict.and_accept_iff.mp ih.1).2
          | inr hx => exact ih.2 x hx⟩

/-- Mechanism-level classification, finer than declaration-level
`LedgerClass`: `modeled` claims a kernel definition or judgment, not
`exact` declaration coverage. `decisionNeeded` is accounted but
unresolved scope; it is unknown, never accept, and no tool resolves it
on the user's behalf. -/
inductive MechanismClass where
  | modeled
  | opaqueBoundary
  | fallback
  | outOfScope
  | decisionNeeded
deriving DecidableEq, Repr

/-- Consistency of one mechanism-ledger entry: `modeled` requires a
counterpart, every other class requires a recorded reason, and
`decisionNeeded` is unknown even when fully recorded. -/
def mechanismVerdict (cls : MechanismClass) (counterpart : Option String)
    (reason : Option String) : Verdict :=
  match cls with
  | .modeled => if counterpart.isSome then .accept else .reject
  | .decisionNeeded => if reason.isSome then .unknown else .reject
  | _ => if reason.isSome then .accept else .reject

theorem mechanismVerdict_modeled_no_counterpart {r : Option String} :
    mechanismVerdict .modeled none r = .reject := rfl

theorem mechanismVerdict_decisionNeeded_ne_accept {c r : Option String} :
    mechanismVerdict .decisionNeeded c r ≠ .accept := by
  unfold mechanismVerdict
  cases r <;> simp

theorem mechanismVerdict_opaque_no_reason {c : Option String} :
    mechanismVerdict .opaqueBoundary c none = .reject := rfl

#print axioms mechanismVerdict_decisionNeeded_ne_accept
#print axioms silentDrops_eq_nil_iff
#print axioms reconciliationVerdict_accept
#print axioms reconciliationVerdict_reject_of_silent_drop
#print axioms reconciliationVerdict_accept_entries

end Essence
