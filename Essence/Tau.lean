import Essence.Refinement

/-!
# Boundary correspondence τ

Dialect conversion upstream joins type conversion, legality, and
materialization through callback chains (`TypeConverter` in
`DialectConversion.h`, pinned snapshot in `research/PROVENANCE.md`):
a conversion callback maps one type to zero or more types, and
source/target materializations rebuild values where the converted
and expected types differ. Essence separates the correspondence
itself from those obligations. This module defines τ as a relation
between boundary ports, before any legality or materialization
judgment and before any conversion driver.

A source port is accounted for by linking it to one or more target
ports (1:N), by declaring it dropped (1:0), or not at all. The
third state is `unknown`, never a silent drop: absence of a link is
not evidence that dropping is intended, and whether a declared
drop is legal is a separate judgment. Symmetrically, a target port
is accounted for by a link, by declaring it created (0:1), or not
at all. A port both linked and declared dropped or created is a
definite conflict and rejects, as do links naming ports outside
the boundaries or crossing between inputs and outputs.

The verdict here is correspondence accounting only. It does not
claim that linked types are convertible, that a drop or creation
is legal, or that a materialization exists; type relation,
legality, materialization, and region, successor, and symbol
correspondence are separate obligations layered on τ. Accepting
this verdict therefore never licenses a conversion by itself.

Composition is relational: a composed link passes through an
intermediate port, a source port whose every intermediate target
is dropped is dropped by the composition, and a target port whose
every intermediate source is created is created by it. A source
port left unaccounted by either factor stays unaccounted, so
composition cannot manufacture accounting that neither factor had.

Identity and associativity are laws of accepted correspondences,
stated up to relational equivalence: same links, drops, and
creations, ignoring provenance, list order, and duplication.
They are not laws of arbitrary declared lists. Composition
normalizes its result — entries are deduplicated, links through
ports outside the intermediate boundary do not survive, and
drop/creation propagation is restricted to boundary ports — so
composition can erase a definite defect of a factor and accept
where the factor rejects. Each factor is therefore judged before
composition; acceptance of a composition never licenses a factor
that was not itself judged.
-/

namespace Essence

/-- Which side of a boundary a port belongs to. Inputs and outputs
are distinct port spaces: conversion rewrites a signature side by
side, so a link crossing sides is a definite defect. -/
inductive PortSide where
  | input
  | output
deriving DecidableEq, Repr

/-- A boundary port, identified by side and position within that
side. Position, not value identity, is the correspondence key:
conversion may rename values, but the boundary slot a value
occupies is what τ relates. -/
structure PortRef where
  side : PortSide
  index : Nat
deriving DecidableEq, Repr

namespace Boundary

/-- Every port of a boundary, inputs then outputs. -/
def ports (b : Boundary) : List PortRef :=
  (List.range b.inputs.length).map (fun i => ⟨.input, i⟩) ++
    (List.range b.outputs.length).map (fun i => ⟨.output, i⟩)

theorem mem_ports_iff {b : Boundary} {p : PortRef} :
    p ∈ b.ports ↔
      (p.side = .input ∧ p.index < b.inputs.length) ∨
        (p.side = .output ∧ p.index < b.outputs.length) := by
  cases p with
  | mk side index =>
      cases side <;> simp [ports]

end Boundary

/-- A boundary correspondence from a source boundary to a target
boundary: links between ports, explicitly dropped source ports,
explicitly created target ports, and provenance. The boundaries
are parameters, so composition only typechecks through a shared
intermediate boundary. -/
structure Tau (src tgt : Boundary) where
  links : List (PortRef × PortRef)
  dropped : List PortRef
  created : List PortRef
  provenance : String
deriving Repr

namespace Tau

/-- Whether a source port has at least one outgoing link. -/
def sourceLinked {src tgt : Boundary} (τ : Tau src tgt)
    (p : PortRef) : Bool :=
  τ.links.any (fun l => l.1 == p)

theorem sourceLinked_iff {src tgt : Boundary} {τ : Tau src tgt}
    {p : PortRef} :
    τ.sourceLinked p = true ↔ ∃ q, (p, q) ∈ τ.links := by
  simp only [sourceLinked, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨a, q⟩, hmem, rfl⟩
    exact ⟨q, hmem⟩
  · rintro ⟨q, hmem⟩
    exact ⟨(p, q), hmem, rfl⟩

/-- Whether a target port has at least one incoming link. -/
def targetLinked {src tgt : Boundary} (τ : Tau src tgt)
    (p : PortRef) : Bool :=
  τ.links.any (fun l => l.2 == p)

theorem targetLinked_iff {src tgt : Boundary} {τ : Tau src tgt}
    {p : PortRef} :
    τ.targetLinked p = true ↔ ∃ q, (q, p) ∈ τ.links := by
  simp only [targetLinked, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨q, b⟩, hmem, rfl⟩
    exact ⟨q, hmem⟩
  · rintro ⟨q, hmem⟩
    exact ⟨(q, p), hmem, rfl⟩

/-- Accounting verdict for one source port: linked xor dropped
accepts, both rejects, neither is `unknown`. -/
def sourceVerdict {src tgt : Boundary} (τ : Tau src tgt)
    (p : PortRef) : Verdict :=
  if p ∈ τ.dropped ∧ τ.sourceLinked p = true then .reject
  else if p ∈ τ.dropped ∨ τ.sourceLinked p = true then .accept
  else .unknown

theorem sourceVerdict_accept_iff {src tgt : Boundary}
    {τ : Tau src tgt} {p : PortRef} :
    τ.sourceVerdict p = .accept ↔
      (p ∈ τ.dropped ∧ ¬ ∃ q, (p, q) ∈ τ.links) ∨
        (p ∉ τ.dropped ∧ ∃ q, (p, q) ∈ τ.links) := by
  unfold sourceVerdict
  by_cases hd : p ∈ τ.dropped <;>
    by_cases hl : ∃ q, (p, q) ∈ τ.links <;>
    simp [hd, hl, sourceLinked_iff]

/-- An unaccounted source port is `unknown`: no link and no
declared drop decides nothing about the port's fate. -/
theorem sourceVerdict_unknown {src tgt : Boundary}
    {τ : Tau src tgt} {p : PortRef}
    (hd : p ∉ τ.dropped) (hl : ¬ ∃ q, (p, q) ∈ τ.links) :
    τ.sourceVerdict p = .unknown := by
  unfold sourceVerdict
  simp [hd, sourceLinked_iff, hl]

/-- A source port both dropped and linked rejects: the two
accountings contradict each other, and neither wins. -/
theorem sourceVerdict_reject {src tgt : Boundary}
    {τ : Tau src tgt} {p : PortRef}
    (hd : p ∈ τ.dropped) (hl : ∃ q, (p, q) ∈ τ.links) :
    τ.sourceVerdict p = .reject := by
  unfold sourceVerdict
  simp [hd, sourceLinked_iff, hl]

/-- Accounting verdict for one target port: linked xor created
accepts, both rejects, neither is `unknown`. -/
def targetVerdict {src tgt : Boundary} (τ : Tau src tgt)
    (p : PortRef) : Verdict :=
  if p ∈ τ.created ∧ τ.targetLinked p = true then .reject
  else if p ∈ τ.created ∨ τ.targetLinked p = true then .accept
  else .unknown

theorem targetVerdict_accept_iff {src tgt : Boundary}
    {τ : Tau src tgt} {p : PortRef} :
    τ.targetVerdict p = .accept ↔
      (p ∈ τ.created ∧ ¬ ∃ q, (q, p) ∈ τ.links) ∨
        (p ∉ τ.created ∧ ∃ q, (q, p) ∈ τ.links) := by
  unfold targetVerdict
  by_cases hc : p ∈ τ.created <;>
    by_cases hl : ∃ q, (q, p) ∈ τ.links <;>
    simp [hc, hl, targetLinked_iff]

theorem targetVerdict_unknown {src tgt : Boundary}
    {τ : Tau src tgt} {p : PortRef}
    (hc : p ∉ τ.created) (hl : ¬ ∃ q, (q, p) ∈ τ.links) :
    τ.targetVerdict p = .unknown := by
  unfold targetVerdict
  simp [hc, targetLinked_iff, hl]

/-- Validity of one link: both ports exist in their boundaries
and lie on the same side. Anything else is a definite defect,
not an unknown, because the boundaries are fully given. -/
def linkVerdict {src tgt : Boundary} (_τ : Tau src tgt)
    (l : PortRef × PortRef) : Verdict :=
  if l.1 ∈ src.ports ∧ l.2 ∈ tgt.ports ∧ l.1.side = l.2.side then
    .accept
  else .reject

theorem linkVerdict_accept_iff {src tgt : Boundary}
    {τ : Tau src tgt} {l : PortRef × PortRef} :
    τ.linkVerdict l = .accept ↔
      l.1 ∈ src.ports ∧ l.2 ∈ tgt.ports ∧ l.1.side = l.2.side := by
  unfold linkVerdict
  split <;> simp_all

/-- Correspondence accounting verdict: every link valid, every
source and target port accounted for exactly once, declared
drops and creations naming real ports, and no duplicated
accounting entries. Duplicates reject rather than being silently
merged, because a duplicated entry is ambiguous bookkeeping in a
declared correspondence; composition, which constructs its
entries, normalizes its own result instead. -/
def correspondenceVerdict {src tgt : Boundary}
    (τ : Tau src tgt) : Verdict :=
  allVerdict
    (τ.links.map τ.linkVerdict ++
      src.ports.map τ.sourceVerdict ++
      tgt.ports.map τ.targetVerdict ++
      τ.dropped.map (fun p =>
        if p ∈ src.ports then Verdict.accept else .reject) ++
      τ.created.map (fun p =>
        if p ∈ tgt.ports then Verdict.accept else .reject) ++
      [if τ.links.Nodup ∧ τ.dropped.Nodup ∧ τ.created.Nodup then
        Verdict.accept else .reject])

theorem correspondenceVerdict_accept_iff {src tgt : Boundary}
    {τ : Tau src tgt} :
    τ.correspondenceVerdict = .accept ↔
      (∀ l ∈ τ.links,
        l.1 ∈ src.ports ∧ l.2 ∈ tgt.ports ∧
          l.1.side = l.2.side) ∧
      (∀ p ∈ src.ports,
        (p ∈ τ.dropped ∧ ¬ ∃ q, (p, q) ∈ τ.links) ∨
          (p ∉ τ.dropped ∧ ∃ q, (p, q) ∈ τ.links)) ∧
      (∀ p ∈ tgt.ports,
        (p ∈ τ.created ∧ ¬ ∃ q, (q, p) ∈ τ.links) ∨
          (p ∉ τ.created ∧ ∃ q, (q, p) ∈ τ.links)) ∧
      (∀ p ∈ τ.dropped, p ∈ src.ports) ∧
      (∀ p ∈ τ.created, p ∈ tgt.ports) ∧
      τ.links.Nodup ∧ τ.dropped.Nodup ∧ τ.created.Nodup := by
  unfold correspondenceVerdict
  rw [allVerdict_accept_iff]
  constructor
  · intro h
    have hnd : τ.links.Nodup ∧ τ.dropped.Nodup ∧
        τ.created.Nodup := by
      by_contra hcon
      have := h (if τ.links.Nodup ∧ τ.dropped.Nodup ∧
          τ.created.Nodup then Verdict.accept else Verdict.reject)
        (List.mem_append_right _ (List.mem_singleton.mpr rfl))
      simp [hcon] at this
    refine ⟨?_, ?_, ?_, ?_, ?_, hnd.1, hnd.2.1, hnd.2.2⟩
    · intro l hl
      have := h (τ.linkVerdict l)
        (List.mem_append_left _
          (List.mem_append_left _
            (List.mem_append_left _
              (List.mem_append_left _
                (List.mem_append_left _
                  (List.mem_map_of_mem hl))))))
      exact linkVerdict_accept_iff.mp this
    · intro p hp
      have := h (τ.sourceVerdict p)
        (List.mem_append_left _
          (List.mem_append_left _
            (List.mem_append_left _
              (List.mem_append_left _
                (List.mem_append_right _
                  (List.mem_map_of_mem hp))))))
      exact sourceVerdict_accept_iff.mp this
    · intro p hp
      have := h (τ.targetVerdict p)
        (List.mem_append_left _
          (List.mem_append_left _
            (List.mem_append_left _
              (List.mem_append_right _
                (List.mem_map_of_mem hp)))))
      exact targetVerdict_accept_iff.mp this
    · intro p hp
      have := h (if p ∈ src.ports then Verdict.accept
        else Verdict.reject)
        (List.mem_append_left _
          (List.mem_append_left _
            (List.mem_append_right _
              (List.mem_map_of_mem hp))))
      by_cases hpp : p ∈ src.ports
      · exact hpp
      · simp [hpp] at this
    · intro p hp
      have := h (if p ∈ tgt.ports then Verdict.accept
        else Verdict.reject)
        (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map_of_mem hp)))
      by_cases hpp : p ∈ tgt.ports
      · exact hpp
      · simp [hpp] at this
  · rintro ⟨hlinks, hsrc, htgt, hdrop, hcreate, hnd1, hnd2, hnd3⟩
    intro v hv
    simp only [List.mem_append, List.mem_map, List.mem_singleton]
      at hv
    rcases hv with ((((⟨l, hl, hv⟩ | ⟨p, hp, hv⟩) |
      ⟨p, hp, hv⟩) | ⟨p, hp, hv⟩) | ⟨p, hp, hv⟩) | hv
    · rw [← hv]
      exact linkVerdict_accept_iff.mpr (hlinks l hl)
    · rw [← hv]
      exact sourceVerdict_accept_iff.mpr (hsrc p hp)
    · rw [← hv]
      exact targetVerdict_accept_iff.mpr (htgt p hp)
    · rw [← hv]
      simp [hdrop p hp]
    · rw [← hv]
      simp [hcreate p hp]
    · rw [hv]
      simp [hnd1, hnd2, hnd3]

/-- Relational equivalence of correspondences over the same
boundaries: the same links, dropped ports, and created ports.
Provenance, list order, and duplication are bookkeeping, not
correspondence content. Duplication is not thereby excused:
`correspondenceVerdict` rejects duplicated entries, so acceptance
transfers across equivalence only when the target lists are
duplicate-free, as `correspondenceVerdict_accept_of_equiv`
states. -/
def Equiv {src tgt : Boundary} (τ σ : Tau src tgt) : Prop :=
  (∀ l, l ∈ τ.links ↔ l ∈ σ.links) ∧
    (∀ p, p ∈ τ.dropped ↔ p ∈ σ.dropped) ∧
    (∀ p, p ∈ τ.created ↔ p ∈ σ.created)

theorem Equiv.refl {src tgt : Boundary} (τ : Tau src tgt) :
    τ.Equiv τ :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

theorem Equiv.symm {src tgt : Boundary} {τ σ : Tau src tgt}
    (h : τ.Equiv σ) : σ.Equiv τ :=
  ⟨fun l => (h.1 l).symm, fun p => (h.2.1 p).symm,
    fun p => (h.2.2 p).symm⟩

theorem Equiv.trans {src tgt : Boundary}
    {τ σ ρ : Tau src tgt}
    (h₁ : τ.Equiv σ) (h₂ : σ.Equiv ρ) : τ.Equiv ρ :=
  ⟨fun l => (h₁.1 l).trans (h₂.1 l),
    fun p => (h₁.2.1 p).trans (h₂.2.1 p),
    fun p => (h₁.2.2 p).trans (h₂.2.2 p)⟩

/-- Acceptance transfers across equivalence to a duplicate-free
correspondence. The duplicate-free hypothesis is not redundant:
equivalence identifies a correspondence with its deduplication,
while the verdict rejects the duplicated form. -/
theorem correspondenceVerdict_accept_of_equiv
    {src tgt : Boundary} {τ σ : Tau src tgt}
    (h : τ.Equiv σ)
    (hσnd : σ.links.Nodup ∧ σ.dropped.Nodup ∧ σ.created.Nodup)
    (hτ : τ.correspondenceVerdict = .accept) :
    σ.correspondenceVerdict = .accept := by
  rw [correspondenceVerdict_accept_iff] at hτ ⊢
  obtain ⟨hlinks, hsrc, htgt, hdrop, hcreate, -, -, -⟩ := hτ
  refine ⟨?_, ?_, ?_, ?_, ?_, hσnd.1, hσnd.2.1, hσnd.2.2⟩
  · intro l hl
    exact hlinks l ((h.1 l).mpr hl)
  · intro p hp
    rcases hsrc p hp with ⟨hd, hnl⟩ | ⟨hd, hex⟩
    · exact Or.inl ⟨(h.2.1 p).mp hd,
        fun ⟨q, hq⟩ => hnl ⟨q, (h.1 (p, q)).mpr hq⟩⟩
    · obtain ⟨q, hq⟩ := hex
      exact Or.inr ⟨fun hdσ => hd ((h.2.1 p).mpr hdσ),
        q, (h.1 (p, q)).mp hq⟩
  · intro p hp
    rcases htgt p hp with ⟨hc, hnl⟩ | ⟨hc, hex⟩
    · exact Or.inl ⟨(h.2.2 p).mp hc,
        fun ⟨q, hq⟩ => hnl ⟨q, (h.1 (q, p)).mpr hq⟩⟩
    · obtain ⟨q, hq⟩ := hex
      exact Or.inr ⟨fun hcσ => hc ((h.2.2 p).mpr hcσ),
        q, (h.1 (q, p)).mp hq⟩
  · intro p hp
    exact hdrop p ((h.2.1 p).mpr hp)
  · intro p hp
    exact hcreate p ((h.2.2 p).mpr hp)

/-- The identity correspondence: every port links to itself,
nothing dropped or created. Ordinary rewrite is conversion under
this τ, which is why identity must be a correspondence and not a
special case in a driver. -/
def id (b : Boundary) : Tau b b where
  links := (b.ports.map (fun p => (p, p))).dedup
  dropped := []
  created := []
  provenance := "identity"

theorem mem_id_links {b : Boundary} {p q : PortRef} :
    (p, q) ∈ (id b).links ↔ p = q ∧ p ∈ b.ports := by
  rw [show (id b).links =
      (b.ports.map (fun p => (p, p))).dedup from rfl,
    List.mem_dedup]
  simp only [List.mem_map]
  constructor
  · rintro ⟨r, hr, h⟩
    injection h with h1 h2
    exact ⟨h1.symm.trans h2, h1 ▸ hr⟩
  · rintro ⟨rfl, hp⟩
    exact ⟨p, hp, rfl⟩

theorem id_correspondenceVerdict (b : Boundary) :
    (id b).correspondenceVerdict = .accept := by
  rw [correspondenceVerdict_accept_iff]
  refine ⟨?_, ?_, ?_, by simp [id], by simp [id],
    List.nodup_dedup _, by simp [id], by simp [id]⟩
  · intro l hl
    obtain ⟨p, q⟩ := l
    rw [mem_id_links] at hl
    obtain ⟨rfl, hp⟩ := hl
    exact ⟨hp, hp, rfl⟩
  · intro p hp
    exact Or.inr ⟨by simp [id], p, mem_id_links.mpr ⟨rfl, hp⟩⟩
  · intro p hp
    exact Or.inr ⟨by simp [id], p, mem_id_links.mpr ⟨rfl, hp⟩⟩

/-- Whether every intermediate target of a source port is dropped
by the second factor, and at least one such target exists. -/
def allTargetsDropped {src mid tgt : Boundary}
    (τ : Tau src mid) (σ : Tau mid tgt) (p : PortRef) : Bool :=
  τ.sourceLinked p &&
    τ.links.all (fun l =>
      !(l.1 == p) || decide (l.2 ∈ σ.dropped))

theorem allTargetsDropped_iff {src mid tgt : Boundary}
    {τ : Tau src mid} {σ : Tau mid tgt} {p : PortRef} :
    allTargetsDropped τ σ p = true ↔
      (∃ q, (p, q) ∈ τ.links) ∧
        ∀ q, (p, q) ∈ τ.links → q ∈ σ.dropped := by
  simp only [allTargetsDropped, Bool.and_eq_true, sourceLinked_iff,
    List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hex, hall⟩
    refine ⟨hex, fun q hq => ?_⟩
    have := hall (p, q) hq
    simp at this
    exact this
  · rintro ⟨hex, hall⟩
    refine ⟨hex, fun l hl => ?_⟩
    obtain ⟨a, q⟩ := l
    by_cases ha : a = p
    · subst ha
      exact Or.inr (hall q hl)
    · exact Or.inl (by simp [ha])

/-- Whether every intermediate source of a target port is created
by the first factor, and at least one such source exists. -/
def allSourcesCreated {src mid tgt : Boundary}
    (τ : Tau src mid) (σ : Tau mid tgt) (p : PortRef) : Bool :=
  σ.targetLinked p &&
    σ.links.all (fun l =>
      !(l.2 == p) || decide (l.1 ∈ τ.created))

theorem allSourcesCreated_iff {src mid tgt : Boundary}
    {τ : Tau src mid} {σ : Tau mid tgt} {p : PortRef} :
    allSourcesCreated τ σ p = true ↔
      (∃ q, (q, p) ∈ σ.links) ∧
        ∀ q, (q, p) ∈ σ.links → q ∈ τ.created := by
  simp only [allSourcesCreated, Bool.and_eq_true, targetLinked_iff,
    List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hex, hall⟩
    refine ⟨hex, fun q hq => ?_⟩
    have := hall (q, p) hq
    simp at this
    exact this
  · rintro ⟨hex, hall⟩
    refine ⟨hex, fun l hl => ?_⟩
    obtain ⟨q, b⟩ := l
    by_cases hb : b = p
    · subst hb
      exact Or.inr (hall q hl)
    · exact Or.inl (by simp [hb])

/-- Relational composition of correspondences through a shared
intermediate boundary. Links pass through intermediate ports;
drops and creations propagate through ports whose every
counterpart is dropped or created. Entries are deduplicated
because the composition of two relations is a relation: two
intermediate ports witnessing the same composed link are one
link, not a duplicated accounting entry. -/
def comp {src mid tgt : Boundary}
    (τ : Tau src mid) (σ : Tau mid tgt) : Tau src tgt where
  links :=
    (τ.links.flatMap (fun l => σ.links.filterMap (fun m =>
      if l.2 = m.1 then some (l.1, m.2) else none))).dedup
  dropped :=
    (τ.dropped ++ src.ports.filter (fun p =>
      decide (p ∉ τ.dropped) && allTargetsDropped τ σ p)).dedup
  created :=
    (σ.created ++ tgt.ports.filter (fun p =>
      decide (p ∉ σ.created) && allSourcesCreated τ σ p)).dedup
  provenance := τ.provenance ++ " then " ++ σ.provenance

theorem mem_comp_links {src mid tgt : Boundary}
    {τ : Tau src mid} {σ : Tau mid tgt} {p r : PortRef} :
    (p, r) ∈ (τ.comp σ).links ↔
      ∃ q, (p, q) ∈ τ.links ∧ (q, r) ∈ σ.links := by
  rw [show (τ.comp σ).links =
      (τ.links.flatMap (fun l => σ.links.filterMap (fun m =>
        if l.2 = m.1 then some (l.1, m.2) else none))).dedup
      from rfl, List.mem_dedup]
  simp only [List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, q⟩, hτ, ⟨q', r'⟩, hσ, hif⟩
    split at hif
    · rename_i hqq
      injection hif with hpair
      injection hpair with h1 h2
      subst h1
      subst h2
      subst hqq
      exact ⟨q, hτ, hσ⟩
    · simp at hif
  · rintro ⟨q, hτ, hσ⟩
    exact ⟨(p, q), hτ, (q, r), hσ, by simp⟩

theorem mem_comp_dropped {src mid tgt : Boundary}
    {τ : Tau src mid} {σ : Tau mid tgt} {p : PortRef} :
    p ∈ (τ.comp σ).dropped ↔
      p ∈ τ.dropped ∨
        (p ∈ src.ports ∧ p ∉ τ.dropped ∧
          (∃ q, (p, q) ∈ τ.links) ∧
            ∀ q, (p, q) ∈ τ.links → q ∈ σ.dropped) := by
  simp [comp, List.mem_dedup, List.mem_filter, allTargetsDropped_iff,
    ]

theorem mem_comp_created {src mid tgt : Boundary}
    {τ : Tau src mid} {σ : Tau mid tgt} {p : PortRef} :
    p ∈ (τ.comp σ).created ↔
      p ∈ σ.created ∨
        (p ∈ tgt.ports ∧ p ∉ σ.created ∧
          (∃ q, (q, p) ∈ σ.links) ∧
            ∀ q, (q, p) ∈ σ.links → q ∈ τ.created) := by
  simp [comp, List.mem_dedup, List.mem_filter, allSourcesCreated_iff,
    ]

/-- Dropped ports of a composition, at a source-boundary port:
already dropped by the first factor, or linked by it only to
ports the second factor drops. -/
theorem mem_comp_dropped_of_mem {src mid tgt : Boundary}
    {τ : Tau src mid} {σ : Tau mid tgt} {p : PortRef}
    (hp : p ∈ src.ports) :
    p ∈ (τ.comp σ).dropped ↔
      p ∈ τ.dropped ∨
        ((∃ q, (p, q) ∈ τ.links) ∧
          ∀ q, (p, q) ∈ τ.links → q ∈ σ.dropped) := by
  rw [mem_comp_dropped]
  constructor
  · rintro (h | ⟨-, -, hex, hall⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hex, hall⟩
  · rintro (h | ⟨hex, hall⟩)
    · exact Or.inl h
    · by_cases hd : p ∈ τ.dropped
      · exact Or.inl hd
      · exact Or.inr ⟨hp, hd, hex, hall⟩

/-- Created ports of a composition, at a target-boundary port:
already created by the second factor, or linked by it only from
ports the first factor creates. -/
theorem mem_comp_created_of_mem {src mid tgt : Boundary}
    {τ : Tau src mid} {σ : Tau mid tgt} {p : PortRef}
    (hp : p ∈ tgt.ports) :
    p ∈ (τ.comp σ).created ↔
      p ∈ σ.created ∨
        ((∃ q, (q, p) ∈ σ.links) ∧
          ∀ q, (q, p) ∈ σ.links → q ∈ τ.created) := by
  rw [mem_comp_created]
  constructor
  · rintro (h | ⟨-, -, hex, hall⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hex, hall⟩
  · rintro (h | ⟨hex, hall⟩)
    · exact Or.inl h
    · by_cases hc : p ∈ σ.created
      · exact Or.inl hc
      · exact Or.inr ⟨hp, hc, hex, hall⟩

/-- Composition preserves accepted accounting: if both factors
account for every port exactly once, so does their composition.
In particular an intermediate drop or creation is propagated, not
lost, and no port becomes accounted for that a factor left
unaccounted, since acceptance of the factors leaves no such
port. -/
theorem comp_correspondenceVerdict_accept
    {src mid tgt : Boundary} {τ : Tau src mid} {σ : Tau mid tgt}
    (hτ : τ.correspondenceVerdict = .accept)
    (hσ : σ.correspondenceVerdict = .accept) :
    (τ.comp σ).correspondenceVerdict = .accept := by
  rw [correspondenceVerdict_accept_iff] at hτ hσ ⊢
  obtain ⟨hτlinks, hτsrc, hτtgt, hτdrop, hτcreate,
    -, -, -⟩ := hτ
  obtain ⟨hσlinks, hσsrc, hσtgt, hσdrop, hσcreate,
    -, -, -⟩ := hσ
  refine ⟨?_, ?_, ?_, ?_, ?_, List.nodup_dedup _,
    List.nodup_dedup _, List.nodup_dedup _⟩
  · intro l hl
    obtain ⟨p, r⟩ := l
    rw [mem_comp_links] at hl
    obtain ⟨q, hτl, hσl⟩ := hl
    have h1 := hτlinks (p, q) hτl
    have h2 := hσlinks (q, r) hσl
    exact ⟨h1.1, h2.2.1, h1.2.2.trans h2.2.2⟩
  · intro p hp
    rcases hτsrc p hp with ⟨hd, hnl⟩ | ⟨hd, ⟨q, hq⟩⟩
    · refine Or.inl ⟨mem_comp_dropped.mpr (Or.inl hd), ?_⟩
      rintro ⟨r, hr⟩
      rw [mem_comp_links] at hr
      obtain ⟨q, hτl, -⟩ := hr
      exact hnl ⟨q, hτl⟩
    · by_cases hcomp : ∃ r, (p, r) ∈ (τ.comp σ).links
      · refine Or.inr ⟨?_, hcomp⟩
        rw [mem_comp_dropped]
        rintro (h | ⟨-, -, -, hall⟩)
        · exact hd h
        · obtain ⟨r, hr⟩ := hcomp
          rw [mem_comp_links] at hr
          obtain ⟨q', hτl, hσl⟩ := hr
          have hq'mid : q' ∈ mid.ports :=
            (hτlinks (p, q') hτl).2.1
          rcases hσsrc q' hq'mid with ⟨hdrop, hnl⟩ | ⟨hdrop, -⟩
          · exact hnl ⟨r, hσl⟩
          · exact hdrop (hall q' hτl)
      · refine Or.inl ⟨?_, hcomp⟩
        rw [mem_comp_dropped]
        refine Or.inr ⟨hp, hd, ⟨q, hq⟩, fun q' hτl => ?_⟩
        have hq'mid : q' ∈ mid.ports :=
          (hτlinks (p, q') hτl).2.1
        rcases hσsrc q' hq'mid with ⟨hdrop, -⟩ | ⟨-, ⟨r, hσl⟩⟩
        · exact hdrop
        · exact absurd ⟨r, mem_comp_links.mpr ⟨q', hτl, hσl⟩⟩
            hcomp
  · intro p hp
    rcases hσtgt p hp with ⟨hc, hnl⟩ | ⟨hc, ⟨q, hq⟩⟩
    · refine Or.inl ⟨mem_comp_created.mpr (Or.inl hc), ?_⟩
      rintro ⟨r, hr⟩
      rw [mem_comp_links] at hr
      obtain ⟨q, -, hσl⟩ := hr
      exact hnl ⟨q, hσl⟩
    · by_cases hcomp : ∃ r, (r, p) ∈ (τ.comp σ).links
      · refine Or.inr ⟨?_, hcomp⟩
        rw [mem_comp_created]
        rintro (h | ⟨-, -, -, hall⟩)
        · exact hc h
        · obtain ⟨r, hr⟩ := hcomp
          rw [mem_comp_links] at hr
          obtain ⟨q', hτl, hσl⟩ := hr
          have hq'mid : q' ∈ mid.ports :=
            (hσlinks (q', p) hσl).1
          rcases hτtgt q' hq'mid with ⟨hcreate, hnl⟩ |
            ⟨hcreate, -⟩
          · exact hnl ⟨r, hτl⟩
          · exact hcreate (hall q' hσl)
      · refine Or.inl ⟨?_, hcomp⟩
        rw [mem_comp_created]
        refine Or.inr ⟨hp, hc, ⟨q, hq⟩, fun q' hσl => ?_⟩
        have hq'mid : q' ∈ mid.ports :=
          (hσlinks (q', p) hσl).1
        rcases hτtgt q' hq'mid with ⟨hcreate, -⟩ |
          ⟨-, ⟨r, hτl⟩⟩
        · exact hcreate
        · exact absurd ⟨r, mem_comp_links.mpr ⟨q', hτl, hσl⟩⟩
            hcomp
  · intro p hp
    rw [mem_comp_dropped] at hp
    rcases hp with h | ⟨hp, -⟩
    · exact hτdrop p h
    · exact hp
  · intro p hp
    rw [mem_comp_created] at hp
    rcases hp with h | ⟨hp, -⟩
    · exact hσcreate p h
    · exact hp

/-- Left identity, for an accepted correspondence: composing
with the identity on the source boundary changes neither links,
drops, nor creations. Acceptance is a hypothesis, not a
consequence: without it, composition would silently discard
links and drops naming ports outside the boundary. -/
theorem id_comp_equiv {src tgt : Boundary} {τ : Tau src tgt}
    (hτ : τ.correspondenceVerdict = .accept) :
    ((id src).comp τ).Equiv τ := by
  obtain ⟨hlinks, -, -, hdrop, -, -, -, -⟩ :=
    correspondenceVerdict_accept_iff.mp hτ
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨p, r⟩
    rw [mem_comp_links]
    constructor
    · rintro ⟨q, hq, hl⟩
      rw [mem_id_links] at hq
      obtain ⟨rfl, -⟩ := hq
      exact hl
    · intro hl
      exact ⟨p, mem_id_links.mpr ⟨rfl, (hlinks (p, r) hl).1⟩,
        hl⟩
  · intro p
    rw [mem_comp_dropped]
    constructor
    · rintro (h | ⟨hp, -, ⟨q, hq⟩, hall⟩)
      · simp [id] at h
      · rw [mem_id_links] at hq
        obtain ⟨rfl, -⟩ := hq
        exact hall _ (mem_id_links.mpr ⟨rfl, hp⟩)
    · intro hd
      refine Or.inr ⟨hdrop p hd, by simp [id],
        ⟨p, mem_id_links.mpr ⟨rfl, hdrop p hd⟩⟩, ?_⟩
      intro q hq
      rw [mem_id_links] at hq
      obtain ⟨rfl, -⟩ := hq
      exact hd
  · intro p
    rw [mem_comp_created]
    constructor
    · rintro (h | ⟨-, -, ⟨q, hq⟩, hall⟩)
      · exact h
      · have hqc := hall q hq
        simp [id] at hqc
    · intro h
      exact Or.inl h

/-- Right identity, for an accepted correspondence: composing
with the identity on the target boundary changes neither links,
drops, nor creations. -/
theorem comp_id_equiv {src tgt : Boundary} {τ : Tau src tgt}
    (hτ : τ.correspondenceVerdict = .accept) :
    (τ.comp (id tgt)).Equiv τ := by
  obtain ⟨hlinks, -, -, -, hcreate, -, -, -⟩ :=
    correspondenceVerdict_accept_iff.mp hτ
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨p, r⟩
    rw [mem_comp_links]
    constructor
    · rintro ⟨q, hl, hq⟩
      rw [mem_id_links] at hq
      obtain ⟨rfl, -⟩ := hq
      exact hl
    · intro hl
      exact ⟨r, hl,
        mem_id_links.mpr ⟨rfl, (hlinks (p, r) hl).2.1⟩⟩
  · intro p
    rw [mem_comp_dropped]
    constructor
    · rintro (h | ⟨-, -, ⟨q, hq⟩, hall⟩)
      · exact h
      · have hqd := hall q hq
        simp [id] at hqd
    · intro h
      exact Or.inl h
  · intro p
    rw [mem_comp_created]
    constructor
    · rintro (h | ⟨hp, -, ⟨q, hq⟩, hall⟩)
      · simp [id] at h
      · rw [mem_id_links] at hq
        obtain ⟨rfl, -⟩ := hq
        exact hall _ (mem_id_links.mpr ⟨rfl, hp⟩)
    · intro hc
      refine Or.inr ⟨hcreate p hc, by simp [id],
        ⟨p, mem_id_links.mpr ⟨rfl, hcreate p hc⟩⟩, ?_⟩
      intro q hq
      rw [mem_id_links] at hq
      obtain ⟨rfl, -⟩ := hq
      exact hc

/-- Associativity, for accepted correspondences: regrouping a
threefold composition changes neither links, drops, nor
creations. The accounting of the intermediate boundary is what
makes the drop and creation clauses agree: an intermediate port
is dropped or created by one factor, or linked through it, with
no third state for the two groupings to resolve differently.
Without acceptance the groupings can differ, because each
composition normalizes away entries the other grouping would
have propagated. -/
theorem comp_assoc_equiv {src mid tgt dst : Boundary}
    {τ : Tau src mid} {σ : Tau mid tgt} {ρ : Tau tgt dst}
    (hτ : τ.correspondenceVerdict = .accept)
    (hσ : σ.correspondenceVerdict = .accept)
    (hρ : ρ.correspondenceVerdict = .accept) :
    ((τ.comp σ).comp ρ).Equiv (τ.comp (σ.comp ρ)) := by
  obtain ⟨hτlinks, -, -, -, -, -, -, -⟩ :=
    correspondenceVerdict_accept_iff.mp hτ
  obtain ⟨-, hσsrc, hσtgt, -, -, -, -, -⟩ :=
    correspondenceVerdict_accept_iff.mp hσ
  obtain ⟨hρlinks, -, -, -, -, -, -, -⟩ :=
    correspondenceVerdict_accept_iff.mp hρ
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨p, s⟩
    simp only [mem_comp_links]
    constructor
    · rintro ⟨r, ⟨q, h1, h2⟩, h3⟩
      exact ⟨q, h1, r, h2, h3⟩
    · rintro ⟨q, h1, r, h2, h3⟩
      exact ⟨r, ⟨q, h1, h2⟩, h3⟩
  · intro p
    by_cases hp : p ∈ src.ports
    · have hleft : p ∈ ((τ.comp σ).comp ρ).dropped ↔
          (p ∈ τ.dropped ∨
            ((∃ q, (p, q) ∈ τ.links) ∧
              ∀ q, (p, q) ∈ τ.links → q ∈ σ.dropped)) ∨
            ((∃ r, (p, r) ∈ (τ.comp σ).links) ∧
              ∀ r, (p, r) ∈ (τ.comp σ).links →
                r ∈ ρ.dropped) := by
        rw [mem_comp_dropped_of_mem hp,
          mem_comp_dropped_of_mem hp]
      have hright : p ∈ (τ.comp (σ.comp ρ)).dropped ↔
          p ∈ τ.dropped ∨
            ((∃ q, (p, q) ∈ τ.links) ∧
              ∀ q, (p, q) ∈ τ.links →
                q ∈ (σ.comp ρ).dropped) :=
        mem_comp_dropped_of_mem hp
      rw [hleft, hright]
      constructor
      · rintro ((hd | ⟨hex, hall⟩) | ⟨hexr, hallr⟩)
        · exact Or.inl hd
        · exact Or.inr ⟨hex, fun q hq =>
            mem_comp_dropped.mpr (Or.inl (hall q hq))⟩
        · obtain ⟨r, hr⟩ := hexr
          rw [mem_comp_links] at hr
          obtain ⟨q, hpq, -⟩ := hr
          refine Or.inr ⟨⟨q, hpq⟩, ?_⟩
          intro q' hq'
          have hq'mid : q' ∈ mid.ports :=
            (hτlinks (p, q') hq').2.1
          rw [mem_comp_dropped_of_mem hq'mid]
          rcases hσsrc q' hq'mid with ⟨hd, -⟩ | ⟨-, hexσ⟩
          · exact Or.inl hd
          · exact Or.inr ⟨hexσ, fun r' hr' =>
              hallr r' (mem_comp_links.mpr ⟨q', hq', hr'⟩)⟩
      · rintro (hd | ⟨hex, hall⟩)
        · exact Or.inl (Or.inl hd)
        · by_cases hallσ :
              ∀ q, (p, q) ∈ τ.links → q ∈ σ.dropped
          · exact Or.inl (Or.inr ⟨hex, hallσ⟩)
          · push Not at hallσ
            obtain ⟨q0, hq0, hq0nd⟩ := hallσ
            have hq0mid : q0 ∈ mid.ports :=
              (hτlinks (p, q0) hq0).2.1
            obtain hexσ : ∃ r, (q0, r) ∈ σ.links := by
              rcases hσsrc q0 hq0mid with ⟨hd, -⟩ | ⟨-, hex⟩
              · exact absurd hd hq0nd
              · exact hex
            obtain ⟨r0, hr0⟩ := hexσ
            refine Or.inr
              ⟨⟨r0, mem_comp_links.mpr ⟨q0, hq0, hr0⟩⟩, ?_⟩
            intro r hr
            rw [mem_comp_links] at hr
            obtain ⟨q, hpq, hqr⟩ := hr
            have hqmid : q ∈ mid.ports :=
              (hτlinks (p, q) hpq).2.1
            have hqB := hall q hpq
            rw [mem_comp_dropped_of_mem hqmid] at hqB
            rcases hqB with hdσ | ⟨-, hallρ⟩
            · rcases hσsrc q hqmid with ⟨-, hnl⟩ | ⟨hnd, -⟩
              · exact absurd ⟨r, hqr⟩ hnl
              · exact absurd hdσ hnd
            · exact hallρ r hqr
    · have hleft : p ∈ ((τ.comp σ).comp ρ).dropped ↔
          p ∈ τ.dropped := by
        rw [mem_comp_dropped, mem_comp_dropped]
        simp [hp]
      have hright : p ∈ (τ.comp (σ.comp ρ)).dropped ↔
          p ∈ τ.dropped := by
        rw [mem_comp_dropped]
        simp [hp]
      rw [hleft, hright]
  · intro p
    by_cases hp : p ∈ dst.ports
    · have hleft : p ∈ ((τ.comp σ).comp ρ).created ↔
          p ∈ ρ.created ∨
            ((∃ r, (r, p) ∈ ρ.links) ∧
              ∀ r, (r, p) ∈ ρ.links →
                r ∈ (τ.comp σ).created) :=
        mem_comp_created_of_mem hp
      have hright : p ∈ (τ.comp (σ.comp ρ)).created ↔
          (p ∈ ρ.created ∨
            ((∃ r, (r, p) ∈ ρ.links) ∧
              ∀ r, (r, p) ∈ ρ.links → r ∈ σ.created)) ∨
            ((∃ q, (q, p) ∈ (σ.comp ρ).links) ∧
              ∀ q, (q, p) ∈ (σ.comp ρ).links →
                q ∈ τ.created) := by
        rw [mem_comp_created_of_mem hp,
          mem_comp_created_of_mem hp]
      rw [hleft, hright]
      constructor
      · rintro (hc | ⟨hexr, hallr⟩)
        · exact Or.inl (Or.inl hc)
        · by_cases hallσ :
              ∀ r, (r, p) ∈ ρ.links → r ∈ σ.created
          · exact Or.inl (Or.inr ⟨hexr, hallσ⟩)
          · push Not at hallσ
            obtain ⟨r0, hr0, hr0nc⟩ := hallσ
            have hr0tgt : r0 ∈ tgt.ports :=
              (hρlinks (r0, p) hr0).1
            obtain hexσ : ∃ q, (q, r0) ∈ σ.links := by
              rcases hσtgt r0 hr0tgt with ⟨hc, -⟩ | ⟨-, hex⟩
              · exact absurd hc hr0nc
              · exact hex
            obtain ⟨q0, hq0⟩ := hexσ
            refine Or.inr
              ⟨⟨q0, mem_comp_links.mpr ⟨r0, hq0, hr0⟩⟩, ?_⟩
            intro q hq
            rw [mem_comp_links] at hq
            obtain ⟨r, hqr, hrp⟩ := hq
            have hrtgt : r ∈ tgt.ports :=
              (hρlinks (r, p) hrp).1
            have hrA := hallr r hrp
            rw [mem_comp_created_of_mem hrtgt] at hrA
            rcases hrA with hcσ | ⟨-, hallτ⟩
            · rcases hσtgt r hrtgt with ⟨-, hnl⟩ | ⟨hnc, -⟩
              · exact absurd ⟨q, hqr⟩ hnl
              · exact absurd hcσ hnc
            · exact hallτ q hqr
      · rintro ((hc | ⟨hexr, hallr⟩) | ⟨hexq, hallq⟩)
        · exact Or.inl hc
        · exact Or.inr ⟨hexr, fun r hr =>
            mem_comp_created.mpr (Or.inl (hallr r hr))⟩
        · obtain ⟨q, hq⟩ := hexq
          rw [mem_comp_links] at hq
          obtain ⟨r, -, hrp⟩ := hq
          refine Or.inr ⟨⟨r, hrp⟩, ?_⟩
          intro r' hr'
          have hr'tgt : r' ∈ tgt.ports :=
            (hρlinks (r', p) hr').1
          rw [mem_comp_created_of_mem hr'tgt]
          rcases hσtgt r' hr'tgt with ⟨hc, -⟩ | ⟨-, hexσ⟩
          · exact Or.inl hc
          · exact Or.inr ⟨hexσ, fun q' hq' =>
              hallq q' (mem_comp_links.mpr ⟨r', hq', hr'⟩)⟩
    · have hleft : p ∈ ((τ.comp σ).comp ρ).created ↔
          p ∈ ρ.created := by
        rw [mem_comp_created]
        simp [hp]
      have hright : p ∈ (τ.comp (σ.comp ρ)).created ↔
          p ∈ ρ.created := by
        rw [mem_comp_created, mem_comp_created]
        simp [hp]
      rw [hleft, hright]

/-! Specification examples: 1:N links, declared drop and
creation, unaccounted ports, and definite conflicts. The
boundaries carry a placeholder type term; correspondence
accounting does not inspect types. -/

private def exampleType : Term :=
  .ctor .type ⟨"example", "type"⟩ []

private def oneInput : Boundary :=
  ⟨[(0, exampleType)], []⟩

private def twoInputs : Boundary :=
  ⟨[(0, exampleType), (1, exampleType)], []⟩

private def emptyBoundary : Boundary :=
  ⟨[], []⟩

/-- 1:N: one source input linked to two target inputs. -/
example :
    (⟨[(⟨.input, 0⟩, ⟨.input, 0⟩),
        (⟨.input, 0⟩, ⟨.input, 1⟩)], [], [],
      "example"⟩ :
      Tau oneInput twoInputs).correspondenceVerdict =
        .accept := by
  decide

/-- 1:0 by declaration: a dropped source port is accounted for.
Whether dropping it is legal is not decided here. -/
example :
    (⟨[], [⟨.input, 0⟩], [], "example"⟩ :
      Tau oneInput emptyBoundary).correspondenceVerdict =
        .accept := by
  decide

/-- 0:1 by declaration: a created target port is accounted for. -/
example :
    (⟨[], [], [⟨.input, 0⟩], "example"⟩ :
      Tau emptyBoundary oneInput).correspondenceVerdict =
        .accept := by
  decide

/-- An unaccounted port is `unknown`, not a silent drop. -/
example :
    (⟨[], [], [], "example"⟩ :
      Tau oneInput emptyBoundary).correspondenceVerdict =
        .unknown := by
  decide

/-- A port both dropped and linked rejects. -/
example :
    (⟨[(⟨.input, 0⟩, ⟨.input, 0⟩)], [⟨.input, 0⟩], [],
      "example"⟩ :
      Tau oneInput oneInput).correspondenceVerdict =
        .reject := by
  decide

/-- A link crossing from input to output rejects. -/
example :
    (⟨[(⟨.input, 0⟩, ⟨.output, 0⟩)], [], [], "example"⟩ :
      Tau oneInput ⟨[], [(0, exampleType)]⟩).correspondenceVerdict =
        .reject := by
  decide

/-- Composition erases a definite defect of a factor: this
correspondence rejects (a link from a port outside the source
boundary, beside a drop and a creation of the real port), yet
composing it after the identity accepts, because the invalid
link does not survive composition. Acceptance of a composition
therefore never licenses an unjudged factor; the identity and
associativity laws above are stated for accepted factors for
exactly this reason. -/
example :
    (⟨[(⟨.input, 1⟩, ⟨.input, 0⟩)], [⟨.input, 0⟩],
        [⟨.input, 0⟩], "example"⟩ :
      Tau oneInput oneInput).correspondenceVerdict = .reject ∧
    ((id oneInput).comp
      (⟨[(⟨.input, 1⟩, ⟨.input, 0⟩)], [⟨.input, 0⟩],
          [⟨.input, 0⟩], "example"⟩ :
        Tau oneInput oneInput)).correspondenceVerdict =
      .accept := by
  decide

#print axioms Boundary.mem_ports_iff
#print axioms sourceVerdict_accept_iff
#print axioms correspondenceVerdict_accept_iff
#print axioms id_correspondenceVerdict
#print axioms mem_comp_links
#print axioms comp_correspondenceVerdict_accept
#print axioms correspondenceVerdict_accept_of_equiv
#print axioms id_comp_equiv
#print axioms comp_id_equiv
#print axioms comp_assoc_equiv

end Tau

end Essence
