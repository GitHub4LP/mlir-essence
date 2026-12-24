import Essence.Legality

/-!
# Data layout environment judgment

Upstream data layout (`mlir/docs/DataLayout.md`, pinned snapshot in
`research/PROVENANCE.md`) is a scoped, open key-value environment:
specification attributes hold entries keyed by a type instance or by
a dialect identifier, scopes nest with the region structure, a type
class sees every entry whose key belongs to that class, and layout
property queries (size, alignment, index bitwidth) are answered by
interface hooks. Compatibility between nested scopes is likewise a
hook; upstream does not prescribe what it means.

This module models the environment layer and keeps the hook layer
opaque, per the environment standard:

- entry resolution over a scope chain (innermost first): the
  innermost scope carrying an exact-key entry decides, distinct
  exact values in that scope conflict, class-relevant entries
  without an exact key leave the answer to type-class
  interpolation, and no relevant entry leaves the type's natural
  layout. Conflict, interpolation, and natural layout are all
  `unknown` here — the specification verifier and the type hook
  that would decide them are opaque bodies — but they are distinct
  resolutions, not one collapsed absence.
- key relevance is typed: a type query sees entries of its type
  class (same constructor identity, any parameters) and never
  dialect-identifier entries; a dialect query sees only its own
  identifier. Cross-kind visibility would let one dialect's layout
  facts leak into another's query.
- a property query accepts only when resolution is exact and a
  registered query hook accepts under the oracle. An exact entry
  alone does not answer size or alignment; the computation is the
  hook's, and an unregistered hook is `unknown`, not a default
  layout. Upstream guarantees queries always answer; Essence
  records that guarantee as the hook obligation instead of
  inheriting a fabricated answer.
- nested-scope compatibility is a registered opaque predicate.
  Absent a claim it is `unknown`: nesting a scope is not evidence
  of compatibility, and a transformation touching a scoping
  operation inherits this obligation.
-/

namespace Essence

/-- Key of a data layout entry: a type instance, or a dialect
identifier for facts not tied to a type class. -/
inductive LayoutKey where
  | typeKey (ty : Term)
  | dialectKey (name : String)
deriving Repr

namespace LayoutKey

/-- Exact key identity. Type keys compare as terms; a type key is
never a dialect key. -/
def exact : LayoutKey → LayoutKey → Bool
  | .typeKey a, .typeKey b => Term.beq a b
  | .dialectKey a, .dialectKey b => a == b
  | _, _ => false

/-- Whether an entry key is relevant to a query key: same type
class (constructor identity, parameters free) for type queries,
the same identifier for dialect queries, never across kinds. -/
def relevant : LayoutKey → LayoutKey → Bool
  | .typeKey (.ctor _ id₁ _), .typeKey (.ctor _ id₂ _) => id₁ == id₂
  | .dialectKey a, .dialectKey b => a == b
  | _, _ => false

theorem exact_typeKey_refl (t : Term) :
    exact (.typeKey t) (.typeKey t) = true := by
  simp [exact, Term.beq_refl]

theorem relevant_cross_kind (t : Term) (name : String) :
    relevant (.typeKey t) (.dialectKey name) = false ∧
      relevant (.dialectKey name) (.typeKey t) = false := by
  cases t <;> exact ⟨rfl, rfl⟩

/-- A type query sees other instances of its type class: relevance
is by constructor identity, not by exact instance. -/
theorem relevant_type_class {id : CtorId} {ps qs : List Term} :
    relevant (.typeKey (.ctor .type id ps))
      (.typeKey (.ctor .type id qs)) = true := by
  simp [relevant]

end LayoutKey

/-- One data layout specification entry. The value is an attribute
term; its interpretation belongs to the owning type or dialect
hook, not to resolution. -/
structure LayoutEntry where
  key : LayoutKey
  value : Term
  provenance : String
deriving Repr

/-- A data layout specification: the entries one scope contributes.
A specification is partial by design; absence of an entry is not a
default value. -/
structure LayoutSpec where
  entries : List LayoutEntry
  provenance : String
deriving Repr

namespace LayoutSpec

/-- Values this specification assigns to exactly this key. -/
def exactValues (spec : LayoutSpec) (key : LayoutKey) :
    List Term :=
  (spec.entries.filter (fun e => key.exact e.key)).map
    LayoutEntry.value

/-- Whether this specification carries any entry relevant to the
query, exact or class-level. -/
def hasRelevant (spec : LayoutSpec) (key : LayoutKey) : Bool :=
  spec.entries.any (fun e => key.relevant e.key)

end LayoutSpec

/-- Outcome of resolving a key over a scope chain. The three
non-exact outcomes are distinct unknown kinds: conflicting exact
entries in the deciding scope, class-level entries whose
interpolation is the type hook's, and no relevant entry, where the
natural layout is the type hook's. -/
inductive LayoutResolution where
  | exact (value : Term)
  | conflict
  | classOnly
  | absent
deriving Repr

/-- Resolve a key over scopes listed innermost first. The
innermost scope with an exact entry decides: one distinct value
resolves, distinct values conflict. Scopes without an exact entry
do not override an outer exact entry, and class-relevant entries
anywhere in the chain are reported when no scope decides exactly. -/
def resolveLayout : List LayoutSpec → LayoutKey → LayoutResolution
  | [], _ => .absent
  | spec :: rest, key =>
      match spec.exactValues key with
      | [] =>
          match resolveLayout rest key with
          | .absent =>
              if spec.hasRelevant key then .classOnly else .absent
          | r => r
      | [v] => .exact v
      | v :: w :: _ =>
          if (v :: w :: []).all (fun x => Term.beq x v) &&
              (spec.exactValues key).all (fun x => Term.beq x v)
          then .exact v else .conflict

/-- Resolution verdict: only an exact resolution accepts.
Conflict, interpolation, and natural layout stay `unknown` with
their resolution recorded separately. -/
def LayoutResolution.verdict : LayoutResolution → Verdict
  | .exact _ => .accept
  | _ => .unknown

theorem resolveLayout_nil (key : LayoutKey) :
    resolveLayout [] key = .absent := rfl

theorem LayoutResolution.verdict_unknown_of_ne_exact
    {r : LayoutResolution}
    (h : ∀ v, r ≠ .exact v) : r.verdict = .unknown := by
  cases r with
  | exact v => exact absurd rfl (h v)
  | conflict => rfl
  | classOnly => rfl
  | absent => rfl

/-- An inner exact entry decides over an outer exact entry: scope
precedence is by nesting, and redefinition in a nested scope is
the mechanism, not a conflict. -/
theorem resolveLayout_inner_wins {inner outer : LayoutSpec}
    {key : LayoutKey} {v : Term}
    (h : inner.exactValues key = [v]) :
    resolveLayout [inner, outer] key = .exact v := by
  simp [resolveLayout, h]

/-- Distinct exact values in the deciding scope conflict; neither
wins by position within the specification. -/
theorem resolveLayout_conflict {spec : LayoutSpec}
    {key : LayoutKey} {v w : Term} {rest : List LayoutSpec}
    (h : spec.exactValues key = [v, w])
    (hne : Term.beq w v = false) :
    resolveLayout (spec :: rest) key = .conflict := by
  simp [resolveLayout, h, hne, Term.beq_refl]

/-- Class-relevant entries without an exact key do not resolve:
interpolation between instances is the type hook's computation. -/
theorem resolveLayout_classOnly {spec : LayoutSpec}
    {key : LayoutKey}
    (hexact : spec.exactValues key = [])
    (hrel : spec.hasRelevant key = true) :
    resolveLayout [spec] key = .classOnly := by
  simp [resolveLayout, hexact, hrel]

theorem resolveLayout_absent {spec : LayoutSpec} {key : LayoutKey}
    (hexact : spec.exactValues key = [])
    (hrel : spec.hasRelevant key = false) :
    resolveLayout [spec] key = .absent := by
  simp [resolveLayout, hexact, hrel]

/-- A layout property query: exact resolution conjoined with a
registered query hook decided by the oracle. The hook computes
size or alignment from the resolved entry; without a registered
hook the query is `unknown` even when the entry resolves, because
the entry's meaning is the hook's. -/
def layoutQueryVerdict (chain : List LayoutSpec) (key : LayoutKey)
    (hook : Option OpaquePred) (oracle : Oracle) : Verdict :=
  Verdict.and (resolveLayout chain key).verdict
    (match hook with
     | none => .unknown
     | some pred => oracle pred)

theorem layoutQueryVerdict_no_hook (chain : List LayoutSpec)
    (key : LayoutKey) (oracle : Oracle) :
    layoutQueryVerdict chain key none oracle ≠ .accept := by
  unfold layoutQueryVerdict
  cases h : (resolveLayout chain key).verdict <;> simp [Verdict.and]

theorem layoutQueryVerdict_absent (key : LayoutKey)
    (hook : Option OpaquePred) (oracle : Oracle) :
    layoutQueryVerdict [] key hook oracle ≠ .accept := by
  unfold layoutQueryVerdict
  rw [resolveLayout_nil]
  cases hook with
  | none => simp [LayoutResolution.verdict, Verdict.and]
  | some pred =>
      cases h : oracle pred <;> simp [h, LayoutResolution.verdict, Verdict.and]

/-- Nested-scope compatibility verdict: a registered opaque
predicate decided by the oracle. No claim is `unknown` — nesting
alone is not compatibility, and upstream prescribes no meaning
that could be inherited as a default. -/
def layoutCompatVerdict (claim : Option OpaquePred)
    (oracle : Oracle) : Verdict :=
  match claim with
  | none => .unknown
  | some pred => oracle pred

theorem layoutCompatVerdict_no_claim (oracle : Oracle) :
    layoutCompatVerdict none oracle = .unknown := rfl

theorem layoutCompatVerdict_claim (pred : OpaquePred)
    (oracle : Oracle) :
    layoutCompatVerdict (some pred) oracle = oracle pred := rfl

/-! Specification examples: scoped redefinition, class relevance
without exact resolution, and cross-kind isolation. -/

private def layoutTypeA : Term := .ctor .type ⟨"example", "a"⟩ []

private def layoutTypeA' : Term :=
  .ctor .type ⟨"example", "a"⟩ [.int 8]

private def layoutValue : Term := .ctor .attr ⟨"example", "v"⟩ []

example :
    resolveLayout
      [⟨[⟨.typeKey layoutTypeA, layoutValue, "example"⟩],
        "example"⟩]
      (.typeKey layoutTypeA) = .exact layoutValue := by
  have h : (⟨[⟨.typeKey layoutTypeA, layoutValue, "example"⟩],
      "example"⟩ : LayoutSpec).exactValues
        (.typeKey layoutTypeA) = [layoutValue] := by
    simp [LayoutSpec.exactValues, LayoutKey.exact, layoutTypeA,
      layoutValue, Term.beq_refl]
  simp [resolveLayout, h]

/-- An entry for another instance of the same type class is
relevant but does not resolve the query exactly. -/
example :
    resolveLayout
      [⟨[⟨.typeKey layoutTypeA', layoutValue, "example"⟩],
        "example"⟩]
      (.typeKey layoutTypeA) = .classOnly := by
  apply resolveLayout_classOnly
  · simp [LayoutSpec.exactValues, LayoutKey.exact, layoutTypeA,
      layoutTypeA', layoutValue, Term.beq, Term.beqList]
  · simp [LayoutSpec.hasRelevant, LayoutKey.relevant, layoutTypeA,
      layoutTypeA', layoutValue]

/-- A dialect-identifier entry is invisible to a type query. -/
example :
    resolveLayout
      [⟨[⟨.dialectKey "example.endianness", layoutValue,
          "example"⟩], "example"⟩]
      (.typeKey layoutTypeA) = .absent := by
  simp [resolveLayout, LayoutSpec.exactValues, LayoutSpec.hasRelevant,
    LayoutKey.exact, LayoutKey.relevant, layoutTypeA, layoutValue]

#print axioms resolveLayout_inner_wins
#print axioms resolveLayout_conflict
#print axioms layoutQueryVerdict_no_hook
#print axioms layoutCompatVerdict_no_claim

end Essence
