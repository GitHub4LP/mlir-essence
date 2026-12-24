import Essence.Trait

/-!
# OpAsm and RegionKind interface judgments

`RegionKindInterface` (`RegionKindInterface.td`/`.h`, pinned
snapshot) is a static capability query, `getRegionKind(index)`, with
no verifier and no default body: the kind is per-operation C++
behavior. Three corners are nevertheless declaration data. A
registered operation that does not implement the interface has SSACFG
regions by the upstream registered-op rule. The `HasOnlyGraphRegion`
trait determines graph kind for every index. `hasSSADominance` has a
declared default body, kind equality with SSACFG. Everything else —
a claimed interface with neither trait nor a modeled body — stays
`unknown`, and an unregistered operation's kind is `unknown`, never
the SSACFG default: upstream `mayHaveSSADominance` and
`mayBeGraphRegion` both answer true there, which is exactly the
three-valued state this judgment records.

`OpAsmOpInterface` (`OpAsmInterface.td`, pinned snapshot) is a
printing/parsing hook surface with no verifier: result, block
argument, and block naming hooks and a static default-dialect hook,
each with a declared default body (no names, empty dialect) that an
operation may override. The override bodies are capability and stay
`unknown` at summary level. What is checkable from the declaration
is the shape of a proposed naming: a result pack starts at a result
index of the operation, pack starts are distinct, and an alias
proposed through the dialect/type/attribute alias hooks
(`OpAsmDialectInterface.td`, `OpAsmInterface.td`) must not contain
`.` or end with a numeric digit. A naming that violates those
conditions is rejected however the hook body produced it; a naming
that satisfies them is not thereby the hook's output.
-/

namespace Essence

/-- Evidence for one region index's kind. `membership` is the
`RegionKindInterface` claim: `accept` claimed, `reject` absent over
a complete closed trait list, `unknown` undetermined.
`graphTrait` is the `HasOnlyGraphRegion` claim on the same scale.
`registered` is `accept` for a registered operation, `reject` for
an unregistered one, `unknown` when registration is undetermined. -/
structure RegionKindEvidence where
  registered : Verdict
  membership : Verdict
  graphTrait : Verdict
deriving Repr

/-- The region kind the evidence determines. The graph trait
determines graph kind; registered absence of the interface
determines SSACFG by the upstream rule; a claimed interface without
the trait, an unregistered operation, and undetermined evidence all
leave the kind `unknown`. -/
def regionKindOf (e : RegionKindEvidence) : RegionKind :=
  if e.graphTrait = .accept then .graph
  else if e.registered = .accept && e.membership = .reject then .ssacfg
  else .unknown

theorem regionKindOf_graphTrait {e : RegionKindEvidence}
    (h : e.graphTrait = .accept) : regionKindOf e = .graph := by
  simp [regionKindOf, h]

theorem regionKindOf_ssacfg {e : RegionKindEvidence}
    (hr : e.registered = .accept) (hm : e.membership = .reject)
    (hg : e.graphTrait ≠ .accept) : regionKindOf e = .ssacfg := by
  simp [regionKindOf, hr, hm, hg]

/-- A claimed interface without the graph trait determines no kind:
the `getRegionKind` body is per-operation behavior. -/
theorem regionKindOf_claimed_unknown {e : RegionKindEvidence}
    (hm : e.membership = .accept) (hg : e.graphTrait ≠ .accept) :
    regionKindOf e = .unknown := by
  simp [regionKindOf, hm, hg]

/-- An unregistered operation never inherits the SSACFG default. -/
theorem regionKindOf_unregistered_unknown {e : RegionKindEvidence}
    (hr : e.registered = .reject) (hg : e.graphTrait ≠ .accept) :
    regionKindOf e = .unknown := by
  simp [regionKindOf, hr, hg]

/-- `hasSSADominance` under its declared default body: SSACFG kind
requires SSA dominance, graph kind does not, unknown kind decides
neither. An operation overriding the method is outside this
judgment; the default is recorded, not assumed of every claim. -/
def ssaDominanceVerdict (kind : RegionKind) : Verdict :=
  match kind with
  | .ssacfg => .accept
  | .graph => .reject
  | .unknown => .unknown

theorem ssaDominanceVerdict_unknown :
    ssaDominanceVerdict .unknown = .unknown := rfl

/-- Upstream `mayHaveSSADominance` as a three-valued judgment:
unregistered operations and registered operations without the
interface may have SSA dominance; a determined graph kind may not;
a claimed interface with undetermined kind is `unknown`, not the
upstream boolean's conservative true. -/
def mayHaveSSADominance (e : RegionKindEvidence) : Verdict :=
  match regionKindOf e with
  | .ssacfg => .accept
  | .graph => .reject
  | .unknown =>
      if e.registered = .reject then .accept else .unknown

/-- Upstream `mayBeGraphRegion` as a three-valued judgment:
unregistered operations may be graph regions; registered absence of
the interface may not; a claimed interface with undetermined kind
is `unknown`. -/
def mayBeGraphRegion (e : RegionKindEvidence) : Verdict :=
  match regionKindOf e with
  | .graph => .accept
  | .ssacfg => .reject
  | .unknown =>
      if e.registered = .reject then .accept else .unknown

theorem mayBeGraphRegion_absent_reject {e : RegionKindEvidence}
    (hr : e.registered = .accept) (hm : e.membership = .reject)
    (hg : e.graphTrait ≠ .accept) :
    mayBeGraphRegion e = .reject := by
  simp [mayBeGraphRegion, regionKindOf_ssacfg hr hm hg]

theorem mayHaveSSADominance_unregistered {e : RegionKindEvidence}
    (hr : e.registered = .reject) (hg : e.graphTrait ≠ .accept) :
    mayHaveSSADominance e = .accept ∧ mayBeGraphRegion e = .accept := by
  simp [mayHaveSSADominance, mayBeGraphRegion,
    regionKindOf_unregistered_unknown hr hg, hr]

/-- Checking a proposed alias from an OpAsm alias hook. The
declaration states two conditions: no `.`, and no trailing numeric
digit. An empty alias is not decided by the declaration — it is
neither a stated alias nor the `NoAlias` result — so it is
`unknown`, not accepted. -/
def aliasVerdict (alias : String) : Verdict :=
  if alias.isEmpty then .unknown
  else if alias.any (· = '.') then .reject
  else if alias.back?.any Char.isDigit then .reject
  else .accept

theorem aliasVerdict_dot_reject {alias : String}
    (h : alias.any (· = '.') = true) (hne : alias.isEmpty = false) :
    aliasVerdict alias = .reject := by
  simp [aliasVerdict, h, hne]

theorem aliasVerdict_empty_unknown : aliasVerdict "" = .unknown := rfl

#guard aliasVerdict "my_alias" = .accept
#guard aliasVerdict "alias1" = .reject
#guard aliasVerdict "my.alias" = .reject

/-- Checking a proposed result-pack naming: each pack starts at a
result index of the operation and pack starts are distinct. The
names themselves are hook output; satisfying this shape does not
establish that the hook produced them. -/
def resultPackVerdict (numResults : Nat) (starts : List Nat) :
    Verdict :=
  if starts.all (· < numResults) && starts.Nodup then .accept
  else .reject

theorem resultPackVerdict_out_of_range {numResults start : Nat}
    {starts : List Nat} (h : start ∈ starts)
    (hr : numResults ≤ start) :
    resultPackVerdict numResults starts = .reject := by
  unfold resultPackVerdict
  have hall : starts.all (· < numResults) = false := by
    rw [List.all_eq_false]
    exact ⟨start, h, by simp [Nat.not_lt.mpr hr]⟩
  simp [hall]

theorem resultPackVerdict_accept {numResults : Nat}
    {starts : List Nat}
    (h : resultPackVerdict numResults starts = .accept) :
    (∀ s ∈ starts, s < numResults) ∧ starts.Nodup := by
  unfold resultPackVerdict at h
  split at h
  · rename_i hcond
    rw [Bool.and_eq_true_iff] at hcond
    exact ⟨fun s hs => of_decide_eq_true
      (List.all_eq_true.mp hcond.1 s hs),
      of_decide_eq_true hcond.2⟩
  · simp at h

example : resultPackVerdict 4 [0, 1, 3] = .accept := by decide
example : resultPackVerdict 4 [0, 4] = .reject := by decide
example : resultPackVerdict 4 [1, 1] = .reject := by decide

#print axioms regionKindOf_ssacfg
#print axioms regionKindOf_claimed_unknown
#print axioms mayBeGraphRegion_absent_reject
#print axioms aliasVerdict_dot_reject
#print axioms resultPackVerdict_accept

end Essence
