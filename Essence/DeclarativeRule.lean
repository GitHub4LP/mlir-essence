import Essence.Formula

/-!
# Declarative rewrite rules as data

Declarative rewrites (`Pattern` / `Pat` in `PatternBase.td`, pinned
snapshot) are the one upstream rule surface that is declaration data
rather than a C++ body: a source DAG, result DAGs, constraint DAGs,
supplemental DAGs, and a benefit delta. Ingestion therefore captures
them in batch as rule records; no rule is transcribed by hand. The
native escape inside a DAG (`NativeCodeCall`) and multi-entity
constraints are bodies behind declared names: they keep the rule
body-axis unmodeled and its applicability `unknown`, never acceptance.
A rule record supplies a candidate for the morphism judgment; it
never accepts a rewrite by itself.
-/

namespace Essence

/-- One node of a declarative-rule DAG. Operation nodes name the
TableGen definition as declared; resolution to a kernel identity is
an environment fact supplied by ingestion, not guessed from the
name. A bound symbol is a pattern variable. A native leaf is the
`NativeCodeCall` escape: its expression is recorded verbatim and
its body is unmodeled. Literals are recorded as text. -/
inductive RuleDag where
  | op (defName : String) (argNames : List (Option String))
      (args : List RuleDag)
  | symbol (name : String)
  | native (expression : String) (args : List RuleDag)
  | literal (text : String)
deriving Repr

namespace RuleDag

/-- Operation definition names occurring in the DAG, in order. -/
def opNames : RuleDag → List String
  | .op n _ args => n :: (args.map opNames).flatten
  | .symbol _ => []
  | .native _ args => (args.map opNames).flatten
  | .literal _ => []

/-- Whether the DAG contains the native-code escape. -/
def hasNative : RuleDag → Bool
  | .op _ _ args => args.any hasNative
  | .symbol _ => false
  | .native _ _ => true
  | .literal _ => false

/-- Number of operation nodes: the default benefit base upstream
assigns a declarative rule before its declared delta. -/
def opCount : RuleDag → Nat
  | .op _ _ args => 1 + (args.map opCount).sum
  | .symbol _ => 0
  | .native _ args => (args.map opCount).sum
  | .literal _ => 0

/-- Node count, a fuel bound for DAG traversals. -/
def size : RuleDag → Nat
  | .op _ _ args => 1 + (args.map size).sum
  | .symbol _ => 1
  | .native _ args => 1 + (args.map size).sum
  | .literal _ => 1

/-- Binding names align with arguments at every operation node.
Misalignment is an ingestion defect the judgment reports as
`unknown`, never a silently truncated binding. -/
def namesAligned : RuleDag → Bool
  | .op _ names args =>
      names.length == args.length && args.all namesAligned
  | .symbol _ => true
  | .native _ args => args.all namesAligned
  | .literal _ => true

end RuleDag

/-- One ingested declarative rule: identity, the declared DAGs,
benefit delta, and provenance. Exactness is two-axis as for
declarations; a native leaf or a constraint DAG is a body-axis
reason, never a declaration-axis one. -/
structure DeclarativeRule where
  id : String
  source : RuleDag
  results : List RuleDag
  constraints : List RuleDag
  supplemental : List RuleDag
  benefitDelta : Int
  provenance : String
deriving Repr

namespace DeclarativeRule

/-- All DAGs the declaration carries. -/
def dags (r : DeclarativeRule) : List RuleDag :=
  r.source :: r.results ++ r.constraints ++ r.supplemental

/-- Body-axis reasons the declaration itself records: the native
escape and multi-entity constraints are C++ bodies behind declared
names. Empty means no such body is declared, not that the rule is
verified. -/
def bodyReasons (r : DeclarativeRule) : List String :=
  (if r.dags.any RuleDag.hasNative then ["native-code-call"] else []) ++
  (if r.constraints.isEmpty then [] else ["pattern-constraint"])

/-- Benefit as upstream computes it: source operation count plus
the declared delta. Benefit is driver strategy, never legality. -/
def benefit (r : DeclarativeRule) : Int :=
  (r.source.opCount : Int) + r.benefitDelta

/-- Applicability judgment against the ingested declaration names.
An operation name ingestion did not resolve is `unknown`, not a
rejection: the declaration may exist outside the ingested tree. A
declared native body or constraint is `unknown`: the record cannot
decide what the body does. Only a fully resolved, body-free record
accepts as a candidate; acceptance still does not accept any
rewrite, which remains the morphism judgment's question. -/
def verdict (known : List String) (r : DeclarativeRule) : Verdict :=
  if r.dags.all (fun d => d.opNames.all (fun n => known.contains n)) &&
      r.dags.all RuleDag.namesAligned &&
      r.bodyReasons.isEmpty then .accept else .unknown

theorem verdict_ne_reject (known : List String) (r : DeclarativeRule) :
    r.verdict known ≠ .reject := by
  unfold verdict
  split <;> simp

theorem verdict_unknown_of_native {known : List String}
    {r : DeclarativeRule} (h : r.dags.any RuleDag.hasNative = true) :
    r.verdict known = .unknown := by
  unfold verdict bodyReasons
  simp [h]

theorem verdict_unknown_of_unresolved {known : List String}
    {r : DeclarativeRule} {d : RuleDag} {n : String}
    (hd : d ∈ r.dags) (hn : n ∈ d.opNames) (hk : n ∉ known) :
    r.verdict known = .unknown := by
  unfold verdict
  rw [if_neg]
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    not_and]
  intro hall
  have := hall.1 d hd n hn
  simp [List.contains_iff_mem, hk] at this

end DeclarativeRule

/-- A rule registry is a list of ingested records; identity
uniqueness is a judgment, not a representation invariant. -/
abbrev DeclarativeRuleRegistry := List DeclarativeRule

namespace DeclarativeRuleRegistry

/-- Duplicate identities reject: two rules under one identity would
make selection depend on list order. -/
def verdict (reg : DeclarativeRuleRegistry) : Verdict :=
  if reg.Pairwise (fun a b => a.id ≠ b.id) then .accept else .reject

/-- Silent drops and phantom entries against a source inventory of
rule identities, computed as set differences. Reconciliation proves
bookkeeping relative to the supplied inventory only. -/
def silentDrops (inventory : List String)
    (reg : DeclarativeRuleRegistry) : List String :=
  inventory.filter (fun i => !(reg.map DeclarativeRule.id).contains i)

def phantomEntries (inventory : List String)
    (reg : DeclarativeRuleRegistry) : List String :=
  (reg.map DeclarativeRule.id).filter (fun i => !inventory.contains i)

theorem silentDrops_nil_of_cover {inventory : List String}
    {reg : DeclarativeRuleRegistry}
    (h : ∀ i ∈ inventory, i ∈ reg.map DeclarativeRule.id) :
    silentDrops inventory reg = [] := by
  unfold silentDrops
  rw [List.filter_eq_nil_iff]
  intro i hi
  simp [List.contains_iff_mem, h i hi]

end DeclarativeRuleRegistry

end Essence
