import Essence.InlineSplice
import Essence.Interpret
import Essence.LoopCall

/-!
# Inliner driver

The driver layer above the hygienic inlining judgment and the
splice construction. It enumerates call sites, resolves callees
against a supplied definition registry, generates fresh renaming
and block identities, and applies accepted candidates greedily.
It decides nothing the judgment layer owns: a candidate is applied
only when the hygienic gate and the morphism judgment both accept,
exactly as for a single-site rule.

Call graph, recursion, and cost are driver policy, not judgment.
Policy therefore produces a decision separate from any verdict:

- `selected`: policy admits the site; the gate and morphism
  judgments decide it.
- `declined`: policy refuses the site, because the callee is
  definitely recursive under a no-recursion policy or its body
  cost exceeds the supplied bound. Declining is not a rejection
  of the site by any judgment, and a declined site neither blocks
  nor certifies anything beyond the policy.
- `undecided`: policy cannot decide, because the callee does not
  resolve to exactly one registered definition, or recursion is
  undecided under a no-recursion policy. An undecided site blocks
  convergence: absence of a decision is not evidence that no
  inlining applies.

Recursion is three-valued for the same reason. A call-graph path
from callee back to caller is definite recursion. Absence of a
path is definite non-recursion only when the call graph is
complete: every call-like operation in every registered body
resolves to a registered definition. An external or indirect call
makes the graph incomplete, and non-recursion undecided, because
the unregistered body could call back.

Cost is the operation count of the callee body at every depth.
It is a strategy measure, not a legality or profitability claim;
the bound is supplied by policy and compared, never derived.

Report semantics reuse the engine taxonomy. `converged` is a
fixpoint relative to the supplied registry and policy: final
enumeration has no accepted selected candidate, no undecided or
unknown selected candidate, and no cast residue in a selected
target. Declined sites may remain; convergence does not claim
they were inlined, judged illegal, or absent. `blocked`,
`castResidue`, `partialProgress`, `fuelExhausted`, and `skipped`
(no definitions supplied, so nothing was examined) keep their
engine meanings. Fuel bounds total applied steps, which is also
what bounds inlining under a recursion-allowing policy; the
driver proves no termination of inlining itself.
-/

namespace Essence

namespace Inliner

/-- Driver policy: recursion admission, an optional body-cost
bound, and the operation declarations recognized as calls beside
direct definition uses and readable callee attributes.
`callUnknownDecls` are declarations whose call membership is
undecided: their instances are enumerated as possible call
sites, so an indirect or conditional call is an undecided
candidate rather than a silently missed one. -/
structure Policy where
  allowRecursive : Bool
  maxCost : Option Nat
  callDecls : List CtorId
  callUnknownDecls : List CtorId := []

/-- Policy whose call declarations are derived from a declaration
context by `Call.supplyOf`: declared `CallOpInterface`
membership supplies `callDecls`, undecided membership supplies
`callUnknownDecls`. The supply is a lower bound — C++-only
registration is invisible to it — so convergence under this
policy is relative to the derived supply, never a claim that
every call-like operation was enumerated. -/
def Policy.fromContext (ctx : DeclarationContext)
    (allowRecursive : Bool) (maxCost : Option Nat) : Policy :=
  let supply := Call.supplyOf ctx
  { allowRecursive := allowRecursive
    maxCost := maxCost
    callDecls := supply.decls
    callUnknownDecls := supply.unknowns.map Prod.fst }

theorem Policy.fromContext_callDecls {ctx : DeclarationContext}
    {allowRecursive : Bool} {maxCost : Option Nat} {id : CtorId}
    (h : id ∈ (Policy.fromContext ctx allowRecursive maxCost).callDecls) :
    Call.membershipVerdict ctx id = .accept :=
  (Call.mem_supplyOf_decls.mp h).2

theorem Policy.fromContext_callUnknownDecls
    {ctx : DeclarationContext} {allowRecursive : Bool}
    {maxCost : Option Nat} {id : CtorId}
    (h : id ∈ (Policy.fromContext ctx allowRecursive
      maxCost).callUnknownDecls) :
    Call.membershipVerdict ctx id = .unknown := by
  unfold Policy.fromContext at h
  simp only [List.mem_map] at h
  obtain ⟨⟨id', reason⟩, hmem, hid⟩ := h
  simp only [Prod.fst] at hid
  subst hid
  exact Call.mem_supplyOf_unknowns_membership hmem

/-- Everything a driver run is certified against: the engine
judgment context, inlining hook and legality registrations, the
destination symbol table, supplied branch/return identities, the
definition registry, policy, and the caller identity recursion is
judged against. -/
structure Config where
  engine : Engine.Context
  inlineFuel : Nat
  hooks : Inline.Hooks
  opLegality : List Inline.OpLegality
  table : SymbolTable
  branchDecl : CtorId
  returnDecls : List CtorId
  definitions : List Definition
  policy : Policy
  caller : CtorId

/-- Policy decision for one call site, kept apart from verdicts. -/
inductive Decision where
  | selected
  | declined
  | undecided
deriving DecidableEq, Repr

/-- Three-valued recursion of a callee relative to a caller. -/
inductive Recursion where
  | recursive
  | nonRecursive
  | undecided
deriving DecidableEq, Repr

/-- Whether an operation carries a callee attribute at all,
readable or not. -/
def hasCalleeAttr (op : Operation) : Bool :=
  (op.properties ++ op.inherentAttrs).any (fun a => a.1 = "callee")

/-- Call-like operations: a supplied call declaration, a
declaration of undecided call membership, a readable or
unreadable callee attribute, or a direct use of a registered
definition. An indirect call carries no callee attribute, so
without its declaration in one of the two lists it would be
silently missed; with it, an unresolved callee is an undecided
candidate. Other operations are not call sites and generate no
candidate; that is enumeration scope, not a verdict. -/
def callLike (cfg : Config) (op : Operation) : Bool :=
  op.decl ∈ cfg.policy.callDecls ∨
    op.decl ∈ cfg.policy.callUnknownDecls ∨ hasCalleeAttr op ∨
    cfg.definitions.any (fun d => d.id = op.decl)

theorem callLike_of_callDecl {cfg : Config} {op : Operation}
    (h : op.decl ∈ cfg.policy.callDecls) :
    callLike cfg op = true := by
  simp [callLike, h]

theorem callLike_of_callUnknownDecl {cfg : Config} {op : Operation}
    (h : op.decl ∈ cfg.policy.callUnknownDecls) :
    callLike cfg op = true := by
  simp [callLike, h]

/-- The call-graph target name of an operation, when readable: a
flat callee reference, or a direct definition use. -/
def targetName (cfg : Config) (op : Operation) : Option String :=
  match Inline.calleeName op with
  | some name => some name
  | none =>
      if cfg.definitions.any (fun d => d.id = op.decl)
      then some op.decl.name else none

/-- Call-graph edges out of one registered name. Duplicate
registrations under one name contribute all their edges; the
graph does not silently pick a body. -/
def edgesOf (cfg : Config) (name : String) : List String :=
  (cfg.definitions.filter (fun d => d.id.name = name)).flatMap
    (fun d => (Definition.regionOps d.graph.body).filterMap
      (targetName cfg))

/-- Call-graph completeness: every call-like operation in every
registered body resolves to a registered definition. External,
indirect, and unreadable calls make the graph incomplete. -/
def callGraphComplete (cfg : Config) : Bool :=
  cfg.definitions.all (fun d =>
    (Definition.regionOps d.graph.body).all (fun op =>
      !callLike cfg op ||
        (match targetName cfg op with
         | some name =>
             cfg.definitions.any (fun e => e.id.name = name)
         | none => false)))

/-- Bounded reachability over call-graph names, visiting each
name once. The bound is the registry size: a shortest path
repeats no name, so it needs no more steps than there are
registered definitions. -/
def reachesAux (cfg : Config) :
    Nat → List String → String → String → Bool
  | 0, _, src, tgt => src = tgt
  | fuel + 1, visited, src, tgt =>
      src = tgt ||
        (src ∉ visited &&
          (edgesOf cfg src).any
            (fun next => reachesAux cfg fuel (src :: visited)
              next tgt))

/-- Whether one name reaches another in the call graph. -/
def reaches (cfg : Config) (src tgt : String) : Bool :=
  reachesAux cfg (cfg.definitions.length + 1) [] src tgt

/-- Recursion of a callee relative to the caller: a path back is
definite; no path is definite only under a complete call graph. -/
def recursion (cfg : Config) (callee : Definition) : Recursion :=
  if reaches cfg callee.id.name cfg.caller.name then .recursive
  else if callGraphComplete cfg then .nonRecursive
  else .undecided

/-- Self-recursion is definite, whatever the call graph's
completeness. -/
theorem recursion_self {cfg : Config} {callee : Definition}
    (h : callee.id.name = cfg.caller.name) :
    recursion cfg callee = .recursive := by
  unfold recursion reaches
  cases cfg.definitions.length with
  | zero => simp [reachesAux, h]
  | succ n => simp [reachesAux, h]

/-- Body cost under policy: operations at every depth. -/
def cost (d : Definition) : Nat :=
  (Definition.regionOps d.graph.body).length

/-- Policy decision for a resolved callee. Cost refusal is
definite even when recursion is undecided; recursion refusal
requires definite recursion, and undecided recursion under a
no-recursion policy is undecided, never declined by default. -/
def policyDecision (cfg : Config) (d : Definition) : Decision :=
  match cfg.policy.maxCost with
  | some bound =>
      if cost d > bound then .declined
      else policyDecisionRecursion cfg d
  | none => policyDecisionRecursion cfg d
where
  policyDecisionRecursion (cfg : Config) (d : Definition) :
      Decision :=
    match recursion cfg d with
    | .recursive =>
        if cfg.policy.allowRecursive then .selected else .declined
    | .nonRecursive => .selected
    | .undecided =>
        if cfg.policy.allowRecursive then .selected else .undecided

theorem policyDecision_declined_of_cost {cfg : Config}
    {d : Definition} {bound : Nat}
    (hbound : cfg.policy.maxCost = some bound)
    (hcost : cost d > bound) :
    policyDecision cfg d = .declined := by
  unfold policyDecision
  rw [hbound]
  simp [hcost]

theorem policyDecision_declined_of_recursive {cfg : Config}
    {d : Definition}
    (hcost : ∀ bound, cfg.policy.maxCost = some bound →
      ¬ cost d > bound)
    (hrec : recursion cfg d = .recursive)
    (hallow : cfg.policy.allowRecursive = false) :
    policyDecision cfg d = .declined := by
  unfold policyDecision policyDecision.policyDecisionRecursion
  cases hbound : cfg.policy.maxCost with
  | none => simp [hrec, hallow]
  | some bound =>
      simp [hcost bound hbound, hrec, hallow]

mutual

/-- Nesting depth of a region: one plus the deepest operation
region depth below it. -/
def regionDepth : Region → Nat
  | ⟨_, blocks⟩ =>
      1 + blocks.foldl (fun acc b => max acc (blockDepth b)) 0

def blockDepth : Block → Nat
  | ⟨_, _, ops⟩ =>
      ops.foldl (fun acc op => max acc (opDepth op)) 0

def opDepth : Operation → Nat
  | ⟨_, _, _, _, _, _, _, regions⟩ =>
      regions.foldl (fun acc r => max acc (regionDepth r)) 0

end

/-- Every occurrence path in a region, at every depth. The
enumeration fuel is the region's own nesting depth, so no call
site is silently beyond the bound: a nested region's depth is
strictly below its parent's. -/
def regionPaths (r : Region) : List Canonicalize.Path :=
  Canonicalize.allPaths (regionDepth r) r

mutual

/-- Every block identity in a region, at every depth. -/
def regionBlockIds : Region → List BlockId
  | ⟨_, blocks⟩ => blocks.flatMap blockBlockIds

def blockBlockIds : Block → List BlockId
  | ⟨id, _, ops⟩ => id :: ops.flatMap opBlockIds

def opBlockIds : Operation → List BlockId
  | ⟨_, _, _, _, _, _, _, regions⟩ =>
      regions.flatMap regionBlockIds

end

/-- Fresh value base above every value identity appearing in the
host boundary or body, defined or used. -/
def freshValueBase (host : Graph) : Nat :=
  ((host.boundary.inputs ++ host.boundary.outputs).map Prod.fst ++
    Graph.regionDefs host.body ++
    Graph.regionUses host.body).foldl max 0 + 1

/-- Generated renaming: boundary inputs substitute to call
operands in order; internal definitions rename to fresh
identities. Generation is strategy; the hygienic judgment
re-checks freshness, capture, and substitution. -/
def generatedRenaming (host : Graph) (d : Definition)
    (call : Operation) : Splice.Renaming :=
  (d.graph.boundary.inputs.map Prod.fst).zip call.operands ++
    (Graph.regionDefs d.graph.body).zipIdx.map
      (fun p => (p.1, freshValueBase host + p.2))

/-- Generated block renaming to identities fresh in the host. -/
def blockRenaming (host : Graph) (d : Definition) :
    List (BlockId × BlockId) :=
  let base := (regionBlockIds host.body).foldl max 0 + 1
  d.graph.body.blocks.zipIdx.map
    (fun p => (p.1.id, base + p.2))

/-- Generated splice plan: supplied branch/return identities, a
continuation identity fresh in the host and against the renamed
body blocks. -/
def plan (cfg : Config) (host : Graph) (d : Definition) :
    InlineSplice.Plan where
  branchDecl := cfg.branchDecl
  returnDecls := cfg.returnDecls
  continuation :=
    (regionBlockIds host.body).foldl max 0 + 1 +
      d.graph.body.blocks.length

/-- One enumerated call-site candidate. `verdict` is the judgment
verdict for a selected site — hygienic gate and morphism
judgment conjoined — and `unknown` for an undecided site. A
declined site carries no judgment; its `verdict` is never read
as one, and classification ignores it. -/
structure Candidate where
  path : Canonicalize.Path
  decision : Decision
  verdict : Verdict
  target : Graph

/-- The verdict under which a candidate may be applied: only a
selected site, and only on judgment acceptance. Policy refusal
and policy indecision are not acceptance under any reading. -/
def acceptVerdict (c : Candidate) : Verdict :=
  match c.decision with
  | .selected => c.verdict
  | _ => .reject

theorem acceptVerdict_declined {c : Candidate}
    (h : c.decision = .declined) :
    acceptVerdict c = .reject := by
  unfold acceptVerdict
  rw [h]

theorem acceptVerdict_undecided {c : Candidate}
    (h : c.decision = .undecided) :
    acceptVerdict c = .reject := by
  unfold acceptVerdict
  rw [h]

/-- Candidate generation at one occurrence. A non-call operation
generates none. A call resolving to other than exactly one
registered definition is undecided with the host as target:
external and ambiguous callees are not silently skipped, and no
splice is invented for them. -/
def candidateAt (cfg : Config) (host : Graph)
    (path : Canonicalize.Path) (op : Operation) :
    Option Candidate :=
  if !callLike cfg op then none
  else
    match cfg.definitions.filter (fun d =>
        decide (d.id = op.decl) ||
          decide (Inline.calleeName op = some d.id.name)) with
    | [d] =>
        match policyDecision cfg d with
        | .selected =>
            let ρ := generatedRenaming host d op
            let β := blockRenaming host d
            let target := InlineSplice.splice cfg.inlineFuel
              (plan cfg host d) path host d ρ β
            some ⟨path, .selected,
              Verdict.and
                (InlineSplice.gateVerdict cfg.engine.declarations
                  cfg.engine.oracle cfg.inlineFuel
                  cfg.engine.noTerminator cfg.hooks
                  cfg.opLegality cfg.table (plan cfg host d)
                  host path d ρ β)
                (Engine.candidateVerdict cfg.engine
                  ⟨"inline", fun _ => []⟩ host target),
              target⟩
        | .declined => some ⟨path, .declined, .unknown, host⟩
        | .undecided => some ⟨path, .undecided, .unknown, host⟩
    | _ => some ⟨path, .undecided, .unknown, host⟩

/-- Every call-site candidate in the host, at every depth.
Enumeration is exhaustive over call-like operations; judgment
and policy classification happen per candidate, never by
omission. -/
def candidates (cfg : Config) (host : Graph) : List Candidate :=
  (regionPaths host.body).filterMap (fun path =>
    (Canonicalize.opAtPath host.body path).bind
      (candidateAt cfg host path))

/-- An unresolved or ambiguous callee is an undecided candidate,
not an absent one. -/
theorem candidateAt_unresolved {cfg : Config} {host : Graph}
    {path : Canonicalize.Path} {op : Operation} {c : Candidate}
    (hcall : callLike cfg op = true)
    (hmatch : ∀ d, cfg.definitions.filter (fun e =>
        decide (e.id = op.decl) ||
          decide (Inline.calleeName op = some e.id.name)) ≠ [d])
    (h : candidateAt cfg host path op = some c) :
    c.decision = .undecided ∧ c.verdict = .unknown ∧
      c.target = host := by
  unfold candidateAt at h
  rw [if_neg (by simp [hcall])] at h
  match hfilter : cfg.definitions.filter (fun d =>
      decide (d.id = op.decl) ||
        decide (Inline.calleeName op = some d.id.name)) with
  | [] => simp only [hfilter] at h; have hc : c = ⟨path, .undecided, .unknown, host⟩ := Option.some.inj h.symm; subst hc; exact ⟨rfl, rfl, rfl⟩
  | [d] => exact absurd hfilter (hmatch d)
  | _ :: _ :: _ => simp only [hfilter] at h; have hc : c = ⟨path, .undecided, .unknown, host⟩ := Option.some.inj h.symm; subst hc; exact ⟨rfl, rfl, rfl⟩

/-- Classification of a completed enumeration with no accepted
selected candidate, reusing the engine taxonomy. Cast residue
in a selected target is definite; an undecided site or an
unknown selected verdict blocks; declined sites are ignored,
because policy refusal is neither blockage nor convergence
evidence about judgments. -/
def classify (cs : List Candidate) : Engine.Report :=
  if cs.any (fun c => c.decision = .selected ∧
      castResidueVerdict (Definition.regionOps c.target.body) =
        .reject) then
    .castResidue
  else if cs.any (fun c => c.decision ≠ .declined ∧
      c.verdict = .unknown) then
    .blocked
  else
    .converged

/-- An undecided site blocks convergence, however the remaining
sites classify. -/
theorem classify_blocked_of_undecided {cs : List Candidate}
    {c : Candidate} (hmem : c ∈ cs)
    (hdec : c.decision = .undecided)
    (hverdict : c.verdict = .unknown)
    (hcast : ∀ d ∈ cs, d.decision = .selected →
      castResidueVerdict (Definition.regionOps d.target.body) ≠
        .reject) :
    classify cs = .blocked := by
  unfold classify
  rw [if_neg, if_pos]
  · rw [List.any_eq_true]
    exact ⟨c, hmem, by simp [hdec, hverdict]⟩
  · intro h
    rw [List.any_eq_true] at h
    obtain ⟨d, hd, hp⟩ := h
    simp only [decide_eq_true_eq] at hp
    exact hcast d hd hp.1 hp.2

/-- Greedy driver run bounded by fuel. Each step re-enumerates
call sites in the new graph — inlined bodies may expose further
calls — and applies the first accepted selected candidate. -/
def runAux (cfg : Config) : Nat → Nat → Graph → Engine.Outcome
  | 0, applied, g =>
      let cs := candidates cfg g
      if cfg.definitions.isEmpty then ⟨g, .skipped, applied⟩
      else if cs.any (fun c => acceptVerdict c = .accept) then
        ⟨g, if applied = 0 then .fuelExhausted
          else .partialProgress, applied⟩
      else ⟨g, classify cs, applied⟩
  | fuel + 1, applied, g =>
      if cfg.definitions.isEmpty then ⟨g, .skipped, applied⟩
      else
        match Engine.firstAcceptedBy acceptVerdict
            (candidates cfg g) with
        | some c => runAux cfg fuel (applied + 1) c.target
        | none => ⟨g, classify (candidates cfg g), applied⟩

/-- Run the inliner driver with a fuel bound on applied steps. -/
def run (cfg : Config) (fuel : Nat) (g : Graph) :
    Engine.Outcome :=
  runAux cfg fuel 0 g

theorem runAux_zero (cfg : Config) (applied : Nat) (g : Graph) :
    runAux cfg 0 applied g =
      (let cs := candidates cfg g
       if cfg.definitions.isEmpty then ⟨g, .skipped, applied⟩
       else if cs.any (fun c => acceptVerdict c = .accept) then
         ⟨g, if applied = 0 then .fuelExhausted
           else .partialProgress, applied⟩
       else ⟨g, classify cs, applied⟩) := rfl

theorem runAux_succ (cfg : Config) (fuel applied : Nat)
    (g : Graph) :
    runAux cfg (fuel + 1) applied g =
      (if cfg.definitions.isEmpty then ⟨g, .skipped, applied⟩
       else
         match Engine.firstAcceptedBy acceptVerdict
             (candidates cfg g) with
         | some c => runAux cfg fuel (applied + 1) c.target
         | none => ⟨g, classify (candidates cfg g), applied⟩) :=
  rfl

/-- No definitions supplied: nothing was examined, and vacuous
enumeration is not convergence. -/
example (cfg : Config) (fuel : Nat) (g : Graph)
    (h : cfg.definitions = []) :
    (run cfg fuel g).report = .skipped := by
  unfold run
  cases fuel with
  | zero => rw [runAux_zero]; simp [h]
  | succ fuel => rw [runAux_succ]; simp [h]

/-- Applied steps are bounded by fuel, under either recursion
policy. -/
theorem runAux_applied_le (cfg : Config) :
    ∀ (fuel applied : Nat) (g : Graph),
      (runAux cfg fuel applied g).applied ≤ applied + fuel := by
  intro fuel
  induction fuel with
  | zero =>
      intro applied g
      rw [runAux_zero]
      dsimp only
      split <;> simp
      split <;> simp
  | succ fuel ih =>
      intro applied g
      rw [runAux_succ]
      split
      · simp
      · split
        · rename_i c _
          have := ih (applied + 1) c.target
          omega
        · simp

/-- Classification alone certifies absence of blockage and cast
residue among non-declined candidates; absence of acceptance is
a property of the run that calls it, proved below. -/
theorem classify_converged {cs : List Candidate}
    (h : classify cs = .converged) :
    (∀ c ∈ cs, c.decision ≠ .declined →
      c.verdict ≠ .unknown) ∧
      ∀ c ∈ cs, c.decision = .selected →
        castResidueVerdict
          (Definition.regionOps c.target.body) ≠ .reject := by
  unfold classify at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · rename_i hcast hblocked
      constructor
      · intro c hc hdec hunk
        apply hblocked
        rw [List.any_eq_true]
        exact ⟨c, hc, by simp [hdec, hunk]⟩
      · intro c hc hdec hcastc
        apply hcast
        rw [List.any_eq_true]
        exact ⟨c, hc, by simp [hdec, hcastc]⟩

/-- A converged run certifies its final graph relative to the
registry and policy: enumerating call sites there yields no
accepted selected candidate, no undecided or unknown
non-declined candidate, and no cast residue in a selected
target. Declined sites may remain and are not certified away. -/
theorem runAux_converged (cfg : Config) :
    ∀ (fuel applied : Nat) (g : Graph),
      (runAux cfg fuel applied g).report = .converged →
      ∀ c ∈ candidates cfg (runAux cfg fuel applied g).graph,
        acceptVerdict c ≠ .accept ∧
          (c.decision ≠ .declined → c.verdict ≠ .unknown) ∧
          (c.decision = .selected →
            castResidueVerdict
              (Definition.regionOps c.target.body) ≠ .reject) := by
  intro fuel
  induction fuel with
  | zero =>
      intro applied g h c hc
      rw [runAux_zero] at h hc
      dsimp only at h hc
      by_cases hempty : cfg.definitions.isEmpty = true
      · rw [if_pos hempty] at h; simp at h
      · rw [if_neg hempty] at h hc
        by_cases hacc : (candidates cfg g).any
            (fun c => acceptVerdict c = .accept) = true
        · rw [if_pos hacc] at h
          split at h <;> simp at h
        · rw [if_neg hacc] at h hc
          have hclass := classify_converged h
          refine ⟨?_, hclass.1 c hc, hclass.2 c hc⟩
          intro hcacc
          apply hacc
          rw [List.any_eq_true]
          exact ⟨c, hc, by simp [hcacc]⟩
  | succ fuel ih =>
      intro applied g h c hc
      rw [runAux_succ] at h hc
      by_cases hempty : cfg.definitions.isEmpty = true
      · rw [if_pos hempty] at h; simp at h
      · rw [if_neg hempty] at h hc
        cases hmatch : Engine.firstAcceptedBy acceptVerdict
            (candidates cfg g) with
        | some cand =>
            rw [hmatch] at h hc
            exact ih (applied + 1) cand.target h c hc
        | none =>
            rw [hmatch] at h hc
            have hclass := classify_converged h
            refine ⟨?_, hclass.1 c hc, hclass.2 c hc⟩
            intro hcacc
            obtain ⟨b, hb⟩ :=
              Engine.firstAcceptedBy_complete hc hcacc
            rw [hmatch] at hb
            simp at hb

/-- An applied candidate passed both judgments: the hygienic
gate and the morphism judgment. Policy selection alone applies
nothing, and neither judgment alone applies anything. -/
theorem applied_judgments {cfg : Config} {host : Graph}
    {c : Candidate} (hmem : c ∈ candidates cfg host)
    (hacc : acceptVerdict c = .accept) :
    c.decision = .selected ∧
      ∃ (path : Canonicalize.Path) (op : Operation)
        (d : Definition),
        Canonicalize.opAtPath host.body path = some op ∧
        cfg.definitions.filter (fun e =>
          decide (e.id = op.decl) ||
            decide (Inline.calleeName op = some e.id.name)) = [d] ∧
        policyDecision cfg d = .selected ∧
        InlineSplice.gateVerdict cfg.engine.declarations
            cfg.engine.oracle cfg.inlineFuel
            cfg.engine.noTerminator cfg.hooks cfg.opLegality
            cfg.table (plan cfg host d) host path d
            (generatedRenaming host d op) (blockRenaming host d) =
          .accept ∧
        Engine.candidateVerdict cfg.engine
            ⟨"inline", fun _ => []⟩ host c.target = .accept := by
  unfold candidates at hmem
  rw [List.mem_filterMap] at hmem
  obtain ⟨path, _, hbind⟩ := hmem
  cases hop : Canonicalize.opAtPath host.body path with
  | none => simp [hop] at hbind
  | some op =>
      rw [hop] at hbind
      change candidateAt cfg host path op = some c at hbind
      unfold candidateAt at hbind
      cases hcall : callLike cfg op with
      | true =>
          rw [if_neg (by simp [hcall])] at hbind
          match hfilter : cfg.definitions.filter (fun e =>
              decide (e.id = op.decl) ||
                decide (Inline.calleeName op = some e.id.name)) with
          | [d] =>
              simp only [hfilter] at hbind
              match hdecision : policyDecision cfg d with
              | .selected =>
                  simp only [hdecision] at hbind
                  simp only [Option.some.injEq] at hbind
                  subst hbind
                  refine ⟨rfl, path, op, d, hop, hfilter,
                    hdecision, ?_, ?_⟩
                  · simp only [acceptVerdict] at hacc
                    exact (Verdict.and_accept_iff.mp hacc).1
                  · exact (Verdict.and_accept_iff.mp hacc).2
              | .declined =>
                  simp only [hdecision] at hbind
                  simp only [Option.some.injEq] at hbind
                  subst hbind
                  unfold acceptVerdict at hacc; simp at hacc
              | .undecided =>
                  simp only [hdecision] at hbind
                  simp only [Option.some.injEq] at hbind
                  subst hbind
                  unfold acceptVerdict at hacc; simp at hacc
          | [] =>
              simp only [hfilter] at hbind
              simp only [Option.some.injEq] at hbind
              subst hbind
              unfold acceptVerdict at hacc; simp at hacc
          | _ :: _ :: _ =>
              simp only [hfilter] at hbind
              simp only [Option.some.injEq] at hbind
              subst hbind
              unfold acceptVerdict at hacc; simp at hacc
      | false =>
          rw [if_pos (by simp [hcall])] at hbind
          simp at hbind

/-- An applied candidate's target is well-formed and cast-free by
morphism acceptance; the driver adds no acceptance of its own. -/
theorem applied_wellFormed {cfg : Config} {host : Graph}
    {c : Candidate} (hmem : c ∈ candidates cfg host)
    (hacc : acceptVerdict c = .accept) :
    WellFormed.graphVerdict cfg.engine.declarations
        cfg.engine.oracle cfg.engine.wfFuel
        cfg.engine.noTerminator c.target = .accept ∧
      castResidueVerdict (Definition.regionOps c.target.body) =
        .accept :=
by
  obtain ⟨_, _, _, _, _, _, _, _, hmorph⟩ :=
    applied_judgments hmem hacc
  exact Engine.applied_target_wellFormed hmorph

/-- An indirect call declaration, as ingested from ODS trait
position, is supplied automatically: no callee attribute exists
to enumerate it by, so declared membership is the only channel,
and it is enough. -/
example :
    (⟨"func", "call_indirect"⟩ : CtorId) ∈
      (Policy.fromContext
        (declarationContextOf coreTraitRegistry coreInterfaceRegistry
          [{ dialect := "func", mnemonic := "call_indirect"
             operands := [⟨"callee", .single,
               ⟨"AnyType", .cPred "(true)"⟩⟩]
             results := [], attributes := [], regions := []
             successors := []
             traits := [.interfaceTrait Call.callInterfaceId
               false false]
             hooks := [], provenance := "FuncOps.td" }])
        false none).callDecls := by
  apply Call.mem_supplyOf_decls.mpr
  constructor
  · simp [declarationContextOf, interpret, regionKindAbsenceClaim, destinationStyleAbsenceClaim, traitChannelsClosed, regionKindEvidence, suppliedRegionKind, claimsRegionKindInterface]
  · simp [Call.membershipVerdict, DeclarationContext.summary?,
      declarationContextOf, interpret, regionKindAbsenceClaim, destinationStyleAbsenceClaim, traitChannelsClosed, regionKindEvidence, suppliedRegionKind, claimsRegionKindInterface, compileTraits, compileTrait,
      TraitCompilation.append, TraitCompilation.summary,
      TraitCompilation.empty, MechanismSummary.interfaceVerdicts,
      Verdict.consensus, InterfaceClaim.normalize,
      SummaryRegistry.lookup, Environment.lookup]

/-- Conditional call membership is supplied as unknown, not
dropped and not promoted to a call declaration. -/
example :
    let ctx := declarationContextOf coreTraitRegistry
      coreInterfaceRegistry
      [{ dialect := "example", mnemonic := "maybe_call"
         operands := [], results := [], attributes := []
         regions := [], successors := []
         traits := [.interfaceTrait Call.callInterfaceId false true]
         hooks := [], provenance := "example" }]
    (⟨"example", "maybe_call"⟩ : CtorId) ∈
        (Policy.fromContext ctx false none).callUnknownDecls ∧
      (⟨"example", "maybe_call"⟩ : CtorId) ∉
        (Policy.fromContext ctx false none).callDecls := by
  intro ctx
  have hmembership :
      Call.membershipVerdict ctx ⟨"example", "maybe_call"⟩ =
        .unknown := by
    simp [ctx, Call.membershipVerdict, DeclarationContext.summary?,
      declarationContextOf, interpret, regionKindAbsenceClaim, destinationStyleAbsenceClaim, traitChannelsClosed, regionKindEvidence, suppliedRegionKind, claimsRegionKindInterface, compileTraits, compileTrait,
      TraitCompilation.append, TraitCompilation.summary,
      TraitCompilation.empty, MechanismSummary.interfaceVerdicts,
      Verdict.consensus, InterfaceClaim.normalize,
      SummaryRegistry.lookup, Environment.lookup]
  constructor
  · unfold Policy.fromContext
    apply List.mem_map.mpr
    refine ⟨(⟨"example", "maybe_call"⟩, "call-membership-unknown"),
      ?_, rfl⟩
    simp [Call.supplyOf, ctx, DeclarationContext.summary?,
      declarationContextOf, interpret, regionKindAbsenceClaim, destinationStyleAbsenceClaim, traitChannelsClosed, regionKindEvidence, suppliedRegionKind, claimsRegionKindInterface, compileTraits, compileTrait,
      TraitCompilation.append, TraitCompilation.summary,
      TraitCompilation.empty, MechanismSummary.interfaceVerdicts,
      Verdict.consensus, InterfaceClaim.normalize,
      SummaryRegistry.lookup, Environment.lookup]
  · intro hmem
    have := Policy.fromContext_callDecls hmem
    rw [hmembership] at this
    simp at this

#print axioms Policy.fromContext_callDecls
#print axioms Policy.fromContext_callUnknownDecls
#print axioms callLike_of_callUnknownDecl
#print axioms recursion_self
#print axioms policyDecision_declined_of_cost
#print axioms policyDecision_declined_of_recursive
#print axioms classify_blocked_of_undecided
#print axioms runAux_applied_le
#print axioms runAux_converged
#print axioms applied_judgments
#print axioms applied_wellFormed

end Inliner

end Essence

