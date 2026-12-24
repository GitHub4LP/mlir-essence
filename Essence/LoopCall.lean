import Essence.Graph
import Essence.Mechanism

/-!
# Loop-like and call interface judgments

`LoopLikeOpInterface` (`LoopLikeInterface.td`, pinned snapshot)
exposes loop-carried variables through per-operation methods:
inits, region iter_args, yielded values, and optional loop
results. Which values those are is capability, opaque here. The
interface verifier (`verifyLoopLikeOpInterface`) is, over the
supplied lists, fully determined: init and iter_arg counts match;
a nonempty yielded list and a present loop-result list match the
iter_arg count; and, unless the operation also implements
`RegionBranchOpInterface` (which defers type compatibility to its
own hook), corresponding types are equal. Checking below judges
exactly that relation over declared lists; it does not borrow the
capability that supplies them, and capability stays `unknown`.

`CallOpInterface` / `CallableOpInterface` (`CallInterfaces.td`)
have no automatic interface verifier; checking is the helper
`verifyCallOpInterface`, invoked by operation verifiers, which
requires forwarded operand/result types to match the callee
signature exactly. An unresolved callee verifies nothing
upstream; here that is `unknown`, never borrowed accept. The
remaining determined content is structural: an operation must not provide both interfaces;
forwarded operand and result ranges are contiguous sub-ranges;
argument/result attribute arrays are absent or match the
argument/result counts. Callee identity, resolution, and which
operands forward are per-operation capability and stay `unknown`.
Declared membership does determine one thing exactly: which
declarations are call-like, as a lower bound. `Call.supplyOf`
derives that supply from a declaration context for enumerators
such as the inliner, naming undecided membership instead of
dropping it and never claiming completeness over C++-only
registration.
-/

namespace Essence

namespace LoopLike

def interfaceId : InterfaceId :=
  ⟨.op, ⟨"mlir", "LoopLikeOpInterface"⟩⟩

/-- Declared loop-carried structure: types of inits, region
iter_args, yielded values, and optional loop results, plus
whether type compatibility is deferred to
`RegionBranchOpInterface`. -/
structure Carried where
  inits : List Term
  iterArgs : List Term
  yielded : List Term
  loopResults : Option (List Term)
  deferTypes : Bool


def typesEq (a b : List Term) : Bool :=
  a.length == b.length && (a.zip b).all (fun p => Term.beq p.1 p.2)

/-- Checking verdict: the interface verifier's count and type
obligations over the declared lists. -/
def checkingVerdict (c : Carried) : Verdict :=
  if c.inits.length != c.iterArgs.length then .reject
  else if !c.yielded.isEmpty && c.yielded.length != c.iterArgs.length
    then .reject
  else if c.loopResults.any (·.length != c.iterArgs.length)
    then .reject
  else if c.deferTypes then .accept
  else if typesEq c.inits c.iterArgs &&
      (c.yielded.isEmpty || typesEq c.iterArgs c.yielded) &&
      c.loopResults.all (typesEq c.iterArgs) then .accept
  else .reject

theorem checking_reject_of_count_mismatch {c : Carried}
    (h : c.inits.length ≠ c.iterArgs.length) :
    checkingVerdict c = .reject := by
  simp [checkingVerdict, h]

theorem checking_accept_counts {c : Carried}
    (h : checkingVerdict c = .accept) :
    c.inits.length = c.iterArgs.length ∧
    (c.yielded.isEmpty ∨ c.yielded.length = c.iterArgs.length) ∧
    c.loopResults.all (·.length = c.iterArgs.length) := by
  by_cases h1 : c.inits.length = c.iterArgs.length
  · by_cases h2 : c.yielded.isEmpty ∨
        c.yielded.length = c.iterArgs.length
    · refine ⟨h1, h2, ?_⟩
      cases hr : c.loopResults with
      | none => simp
      | some rs =>
        by_cases h3 : rs.length = c.iterArgs.length
        · simp [h3]
        · exfalso
          cases h2 with
          | inl hy => simp [checkingVerdict, h1, hr, h3, hy] at h
          | inr hy => simp [checkingVerdict, h1, hr, h3, hy] at h
    · exfalso
      simp only [not_or] at h2
      simp [checkingVerdict, h1, h2.1, h2.2] at h
  · exfalso
    simp [checkingVerdict, h1] at h

/-- Capability verdict: which values are inits, iter_args, or
yielded is per-operation behavior. -/
def capabilityVerdict (_op : Operation) : Verdict := .unknown

theorem capability_ne_accept (op : Operation) :
    capabilityVerdict op ≠ .accept := by
  simp [capabilityVerdict]

#print axioms checking_accept_counts
#print axioms capability_ne_accept

end LoopLike

namespace Call

def callInterfaceId : InterfaceId :=
  ⟨.op, ⟨"mlir", "CallOpInterface"⟩⟩

def callableInterfaceId : InterfaceId :=
  ⟨.op, ⟨"mlir", "CallableOpInterface"⟩⟩

/-- Declared call structure: interface provision, forwarded
operand/result ranges as offset and length, and optional
argument/result attribute counts against argument/result
counts. -/
structure Shape where
  providesCall : Bool
  providesCallable : Bool
  operandCount : Nat
  forwardedOperands : Nat × Nat
  resultCount : Nat
  forwardedResults : Nat × Nat
  argAttrs : Option Nat
  argCount : Nat
  resAttrs : Option Nat
deriving DecidableEq, Repr

private def rangeOk (count : Nat) (r : Nat × Nat) : Bool :=
  r.1 + r.2 ≤ count

/-- Checking verdict: mutual exclusion, contiguous forwarded
ranges within bounds, and attribute-array arity. -/
def checkingVerdict (s : Shape) : Verdict :=
  if s.providesCall && s.providesCallable then .reject
  else if !rangeOk s.operandCount s.forwardedOperands then .reject
  else if !rangeOk s.resultCount s.forwardedResults then .reject
  else if s.argAttrs.any (· != s.argCount) then .reject
  else if s.resAttrs.any (· != s.resultCount) then .reject
  else .accept

theorem checking_reject_of_both {s : Shape}
    (h1 : s.providesCall = true) (h2 : s.providesCallable = true) :
    checkingVerdict s = .reject := by
  simp [checkingVerdict, h1, h2]

theorem checking_accept_forwarded_within {s : Shape}
    (h : checkingVerdict s = .accept) :
    s.forwardedOperands.1 + s.forwardedOperands.2 ≤ s.operandCount ∧
    s.forwardedResults.1 + s.forwardedResults.2 ≤ s.resultCount ∧
    ¬(s.providesCall && s.providesCallable) := by
  unfold checkingVerdict at h
  repeat' split at h
  · simp at h
  all_goals simp_all [rangeOk]

/-- Signature checking over declared forwarded and callee
types; `none` callee signature is the unresolved case. -/
def signatureVerdict (forwardedArgs forwardedResults : List Term)
    (callee : Option (List Term × List Term)) : Verdict :=
  match callee with
  | none => .unknown
  | some (argTypes, resultTypes) =>
    if LoopLike.typesEq forwardedArgs argTypes &&
        LoopLike.typesEq forwardedResults resultTypes
      then .accept else .reject

theorem signature_unknown_of_unresolved
    (a r : List Term) :
    signatureVerdict a r none = .unknown := rfl

theorem signature_reject_of_arg_count {a r at_ rt : List Term}
    (h : a.length ≠ at_.length) :
    signatureVerdict a r (some (at_, rt)) = .reject := by
  simp [signatureVerdict, LoopLike.typesEq, h]

/-- Declared `CallOpInterface` membership of one declaration in
context. Absence of a declaration, a summary, or a claim is
`unknown`, never rejection: membership may be supplied in C++
without an ODS trait, as `func.func` provides
`CallableOpInterface` without declaring it, so the declaration
data alone does not determine non-membership. -/
def membershipVerdict (ctx : DeclarationContext) (id : CtorId) :
    Verdict :=
  match ctx.summary? id with
  | some s =>
      match s.interfaceVerdicts callInterfaceId with
      | some v => v.membership
      | none => .unknown
  | none => .unknown

theorem membershipVerdict_unknown_of_no_summary
    {ctx : DeclarationContext} {id : CtorId}
    (h : ctx.summary? id = none) :
    membershipVerdict ctx id = .unknown := by
  unfold membershipVerdict
  rw [h]

theorem membershipVerdict_unknown_of_no_claim
    {ctx : DeclarationContext} {id : CtorId}
    {s : MechanismSummary} (hs : ctx.summary? id = some s)
    (h : s.interfaceVerdicts callInterfaceId = none) :
    membershipVerdict ctx id = .unknown := by
  simp [membershipVerdict, hs, h]

/-- Call declarations derived from a declaration context, with the
declarations whose call membership the context leaves undecided
named beside them. `decls` is a lower bound, not a census:
`completeness` stays `unknown` because C++-only registration is
invisible to declaration ingestion, and no derivation from
declarations can certify that no other operation is call-like.
A declaration with no call claim at all is not listed as an
unknown; that absence is exactly what `completeness` records.
A claim whose membership is undecided — conditional
(`extraClassOf`) or conflicting — is named in `unknowns`, so an
enumerator can surface its instances instead of silently
skipping a possible call. `CallableOpInterface` membership
supplies nothing here: a callable is a callee, not a call. -/
structure Supply where
  decls : List CtorId
  unknowns : List (CtorId × String)
  completeness : Verdict := .unknown
deriving Repr

/-- Derive the supply from every declaration identity in context.
Duplicate identities are derived once; conflicting summaries
behind one identity leave membership undecided by consensus and
land in `unknowns`, never resolved by entry order. -/
def supplyOf (ctx : DeclarationContext) : Supply :=
  let ids := (ctx.environment.declarations.map Declaration.id).eraseDups
  { decls := ids.filter (fun id => membershipVerdict ctx id = .accept)
    unknowns := ids.filterMap (fun id =>
      match ctx.summary? id with
      | none => some (id, "call-summary-missing")
      | some s =>
          match s.interfaceVerdicts callInterfaceId with
          | none => none
          | some v =>
              if v.membership = .unknown
              then some (id, "call-membership-unknown")
              else none)
    completeness := .unknown }

theorem mem_supplyOf_decls {ctx : DeclarationContext} {id : CtorId} :
    id ∈ (supplyOf ctx).decls ↔
      id ∈ (ctx.environment.declarations.map Declaration.id).eraseDups ∧
        membershipVerdict ctx id = .accept := by
  simp [supplyOf]

theorem mem_supplyOf_unknowns_membership {ctx : DeclarationContext}
    {id : CtorId} {reason : String}
    (h : (id, reason) ∈ (supplyOf ctx).unknowns) :
    membershipVerdict ctx id = .unknown := by
  unfold supplyOf at h
  simp only [List.mem_filterMap] at h
  obtain ⟨id', _, hsome⟩ := h
  cases hs : ctx.summary? id' with
  | none =>
      simp only [hs, Option.some.injEq, Prod.mk.injEq] at hsome
      obtain ⟨rfl, _⟩ := hsome
      simp [membershipVerdict, hs]
  | some s =>
      cases hv : s.interfaceVerdicts callInterfaceId with
      | none => simp [hs, hv] at hsome
      | some v =>
          by_cases hm : v.membership = .unknown
          · simp only [hs, hv, if_pos hm, Option.some.injEq,
              Prod.mk.injEq] at hsome
            obtain ⟨rfl, _⟩ := hsome
            simp [membershipVerdict, hs, hv, hm]
          · simp [hs, hv, hm] at hsome

/-- A supplied declaration is never also a named unknown: decided
membership and undecided membership do not overlap. -/
theorem supplyOf_decls_disjoint_unknowns {ctx : DeclarationContext}
    {id : CtorId} (h : id ∈ (supplyOf ctx).decls) :
    ∀ reason, (id, reason) ∉ (supplyOf ctx).unknowns := by
  intro reason hunk
  have hacc := (mem_supplyOf_decls.mp h).2
  have hunknown := mem_supplyOf_unknowns_membership hunk
  rw [hacc] at hunknown
  simp at hunknown

/-- Derivation from declarations never certifies its own
completeness. -/
theorem supplyOf_completeness_ne_accept (ctx : DeclarationContext) :
    (supplyOf ctx).completeness ≠ .accept := by
  simp [supplyOf]

/-- Capability verdict: callee identity and resolution are
per-operation behavior. -/
def capabilityVerdict (_op : Operation) : Verdict := .unknown

theorem capability_ne_accept (op : Operation) :
    capabilityVerdict op ≠ .accept := by
  simp [capabilityVerdict]

/-- A callable-only declaration is not supplied as a call, and
its call membership is unknown rather than rejected: the
callable claim decides nothing about the call interface. -/
example :
    let id : CtorId := ⟨"example", "callee"⟩
    let ctx : DeclarationContext :=
      ⟨⟨[⟨id, ⟨[], [], [], [], [], [], .top⟩, "example",
          ⟨.inexact ["example"], .modeled⟩, none, none, none⟩]⟩,
       ⟨[⟨id,
          ⟨[], [⟨callableInterfaceId, .declared, .accept, .unknown,
            .unknown, "CallInterfaces.td"⟩],
           .unknown "example", .unknown, []⟩,
          "example"⟩]⟩⟩
    id ∉ (supplyOf ctx).decls ∧
      membershipVerdict ctx id = .unknown := by
  decide +kernel

#print axioms checking_accept_forwarded_within
#print axioms capability_ne_accept
#print axioms mem_supplyOf_decls
#print axioms mem_supplyOf_unknowns_membership
#print axioms supplyOf_decls_disjoint_unknowns
#print axioms supplyOf_completeness_ne_accept

end Call

end Essence
