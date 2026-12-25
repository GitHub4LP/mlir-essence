import Essence.Correspondence
import Essence.Legality
import Essence.LoopCall

/-!
# Call-site co-conversion

Signature conversion does not end at the callable: every call
site must move with it. Upstream, signature conversion rewrites
the callable's type and the conversion driver rewrites call
operands and results through the same type converter
(`DialectConversion.md`, pinned snapshot); a call site left at
the source types is not a partially converted program, it is a
call to a signature that no longer exists. This module states
that obligation as a judgment over a `CallableCorr`: the source
call agrees with the source signature, the target call agrees
with the target signature, both name the linked callable, and
the signature τ discharges its grouped materialization
obligation. Agreement reuses `Call.signatureVerdict`, so an
unresolved callee stays `unknown` and a definite type mismatch
rejects; nothing here re-derives signature checking. Indirect
calls, variadic callables, and argument/result attributes are
not modeled; a call whose callable has no co-conversion
record is `unknown`, not identity-converted by default.
-/

namespace Essence

namespace CallSiteConversion

structure CallSite where
  callee : String
  operandTypes : List Term
  resultTypes : List Term

private def sigTypes (b : Boundary) : List Term × List Term :=
  (b.inputs.map Prod.snd, b.outputs.map Prod.snd)

/-- Call-site co-conversion verdict for one callable: both
calls name the linked callable, the source call agrees with
the source signature, the target call agrees with the target
signature, and the signature τ discharges grouped
materialization. -/
def verdict (k : CallableCorr) (srcCall tgtCall : CallSite)
    (reg : MaterializationRegistry) : Verdict :=
  Verdict.and
    (if srcCall.callee = k.srcName ∧ tgtCall.callee = k.tgtName
     then .accept else .reject)
    (Verdict.and
      (Call.signatureVerdict srcCall.operandTypes
        srcCall.resultTypes (some (sigTypes k.srcSig)))
      (Verdict.and
        (Call.signatureVerdict tgtCall.operandTypes
          tgtCall.resultTypes (some (sigTypes k.tgtSig)))
        (k.sigTau.groupedBoundaryVerdict reg)))

/-- Without a co-conversion record for the callee, the call
site's fate is `unknown`: absence of a record is not an
identity conversion. -/
def verdictOfOption : Option CallableCorr → CallSite →
    CallSite → MaterializationRegistry → Verdict
  | none, _, _, _ => .unknown
  | some k, srcCall, tgtCall, reg => verdict k srcCall tgtCall reg

theorem verdictOfOption_none (srcCall tgtCall : CallSite)
    (reg : MaterializationRegistry) :
    verdictOfOption none srcCall tgtCall reg = .unknown := rfl

theorem verdict_accept_iff {k : CallableCorr}
    {srcCall tgtCall : CallSite}
    {reg : MaterializationRegistry} :
    verdict k srcCall tgtCall reg = .accept ↔
      srcCall.callee = k.srcName ∧ tgtCall.callee = k.tgtName ∧
      Call.signatureVerdict srcCall.operandTypes
          srcCall.resultTypes (some (sigTypes k.srcSig)) =
        .accept ∧
      Call.signatureVerdict tgtCall.operandTypes
          tgtCall.resultTypes (some (sigTypes k.tgtSig)) =
        .accept ∧
      k.sigTau.groupedBoundaryVerdict reg = .accept := by
  unfold verdict
  simp only [Verdict.and_accept_iff]
  constructor
  · rintro ⟨hname, hsrc, htgt, hmat⟩
    by_cases h : srcCall.callee = k.srcName ∧
        tgtCall.callee = k.tgtName
    · exact ⟨h.1, h.2, hsrc, htgt, hmat⟩
    · simp [h] at hname
  · rintro ⟨h1, h2, hsrc, htgt, hmat⟩
    exact ⟨by simp [h1, h2], hsrc, htgt, hmat⟩

/-- Acceptance synchronizes the target call with the converted
signature: the target call's types are checked against the
target signature, never carried over from the source call. -/
theorem target_signature_accept_of_verdict_accept
    {k : CallableCorr} {srcCall tgtCall : CallSite}
    {reg : MaterializationRegistry}
    (h : verdict k srcCall tgtCall reg = .accept) :
    Call.signatureVerdict tgtCall.operandTypes
        tgtCall.resultTypes (some (sigTypes k.tgtSig)) =
      .accept :=
  (verdict_accept_iff.mp h).2.2.2.1

/-- A target call whose types definitely disagree with the
converted signature rejects the co-conversion, however the
source call and materialization stand. -/
theorem verdict_reject_of_target_mismatch {k : CallableCorr}
    {srcCall tgtCall : CallSite}
    {reg : MaterializationRegistry}
    (h : Call.signatureVerdict tgtCall.operandTypes
        tgtCall.resultTypes (some (sigTypes k.tgtSig)) =
      .reject) :
    verdict k srcCall tgtCall reg = .reject := by
  unfold verdict
  rw [Verdict.and_reject_iff]
  right
  rw [Verdict.and_reject_iff]
  right
  rw [Verdict.and_reject_iff]
  exact Or.inl h


#print axioms verdictOfOption_none
#print axioms verdict_accept_iff
#print axioms target_signature_accept_of_verdict_accept
#print axioms verdict_reject_of_target_mismatch

end CallSiteConversion

end Essence
