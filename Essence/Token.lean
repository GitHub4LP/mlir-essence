import Essence.Typing
import Essence.Mechanism

/-!
# Token values

A token is an SSA value of the builtin parameterless `token` type
(LangRef, Token Type; `Tokens.md`, pinned snapshot). Its identity is
its semantics: a use's definition is the semantic producer, so no
forwarding step may intervene between use and producer. The checkable
structural contract modeled here:

- an operation producing a token result, or owning a region whose
  entry block takes a token argument, must carry
  `TokenProducerTrait`;
- an operation consuming a token operand must carry
  `TokenConsumerTrait`;
- a token block argument in a non-entry block rejects: the parallel
  copy binding of a successor edge is forwarding;
- a token successor operand rejects for the same reason.

Trait presence is a mechanism-summary claim, so an unrecorded trait
beside a definite token is `unknown`, never a guessed boolean, and a
known-absent trait beside a definite token rejects. A value whose
type is unresolved or whose definition is outside the graph may be a
token: presence is then `unknown` and blocks acceptance without
manufacturing a rejection.

Not decided here, each a stated boundary: forwarding through
interface positions (call/callable arguments and results, region
branch yields) is the corresponding interface judgment's obligation;
whether a declaration's slot constraint admits tokens at all is
constraint satisfaction (`AnyType` excludes tokens, `Token` admits
only tokens); constant folding has no token instance to judge, since
no constant of token type exists upstream.
-/

namespace Essence

/-- ODS identity of the token producer trait. -/
def tokenProducerTraitId : CtorId := ⟨"ods", "TokenProducerTrait"⟩

/-- ODS identity of the token consumer trait. -/
def tokenConsumerTraitId : CtorId := ⟨"ods", "TokenConsumerTrait"⟩

/-- Whether a carried type term is the token type. A ground term
decides; an unresolved term is `unknown`, since it may resolve to
the token type. -/
def isTokenVerdict (t : Term) : Verdict :=
  if t.beq tokenType then .accept
  else if t.isGround then .reject
  else .unknown

theorem isTokenVerdict_token : isTokenVerdict tokenType = .accept := by
  simp [isTokenVerdict, tokenType, Term.beq_refl]

theorem isTokenVerdict_ground_other {t : Term}
    (hbeq : t.beq tokenType = false) (hg : t.isGround = true) :
    isTokenVerdict t = .reject := by
  simp [isTokenVerdict, hbeq, hg]

theorem isTokenVerdict_var (id : Nat) :
    isTokenVerdict (.var id) = .unknown := by
  simp [isTokenVerdict, tokenType, Term.beq, Term.isGround]

/-- Token presence among carried types, where `none` is a value whose
definition (and so type) is outside the graph. Presence accepts when
some type is definitely the token type, rejects when every type is
definitely not, and is `unknown` otherwise: a possibly-token value
does not collapse to absence. -/
def tokenPresenceVerdict : List (Option Term) → Verdict
  | [] => .reject
  | none :: rest =>
      match tokenPresenceVerdict rest with
      | .accept => .accept
      | _ => .unknown
  | some t :: rest =>
      match isTokenVerdict t, tokenPresenceVerdict rest with
      | .accept, _ => .accept
      | _, .accept => .accept
      | .reject, .reject => .reject
      | _, _ => .unknown

theorem tokenPresenceVerdict_nil :
    tokenPresenceVerdict [] = .reject := rfl

theorem tokenPresenceVerdict_token_mem {ts : List (Option Term)}
    (hmem : some tokenType ∈ ts) :
    tokenPresenceVerdict ts = .accept := by
  induction ts with
  | nil => simp at hmem
  | cons t rest ih =>
      rw [List.mem_cons] at hmem
      cases t with
      | none =>
          simp only [tokenPresenceVerdict]
          cases hmem with
          | inl h => simp at h
          | inr h => rw [ih h]
      | some t =>
          simp only [tokenPresenceVerdict]
          cases hmem with
          | inl h =>
              have : t = tokenType := by
                exact (Option.some.inj h).symm
              subst this
              rw [isTokenVerdict_token]
          | inr h =>
              rw [ih h]
              cases isTokenVerdict t <;> rfl

/-- Token discipline of one operation instance: producer trait for
token results and token entry-block arguments of owned regions,
consumer trait for token operands, and no token forwarding through
successor operands or non-entry block arguments. Each trait
obligation is a Kleene implication from token presence, so an
operation with definitely no token owes nothing whatever its summary
records. -/
def opTokenVerdict (ctx : DeclarationContext)
    (types : List (ValueId × Term)) (op : Operation) : Verdict :=
  let entryArgs : List (Option Term) :=
    op.regions.flatMap (fun r =>
      match r.blocks with
      | [] => []
      | entry :: _ => entry.args.map (fun p => some p.2))
  let nonEntryArgs : List (Option Term) :=
    op.regions.flatMap (fun r =>
      match r.blocks with
      | [] => []
      | _ :: rest => rest.flatMap (fun b => b.args.map (fun p => some p.2)))
  allVerdict
    [ Verdict.implies
        (tokenPresenceVerdict
          (op.results.map (fun p => some p.2) ++ entryArgs))
        (ctx.traitVerdict op.decl tokenProducerTraitId),
      Verdict.implies
        (tokenPresenceVerdict
          (op.operands.map (Typing.typeOf? types)))
        (ctx.traitVerdict op.decl tokenConsumerTraitId),
      Verdict.not (tokenPresenceVerdict
        (op.successors.flatMap (fun s =>
          s.2.map (Typing.typeOf? types)))),
      Verdict.not (tokenPresenceVerdict nonEntryArgs) ]

/-- A definite token successor operand rejects the operation: the
successor edge would forward the token away from its producer,
whatever the trait registry says. -/
theorem opTokenVerdict_successor_token_reject
    {ctx : DeclarationContext} {types : List (ValueId × Term)}
    {op : Operation} {succ : BlockId × List ValueId} {v : ValueId}
    (hsucc : succ ∈ op.successors) (hv : v ∈ succ.2)
    (htype : Typing.typeOf? types v = some tokenType) :
    opTokenVerdict ctx types op = .reject := by
  unfold opTokenVerdict
  apply allVerdict_reject_of_mem (v :=
    Verdict.not (tokenPresenceVerdict
      (op.successors.flatMap (fun s => s.2.map (Typing.typeOf? types)))))
  · simp
  · have hmem : some tokenType ∈
        op.successors.flatMap (fun s => s.2.map (Typing.typeOf? types)) :=
      List.mem_flatMap.mpr ⟨succ, hsucc,
        List.mem_map.mpr ⟨v, hv, htype⟩⟩
    rw [tokenPresenceVerdict_token_mem hmem]
    rfl

/-- A definite token result beside a known-absent producer trait
rejects the operation. -/
theorem opTokenVerdict_result_without_producer_reject
    {ctx : DeclarationContext} {types : List (ValueId × Term)}
    {op : Operation} {v : ValueId}
    (hresult : (v, tokenType) ∈ op.results)
    (htrait : ctx.traitVerdict op.decl tokenProducerTraitId = .reject) :
    opTokenVerdict ctx types op = .reject := by
  unfold opTokenVerdict
  apply allVerdict_reject_of_mem (v :=
    Verdict.implies
      (tokenPresenceVerdict
        (op.results.map (fun p => some p.2) ++
          op.regions.flatMap (fun r =>
            match r.blocks with
            | [] => []
            | entry :: _ => entry.args.map (fun p => some p.2))))
      (ctx.traitVerdict op.decl tokenProducerTraitId))
  · simp
  · rw [Verdict.implies_reject_iff]
    refine ⟨?_, htrait⟩
    apply tokenPresenceVerdict_token_mem
    exact List.mem_append_left _
      (List.mem_map.mpr ⟨(v, tokenType), hresult, rfl⟩)

/-- A definite token result beside an unrecorded producer trait does
not accept: presence is definite, trait membership is not, and the
two do not collapse into each other. -/
theorem opTokenVerdict_result_unrecorded_producer_ne_accept
    {ctx : DeclarationContext} {types : List (ValueId × Term)}
    {op : Operation} {v : ValueId}
    (hresult : (v, tokenType) ∈ op.results)
    (htrait : ctx.traitVerdict op.decl tokenProducerTraitId = .unknown) :
    opTokenVerdict ctx types op ≠ .accept := by
  intro hacc
  have hmem : Verdict.implies
      (tokenPresenceVerdict
        (op.results.map (fun p => some p.2) ++
          op.regions.flatMap (fun r =>
            match r.blocks with
            | [] => []
            | entry :: _ => entry.args.map (fun p => some p.2))))
      (ctx.traitVerdict op.decl tokenProducerTraitId) = .accept :=
    allVerdict_accept_iff.mp hacc _ (by simp [opTokenVerdict])
  rw [Verdict.implies_accept_iff] at hmem
  have hpresence : tokenPresenceVerdict
      (op.results.map (fun p => some p.2) ++
        op.regions.flatMap (fun r =>
          match r.blocks with
          | [] => []
          | entry :: _ => entry.args.map (fun p => some p.2))) = .accept :=
    tokenPresenceVerdict_token_mem
      (List.mem_append_left _
        (List.mem_map.mpr ⟨(v, tokenType), hresult, rfl⟩))
  cases hmem with
  | inl h => rw [hpresence] at h; exact Verdict.noConfusion h
  | inr h => rw [htrait] at h; exact Verdict.noConfusion h

#print axioms opTokenVerdict_successor_token_reject
#print axioms opTokenVerdict_result_without_producer_reject
#print axioms opTokenVerdict_result_unrecorded_producer_ne_accept

end Essence
