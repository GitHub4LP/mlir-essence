import Essence.Conformance

/-!
# Value typing coherence

Every value definition carries its type as a term: operation results,
block arguments, and boundary inputs. A use carries no type of its own;
its type is the type of its definition. This module is the judgment that
those carried types cohere:

- a carried type term is a ground constructor of sort `type`; a term of
  another sort in type position rejects, and an unresolved variable —
  alone or inside a type constructor's parameters — is `unknown`, never
  a guessed type;
- one value identity never carries two different ground types;
- successor operands match the target block's arguments in count and in
  type, the parallel-copy binding of LangRef's block arguments. Official
  MLIR checks this through `BranchOpInterface` verification
  (`verifyBranchSuccessorOperands` in `ControlFlowInterfaces.td`), where
  which operands forward to which successor is interface behavior and
  type compatibility defaults to equality but may be overridden
  (`areTypesCompatible`). In this model the pairing is explicit data in
  the successor slot, so count and type coherence are kernel-checkable;
  requiring equality rather than an unrecorded compatibility override is
  a recorded remedy, and which operands a declaration forwards remains a
  declaration obligation this judgment does not decide;
- a boundary output's declared type matches its definition's type.

Unknown does not collapse: a successor naming a block outside its region
and a use whose definition is outside the graph are `unknown` here —
target resolution and definedness are structural judgments, and this
judgment does not borrow their rejections or manufacture its own.
Operand and result types against a declaration's slot constraints are a
separate judgment over a variable assignment and an opaque-predicate
oracle; nothing here evaluates slot formulas.
-/

namespace Essence

namespace Typing

/-- A term in type position: a ground `type`-sorted constructor accepts;
a constructor of another sort, an integer, or a string rejects; an
unresolved variable, alone or nested in parameters, is `unknown`.
Parameter sorts are not checked: type parameters legitimately carry
attribute, affine, and other terms. -/
def typeTermVerdict (t : Term) : Verdict :=
  match t with
  | .ctor .type _ _ => if t.isGround then .accept else .unknown
  | .ctor _ _ _ => .reject
  | .var _ => .unknown
  | .int _ => .reject
  | .str _ => .reject

theorem typeTermVerdict_ground_type {id : CtorId} {params : List Term}
    (h : (Term.ctor .type id params).isGround = true) :
    typeTermVerdict (.ctor .type id params) = .accept := by
  simp [typeTermVerdict, h]

theorem typeTermVerdict_wrong_sort {s : TermSort} {id : CtorId}
    {params : List Term} (h : s ≠ .type) :
    typeTermVerdict (.ctor s id params) = .reject := by
  cases s <;> simp_all [typeTermVerdict]

theorem typeTermVerdict_var (id : Nat) :
    typeTermVerdict (.var id) = .unknown := rfl

theorem typeTermVerdict_non_ground_type {id : CtorId}
    {params : List Term}
    (h : (Term.ctor .type id params).isGround = false) :
    typeTermVerdict (.ctor .type id params) = .unknown := by
  simp [typeTermVerdict, h]

mutual

/-- Typed definitions of a region: block arguments and operation
results, recursively through nested regions. -/
def regionTypedDefs : Region → List (ValueId × Term)
  | ⟨_, blocks⟩ => blocks.flatMap blockTypedDefs

def blockTypedDefs : Block → List (ValueId × Term)
  | ⟨_, args, ops⟩ => args ++ ops.flatMap opTypedDefs

def opTypedDefs : Operation → List (ValueId × Term)
  | ⟨_, _, results, _, _, _, _, regions⟩ =>
      results ++ regions.flatMap regionTypedDefs

end

/-- The type a value identity carries in a typed-definition list, if it
is defined there. Duplicate identities are judged by
`consistencyVerdict`, not resolved by position here. -/
def typeOf? (types : List (ValueId × Term)) (v : ValueId) :
    Option Term :=
  (types.find? (fun p => p.1 == v)).map Prod.snd

theorem typeOf?_some_mem {types : List (ValueId × Term)} {v : ValueId}
    {t : Term} (h : typeOf? types v = some t) : (v, t) ∈ types := by
  unfold typeOf? at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨v', t'⟩, hfind, ht⟩ := h
  subst ht
  have hmem := List.mem_of_find?_eq_some hfind
  have hid : v' = v := by
    have := List.find?_some hfind
    simpa using this
  subst hid
  exact hmem

theorem typeOf?_none_not_mem {types : List (ValueId × Term)}
    {v : ValueId} (h : typeOf? types v = none) :
    ∀ t, (v, t) ∉ types := by
  intro t hmem
  unfold typeOf? at h
  rw [Option.map_eq_none_iff] at h
  rw [List.find?_eq_none] at h
  exact h (v, t) hmem (by simp)

/-- One value identity carrying two different ground types rejects.
Identical unresolved terms do not conflict here; their unresolvedness
is `typeTermVerdict`'s `unknown`. Duplicate definitions as such are a
structural rejection, not this judgment's. -/
def consistencyVerdict : List (ValueId × Term) → Verdict
  | [] => .accept
  | (v, t) :: rest =>
      Verdict.and
        (allVerdict ((rest.filter (fun p => p.1 == v)).map (fun p =>
          if t.beq p.2 then .accept
          else if t.isGround && p.2.isGround then .reject
          else .unknown)))
        (consistencyVerdict rest)

theorem consistencyVerdict_conflict {v : ValueId} {t t' : Term}
    {rest : List (ValueId × Term)} (hmem : (v, t') ∈ rest)
    (hbeq : t.beq t' = false) (ht : t.isGround = true)
    (ht' : t'.isGround = true) :
    consistencyVerdict ((v, t) :: rest) = .reject := by
  unfold consistencyVerdict
  have hfilter : (v, t') ∈ rest.filter (fun p => p.1 == v) :=
    List.mem_filter.mpr ⟨hmem, by simp⟩
  have hre : allVerdict ((rest.filter (fun p => p.1 == v)).map
      (fun p => if t.beq p.2 then Verdict.accept
        else if t.isGround && p.2.isGround then Verdict.reject
        else Verdict.unknown)) = .reject :=
    allVerdict_reject_of_mem
      (List.mem_map.mpr ⟨(v, t'), hfilter, by simp [hbeq, ht, ht']⟩) rfl
  rw [hre]
  rfl

/-- A use against an expected type: the definition's carried type must
match. No definition in the graph is `unknown` — the value may be
captured from outside the graph, whose typing this judgment does not
see. Ground mismatch rejects; unresolved terms on either side stay
`unknown` unless they are identical. -/
def typeMatchVerdict (types : List (ValueId × Term)) (v : ValueId)
    (expected : Term) : Verdict :=
  match typeOf? types v with
  | none => .unknown
  | some actual =>
      if actual.beq expected then .accept
      else if actual.isGround && expected.isGround then .reject
      else .unknown

theorem typeMatchVerdict_undefined {types : List (ValueId × Term)}
    {v : ValueId} {expected : Term} (h : typeOf? types v = none) :
    typeMatchVerdict types v expected = .unknown := by
  simp [typeMatchVerdict, h]

theorem typeMatchVerdict_mismatch {types : List (ValueId × Term)}
    {v : ValueId} {actual expected : Term}
    (h : typeOf? types v = some actual) (hbeq : actual.beq expected = false)
    (ha : actual.isGround = true) (he : expected.isGround = true) :
    typeMatchVerdict types v expected = .reject := by
  simp [typeMatchVerdict, h, hbeq, ha, he]

theorem typeMatchVerdict_match {types : List (ValueId × Term)}
    {v : ValueId} {actual expected : Term}
    (h : typeOf? types v = some actual) (hbeq : actual.beq expected = true) :
    typeMatchVerdict types v expected = .accept := by
  simp [typeMatchVerdict, h, hbeq]

/-- One successor edge against its target block in the same region:
operand count must equal argument count, and each operand's carried
type must match the corresponding argument's type. A target outside
the region is `unknown` here; duplicate block identities are a
structural rejection, so the first match is not a resolution rule. -/
def successorVerdict (types : List (ValueId × Term))
    (blocks : List Block) (succ : BlockId × List ValueId) : Verdict :=
  match blocks.find? (fun b => b.id == succ.1) with
  | none => .unknown
  | some target =>
      if succ.2.length != target.args.length then .reject
      else allVerdict ((succ.2.zip target.args).map
        (fun p => typeMatchVerdict types p.1 p.2.2))

theorem successorVerdict_missing_target {types : List (ValueId × Term)}
    {blocks : List Block} {succ : BlockId × List ValueId}
    (h : blocks.find? (fun b => b.id == succ.1) = none) :
    successorVerdict types blocks succ = .unknown := by
  simp [successorVerdict, h]

theorem successorVerdict_count_mismatch {types : List (ValueId × Term)}
    {blocks : List Block} {succ : BlockId × List ValueId}
    {target : Block}
    (h : blocks.find? (fun b => b.id == succ.1) = some target)
    (hlen : succ.2.length ≠ target.args.length) :
    successorVerdict types blocks succ = .reject := by
  simp [successorVerdict, h, hlen]

mutual

/-- Successor-edge verdicts of a region and, recursively, its nested
regions. Each edge is judged against the blocks of its own region. -/
def regionSuccessorVerdicts (types : List (ValueId × Term)) :
    Region → List Verdict
  | ⟨_, blocks⟩ => blocks.flatMap (blockSuccessorVerdicts types blocks)

def blockSuccessorVerdicts (types : List (ValueId × Term))
    (blocks : List Block) : Block → List Verdict
  | ⟨_, _, ops⟩ => ops.flatMap (opSuccessorVerdicts types blocks)

def opSuccessorVerdicts (types : List (ValueId × Term))
    (blocks : List Block) : Operation → List Verdict
  | ⟨_, _, _, _, _, _, successors, regions⟩ =>
      successors.map (successorVerdict types blocks) ++
        regions.flatMap (regionSuccessorVerdicts types)

end

/-- Typing coherence of a whole graph: carried type terms are
well-sorted and ground, no identity carries conflicting types,
boundary outputs match their definitions, and every successor edge
matches its target block. -/
def graphVerdict (g : Graph) : Verdict :=
  let types := g.boundary.inputs ++ regionTypedDefs g.body
  allVerdict
    (consistencyVerdict types ::
      (types.map (fun p => typeTermVerdict p.2)) ++
      (g.boundary.outputs.map (fun p =>
        Verdict.and (typeTermVerdict p.2)
          (typeMatchVerdict types p.1 p.2))) ++
      regionSuccessorVerdicts types g.body)

/-- Acceptance decomposes: consistency, every carried type term, every
boundary output, and every successor edge accept. No component borrows
acceptance from another. -/
theorem graphVerdict_accept {g : Graph}
    (h : graphVerdict g = .accept) :
    consistencyVerdict (g.boundary.inputs ++ regionTypedDefs g.body) =
        .accept ∧
      (∀ p ∈ g.boundary.inputs ++ regionTypedDefs g.body,
        typeTermVerdict p.2 = .accept) ∧
      (∀ p ∈ g.boundary.outputs,
        Verdict.and (typeTermVerdict p.2)
          (typeMatchVerdict
            (g.boundary.inputs ++ regionTypedDefs g.body) p.1 p.2) =
          .accept) ∧
      (∀ v ∈ regionSuccessorVerdicts
          (g.boundary.inputs ++ regionTypedDefs g.body) g.body,
        v = .accept) := by
  unfold graphVerdict at h
  rw [allVerdict_accept_iff] at h
  refine ⟨h _ (by simp), fun p hp => h _ ?_, fun p hp => h _ ?_,
    fun v hv => h _ ?_⟩
  · exact List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))
  · exact List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ hv)

/-- A rejected successor edge rejects the graph's typing, whatever the
carried type terms say. -/
theorem graphVerdict_reject_of_successor {g : Graph} {v : Verdict}
    (hmem : v ∈ regionSuccessorVerdicts
      (g.boundary.inputs ++ regionTypedDefs g.body) g.body)
    (h : v = .reject) :
    graphVerdict g = .reject := by
  unfold graphVerdict
  exact allVerdict_reject_of_mem (by simp [hmem]) h

/-! Specification examples: a matching branch accepts, a type-mismatched
branch and a count-mismatched branch reject, and an unresolved result
type is `unknown`. -/

private def indexType : Term := .ctor .type ⟨"builtin", "index"⟩ []

private def i32Type : Term := .ctor .type ⟨"builtin", "i32"⟩ []

private def branchOp (operands : List ValueId) : Operation where
  decl := ⟨"cf", "br"⟩
  operands := []
  results := []
  properties := []
  inherentAttrs := []
  discardableAttrs := []
  successors := [(1, operands)]
  regions := []

private def branchGraph (argType : Term) (operands : List ValueId) :
    Graph where
  boundary := ⟨[(0, indexType)], []⟩
  body := ⟨.ssacfg,
    [⟨0, [], [branchOp operands]⟩,
     ⟨1, [(2, argType)], [branchOp [2]]⟩]⟩

example : graphVerdict (branchGraph indexType [0]) = .accept := by
  simp [graphVerdict, branchGraph, branchOp, indexType,
    regionTypedDefs, blockTypedDefs, opTypedDefs,
    regionSuccessorVerdicts, blockSuccessorVerdicts,
    opSuccessorVerdicts, successorVerdict, typeMatchVerdict, typeOf?,
    consistencyVerdict, typeTermVerdict, allVerdict, Verdict.and,
    Term.beq, Term.beqList, Term.isGround]

example : graphVerdict (branchGraph i32Type [0]) = .reject := by
  simp [graphVerdict, branchGraph, branchOp, indexType, i32Type,
    regionTypedDefs, blockTypedDefs, opTypedDefs,
    regionSuccessorVerdicts, blockSuccessorVerdicts,
    opSuccessorVerdicts, successorVerdict, typeMatchVerdict, typeOf?,
    consistencyVerdict, typeTermVerdict, allVerdict, Verdict.and,
    Term.beq, Term.beqList, Term.isGround]

example : graphVerdict (branchGraph indexType []) = .reject := by
  simp [graphVerdict, branchGraph, branchOp, indexType,
    regionTypedDefs, blockTypedDefs, opTypedDefs,
    regionSuccessorVerdicts, blockSuccessorVerdicts,
    opSuccessorVerdicts, successorVerdict, typeMatchVerdict, typeOf?,
    consistencyVerdict, typeTermVerdict, allVerdict, Verdict.and,
    Term.beq, Term.beqList, Term.isGround]

example :
    graphVerdict ⟨⟨[], []⟩, ⟨.ssacfg, [⟨0, [],
      [{ branchOp [] with results := [(3, .var 0)] }]⟩]⟩⟩ =
      .unknown := by
  simp [graphVerdict, branchOp,
    regionTypedDefs, blockTypedDefs, opTypedDefs,
    regionSuccessorVerdicts, blockSuccessorVerdicts,
    opSuccessorVerdicts, successorVerdict, typeMatchVerdict, typeOf?,
    consistencyVerdict, typeTermVerdict, allVerdict, Verdict.and,
    Term.isGround]

#print axioms typeTermVerdict_wrong_sort
#print axioms typeOf?_some_mem
#print axioms consistencyVerdict_conflict
#print axioms typeMatchVerdict_mismatch
#print axioms successorVerdict_count_mismatch
#print axioms graphVerdict_accept
#print axioms graphVerdict_reject_of_successor

end Typing

end Essence
