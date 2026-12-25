import Essence.Dominance
import Essence.Mechanism
import Essence.Typing
import Essence.Yield
import Essence.Satisfaction
import Essence.Shaped
import Essence.Elementwise
import Essence.Interpret
import Essence.Token
import Essence.Linalg
import Essence.DestinationStyle

/-!
# Graph well-formedness judgment

The separate M1 judgments — structural shape, dominance/scope, value
typing coherence, schema conformance, constraint-formula satisfaction,
region-kind agreement, terminator discipline, entry-block
predecessors, and the structural trait obligations registered in the
trait contract registry (`IsolatedFromAbove`, `SingleBlock`, `NoRegionArguments`,
`AttrSizedOperandSegments`, `AttrSizedResultSegments`,
`SameVariadicOperandSize`, `SameVariadicResultSize`,
`SameTypeOperands`, `SameOperandsAndResultType`,
`SameOperandsShape`, `SameOperandsAndResultShape`,
`SameOperandsElementType`, `SameOperandsAndResultElementType`,
`Elementwise`, and the `All*Match` / `VariadicAll*Match` predicate
traits; the mappable promise traits impose no obligation here)
— composed into one three-valued graph judgment. Composition is Kleene
conjunction: a definite violation anywhere rejects, and an unknown
anywhere (unregistered op, unknown region kind, unrecorded trait)
prevents acceptance without manufacturing a rejection. A trait obligation
is a Kleene implication from the trait verdict: a trait known present
imposes its obligation, a trait known absent imposes nothing, and an
unrecorded trait with a violated obligation is `unknown`, since the
instance may simply not carry the trait. Registering a structural trait
contract without enforcing its obligation here would let a violating
instance accept, so contract registration and obligation enforcement are
kept in step.

Terminator discipline follows the official design (see
`research/MECHANISMS.md`): the last operation of a block must be a
terminator unless the region has a single block and the enclosing operation
carries `NoTerminator`; operations with successors must terminate their
block; the entry block may not be a successor target. Trait questions are
asked of the mechanism summary registry, so an unrecorded trait is
`unknown` (`mightHaveTrait` semantics), never a guessed boolean. This is
deliberately stricter than the official verifier, which relaxes
unregistered operations.

Constraint satisfaction is composed here, so the judgment takes an
opaque-predicate oracle: verdicts for opaque leaves of these instances,
which the kernel does not verify (see `Essence/Satisfaction.lean`).
Operand types come from the graph's typed definitions; scope and
definedness remain the dominance and structural components, so a type
found in that list never by itself makes a use in scope.

Not part of this judgment, each for a stated reason: symbol resolution
(an environment judgment over symbol tables), which operands a
declaration forwards to a successor (a `BranchOpInterface` obligation;
the pairing recorded in the successor slot is checked for count and
type coherence by the typing judgment). Token producer/consumer
discipline is composed here through `Essence.opTokenVerdict`.
-/

namespace Essence

namespace WellFormed

/-- Trait identities are ODS declaration names in the `ods` namespace,
exactly as declaration interpretation records trait claims. The C++ trait
class names (`IsTerminator`, `IsIsolatedFromAbove`) are a different
namespace: querying by them would never match an ingested claim, so every
trait question would silently stay `unknown`. -/
def terminatorTraitId : CtorId := ⟨"ods", "Terminator"⟩

/-- ODS identity of the trait exempting single-block regions from
terminator discipline. -/
def noTerminatorTraitId : CtorId := ⟨"ods", "NoTerminator"⟩

/-- ODS identity of the isolation trait. -/
def isolatedFromAboveTraitId : CtorId := ⟨"ods", "IsolatedFromAbove"⟩

/-- ODS identity of the single-block region trait. -/
def singleBlockTraitId : CtorId := ⟨"ods", "SingleBlock"⟩

/-- ODS identity of the no-region-arguments trait. -/
def noRegionArgumentsTraitId : CtorId := ⟨"ods", "NoRegionArguments"⟩

/-- ODS identity of the operand segment-size trait. -/
def attrSizedOperandSegmentsTraitId : CtorId :=
  ⟨"ods", "AttrSizedOperandSegments"⟩

/-- ODS identity of the result segment-size trait. -/
def attrSizedResultSegmentsTraitId : CtorId :=
  ⟨"ods", "AttrSizedResultSegments"⟩

/-- ODS identity of the same-variadic-operand-size trait. -/
def sameVariadicOperandSizeTraitId : CtorId :=
  ⟨"ods", "SameVariadicOperandSize"⟩

/-- ODS identity of the same-variadic-result-size trait. -/
def sameVariadicResultSizeTraitId : CtorId :=
  ⟨"ods", "SameVariadicResultSize"⟩

/-- ODS identity of the return-like trait. -/
def returnLikeTraitId : CtorId := ⟨"ods", "ReturnLike"⟩

/-- ODS identity of the affine-scope trait. -/
def affineScopeTraitId : CtorId := ⟨"ods", "AffineScope"⟩

/-- ODS identity of the automatic-allocation-scope trait. -/
def automaticAllocationScopeTraitId : CtorId :=
  ⟨"ods", "AutomaticAllocationScope"⟩

/-- Scope-trait obligation (`AffineScope` /
`AutomaticAllocationScope`, `OpDefinition.h`, pinned snapshot):
their `verifyTrait` bodies only assert at compile time that the
operation has one or more regions and return success per
instance. A schema declaring no region slot therefore cannot
carry either trait — a declaration inconsistency, rejected; a
schema declaring region slots discharges the obligation whatever
regions an instance carries; without a schema the obligation is
unknown, not guessed. -/
def scopeTraitVerdict (schema : Option OpSchema) : Verdict :=
  match schema with
  | none => .unknown
  | some s => if s.regions.isEmpty then .reject else .accept

theorem scopeTraitVerdict_no_regions {s : OpSchema}
    (h : s.regions = []) :
    scopeTraitVerdict (some s) = .reject := by
  simp [scopeTraitVerdict, h]

theorem scopeTraitVerdict_no_schema :
    scopeTraitVerdict none = .unknown := rfl

/-- Ancestor chain of an operation instance: enclosing operation
identities, innermost first, and whether the chain is complete to
the graph root. An incomplete chain records that enclosing
operations beyond the known prefix were not supplied; placement
obligations over it are unknown where the prefix does not decide,
never guessed. -/
abbrev Ancestors := List CtorId × Bool

/-- Whether a captured C++ class name matches a placement class
name: exact, or the placement name is namespace-qualified and the
captured name is its final component. A captured name that is
itself qualified must match exactly. -/
def classNameMatches (captured placement : String) : Bool :=
  captured == placement ||
    placement.endsWith ("::" ++ captured)

/-- Placement verdict for one ancestor identity against the named
classes: match accepts, a captured class name outside the list
rejects, and a missing declaration or uncaptured class name is
unknown — the class-to-identity mapping is declaration evidence,
not a naming convention. -/
def ancestorClassVerdict (ctx : DeclarationContext)
    (classes : List String) (ancestor : CtorId) : Verdict :=
  match (ctx.environment.lookup ancestor).bind
      Declaration.cppClassName with
  | none => .unknown
  | some captured =>
      if classes.any (classNameMatches captured) then .accept
      else .reject

/-- `HasParent` obligation: the immediate parent operation's class
is one of the named classes (`OpDefinition.h`, pinned snapshot:
`isa_and_nonnull` over the parent). No parent in a complete chain
rejects; an incomplete chain with no known parent is unknown. -/
def parentVerdict (ctx : DeclarationContext) (classes : List String)
    (ancestors : Ancestors) : Verdict :=
  match ancestors with
  | ([], true) => .reject
  | ([], false) => .unknown
  | (parent :: _, _) => ancestorClassVerdict ctx classes parent

/-- `HasAncestor` obligation: some ancestor operation's class is
one of the named classes. A definite match accepts; every known
ancestor definitely mismatching rejects only when the chain is
complete, since an unsupplied ancestor could still match. -/
def ancestorVerdict (ctx : DeclarationContext)
    (classes : List String) (ancestors : Ancestors) : Verdict :=
  let verdicts := ancestors.1.map (ancestorClassVerdict ctx classes)
  if verdicts.contains .accept then .accept
  else if verdicts.contains .unknown || !ancestors.2 then .unknown
  else .reject

theorem parentVerdict_no_parent_complete {ctx : DeclarationContext}
    {classes : List String} :
    parentVerdict ctx classes ([], true) = .reject := rfl

theorem parentVerdict_no_parent_incomplete {ctx : DeclarationContext}
    {classes : List String} :
    parentVerdict ctx classes ([], false) = .unknown := rfl

theorem ancestorVerdict_empty_complete {ctx : DeclarationContext}
    {classes : List String} :
    ancestorVerdict ctx classes ([], true) = .reject := rfl

theorem ancestorVerdict_empty_incomplete {ctx : DeclarationContext}
    {classes : List String} :
    ancestorVerdict ctx classes ([], false) = .unknown := rfl

/-- Placement obligations from recorded placement claims, each a
Kleene implication from the claim's consensus verdict. -/
def placementObligations (ctx : DeclarationContext)
    (ancestors : Ancestors) (op : Operation) : List Verdict :=
  match ctx.summary? op.decl with
  | none => []
  | some summary =>
      let ids := (summary.traits.filterMap (fun claim =>
        (parsePlacementClaimId claim.id).map (fun _ => claim.id)))
        |>.foldl (fun acc id =>
          if id ∈ acc then acc else acc ++ [id]) []
      ids.filterMap (fun id =>
        (parsePlacementClaimId id).map (fun (kind, classes) =>
          Verdict.implies (ctx.traitVerdict op.decl id)
            (match kind with
             | .parent => parentVerdict ctx classes ancestors
             | .ancestor => ancestorVerdict ctx classes ancestors)))

/-- Terminator discipline of one block. `noTerminator` is the enclosing
operation's `NoTerminator` trait verdict; exemption requires both a
single-block region and that trait. A non-final operation must not be a
terminator and must not carry successors. An empty block is accepted only
under exemption. -/
def blockVerdict (ctx : DeclarationContext) (singleBlock : Bool)
    (noTerminator : Verdict) (b : Block) : Verdict :=
  let exempt : Verdict := if singleBlock then noTerminator else .reject
  Verdict.and
    (allVerdict (b.ops.dropLast.map (fun op =>
      Verdict.and
        (if op.successors.isEmpty then .accept else .reject)
        (Verdict.not (ctx.traitVerdict op.decl terminatorTraitId)))))
    (match b.ops.getLast? with
     | none => exempt
     | some op =>
         Verdict.or exempt (ctx.traitVerdict op.decl terminatorTraitId))

/-- In a multi-block region with no exemption, a lone operation's block
verdict is exactly its terminator trait verdict: unknown trait, unknown
block. -/
theorem blockVerdict_singleton (ctx : DeclarationContext) (id : BlockId)
    (args : List (ValueId × Term)) (op : Operation) :
    blockVerdict ctx false .reject ⟨id, args, [op]⟩ =
      ctx.traitVerdict op.decl terminatorTraitId := by
  cases h : ctx.traitVerdict op.decl terminatorTraitId <;>
    simp [blockVerdict, allVerdict, Verdict.and, Verdict.or, h]

/-- Successors on a non-final operation reject the block outright,
whatever the trait registry says. -/
theorem blockVerdict_middle_successor_reject {ctx : DeclarationContext}
    {singleBlock : Bool} {noTerminator : Verdict} {b : Block}
    {op : Operation} (hmem : op ∈ b.ops.dropLast)
    (hsucc : op.successors ≠ []) :
    blockVerdict ctx singleBlock noTerminator b = .reject := by
  unfold blockVerdict
  have hmid : allVerdict (b.ops.dropLast.map (fun op =>
      Verdict.and
        (if op.successors.isEmpty then .accept else .reject)
        (Verdict.not (ctx.traitVerdict op.decl terminatorTraitId)))) =
      .reject := by
    exact allVerdict_reject_of_mem
      (List.mem_map.mpr ⟨op, hmem, rfl⟩)
      (by cases hsucc' : op.successors with
        | nil => exact absurd hsucc' hsucc
        | cons s ss => simp [Verdict.and])
  rw [hmid]
  rfl

/-- The entry block may not be listed as a successor target. -/
def entryPredecessorVerdict (r : Region) : Verdict :=
  match r.blocks with
  | [] => .accept
  | entry :: _ =>
      if (Dominance.edges r).any (fun e => e.2 == entry.id)
      then .reject else .accept

/-- `SingleBlock` obligation for one region, following the official trait
verifier (`OpDefinition.h`): an empty region is fine, a non-empty region
has exactly one block, and that block is non-empty unless the operation
also carries `NoTerminator` — whose verdict is therefore part of the
obligation, not assumed either way. -/
def singleBlockRegionVerdict (noTerminator : Verdict) (r : Region) :
    Verdict :=
  match r.blocks with
  | [] => .accept
  | [b] => if b.ops.isEmpty then noTerminator else .accept
  | _ :: _ :: _ => .reject

/-- `NoRegionArguments` obligation for one region: the entry block takes
no arguments. An empty region has no entry block and is fine; non-entry
block arguments are successor-bound and are not region arguments. -/
def noRegionArgumentsVerdict (r : Region) : Verdict :=
  match r.blocks with
  | [] => .accept
  | entry :: _ => if entry.args.isEmpty then .accept else .reject

/-- ODS identity of the same-operand-type trait. -/
def sameTypeOperandsTraitId : CtorId := ⟨"ods", "SameTypeOperands"⟩

/-- ODS identity of the same-operand-and-result-type trait. -/
def sameOperandsAndResultTypeTraitId : CtorId :=
  ⟨"ods", "SameOperandsAndResultType"⟩

/-- ODS identity of the same-operand-shape trait. -/
def sameOperandsShapeTraitId : CtorId := ⟨"ods", "SameOperandsShape"⟩

/-- ODS identity of the same-operand-and-result-shape trait. -/
def sameOperandsAndResultShapeTraitId : CtorId :=
  ⟨"ods", "SameOperandsAndResultShape"⟩

/-- ODS identity of the same-operand-element-type trait. -/
def sameOperandsElementTypeTraitId : CtorId :=
  ⟨"ods", "SameOperandsElementType"⟩

/-- ODS identity of the same-operand-and-result-element-type trait. -/
def sameOperandsAndResultElementTypeTraitId : CtorId :=
  ⟨"ods", "SameOperandsAndResultElementType"⟩

/-- Count obligation the official shape/element/type trait verifiers
carry alongside agreement: at least one operand, and for the
operand-and-result forms at least one result. Agreement over an
empty list must not discharge it. -/
def atLeastOneVerdict (operands results : Nat) (needResult : Bool) :
    Verdict :=
  if operands = 0 || (needResult && results = 0) then .reject
  else .accept

/-- Two carried types under a same-type obligation: identical terms
accept, distinct ground terms reject, and unresolved terms stay
`unknown` rather than being guessed equal or distinct. -/
def sameTypeVerdict (a b : Term) : Verdict :=
  if a.beq b then .accept
  else if a.isGround && b.isGround then .reject
  else .unknown

theorem sameTypeVerdict_mismatch {a b : Term}
    (hbeq : a.beq b = false) (ha : a.isGround = true)
    (hb : b.isGround = true) : sameTypeVerdict a b = .reject := by
  simp [sameTypeVerdict, hbeq, ha, hb]

theorem sameTypeVerdict_unresolved {a b : Term}
    (hbeq : a.beq b = false) (ha : a.isGround = false) :
    sameTypeVerdict a b = .unknown := by
  simp [sameTypeVerdict, hbeq, ha]

/-- All carried types in a list agree. A missing carried type is
`unknown` — the value may be defined outside the judged graph — but it
does not mask a definite mismatch among the types that are present:
Kleene conjunction lets the rejection stand. -/
def allSameTypesVerdict (carried : List (Option Term)) : Verdict :=
  let present := carried.filterMap id
  Verdict.and
    (if carried.all Option.isSome then .accept else .unknown)
    (match present with
     | [] => .accept
     | t :: rest => allVerdict (rest.map (sameTypeVerdict t)))

theorem allSameTypesVerdict_mismatch {carried : List (Option Term)}
    {t u : Term} (hu : some u ∈ carried)
    (hfirst : (carried.filterMap id).head? = some t)
    (hbeq : t.beq u = false) (hg : t.isGround = true)
    (hu' : u.isGround = true) (hne : t ≠ u) :
    allSameTypesVerdict carried = .reject := by
  have hmem : u ∈ carried.filterMap id := by
    simp only [List.mem_filterMap]
    exact ⟨some u, hu, rfl⟩
  have hne_nil : carried.filterMap id ≠ [] := by
    intro h
    rw [h] at hfirst
    simp at hfirst
  obtain ⟨x, rest, hpresent⟩ := List.exists_cons_of_ne_nil hne_nil
  have hx : x = t := by
    rw [hpresent] at hfirst
    exact Option.some.inj hfirst
  rw [hx] at hpresent
  have hu_rest : u ∈ rest := by
    rw [hpresent] at hmem
    cases hmem with
    | head => exact absurd rfl hne
    | tail _ h => exact h
  have hre : allVerdict (rest.map (sameTypeVerdict t)) = .reject :=
    allVerdict_reject_of_mem
      (List.mem_map.mpr ⟨u, hu_rest, sameTypeVerdict_mismatch hbeq hg hu'⟩)
      rfl
  unfold allSameTypesVerdict
  dsimp only
  rw [hpresent]
  simp only [hre]
  cases carried.all Option.isSome <;> rfl

/-- Carried type of a named slot, resolved against the declared
schema. The name must resolve to exactly one operand or result slot
of single arity: a variadic or optional slot has no single carried
type, an ambiguous or missing name resolves nothing, and each such
case is `none` — unknown, never a guessed pairing. Operand types
come from the graph's typed definitions; result types are carried
by the operation itself. An attribute slot's carried type is the
type its present value carries (`AllTypesMatch` over a constant's
`value` attribute and its result, `ArithOps.td`): a typed literal
or typed dense value contributes its type, a type attribute
contributes itself, anything else resolves nothing. -/
def attrCarriedType? : Term → Option Term
  | .ctor .attr ⟨"builtin", "typedLiteral"⟩ [_, ty] => some ty
  | .ctor .attr ⟨"builtin", "dense"⟩ [_, ty] => some ty
  | .ctor .type id args => some (.ctor .type id args)
  | _ => none

def namedSlotType? (types : List (ValueId × Term))
    (schema : OpSchema) (op : Operation) (name : String) :
    Option Term :=
  let operandMatches := schema.operands.zipIdx.filter
    (fun p => p.1.name = name)
  let resultMatches := schema.results.zipIdx.filter
    (fun p => p.1.name = name)
  let attrMatches := (schema.properties ++ schema.inherentAttrs).filter
    (fun s => s.name = name)
  match operandMatches, resultMatches, attrMatches with
  | [(slot, i)], [], [] =>
      if slot.arity = .single then
        (op.operands[i]?).bind (Typing.typeOf? types)
      else none
  | [], [(slot, i)], [] =>
      if slot.arity = .single then
        (op.results[i]?).map Prod.snd
      else none
  | [], [], [_] =>
      match (op.properties ++ op.inherentAttrs).filter
          (fun p => p.1 = name) with
      | [(_, value)] => attrCarriedType? value
      | _ => none
  | _, _, _ => none

/-- Agreement verdict for one recognized all-match obligation over
named slots. Without a schema the names resolve nothing and the
verdict is unknown. -/
def allMatchVerdict (kind : AllMatchKind)
    (types : List (ValueId × Term)) (schema : Option OpSchema)
    (op : Operation) (names : List String) : Verdict :=
  match schema with
  | none => .unknown
  | some s =>
      let carried := names.map (namedSlotType? types s op)
      match kind with
      | .rank => Shaped.allRanksVerdict carried
      | .elementType => Shaped.allElementsVerdict carried
      | .shape => Shaped.allShapeEqVerdict carried
      | .type => Shaped.allTypesVerdict carried
      | .tensorDims => Shaped.allTensorDimsVerdict carried

/-- Agreement verdict over the carried types of one variadic slot
run. The operator is evaluated on every element, so rank and shape
kinds also carry the unary shaped-cast validity of each element —
a single scalar element rejects even though pairwise agreement is
vacuous; an empty run is vacuously satisfied, as upstream states.
A missing carried type is unknown and does not mask a definite
disagreement among the types present. -/
def variadicRunVerdict (kind : AllMatchKind)
    (carried : List (Option Term)) : Verdict :=
  let agreement := match kind with
    | .rank => Shaped.allRanksVerdict carried
    | .elementType => Shaped.allElementsVerdict carried
    | .shape => Shaped.allShapeEqVerdict carried
    | .type => Shaped.allTypesVerdict carried
    | .tensorDims => Shaped.allTensorDimsVerdict carried
  let unary := match kind with
    | .rank => allVerdict (carried.map
        (fun t => t.map Shaped.shapedCastVerdict |>.getD .unknown))
    | .shape => allVerdict (carried.map
        (fun t => t.map Shaped.shapedCastVerdict |>.getD .unknown))
    | .elementType => .accept
    | .type => .accept
    | .tensorDims => .accept
  Verdict.and unary agreement

/-- Agreement verdict for one recognized variadic all-match
obligation over a named variadic slot. The name must resolve to
exactly one operand or result slot of variadic arity; a missing,
ambiguous, or non-variadic name is unknown. Counts do not always
determine which values the slot expands to, so the verdict
quantifies over every feasible binding of the actual values to
the declared slots on that side: acceptance requires every
binding to accept, rejection every binding to reject, and a split
is unknown. Segment attributes select one of these bindings, so
quantifying over all of them is sound. -/
def variadicAllMatchVerdict (kind : AllMatchKind)
    (types : List (ValueId × Term)) (schema : Option OpSchema)
    (op : Operation) (name : String) : Verdict :=
  match schema with
  | none => .unknown
  | some s =>
      let operandMatches := s.operands.zipIdx.filter
        (fun p => p.1.name = name)
      let resultMatches := s.results.zipIdx.filter
        (fun p => p.1.name = name)
      let isVariadic : SlotArity → Bool
        | .variadic => true
        | .variadicOfVariadic _ => true
        | _ => false
      match operandMatches, resultMatches with
      | [(slot, i)], [] =>
          if isVariadic slot.arity then
            bindingsVerdict
              (((slotRunBindings PortSlot.arity s.operands
                  op.operands).filterMap
                (fun runs => runs[i]?)).map
              (fun run => variadicRunVerdict kind
                (run.map (Typing.typeOf? types))))
          else .unknown
      | [], [(slot, i)] =>
          if isVariadic slot.arity then
            bindingsVerdict
              (((slotRunBindings PortSlot.arity s.results
                  op.results).filterMap
                (fun runs => runs[i]?)).map
              (fun run => variadicRunVerdict kind
                (run.map (fun r => some r.2))))
          else .unknown
      | _, _ => .unknown

/-- Parse a recorded all-match claim identity back to its kind and
slot names. Only the exact identity interpretation records parses;
anything else is not an all-match claim. -/
def parseAllMatchClaimId (id : CtorId) :
    Option (AllMatchKind × List String) :=
  if id.dialect = "ods" then
    if id.name.startsWith "AllRanksMatch:" then
      some (.rank, (id.name.drop "AllRanksMatch:".length).toString.splitOn ",")
    else if id.name.startsWith "AllElementTypesMatch:" then
      some (.elementType,
        (id.name.drop "AllElementTypesMatch:".length).toString.splitOn ",")
    else if id.name.startsWith "AllShapesMatch:" then
      some (.shape,
        (id.name.drop "AllShapesMatch:".length).toString.splitOn ",")
    else if id.name.startsWith "AllTypesMatch:" then
      some (.type,
        (id.name.drop "AllTypesMatch:".length).toString.splitOn ",")
    else if id.name.startsWith "SameInputOutputTensorDims:" then
      some (.tensorDims,
        (id.name.drop "SameInputOutputTensorDims:".length).toString.splitOn ",")
    else none
  else none

/-- Parse a recorded variadic all-match claim identity back to its
kind and slot name. -/
def parseVariadicAllMatchClaimId (id : CtorId) :
    Option (AllMatchKind × String) :=
  if id.dialect = "ods" then
    if id.name.startsWith "VariadicAllRanksMatch:" then
      some (.rank,
        (id.name.drop "VariadicAllRanksMatch:".length).toString)
    else if id.name.startsWith "VariadicAllElementTypesMatch:" then
      some (.elementType,
        (id.name.drop "VariadicAllElementTypesMatch:".length).toString)
    else if id.name.startsWith "VariadicAllShapesMatch:" then
      some (.shape,
        (id.name.drop "VariadicAllShapesMatch:".length).toString)
    else if id.name.startsWith "VariadicAllTypesMatch:" then
      some (.type,
        (id.name.drop "VariadicAllTypesMatch:".length).toString)
    else none
  else none

/-- Parse a recorded `TypesMatchWith` claim identity. -/
def parseTypesMatchClaimId (id : CtorId) :
    Option (TypesMatchKind × String × String) :=
  if id.dialect = "ods" then
    if id.name.startsWith "TypesMatchWith:element:" then
      match (id.name.drop "TypesMatchWith:element:".length).toString
          |>.splitOn "," with
      | [lhs, rhs] => some (.element, lhs, rhs)
      | _ => none
    else if id.name.startsWith "TypesMatchWith:bufferization:" then
      match (id.name.drop "TypesMatchWith:bufferization:".length).toString
          |>.splitOn "," with
      | [lhs, rhs] => some (.bufferization, lhs, rhs)
      | _ => none
    else if id.name.startsWith "TypesMatchWith:type:" then
      match (id.name.drop "TypesMatchWith:type:".length).toString
          |>.splitOn "," with
      | [lhs, rhs] => some (.type, lhs, rhs)
      | _ => none
    else if id.name.startsWith "TypesMatchWith:i1SameShape:" then
      match (id.name.drop
          "TypesMatchWith:i1SameShape:".length).toString
          |>.splitOn "," with
      | [lhs, rhs] => some (.i1SameShape, lhs, rhs)
      | _ => none
    else none
  else none

/-- `TypesMatchWith` obligation over named slots: identity compares
carried types; element compares the left slot's element type —
shaped or complex container only, a known scalar left side rejects
because the upstream cast is invalid, a dialect left side is
unknown — against the right slot's carried type; `getI1SameShape`
requires the right slot to carry `i1` for a scalar left side, or
the left side's shape with `i1` element for a shaped one, with
undecided shapedness unknown. -/
def typesMatchVerdict (kind : TypesMatchKind)
    (types : List (ValueId × Term)) (schema : Option OpSchema)
    (op : Operation) (lhs rhs : String) : Verdict :=
  match schema with
  | none => .unknown
  | some s =>
      match namedSlotType? types s op lhs,
          namedSlotType? types s op rhs with
      | some lt, some rt =>
          match kind with
          | .type => Shaped.termEqVerdict lt rt
          | .element =>
              match Shaped.view lt with
              | .ranked _ e => Shaped.termEqVerdict e rt
              | .unranked e => Shaped.termEqVerdict e rt
              | .scalar =>
                  match lt with
                  | .ctor .type ⟨"builtin", "complex"⟩ [e] =>
                      Shaped.termEqVerdict e rt
                  | _ => .reject
              | .unknown => .unknown
          | .bufferization =>
              -- Builtin tensor/memref pair: shapes and element
              -- types match (`BufferizationOps.td`); a dialect
              -- tensor-like/buffer-like pair is registration
              -- territory and stays unknown.
              match Shaped.view lt, Shaped.view rt with
              | .ranked ld le, .ranked rd re =>
                  Verdict.and (Shaped.dimsVerdict ld rd)
                    (Shaped.termEqVerdict le re)
              | .unranked le, .unranked re =>
                  Shaped.termEqVerdict le re
              | .ranked _ _, .unranked _ => .reject
              | .unranked _, .ranked _ _ => .reject
              | _, _ => .unknown
          | .i1SameShape =>
              let i1 : Term := .ctor .type ⟨"builtin", "i1"⟩ []
              match Shaped.view lt, Shaped.view rt with
              | .scalar, .scalar => Shaped.termEqVerdict rt i1
              | .ranked ld _, .ranked rd re =>
                  Verdict.and (Shaped.dimsVerdict ld rd)
                    (Shaped.termEqVerdict re i1)
              | .unranked _, .unranked re =>
                  Shaped.termEqVerdict re i1
              | .scalar, .ranked _ _ => .reject
              | .scalar, .unranked _ => .reject
              | .ranked _ _, .scalar => .reject
              | .ranked _ _, .unranked _ => .reject
              | .unranked _, .scalar => .reject
              | .unranked _, .ranked _ _ => .reject
              | _, _ => .unknown
      | _, _ => .unknown

/-- Shaped-type verdict for one carried type: ranked and unranked
shaped types accept, a known scalar rejects, and undecided
shapedness — a dialect type above all — is `unknown`. -/
def shapedTypeVerdict (t : Term) : Verdict :=
  match Shaped.view t with
  | .ranked _ _ => .accept
  | .unranked _ => .accept
  | .scalar => .reject
  | .unknown => .unknown

/-- `TCopVTEtIsSameAs<i, j>` obligation (`OpBase.td`, pinned
snapshot): both operand positions exist, both carried types are
shaped, and their element types agree. A missing position rejects
(the count guard is false); a missing carried type is `unknown`
and does not mask a definite violation at the other position. -/
def operandElementSameVerdict (types : List (ValueId × Term))
    (op : Operation) (i j : Nat) : Verdict :=
  if i ≥ op.operands.length || j ≥ op.operands.length then .reject
  else
    let carried := fun k =>
      (op.operands[k]?).bind (Typing.typeOf? types)
    match carried i, carried j with
    | some a, some b =>
        allVerdict
          [shapedTypeVerdict a, shapedTypeVerdict b,
           match Shaped.elementOrSelf a, Shaped.elementOrSelf b with
           | some e, some f => Shaped.termEqVerdict e f
           | _, _ => .unknown]
    | some a, none => Verdict.and (shapedTypeVerdict a) .unknown
    | none, some b => Verdict.and (shapedTypeVerdict b) .unknown
    | none, none => .unknown

theorem operandElementSameVerdict_out_of_range
    {types : List (ValueId × Term)} {op : Operation} {i j : Nat}
    (h : i ≥ op.operands.length) :
    operandElementSameVerdict types op i j = .reject := by
  simp [operandElementSameVerdict, h]

/-- Parse a recorded operand element-type claim identity. -/
def parseOperandElementSameClaimId (id : CtorId) :
    Option (Nat × Nat) :=
  if id.dialect = "ods" &&
      id.name.startsWith "TCopVTEtIsSameAs:" then
    match (id.name.drop "TCopVTEtIsSameAs:".length).toString
        |>.splitOn "," with
    | [lhs, rhs] =>
        match lhs.toNat?, rhs.toNat? with
        | some i, some j =>
            if lhs = toString i && rhs = toString j then
              some (i, j)
            else none
        | _, _ => none
    | _ => none
  else none

#guard parseOperandElementSameClaimId
    (operandElementSameClaimId 0 1) == some (0, 1)
#guard parseOperandElementSameClaimId
    ⟨"ods", "TCopVTEtIsSameAs:0,x"⟩ == none

/-- Parse a recorded boolean-condition claim identity. -/
def parseBooleanConditionClaimId (id : CtorId) :
    Option (String × String) :=
  if id.dialect = "ods" &&
      id.name.startsWith "BooleanConditionOrMatchingShape:" then
    match (id.name.drop
        "BooleanConditionOrMatchingShape:".length).toString
        |>.splitOn "," with
    | [condition, result] => some (condition, result)
    | _ => none
  else none

#guard parseBooleanConditionClaimId
    (booleanConditionClaimId "condition" "result") ==
  some ("condition", "result")

/-- `BooleanConditionOrMatchingShape` obligation over named slots:
the condition carries signless `i1`, or both slots are shaped with
matching shapes. A known scalar condition of another type and a
shape mismatch reject; undecided shapedness is unknown and does
not mask a definite violation. -/
def booleanConditionVerdict (types : List (ValueId × Term))
    (schema : Option OpSchema) (op : Operation)
    (condition result : String) : Verdict :=
  match schema with
  | none => .unknown
  | some s =>
      match namedSlotType? types s op condition,
          namedSlotType? types s op result with
      | some ct, some rt =>
          let i1 : Term := .ctor .type ⟨"builtin", "i1"⟩ []
          Verdict.or (Shaped.termEqVerdict ct i1)
            (match Shaped.view ct, Shaped.view rt with
             | .ranked cd _, .ranked rd _ =>
                 Shaped.dimsVerdict cd rd
             | .unranked _, .unranked _ => .accept
             | .ranked _ _, .unranked _ => .unknown
             | .unranked _, .ranked _ _ => .unknown
             | .scalar, _ => .reject
             | _, .scalar => .reject
             | _, _ => .unknown)
      | _, _ => .unknown

/-- Obligations from recorded all-match claims in the mechanism
summary, each a Kleene implication from the claim's consensus
verdict. The summary is the authority for which named-slot
obligations a declaration carries; duplicate claims for one
identity combine by consensus through `traitVerdict`, never by
order. -/
def allMatchObligations (ctx : DeclarationContext)
    (types : List (ValueId × Term)) (schema : Option OpSchema)
    (op : Operation) : List Verdict :=
  match ctx.summary? op.decl with
  | none => []
  | some summary =>
      let ids := (summary.traits.filterMap
        (fun claim =>
          ((parseAllMatchClaimId claim.id).map
            (fun _ => claim.id)) <|>
          ((parseVariadicAllMatchClaimId claim.id).map
            (fun _ => claim.id)) <|>
          ((parseTypesMatchClaimId claim.id).map
            (fun _ => claim.id)) <|>
          ((parseOperandElementSameClaimId claim.id).map
            (fun _ => claim.id)) <|>
          ((parseBooleanConditionClaimId claim.id).map
            (fun _ => claim.id)))).foldl
        (fun acc id => if id ∈ acc then acc else acc ++ [id]) []
      ids.filterMap (fun id =>
        ((parseAllMatchClaimId id).map (fun (kind, names) =>
          Verdict.implies (ctx.traitVerdict op.decl id)
            (allMatchVerdict kind types schema op names))) <|>
        ((parseVariadicAllMatchClaimId id).map (fun (kind, name) =>
          Verdict.implies (ctx.traitVerdict op.decl id)
            (variadicAllMatchVerdict kind types schema op name))) <|>
        ((parseTypesMatchClaimId id).map (fun (kind, lhs, rhs) =>
          Verdict.implies (ctx.traitVerdict op.decl id)
            (typesMatchVerdict kind types schema op lhs rhs))) <|>
        ((parseOperandElementSameClaimId id).map (fun (i, j) =>
          Verdict.implies (ctx.traitVerdict op.decl id)
            (operandElementSameVerdict types op i j))) <|>
        ((parseBooleanConditionClaimId id).map
          (fun (condition, result) =>
            Verdict.implies (ctx.traitVerdict op.decl id)
              (booleanConditionVerdict types schema op
                condition result))))

/-- Structural trait obligations of an operation instance, each as a
Kleene implication from the corresponding trait verdict. Isolation is
checked per region over SSA captures; a nested isolated operation is
checked by its own obligation when the recursion reaches it, matching the
official verifier's refusal to recurse into nested isolated operations.
Segment-size and same-variadic obligations need the declared slots, so
they take the schema when a declaration is known; without one, the
slot-dependent part is `unknown` while a segment attribute that is
missing or sums wrongly still rejects. -/
def traitObligations (ctx : DeclarationContext)
    (types : List (ValueId × Term))
    (schema : Option OpSchema) (ancestors : Ancestors)
    (op : Operation) : List Verdict :=
  [Verdict.implies (ctx.traitVerdict op.decl isolatedFromAboveTraitId)
     (allVerdict (op.regions.map isolatedVerdict)),
   Verdict.implies (ctx.traitVerdict op.decl singleBlockTraitId)
     (allVerdict (op.regions.map (singleBlockRegionVerdict
       (ctx.traitVerdict op.decl noTerminatorTraitId)))),
   Verdict.implies (ctx.traitVerdict op.decl noRegionArgumentsTraitId)
     (allVerdict (op.regions.map noRegionArgumentsVerdict)),
   Verdict.implies
     (ctx.traitVerdict op.decl attrSizedOperandSegmentsTraitId)
     (segmentSizesVerdict op.inherentAttrs "operandSegmentSizes"
       (schema.map (fun s => s.operands.length)) op.operands.length),
   Verdict.implies
     (ctx.traitVerdict op.decl attrSizedResultSegmentsTraitId)
     (segmentSizesVerdict op.inherentAttrs "resultSegmentSizes"
       (schema.map (fun s => s.results.length)) op.results.length),
   Verdict.implies
     (ctx.traitVerdict op.decl sameVariadicOperandSizeTraitId)
     (match schema with
      | none => .unknown
      | some s => sameVariadicVerdict (s.operands.map PortSlot.arity)
          op.operands.length),
   Verdict.implies
     (ctx.traitVerdict op.decl sameVariadicResultSizeTraitId)
     (match schema with
      | none => .unknown
      | some s => sameVariadicVerdict (s.results.map PortSlot.arity)
          op.results.length),
   Verdict.implies (ctx.traitVerdict op.decl sameTypeOperandsTraitId)
     (allSameTypesVerdict
       (op.operands.map (Typing.typeOf? types))),
   Verdict.implies
     (ctx.traitVerdict op.decl sameOperandsAndResultTypeTraitId)
     (Verdict.and
       (atLeastOneVerdict op.operands.length op.results.length true)
       (allSameTypesVerdict
         (op.operands.map (Typing.typeOf? types) ++
           op.results.map (fun r => some r.2)))),
   Verdict.implies (ctx.traitVerdict op.decl sameOperandsShapeTraitId)
     (Verdict.and
       (atLeastOneVerdict op.operands.length op.results.length false)
       (Shaped.allShapesVerdict
         (op.operands.map (Typing.typeOf? types)))),
   Verdict.implies
     (ctx.traitVerdict op.decl sameOperandsAndResultShapeTraitId)
     (Verdict.and
       (atLeastOneVerdict op.operands.length op.results.length true)
       (Shaped.allShapesVerdict
         (op.operands.map (Typing.typeOf? types) ++
           op.results.map (fun r => some r.2)))),
   Verdict.implies
     (ctx.traitVerdict op.decl sameOperandsElementTypeTraitId)
     (Verdict.and
       (atLeastOneVerdict op.operands.length op.results.length false)
       (Shaped.allElementsVerdict
         (op.operands.map (Typing.typeOf? types)))),
   Verdict.implies
     (ctx.traitVerdict op.decl sameOperandsAndResultElementTypeTraitId)
     (Verdict.and
       (atLeastOneVerdict op.operands.length op.results.length true)
       (Shaped.allElementsVerdict
         (op.operands.map (Typing.typeOf? types) ++
           op.results.map (fun r => some r.2)))),
   Verdict.implies (ctx.traitVerdict op.decl Elementwise.traitId)
     (Elementwise.verdict
       (op.operands.map (Typing.typeOf? types))
       (op.results.map (fun r => some r.2)))] ++
  allMatchObligations ctx types schema op ++
  placementObligations ctx ancestors op ++
  [Verdict.implies (ctx.traitVerdict op.decl returnLikeTraitId)
     (if op.results.isEmpty && op.successors.isEmpty then .accept
      else .reject),
   Verdict.implies (ctx.traitVerdict op.decl affineScopeTraitId)
     (scopeTraitVerdict schema),
   Verdict.implies
     (ctx.traitVerdict op.decl automaticAllocationScopeTraitId)
     (scopeTraitVerdict schema),
   opTokenVerdict ctx types op,
   Linalg.obligationVerdict
     ((ctx.environment.lookup op.decl).bind Declaration.structured)
     types op,
   DestinationStyle.obligationVerdict ctx types op]

/-- Conjunction of the structural trait obligations. -/
def traitObligationsVerdict (ctx : DeclarationContext)
    (types : List (ValueId × Term))
    (schema : Option OpSchema) (ancestors : Ancestors)
    (op : Operation) : Verdict :=
  allVerdict (traitObligations ctx types schema ancestors op)

/-- A known-present trait with a violated obligation rejects the
obligation conjunction, whichever component carries the violation. -/
theorem traitObligationsVerdict_reject_of_mem {ctx : DeclarationContext}
    {schema : Option OpSchema} {op : Operation} {v : Verdict}
    {types : List (ValueId × Term)} {ancestors : Ancestors}
    (hmem : v ∈ traitObligations ctx types schema ancestors op) (h : v = .reject) :
    traitObligationsVerdict ctx types schema ancestors op =
      .reject :=
  allVerdict_reject_of_mem hmem h

mutual

/-- Per-operation verdict: declaration conformance, region-kind
agreement, and constraint satisfaction when a declaration is present,
`unknown` when it is missing, conjoined with structural trait
obligations and the verdicts of nested regions. A missing declaration
does not suppress a definite violation nested inside the operation. -/
def opVerdict (ctx : DeclarationContext) (oracle : Oracle)
    (types : List (ValueId × Term)) (ancestors : Ancestors) :
    Nat → Operation → Verdict
  | 0, _ => .unknown
  | fuel + 1, op =>
      let declared : Verdict :=
        match ctx.environment.lookup op.decl with
        | none => .unknown
        | some d =>
            Satisfaction.instanceVerdictWith
              (Linalg.knownDiscardable d.structured)
              oracle types d.schema op
      Verdict.and declared
        (Verdict.and
          (traitObligationsVerdict ctx types
            ((ctx.environment.lookup op.decl).map Declaration.schema)
            ancestors op)
          (allVerdict (op.regions.map (fun r =>
            regionVerdict ctx oracle types
              (op.decl :: ancestors.1, ancestors.2) fuel
              (ctx.traitVerdict op.decl noTerminatorTraitId) r))))

/-- Per-region verdict: entry-predecessor discipline, terminator
discipline of every block, and the verdict of every operation directly in
the region. Fuel exhaustion is `unknown`, never a guessed verdict. -/
def regionVerdict (ctx : DeclarationContext) (oracle : Oracle)
    (types : List (ValueId × Term)) (ancestors : Ancestors) :
    Nat → Verdict → Region → Verdict
  | 0, _, _ => .unknown
  | fuel + 1, noTerminator, r =>
      allVerdict
        (entryPredecessorVerdict r ::
          (r.blocks.map (fun b =>
            blockVerdict ctx (r.blocks.length == 1) noTerminator b)) ++
          (r.blocks.flatMap (fun b =>
            b.ops.map (opVerdict ctx oracle types ancestors fuel))))

end

/-- An operation with no declaration is never accepted, however clean its
nested regions are. -/
theorem opVerdict_missing_ne_accept {ctx : DeclarationContext}
    {oracle : Oracle} {types : List (ValueId × Term)}
    {fuel : Nat} {op : Operation} {ancestors : Ancestors}
    (h : ctx.environment.lookup op.decl = none) :
    opVerdict ctx oracle types ancestors (fuel + 1) op ≠ .accept := by
  intro hacc
  unfold opVerdict at hacc
  rw [h] at hacc
  have hdeclared := (Verdict.and_accept_iff.mp hacc).1
  simp at hdeclared

/-- Rejected trait obligations reject the operation: Kleene conjunction
does not let declaration conformance or nested regions outvote them. -/
theorem opVerdict_reject_of_obligations {ctx : DeclarationContext}
    {oracle : Oracle} {types : List (ValueId × Term)}
    {fuel : Nat} {op : Operation} {ancestors : Ancestors}
    (h : traitObligationsVerdict ctx types
      ((ctx.environment.lookup op.decl).map Declaration.schema)
      ancestors op =
      .reject) :
    opVerdict ctx oracle types ancestors (fuel + 1) op = .reject := by
  have hand : ∀ a b : Verdict,
      Verdict.and a (Verdict.and .reject b) = .reject := by
    intro a b
    cases a <;> cases b <;> rfl
  unfold opVerdict
  rw [h]
  exact hand _ _

/-- A known-present isolation trait with a capturing region rejects the
operation, whatever its declaration conformance says. -/
theorem opVerdict_isolated_capture_reject {ctx : DeclarationContext}
    {oracle : Oracle} {types : List (ValueId × Term)}
    {fuel : Nat} {op : Operation} {ancestors : Ancestors} {r : Region}
    (htrait : ctx.traitVerdict op.decl isolatedFromAboveTraitId = .accept)
    (hr : r ∈ op.regions) (hcapture : regionCaptures r ≠ []) :
    opVerdict ctx oracle types ancestors (fuel + 1) op = .reject := by
  have hobligation : traitObligationsVerdict ctx types
        ((ctx.environment.lookup op.decl).map Declaration.schema)
        ancestors op =
        .reject := by
    apply traitObligationsVerdict_reject_of_mem (v :=
      Verdict.implies (ctx.traitVerdict op.decl isolatedFromAboveTraitId)
        (allVerdict (op.regions.map isolatedVerdict)))
      (by simp [traitObligations])
    rw [Verdict.implies_reject_iff]
    refine ⟨htrait, allVerdict_reject_of_mem
      (List.mem_map.mpr ⟨r, hr, rfl⟩) ?_⟩
    simp [isolatedVerdict, hcapture]
  exact opVerdict_reject_of_obligations hobligation

/-- A known-present `SingleBlock` trait with a multi-block region rejects
the operation. An empty region does not: it is fine under the official
trait verifier. -/
theorem opVerdict_singleBlock_multi_reject {ctx : DeclarationContext}
    {oracle : Oracle} {types : List (ValueId × Term)}
    {fuel : Nat} {op : Operation} {ancestors : Ancestors} {r : Region} {b₁ b₂ : Block}
    {rest : List Block}
    (htrait : ctx.traitVerdict op.decl singleBlockTraitId = .accept)
    (hr : r ∈ op.regions) (hblocks : r.blocks = b₁ :: b₂ :: rest) :
    opVerdict ctx oracle types ancestors (fuel + 1) op = .reject := by
  have hobligation : traitObligationsVerdict ctx types
        ((ctx.environment.lookup op.decl).map Declaration.schema)
        ancestors op =
        .reject := by
    apply traitObligationsVerdict_reject_of_mem (v :=
      Verdict.implies (ctx.traitVerdict op.decl singleBlockTraitId)
        (allVerdict (op.regions.map (singleBlockRegionVerdict
          (ctx.traitVerdict op.decl noTerminatorTraitId)))))
      (by simp [traitObligations])
    rw [Verdict.implies_reject_iff]
    refine ⟨htrait, allVerdict_reject_of_mem
      (List.mem_map.mpr ⟨r, hr, rfl⟩) ?_⟩
    simp [singleBlockRegionVerdict, hblocks]
  exact opVerdict_reject_of_obligations hobligation

/-- A known-present `NoRegionArguments` trait with entry-block arguments
rejects the operation. -/
theorem opVerdict_noRegionArguments_reject {ctx : DeclarationContext}
    {oracle : Oracle} {types : List (ValueId × Term)}
    {fuel : Nat} {op : Operation} {ancestors : Ancestors} {r : Region} {entry : Block}
    {rest : List Block}
    (htrait :
      ctx.traitVerdict op.decl noRegionArgumentsTraitId = .accept)
    (hr : r ∈ op.regions) (hblocks : r.blocks = entry :: rest)
    (hargs : entry.args ≠ []) :
    opVerdict ctx oracle types ancestors (fuel + 1) op = .reject := by
  have hobligation : traitObligationsVerdict ctx types
        ((ctx.environment.lookup op.decl).map Declaration.schema)
        ancestors op =
        .reject := by
    apply traitObligationsVerdict_reject_of_mem (v :=
      Verdict.implies (ctx.traitVerdict op.decl noRegionArgumentsTraitId)
        (allVerdict (op.regions.map noRegionArgumentsVerdict)))
      (by simp [traitObligations])
    rw [Verdict.implies_reject_iff]
    refine ⟨htrait, allVerdict_reject_of_mem
      (List.mem_map.mpr ⟨r, hr, rfl⟩) ?_⟩
    simp [noRegionArgumentsVerdict, hblocks, hargs]
  exact opVerdict_reject_of_obligations hobligation

/-- A known-present segment-size trait whose sizes do not cover the
actual operands rejects the operation, even when slot counts alone bind
uniquely. -/
theorem opVerdict_segmentSizes_reject {ctx : DeclarationContext}
    {oracle : Oracle} {types : List (ValueId × Term)}
    {fuel : Nat} {op : Operation} {schema : OpSchema}
    (hlookup : (ctx.environment.lookup op.decl).map Declaration.schema =
      some schema)
    (htrait :
      ctx.traitVerdict op.decl attrSizedOperandSegmentsTraitId = .accept)
    (hsizes : segmentSizesVerdict op.inherentAttrs "operandSegmentSizes"
      (some schema.operands.length) op.operands.length = .reject) :
    opVerdict ctx oracle types ancestors (fuel + 1) op = .reject := by
  have hobligation : traitObligationsVerdict ctx types
        ((ctx.environment.lookup op.decl).map Declaration.schema)
        ancestors op =
        .reject := by
    rw [hlookup]
    apply traitObligationsVerdict_reject_of_mem (v :=
      Verdict.implies
        (ctx.traitVerdict op.decl attrSizedOperandSegmentsTraitId)
        (segmentSizesVerdict op.inherentAttrs "operandSegmentSizes"
          (some schema.operands.length) op.operands.length))
      (by simp [traitObligations])
    rw [Verdict.implies_reject_iff]
    exact ⟨htrait, hsizes⟩
  exact opVerdict_reject_of_obligations hobligation

/-- A known-present same-variadic trait with no equal-size operand
binding rejects the operation, where counts alone would stay unknown. -/
theorem opVerdict_sameVariadicOperand_reject {ctx : DeclarationContext}
    {oracle : Oracle} {types : List (ValueId × Term)}
    {fuel : Nat} {op : Operation} {schema : OpSchema}
    (hlookup : (ctx.environment.lookup op.decl).map Declaration.schema =
      some schema)
    (htrait :
      ctx.traitVerdict op.decl sameVariadicOperandSizeTraitId = .accept)
    (hbinding : sameVariadicVerdict (schema.operands.map PortSlot.arity)
      op.operands.length = .reject) :
    opVerdict ctx oracle types ancestors (fuel + 1) op = .reject := by
  have hobligation : traitObligationsVerdict ctx types
        ((ctx.environment.lookup op.decl).map Declaration.schema)
        ancestors op =
        .reject := by
    rw [hlookup]
    apply traitObligationsVerdict_reject_of_mem (v :=
      Verdict.implies
        (ctx.traitVerdict op.decl sameVariadicOperandSizeTraitId)
        (sameVariadicVerdict (schema.operands.map PortSlot.arity)
          op.operands.length))
      (by simp [traitObligations])
    rw [Verdict.implies_reject_iff]
    exact ⟨htrait, hbinding⟩
  exact opVerdict_reject_of_obligations hobligation

/-- A known-present same-operands-and-result-type trait whose carried
types definitely disagree rejects the operation: registering the
contract is backed by enforcing the obligation, not by the claim. -/
theorem opVerdict_sameOperandsAndResultType_reject
    {ctx : DeclarationContext}
    {oracle : Oracle} {types : List (ValueId × Term)}
    {fuel : Nat} {op : Operation} {ancestors : Ancestors}
    (htrait : ctx.traitVerdict op.decl
      sameOperandsAndResultTypeTraitId = .accept)
    (hbad : Verdict.and
      (atLeastOneVerdict op.operands.length op.results.length true)
      (allSameTypesVerdict
        (op.operands.map (Typing.typeOf? types) ++
          op.results.map (fun r => some r.2))) = .reject) :
    opVerdict ctx oracle types ancestors (fuel + 1) op = .reject := by
  have hobligation : traitObligationsVerdict ctx types
        ((ctx.environment.lookup op.decl).map Declaration.schema)
        ancestors op =
        .reject := by
    apply traitObligationsVerdict_reject_of_mem (v :=
      Verdict.implies
        (ctx.traitVerdict op.decl sameOperandsAndResultTypeTraitId)
        (Verdict.and
          (atLeastOneVerdict op.operands.length op.results.length true)
          (allSameTypesVerdict
            (op.operands.map (Typing.typeOf? types) ++
              op.results.map (fun r => some r.2)))))
      (by simp [traitObligations])
    rw [Verdict.implies_reject_iff]
    exact ⟨htrait, hbad⟩
  exact opVerdict_reject_of_obligations hobligation

/-- A known-present same-operands-shape trait whose carried shapes
are definitely incompatible rejects the operation: registering the
contract is backed by enforcing the obligation, not by the claim. -/
theorem opVerdict_sameOperandsShape_reject
    {ctx : DeclarationContext}
    {oracle : Oracle} {types : List (ValueId × Term)}
    {fuel : Nat} {op : Operation} {ancestors : Ancestors}
    (htrait : ctx.traitVerdict op.decl
      sameOperandsShapeTraitId = .accept)
    (hbad : Verdict.and
      (atLeastOneVerdict op.operands.length op.results.length false)
      (Shaped.allShapesVerdict
        (op.operands.map (Typing.typeOf? types))) = .reject) :
    opVerdict ctx oracle types ancestors (fuel + 1) op = .reject := by
  have hobligation : traitObligationsVerdict ctx types
        ((ctx.environment.lookup op.decl).map Declaration.schema)
        ancestors op =
        .reject := by
    apply traitObligationsVerdict_reject_of_mem (v :=
      Verdict.implies
        (ctx.traitVerdict op.decl sameOperandsShapeTraitId)
        (Verdict.and
          (atLeastOneVerdict op.operands.length op.results.length false)
          (Shaped.allShapesVerdict
            (op.operands.map (Typing.typeOf? types)))))
      (by simp [traitObligations])
    rw [Verdict.implies_reject_iff]
    exact ⟨htrait, hbad⟩
  exact opVerdict_reject_of_obligations hobligation

/-- A recorded all-match obligation whose named slots definitely
disagree rejects the operation: recognizing the predicate trait is
backed by enforcing it over carried types, not by the claim. -/
theorem opVerdict_allMatch_reject
    {ctx : DeclarationContext}
    {oracle : Oracle} {types : List (ValueId × Term)}
    {fuel : Nat} {op : Operation} {ancestors : Ancestors} {kind : AllMatchKind}
    {names : List String}
    (hmem : Verdict.implies
        (ctx.traitVerdict op.decl (kind.claimId names))
        (allMatchVerdict kind types
          ((ctx.environment.lookup op.decl).map Declaration.schema)
          op names) ∈
      allMatchObligations ctx types
        ((ctx.environment.lookup op.decl).map Declaration.schema) op)
    (htrait : ctx.traitVerdict op.decl (kind.claimId names) = .accept)
    (hbad : allMatchVerdict kind types
        ((ctx.environment.lookup op.decl).map Declaration.schema)
        op names = .reject) :
    opVerdict ctx oracle types ancestors (fuel + 1) op = .reject := by
  have hobligation : traitObligationsVerdict ctx types
        ((ctx.environment.lookup op.decl).map Declaration.schema)
        ancestors op =
        .reject := by
    apply traitObligationsVerdict_reject_of_mem (v :=
      Verdict.implies (ctx.traitVerdict op.decl (kind.claimId names))
        (allMatchVerdict kind types
          ((ctx.environment.lookup op.decl).map Declaration.schema)
          op names))
    · simp only [traitObligations, List.mem_append]
      exact Or.inl (Or.inl (Or.inr hmem))
    · rw [Verdict.implies_reject_iff]
      exact ⟨htrait, hbad⟩
  exact opVerdict_reject_of_obligations hobligation

#guard parseAllMatchClaimId
    (AllMatchKind.claimId .rank ["source", "result"]) ==
  some (.rank, ["source", "result"])

#guard parseAllMatchClaimId ⟨"ods", "SameOperandsShape"⟩ == none

#guard parseVariadicAllMatchClaimId
    (AllMatchKind.variadicClaimId .type "args") ==
  some (.type, "args")

/- A single scalar element rejects a rank obligation: pairwise
agreement is vacuous, but the operator casts the element. An empty
run is vacuously satisfied. -/
#guard variadicRunVerdict .rank
    [some (.ctor .type ⟨"builtin", "f32"⟩ [])] == .reject

#guard variadicRunVerdict .rank [] == .accept

#guard variadicRunVerdict .type
    [some (.ctor .type ⟨"builtin", "f32"⟩ []),
     some (.ctor .type ⟨"builtin", "i32"⟩ [])] == .reject

/- Two variadic slots sharing three values: some bindings put the
mismatched pair in `args` and some do not, so the verdict is
unknown — counts do not determine the binding, and none is
guessed. With one variadic slot the binding is determined and the
same mismatch rejects. -/
private def variadicExampleSchema (slots : List PortSlot) :
    OpSchema where
  operands := slots
  results := []
  properties := []
  inherentAttrs := []
  regions := []
  successors := []
  formula := .top

private def variadicExampleOp : Operation where
  decl := ⟨"example", "op"⟩
  operands := [0, 1, 2]
  results := []
  properties := []
  inherentAttrs := []
  discardableAttrs := []
  successors := []
  regions := []

private def variadicExampleTypes : List (ValueId × Term) :=
  [(0, .ctor .type ⟨"builtin", "f32"⟩ []),
   (1, .ctor .type ⟨"builtin", "f32"⟩ []),
   (2, .ctor .type ⟨"builtin", "i32"⟩ [])]

#guard variadicAllMatchVerdict .type variadicExampleTypes
    (some (variadicExampleSchema
      [⟨"args", .variadic, .top⟩, ⟨"rest", .variadic, .top⟩]))
    variadicExampleOp "args" == .unknown

#guard variadicAllMatchVerdict .type variadicExampleTypes
    (some (variadicExampleSchema [⟨"args", .variadic, .top⟩]))
    variadicExampleOp "args" == .reject

#guard variadicAllMatchVerdict .type variadicExampleTypes
    (some (variadicExampleSchema [⟨"args", .single, .top⟩]))
    variadicExampleOp "args" == .unknown

/-- Rejected constraint satisfaction rejects the operation: conformance
of counts and presence does not outvote a violated slot constraint. -/
theorem opVerdict_reject_of_satisfaction {ctx : DeclarationContext}
    {oracle : Oracle} {types : List (ValueId × Term)}
    {fuel : Nat} {op : Operation} {d : Declaration}
    (hlookup : ctx.environment.lookup op.decl = some d)
    (h : Satisfaction.opVerdict oracle types d.schema op =
      .reject) :
    opVerdict ctx oracle types ancestors (fuel + 1) op = .reject := by
  have hinstance : Satisfaction.instanceVerdictWith
      (Linalg.knownDiscardable d.structured) oracle types d.schema
      op = .reject :=
    Satisfaction.instanceVerdictWith_reject_of_opVerdict h
  unfold opVerdict
  rw [hlookup]
  dsimp only
  rw [hinstance]
  rfl

/-- A successor edge into the entry block rejects the region. -/
theorem regionVerdict_entry_predecessor_reject {ctx : DeclarationContext}
    {oracle : Oracle} {types : List (ValueId × Term)}
    {fuel : Nat} {noTerminator : Verdict} {entry : Block}
    {rest : List Block} {kind : RegionKind} {e : BlockId × BlockId}
    (he : e ∈ Dominance.edges ⟨kind, entry :: rest⟩)
    (htarget : e.2 = entry.id) :
    regionVerdict ctx oracle types ancestors (fuel + 1) noTerminator
        ⟨kind, entry :: rest⟩ =
      .reject := by
  have hentry :
      entryPredecessorVerdict ⟨kind, entry :: rest⟩ = .reject := by
    have hany : (Dominance.edges ⟨kind, entry :: rest⟩).any
        (fun e => e.2 == entry.id) = true :=
      List.any_eq_true.mpr ⟨e, he, by simp [htarget]⟩
    simp [entryPredecessorVerdict, hany]
  simp [regionVerdict, hentry, allVerdict, Verdict.and]

/-- Whole-graph well-formedness: context uniqueness, structural shape,
dominance/scope, value typing coherence, region yield/result typing,
and the recursive per-region
judgment, conjoined.
`noTerminator` is the trait verdict of whatever encloses the graph body
(a module-like container accepts; a function-like container rejects; an
unmodeled container is unknown), stated explicitly rather than assumed. -/
def graphVerdict (ctx : DeclarationContext) (oracle : Oracle)
    (fuel : Nat) (noTerminator : Verdict) (g : Graph) : Verdict :=
  allVerdict
    [ctx.wellFormedVerdict,
     Graph.structuralVerdict ctx.environment fuel g,
     Dominance.graphVerdict fuel g,
     Typing.graphVerdict g,
     Yield.graphVerdict Yield.defaultRegistry g,
     regionVerdict ctx oracle
       (g.boundary.inputs ++ Typing.regionTypedDefs g.body)
       ([], false) fuel noTerminator g.body]

/-- Acceptance decomposes: every component judgment accepts. No component
borrows acceptance from another. -/
theorem graphVerdict_accept {ctx : DeclarationContext}
    {oracle : Oracle} {fuel : Nat}
    {noTerminator : Verdict} {g : Graph}
    (h : graphVerdict ctx oracle fuel noTerminator g = .accept) :
    ctx.wellFormedVerdict = .accept ∧
    Graph.structuralVerdict ctx.environment fuel g = .accept ∧
    Dominance.graphVerdict fuel g = .accept ∧
    Typing.graphVerdict g = .accept ∧
    Yield.graphVerdict Yield.defaultRegistry g = .accept ∧
    regionVerdict ctx oracle
        (g.boundary.inputs ++ Typing.regionTypedDefs g.body)
        ([], false) fuel noTerminator g.body = .accept := by
  unfold graphVerdict at h
  rw [allVerdict_accept_iff] at h
  exact ⟨h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp),
    h _ (by simp), h _ (by simp)⟩

/-! Specification examples: unknown traits and exemption. -/

private def exampleOp : Operation where
  decl := ⟨"example", "op"⟩
  operands := []
  results := []
  properties := []
  inherentAttrs := []
  discardableAttrs := []
  successors := []
  regions := []

private def emptyContext : DeclarationContext :=
  ⟨⟨[]⟩, ⟨[]⟩⟩

/-- With nothing declared or recorded, a lone operation's terminator
status is unknown, so its block is unknown — not accepted, not rejected. -/
example : blockVerdict emptyContext false .reject ⟨0, [], [exampleOp]⟩ =
    .unknown := by
  rw [blockVerdict_singleton]
  simp [DeclarationContext.traitVerdict, DeclarationContext.summary?,
    Environment.lookup, SummaryRegistry.lookup, emptyContext]

/-- Under a known `NoTerminator` exemption in a single-block region, the
same block needs no terminator. -/
example : blockVerdict emptyContext true .accept ⟨0, [], [exampleOp]⟩ =
    .accept := by
  simp [blockVerdict, allVerdict, Verdict.and, Verdict.or]

/-- A capturing region with no recorded isolation trait is `unknown`, not
rejected: the operation may simply not carry `IsolatedFromAbove`. The
same region under a known isolation trait rejects, by
`opVerdict_isolated_capture_reject`. -/
example :
    traitObligationsVerdict emptyContext [] none ([], false)
      { exampleOp with
        regions := [⟨.ssacfg, [⟨0, [], [{ exampleOp with
          operands := [7] } ]⟩]⟩] } = .unknown := by
  simp [traitObligationsVerdict, traitObligations, allVerdict,
    Verdict.implies, Verdict.or, segmentSizesVerdict,
    Verdict.not, Verdict.and, DeclarationContext.traitVerdict,
    DeclarationContext.summary?, Environment.lookup,
    SummaryRegistry.lookup, emptyContext, isolatedVerdict, regionCaptures,
    Graph.regionUses, Graph.regionDefs, Graph.blockUses, Graph.blockDefs,
    Graph.opUses, Graph.opDefs, singleBlockRegionVerdict,
    noRegionArgumentsVerdict, allSameTypesVerdict,
    sameTypeVerdict, Typing.typeOf?, exampleOp, Shaped.allShapesVerdict,
    Shaped.allElementsVerdict, Shaped.allVerdictOf, Shaped.pairs,
    Elementwise.verdict, Elementwise.classify, Elementwise.pairs,
    Elementwise.pairVerdict,
    Linalg.obligationVerdict, Linalg.instanceSemantics, Linalg.attrOf,
    Linalg.memoizedVerdict, Linalg.memoizedIndexingMapsName,
    atLeastOneVerdict, allMatchObligations, placementObligations,
    returnLikeTraitId, affineScopeTraitId,
    automaticAllocationScopeTraitId, scopeTraitVerdict,
    opTokenVerdict,
    tokenPresenceVerdict, isTokenVerdict, tokenType,
    DestinationStyle.obligationVerdict,
    DestinationStyle.membershipVerdict, DestinationStyle.interfaceId]

/-- Trait identity is the ODS declaration name as interpretation records
it, so a recorded `Terminator` claim answers the terminator question. -/
example :
    let ctx : DeclarationContext :=
      ⟨⟨[⟨exampleOp.decl, ⟨[], [], [], [], [], [], .top⟩, "example",
          ⟨.exact, .modeled⟩, none, none, none⟩]⟩,
       ⟨[⟨exampleOp.decl,
          ⟨[⟨terminatorTraitId, .accept, "OpBase.td"⟩], [],
            .unknown "example", .unknown, []⟩, "example"⟩]⟩⟩
    ctx.traitVerdict exampleOp.decl terminatorTraitId = .accept := by
  simp [DeclarationContext.traitVerdict, DeclarationContext.summary?,
    Environment.lookup, SummaryRegistry.lookup,
    MechanismSummary.traitVerdict, Verdict.consensus_singleton,
    terminatorTraitId, exampleOp]

/- Placement: a captured parent class outside the named list
rejects, a matching class accepts, and an uncaptured class name is
unknown rather than a guessed identity. -/
private def placementContext : DeclarationContext :=
  ⟨⟨[⟨⟨"func", "func"⟩, ⟨[], [], [], [], [], [], .top⟩, "example",
        ⟨.exact, .modeled⟩, none, none, some "FuncOp"⟩,
      ⟨⟨"scf", "if"⟩, ⟨[], [], [], [], [], [], .top⟩, "example",
        ⟨.exact, .modeled⟩, none, none, some "IfOp"⟩]⟩, ⟨[]⟩⟩

#guard parentVerdict placementContext ["FuncOp"]
    ([⟨"func", "func"⟩], true) == .accept
#guard parentVerdict placementContext ["FuncOp"]
    ([⟨"scf", "if"⟩], true) == .reject
#guard parentVerdict placementContext ["FuncOp"]
    ([⟨"example", "op"⟩], true) == .unknown
#guard ancestorVerdict placementContext ["FuncOp"]
    ([⟨"scf", "if"⟩], false) == .unknown
#guard ancestorVerdict placementContext ["FuncOp"]
    ([⟨"scf", "if"⟩, ⟨"func", "func"⟩], false) == .accept

#print axioms blockVerdict_singleton
#print axioms blockVerdict_middle_successor_reject
#print axioms opVerdict_missing_ne_accept
#print axioms opVerdict_isolated_capture_reject
#print axioms opVerdict_singleBlock_multi_reject
#print axioms opVerdict_noRegionArguments_reject
#print axioms opVerdict_segmentSizes_reject
#print axioms opVerdict_sameVariadicOperand_reject
#print axioms opVerdict_reject_of_satisfaction
#print axioms regionVerdict_entry_predecessor_reject
#print axioms allSameTypesVerdict_mismatch
#print axioms opVerdict_sameOperandsAndResultType_reject
#print axioms opVerdict_sameOperandsShape_reject
#print axioms opVerdict_allMatch_reject
#print axioms graphVerdict_accept

end WellFormed

end Essence
