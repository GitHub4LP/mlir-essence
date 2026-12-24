import Mathlib.Tactic
import Essence.Trait

/-!
# Declaration-to-schema interpretation

Ingestion compiles an ODS declaration, as raw data, into kernel schema
data. The compilation is structure-preserving and escape-explicit:

- slot kinds and arities (single / optional / variadic /
  variadic-of-variadic) are exact structure;
- predicate combinators (`And` / `Or` / `Neg`) are exact structure;
- every leaf that cannot be compiled — a C++ predicate, a
  `SubstLeaves` rewrite, an anonymous constraint, a native trait, a
  hook — becomes an explicit `OpaquePred` or a named downgrade reason,
  never a silent default. Region and successor constraints compile
  through the same path as operand, result, and attribute constraints.

`exact` is therefore a theorem-shaped property of the output: it holds
only when the reason list is empty, which implies the schema formula
contains no opaque leaf. Ingestion does not solve constraints; it only
compiles declarations to data.
-/

namespace Essence

/-- Raw ODS predicate tree as emitted by ingestion. `cPred` is the C++
escape leaf; `substLeaves` rewrites leaf text and is not compilable
without interpreting the substitution. -/
inductive RawPred where
  | cPred (code : String)
  | and (lhs rhs : RawPred)
  | or (lhs rhs : RawPred)
  | neg (child : RawPred)
  | substLeaves (pattern replacement : String) (child : RawPred)
deriving Repr

/-- Raw constraint on a slot: identity plus predicate tree. An anonymous
constraint has no stable identity and cannot be exact. -/
structure RawConstraint where
  name : String
  pred : RawPred
deriving Repr

/-- Raw declared slot. `segmentAttr` is present exactly for
variadic-of-variadic slots. -/
structure RawSlot where
  name : String
  arity : SlotArity
  constraint : RawConstraint
deriving Repr

/-- Raw region/successor slot. Region kind is not declared by the slot
itself in ODS; it comes from traits, so interpretation records
`unknown` kind unless a registered trait contract supplies it. -/
structure RawRegionSlot where
  name : String
  arity : SlotArity
  constraint : RawConstraint
deriving Repr

structure RawSuccessorSlot where
  name : String
  arity : SlotArity
  constraint : RawConstraint
deriving Repr

/-- Raw declared attribute slot with its storage classification and
presence semantics. Unclassified storage downgrades; it is never
guessed. Presence is declaration structure: optional and defaulted
attributes are not required attributes, and a default's C++ text is
carried verbatim as an opaque leaf of the declaration. Presence itself
may be unresolved in the raw data (`none`); that downgrades by name
rather than being guessed as required. -/
structure RawAttrSlot where
  name : String
  storage : AttrStorage
  presence : Option AttrPresence
  constraint : RawConstraint
deriving Repr

/-- Raw trait reference, by official ODS trait class. Native and
parameterized native traits carry a C++ contract invisible to ODS;
generator-internal traits steer generation and may encode structure;
predicate traits carry a predicate tree; trait lists are groupings whose
members carry the meaning. Two further forms are interface declarations
in trait position: a static effect list (`MemoryEffects<[...]>`, whose
empty form is `NoMemoryEffect`) and a declared op interface, which may
carry a verifier body and instance-conditional membership
(`extraClassOf`), both C++ text. -/
inductive RawTrait where
  | native (name : String)
  | paramNative (name params : String)
  | genInternal (name : String)
  | pred (name : String) (pred : RawPred)
  | traitList (name : String) (members : List RawTrait)
  | staticEffects (name : String) (effects : List Effect)
  | interfaceTrait (id : InterfaceId) (hasVerify extraClassOf : Bool)
  | other (name : String)
deriving Repr

/-- Raw argument/result decorator. A resolved decorator is a per-value
effect with slot identity; anything else — a non-effect decorator, an
effect kind outside the kernel vocabulary, opaque effect parameters,
or a decorator that cannot be aligned to a declared slot — is
unresolved by name and downgrades, never dropped. -/
inductive RawDecorator where
  | effect (valueEffect : ValueEffect)
  | unresolved (name : String)
deriving Repr

/-- Raw op declaration: identity, six slot kinds, traits, decorators,
and hook existence. Hook contents are unreachable; existence alone
downgrades. -/
structure RawOpDecl where
  dialect : String
  mnemonic : String
  operands : List RawSlot
  results : List RawSlot
  attributes : List RawAttrSlot
  regions : List RawRegionSlot
  successors : List RawSuccessorSlot
  traits : List RawTrait
  hooks : List String
  provenance : String
  decorators : List RawDecorator := []
deriving Repr

/-- Whether a formula contains no opaque leaf. -/
def Formula.opaqueFree : Formula → Bool
  | .top => true
  | .bot => true
  | .eq _ _ => true
  | .opaque _ => false
  | .and f g => f.opaqueFree && g.opaqueFree
  | .or f g => f.opaqueFree && g.opaqueFree
  | .not f => f.opaqueFree

/-- Compile a predicate tree. Returns the formula and the downgrade
reasons for every uncompilable leaf, in traversal order. The only
compilable C++ leaves are the literal constants; anything else is an
opaque predicate depending on the slot variable `dep`. ODS defines
`CPred` with `predExpr = "(" # pred # ")"` (`Constraints.td`), so the
parenthesized constants are the emitted form of the same leaves. An
uncompiled leaf may depend on its slot and on the whole operation,
since `CPred` text may mention `$_op` besides `$_self`
(`Constraints.td`); recording only the slot would claim a locality
the declaration does not establish. -/
def opaqueDeps (dep : DepScope) : List DepScope :=
  match dep with
  | .wholeOp => [.wholeOp]
  | .wholeTerm => [.wholeTerm]
  | .parameter i => [.parameter i, .wholeTerm]
  | slot => [slot, .wholeOp]

def compilePred (owner : String) (dep : DepScope) :
    RawPred → Formula × List String
  | .cPred "true" => (.top, [])
  | .cPred "(true)" => (.top, [])
  | .cPred "false" => (.bot, [])
  | .cPred "(false)" => (.bot, [])
  | .cPred code =>
      (.opaque ⟨s!"{owner}:cpred", opaqueDeps dep, code⟩,
       [s!"cpred-leaf:{owner}"])
  | .and lhs rhs =>
      let (f, r₁) := compilePred owner dep lhs
      let (g, r₂) := compilePred owner dep rhs
      (.and f g, r₁ ++ r₂)
  | .or lhs rhs =>
      let (f, r₁) := compilePred owner dep lhs
      let (g, r₂) := compilePred owner dep rhs
      (.or f g, r₁ ++ r₂)
  | .neg child =>
      let (f, rs) := compilePred owner dep child
      (.not f, rs)
  | .substLeaves _ _ child =>
      let (_, rs) := compilePred owner dep child
      (.opaque ⟨s!"{owner}:subst-leaves", opaqueDeps dep, owner⟩,
       s!"subst-leaves:{owner}" :: rs)

/-- Compile one named constraint. Anonymous constraints downgrade even
when their predicate compiles, because identity is part of exactness.
Every slot kind compiles through here, so no declared constraint is
dropped for want of a compilation path. -/
def compileConstraint (dep : DepScope) (slotName : String)
    (constraint : RawConstraint) : Formula × List String :=
  let (f, rs) := compilePred constraint.name dep constraint.pred
  let rs := if constraint.name.startsWith "anonymous_" then
      s!"anonymous-constraint:{slotName}" :: rs else rs
  (f, rs)

def compileSlot (dep : DepScope) (slot : RawSlot) :
    PortSlot × List String :=
  let (f, rs) := compileConstraint dep slot.name slot.constraint
  -- A variadic-of-variadic slot whose segment attribute identity the
  -- raw data does not carry (empty name) downgrades by name: the
  -- binding is segment-determined, and an unnamed segment attribute
  -- cannot be checked against an instance.
  let rs := rs ++ (match slot.arity with
    | .variadicOfVariadic "" => [s!"segment-attr-unresolved:{slot.name}"]
    | _ => [])
  (⟨slot.name, slot.arity, f⟩, rs)

/-- Compile port slots under one slot kind, so operand and result
dependencies are distinct scopes at the same position. -/
def compileSlots (mkDep : Nat → DepScope) (slots : List RawSlot) :
    List PortSlot × List String :=
  (slots.zipIdx.map (fun (slot, i) => compileSlot (mkDep i) slot)).unzip |>
    fun (compiled, reasonLists) => (compiled, reasonLists.flatten)

/-- Recognize a sized-region predicate leaf: the exact `CPred` text
ODS emits for `SizedRegion` / `MinSizedRegion` / `MaxSizedRegion`
(`OpBase.td`), parenthesized as `CPred` leaves are, or bare. The bound
must be a natural literal; anything else — a negative or computed
bound, a different callee, extra text — does not match and stays an
opaque leaf. Pattern identity is the whole claim: `$_self` is the
region, and the `hasNItems` family counts its blocks. -/
def parseBlockCount (code : String) : Option BlockCount :=
  -- Character-list parsing, so recognition is kernel-reducible and the
  -- examples below are checked by computation, not by trust.
  let stripParens : List Char → List Char
    | '(' :: rest =>
        if rest.getLast? = some ')' then rest.dropLast else '(' :: rest
    | chars => chars
  let inner := stripParens code.toList
  let parse (pat : String) (mk : Nat → BlockCount) :
      Option BlockCount :=
    if pat.toList.isPrefixOf inner then
      let rest := inner.drop pat.toList.length
      let digits := rest.takeWhile Char.isDigit
      if digits.isEmpty || rest.drop digits.length ≠ [')'] then none
      else some (mk (digits.foldl
        (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0))
    else none
  parse "::llvm::hasNItemsOrMore($_self, " .atLeast <|>
    parse "::llvm::hasNItemsOrLess($_self, " .atMost <|>
    parse "::llvm::hasNItems($_self, " .exactly

/-- Compile one region slot, attaching the supplied region kind. A
sized-region predicate compiles to the structured block count with no
downgrade reason: the bound is the constraint's identity, so the
anonymous name ODS gives the instantiated constraint is not missing
identity. Every other constraint compiles through the generic path
and keeps its reasons. -/
def compileRegionSlot (kind : RegionKind) (dep : DepScope)
    (slot : RawRegionSlot) : RegionSlot × List String :=
  match slot.constraint.pred with
  | .cPred code =>
      match parseBlockCount code with
      | some bound => (⟨slot.name, slot.arity, kind, bound, .top⟩, [])
      | none =>
          let (f, rs) := compileConstraint dep slot.name slot.constraint
          (⟨slot.name, slot.arity, kind, .unconstrained, f⟩, rs)
  | _ =>
      let (f, rs) := compileConstraint dep slot.name slot.constraint
      (⟨slot.name, slot.arity, kind, .unconstrained, f⟩, rs)

/-- A recognized sized-region predicate records its bound, leaves the
constraint formula constant-true, and records no reason. -/
theorem compileRegionSlot_sized {kind : RegionKind} {dep : DepScope}
    {slot : RawRegionSlot} {code : String} {bound : BlockCount}
    (hpred : slot.constraint.pred = .cPred code)
    (hparse : parseBlockCount code = some bound) :
    compileRegionSlot kind dep slot =
      (⟨slot.name, slot.arity, kind, bound, .top⟩, []) := by
  simp [compileRegionSlot, hpred, hparse]

def compileRegionSlots (kind : RegionKind) (slots : List RawRegionSlot) :
    List RegionSlot × List String :=
  (slots.zipIdx.map (fun (slot, i) =>
    compileRegionSlot kind (.region i) slot)).unzip |>
    fun (compiled, reasonLists) => (compiled, reasonLists.flatten)

/-- Compile successor slots with each slot's compiled constraint. An
unconstrained successor (`AnySuccessor`, whose ODS predicate is unset)
arrives as the constant-true leaf and compiles to `Formula.top`. -/
def compileSuccessorSlots (slots : List RawSuccessorSlot) :
    List SuccessorSlot × List String :=
  (slots.zipIdx.map (fun (slot, i) =>
    let (f, rs) := compileConstraint (.successor i) slot.name
      slot.constraint
    (⟨slot.name, slot.arity, f⟩, rs))).unzip |>
    fun (compiled, reasonLists) => (compiled, reasonLists.flatten)

/-- Result of compiling one trait: principal-formula contribution,
downgrade reasons, and mechanism-summary contributions. The two
exactness tracks stay separate: reasons govern declaration
classification, contributions govern the summary. -/
structure TraitCompilation where
  formula : Formula
  reasons : List String
  claims : List TraitClaim
  interfaces : List InterfaceClaim
  effects : List EffectSummary
  speculatable : List Verdict
  regionKinds : List RegionKind
  generatedAttrs : List AttrSlot
deriving Repr

namespace TraitCompilation

def empty : TraitCompilation :=
  ⟨.top, [], [], [], [], [], [], []⟩

def append (a b : TraitCompilation) : TraitCompilation where
  formula := .and a.formula b.formula
  reasons := a.reasons ++ b.reasons
  claims := a.claims ++ b.claims
  interfaces := a.interfaces ++ b.interfaces
  effects := a.effects ++ b.effects
  speculatable := a.speculatable ++ b.speculatable
  regionKinds := a.regionKinds ++ b.regionKinds
  generatedAttrs := a.generatedAttrs ++ b.generatedAttrs

/-- Assemble the mechanism summary from trait contributions. No effect
contribution means effects are unknown, not absent; no speculatability
contribution means unknown. Contributions merge by conjunction for
speculatability and by `EffectSummary.merge` for effects, so one
unknown contribution blocks the corresponding accept. -/
def summary (c : TraitCompilation) : MechanismSummary where
  traits := c.claims
  interfaces := c.interfaces.map InterfaceClaim.normalize
  effects := match c.effects with
    | [] => .unknown "no-effect-declaration"
    | e :: es => es.foldl EffectSummary.merge e
  speculatable := match c.speculatable with
    | [] => .unknown
    | v :: vs => vs.foldl Verdict.and v

theorem summary_no_effects_unknown {c : TraitCompilation}
    (h : c.effects = []) :
    c.summary.effects = .unknown "no-effect-declaration" := by
  unfold summary
  rw [h]

theorem summary_pure_ne_accept_of_no_effects {c : TraitCompilation}
    (h : c.effects = []) : c.summary.pureVerdict ≠ .accept := by
  apply MechanismSummary.pureVerdict_unknown_effects_ne_accept
  exact summary_no_effects_unknown h

end TraitCompilation

/-- Agreement obligations recognized in predicate-trait position:
the named-slot `AllRanksMatch`, `AllElementTypesMatch`,
`AllShapesMatch`, and `AllTypesMatch`, and their variadic forms
over one named variadic slot (`OpBase.td`, pinned snapshot). The
claim identity carries the slot name or names, since the obligation
is over those slots and no others; well-formedness resolves the
names against the declared schema. `AllTypeIDsMatch` is not
recognized: distinct carried constructors do not decide type-ID
distinctness in the kernel, so it stays an opaque leaf. -/
inductive AllMatchKind where
  | rank
  | elementType
  | shape
  | type
deriving DecidableEq, Repr

namespace AllMatchKind

/-- ODS class name of the predicate trait. -/
def traitName : AllMatchKind → String
  | .rank => "AllRanksMatch"
  | .elementType => "AllElementTypesMatch"
  | .shape => "AllShapesMatch"
  | .type => "AllTypesMatch"

/-- ODS class name of the variadic form over one named slot. -/
def variadicTraitName : AllMatchKind → String
  | .rank => "VariadicAllRanksMatch"
  | .elementType => "VariadicAllElementTypesMatch"
  | .shape => "VariadicAllShapesMatch"
  | .type => "VariadicAllTypesMatch"

/-- Claim identity for a recognized obligation over named slots. -/
def claimId (kind : AllMatchKind) (names : List String) : CtorId :=
  ⟨"ods", kind.traitName ++ ":" ++ ",".intercalate names⟩

/-- Claim identity for a recognized variadic obligation over one
named variadic slot. -/
def variadicClaimId (kind : AllMatchKind) (name : String) : CtorId :=
  ⟨"ods", kind.variadicTraitName ++ ":" ++ name⟩

end AllMatchKind

/-- Operator text `AllMatchSameOperatorTrait` substitutes per slot
name, for each recognized kind (`Rank` / `ElementType` in
`OpBase.td`). -/
def allMatchOperator (kind : AllMatchKind) (name : String) : String :=
  match kind with
  | .rank =>
      "::llvm::cast<::mlir::ShapedType>($" ++ name ++
        ".getType()).getRank()"
  | .elementType => "getElementTypeOrSelf($" ++ name ++ ")"
  | .shape =>
      "::llvm::cast<::mlir::ShapedType>($" ++ name ++
        ".getType()).getShape()"
  | .type => "$" ++ name ++ ".getType()"

/-- The exact `CPred` text ODS emits for an `AllMatchPred` over the
given operator values: a chain of equalities closing back to the
first value, parenthesized as `CPred` leaves are. -/
def allMatchPredText (kind : AllMatchKind) (names : List String) :
    String :=
  match names with
  | [] => "(true)"
  | first :: rest =>
      let chain := rest.foldl
        (fun acc name =>
          acc ++ " == (" ++ allMatchOperator kind name ++ ") && (" ++
            allMatchOperator kind name ++ ")")
        ("(" ++ allMatchOperator kind first ++ ")")
      "(" ++ chain ++ " == (" ++ allMatchOperator kind first ++ "))"

/-- Operator marker text preceding each slot name in a recognized
all-match leaf. -/
def allMatchMarker : AllMatchKind → String
  | .rank => "::llvm::cast<::mlir::ShapedType>($"
  | .elementType => "getElementTypeOrSelf($"
  | .shape => "::llvm::cast<::mlir::ShapedType>($"
  | .type => "$"

/-- Scan for operator marker occurrences, reading the slot name
after each. Character-list scanning keeps recognition
kernel-reducible, so the examples below are checked by computation. -/
def scanAllMatchOccurrences (marker : List Char) :
    Nat → List Char → List String
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, c :: rest =>
      if marker.isPrefixOf (c :: rest) then
        let after := (c :: rest).drop marker.length
        let name := after.takeWhile
          (fun c => c.isAlphanum || c = '_')
        String.ofList name ::
          scanAllMatchOccurrences marker fuel (after.drop name.length)
      else
        scanAllMatchOccurrences marker fuel rest

/-- Slot names at each operator occurrence, in order. -/
def allMatchOccurrences (kind : AllMatchKind) (code : String) :
    List String :=
  scanAllMatchOccurrences (allMatchMarker kind).toList
    (code.toList.length + 1) code.toList

/-- Distinct slot names at operator occurrences, first occurrence
order. -/
def allMatchNames (kind : AllMatchKind) (code : String) :
    List String :=
  (allMatchOccurrences kind code).foldl
    (fun acc name => if name ∈ acc then acc else acc ++ [name]) []

/-- Recognize one all-match kind in a predicate leaf. Slot names
are read from the operator occurrences, then the whole leaf must
equal the exact text ODS emits for those names: recognition is
reconstruction, so a look-alike predicate — a different operator,
an extra conjunct, a computed name — does not match and stays an
opaque leaf. -/
def parseAllMatchKind (kind : AllMatchKind) (code : String) :
    Option (AllMatchKind × List String) :=
  if (allMatchNames kind code).length ≥ 2 &&
      (allMatchNames kind code).all (fun name => !name.isEmpty) &&
      code = allMatchPredText kind (allMatchNames kind code) then
    some (kind, allMatchNames kind code)
  else none

def parseAllMatch (code : String) :
    Option (AllMatchKind × List String) :=
  parseAllMatchKind .rank code <|>
    parseAllMatchKind .elementType code <|>
    parseAllMatchKind .shape code <|>
    parseAllMatchKind .type code

theorem parseAllMatchKind_sound {kind : AllMatchKind} {code : String}
    {kind' : AllMatchKind} {names : List String}
    (h : parseAllMatchKind kind code = some (kind', names)) :
    kind' = kind ∧ code = allMatchPredText kind names ∧
      names.length ≥ 2 := by
  by_cases hcond :
      ((allMatchNames kind code).length ≥ 2 &&
        (allMatchNames kind code).all (fun name => !name.isEmpty) &&
        code = allMatchPredText kind (allMatchNames kind code)) =
        true
  · simp only [parseAllMatchKind, hcond, if_true] at h
    obtain ⟨rfl, rfl⟩ := Option.some.inj h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    exact ⟨rfl, hcond.2, hcond.1.1⟩
  · simp only [parseAllMatchKind, hcond, if_false] at h
    simp at h

/-- A recognized all-match leaf reconstructs exactly: recognition
never widens the predicate it claims to compile. -/
theorem parseAllMatch_sound {code : String}
    {kind : AllMatchKind} {names : List String}
    (h : parseAllMatch code = some (kind, names)) :
    code = allMatchPredText kind names ∧ names.length ≥ 2 := by
  unfold parseAllMatch at h
  cases hr : parseAllMatchKind .rank code with
  | some p =>
      rw [hr] at h
      obtain rfl : p = (kind, names) := Option.some.inj h
      have hk := (parseAllMatchKind_sound hr).1
      subst hk
      exact ⟨(parseAllMatchKind_sound hr).2.1,
        (parseAllMatchKind_sound hr).2.2⟩
  | none =>
      rw [hr] at h
      cases he : parseAllMatchKind .elementType code with
      | some p =>
          rw [he] at h
          obtain rfl : p = (kind, names) := Option.some.inj h
          have hk := (parseAllMatchKind_sound he).1
          subst hk
          exact ⟨(parseAllMatchKind_sound he).2.1,
            (parseAllMatchKind_sound he).2.2⟩
      | none =>
          rw [he] at h
          cases hs : parseAllMatchKind .shape code with
          | some p =>
              rw [hs] at h
              obtain rfl : p = (kind, names) := Option.some.inj h
              have hk := (parseAllMatchKind_sound hs).1
              subst hk
              exact ⟨(parseAllMatchKind_sound hs).2.1,
                (parseAllMatchKind_sound hs).2.2⟩
          | none =>
              rw [hs] at h
              have hk := (parseAllMatchKind_sound h).1
              subst hk
              exact ⟨(parseAllMatchKind_sound h).2.1,
                (parseAllMatchKind_sound h).2.2⟩

/-- Operator text the variadic form substitutes for each element:
`VariadicAllMatchSameOperatorPred` replaces `$_self` with the
element value `v` in the same operator the named form uses. -/
def variadicAllMatchOperator : AllMatchKind → String
  | .rank =>
      "::llvm::cast<::mlir::ShapedType>(v.getType()).getRank()"
  | .elementType => "getElementTypeOrSelf(v)"
  | .shape =>
      "::llvm::cast<::mlir::ShapedType>(v.getType()).getShape()"
  | .type => "v.getType()"

/-- The exact `CPred` text ODS emits for a variadic all-match
predicate over the named slot, parenthesized as `CPred` leaves
are. -/
def variadicAllMatchPredText (kind : AllMatchKind) (name : String) :
    String :=
  "(::llvm::all_equal(::llvm::map_range($" ++ name ++
    ", [](::mlir::Value v) { return " ++
    variadicAllMatchOperator kind ++ "; })))"

/-- Recognize one variadic all-match kind in a predicate leaf. The
slot name is read after `map_range($`, then the whole leaf must
equal the exact text ODS emits for that name and kind: a
look-alike predicate stays an opaque leaf. -/
def parseVariadicAllMatchKind (kind : AllMatchKind) (code : String) :
    Option (AllMatchKind × String) :=
  match scanAllMatchOccurrences "::llvm::map_range($".toList
      (code.toList.length + 1) code.toList with
  | [name] =>
      if !name.isEmpty &&
          code = variadicAllMatchPredText kind name then
        some (kind, name)
      else none
  | _ => none

def parseVariadicAllMatch (code : String) :
    Option (AllMatchKind × String) :=
  parseVariadicAllMatchKind .rank code <|>
    parseVariadicAllMatchKind .elementType code <|>
    parseVariadicAllMatchKind .shape code <|>
    parseVariadicAllMatchKind .type code

theorem parseVariadicAllMatchKind_sound {kind : AllMatchKind}
    {code : String} {kind' : AllMatchKind} {name : String}
    (h : parseVariadicAllMatchKind kind code = some (kind', name)) :
    kind' = kind ∧ code = variadicAllMatchPredText kind name := by
  simp only [parseVariadicAllMatchKind] at h
  split at h
  · split at h
    · rename_i hcond
      obtain ⟨rfl, rfl⟩ := Option.some.inj h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨rfl, hcond.2⟩
    · simp at h
  · simp at h

/-- A recognized variadic all-match leaf reconstructs exactly. -/
theorem parseVariadicAllMatch_sound {code : String}
    {kind : AllMatchKind} {name : String}
    (h : parseVariadicAllMatch code = some (kind, name)) :
    code = variadicAllMatchPredText kind name := by
  unfold parseVariadicAllMatch at h
  cases hr : parseVariadicAllMatchKind .rank code with
  | some p =>
      rw [hr] at h
      obtain rfl : p = (kind, name) := Option.some.inj h
      have hk := (parseVariadicAllMatchKind_sound hr).1
      subst hk
      exact (parseVariadicAllMatchKind_sound hr).2
  | none =>
      rw [hr] at h
      cases he : parseVariadicAllMatchKind .elementType code with
      | some p =>
          rw [he] at h
          obtain rfl : p = (kind, name) := Option.some.inj h
          have hk := (parseVariadicAllMatchKind_sound he).1
          subst hk
          exact (parseVariadicAllMatchKind_sound he).2
      | none =>
          rw [he] at h
          cases hs : parseVariadicAllMatchKind .shape code with
          | some p =>
              rw [hs] at h
              obtain rfl : p = (kind, name) := Option.some.inj h
              have hk := (parseVariadicAllMatchKind_sound hs).1
              subst hk
              exact (parseVariadicAllMatchKind_sound hs).2
          | none =>
              rw [hs] at h
              have hk := (parseVariadicAllMatchKind_sound h).1
              subst hk
              exact (parseVariadicAllMatchKind_sound h).2

#guard parseAllMatch (allMatchPredText .rank ["source", "result"]) ==
  some (.rank, ["source", "result"])

#guard parseAllMatch
    (allMatchPredText .elementType ["lhs", "rhs", "result"]) ==
  some (.elementType, ["lhs", "rhs", "result"])

#guard parseAllMatch "($_op.getNumOperands() > 0)" == none

#guard parseAllMatch (allMatchPredText .shape ["source", "result"]) ==
  some (.shape, ["source", "result"])

#guard parseAllMatch (allMatchPredText .type ["lhs", "rhs"]) ==
  some (.type, ["lhs", "rhs"])

#guard parseVariadicAllMatch
    (variadicAllMatchPredText .type "args") == some (.type, "args")

#guard parseVariadicAllMatch
    (variadicAllMatchPredText .rank "inputs") ==
  some (.rank, "inputs")

#guard parseVariadicAllMatch
    "(::llvm::all_equal(::llvm::map_range($args, [](::mlir::Value v) { return v.getType().getTypeID(); })))" ==
  none

/-- Compile one trait against the contract registries. A trait with no
registered contract, or a contract registered as opaque, downgrades by
name while still contributing its explicit unknown summary. Predicate
traits compile their predicate tree; trait lists compile memberwise, so
packages such as `Pure` inherit exactly their members' contributions
and reasons. A static effect list is exact structure: it contributes a
known effect summary and declared interface membership with accepted
capability, checking unknown because no interface verifier is declared.
A declared interface ingests as membership declared, capability from
its registered contract or unknown, checking accepted only as
"verifier applies" when a verify body exists — the body itself is
opaque and downgrades. Instance-conditional membership
(`extraClassOf`) makes membership unknown and downgrades. -/
def compileTrait (reg : TraitRegistry) (ireg : InterfaceRegistry) :
    RawTrait → TraitCompilation
  | .native name => compileContract reg name s!"native-trait-contract:{name}"
  | .paramNative name params =>
      compileContract reg name
        s!"param-native-trait-contract:{name}<{params}>"
  | .genInternal name =>
      compileContract reg name s!"gen-internal-trait-contract:{name}"
  | .pred name pred =>
      match pred with
      | .cPred code =>
          match parseAllMatch code with
          | some (kind, names) =>
              -- The obligation is enforced by well-formedness over
              -- the named slots' carried types; the principal
              -- formula stays constant-true because the agreement
              -- is a judgment over instances, not a slot formula.
              { TraitCompilation.empty with
                claims := [⟨kind.claimId names, .accept,
                  "OpBase.td"⟩] }
          | none =>
          match parseVariadicAllMatch code with
          | some (kind, slotName) =>
              { TraitCompilation.empty with
                claims := [⟨kind.variadicClaimId slotName, .accept,
                  "OpBase.td"⟩] }
          | none =>
              let (f, rs) := compilePred name .wholeOp pred
              { TraitCompilation.empty with
                formula := f
                reasons := rs
                claims := [⟨⟨"ods", name⟩,
                  if rs.isEmpty then .accept else .unknown,
                  "PredOpTrait"⟩] }
      | _ =>
          let (f, rs) := compilePred name .wholeOp pred
          { TraitCompilation.empty with
            formula := f
            reasons := rs
            claims := [⟨⟨"ods", name⟩,
              if rs.isEmpty then .accept else .unknown,
              "PredOpTrait"⟩] }
  | .traitList _ members =>
      members.foldl (fun acc t => acc.append (compileTrait reg ireg t))
        .empty
  | .staticEffects _ effects =>
      { TraitCompilation.empty with
        interfaces :=
          [⟨⟨.op, ⟨"mlir", "MemoryEffectOpInterface"⟩⟩, .declared,
            .accept, .accept, .unknown, "SideEffectInterfaces.td"⟩]
        effects := [.known effects] }
  | .interfaceTrait id hasVerify extraClassOf =>
      let contract := ireg.lookup id
      { TraitCompilation.empty with
        reasons :=
          (if contract.isNone then
             [s!"interface-contract-unregistered:{id.id.name}"] else []) ++
          (if hasVerify then
             [s!"interface-verify-opaque:{id.id.name}"] else []) ++
          (if extraClassOf then
             [s!"interface-membership-conditional:{id.id.name}"]
           else [])
        interfaces :=
          [⟨id, .declared,
            if extraClassOf then .unknown else .accept,
            contract.map InterfaceContract.capability |>.getD .unknown,
            if hasVerify then .accept else .unknown,
            "Interfaces.td"⟩]
        effects := contract.bind InterfaceContract.effects |>.toList
        speculatable :=
          contract.bind InterfaceContract.speculatable |>.toList }
  | .other name =>
      { TraitCompilation.empty with
        reasons := [s!"unclassified-trait:{name}"] }
where
  compileContract (reg : TraitRegistry) (name missingReason : String) :
      TraitCompilation :=
    match reg.lookup name with
    | none => { TraitCompilation.empty with reasons := [missingReason] }
    | some c =>
        { TraitCompilation.empty with
          reasons := if c.kind == .opaque then
              [s!"trait-contract-opaque:{name}"] else []
          claims := [⟨⟨"ods", name⟩,
            if c.kind == .opaque then .unknown else .accept,
            c.provenance⟩]
          interfaces := c.interfaces
          effects := c.effects.toList
          speculatable := c.speculatable.toList
          regionKinds := c.regionKind.toList
          generatedAttrs := c.generatedAttrs }

/-- A native trait compiled with no downgrade reason has a registered
non-opaque contract. Exactness over traits is never claimed for an
unregistered or opaque contract, however explicit its unknown summary
contribution is. -/
theorem compileTrait_native_no_reasons {reg : TraitRegistry}
    {ireg : InterfaceRegistry} {name : String}
    (h : (compileTrait reg ireg (.native name)).reasons = []) :
    ∃ c, reg.lookup name = some c ∧ c.kind ≠ .opaque := by
  unfold compileTrait compileTrait.compileContract at h
  cases hc : reg.lookup name with
  | none => simp [hc] at h
  | some c =>
      by_cases hop : c.kind = .opaque
      · simp [hc, hop] at h
      · exact ⟨c, rfl, hop⟩

/-- An interface trait compiled with no downgrade reason has a
registered contract, no opaque verifier body, and unconditional
membership. -/
theorem compileTrait_interface_no_reasons {reg : TraitRegistry}
    {ireg : InterfaceRegistry} {id : InterfaceId}
    {hasVerify extraClassOf : Bool}
    (h : (compileTrait reg ireg
      (.interfaceTrait id hasVerify extraClassOf)).reasons = []) :
    (ireg.lookup id).isSome ∧ hasVerify = false ∧
      extraClassOf = false := by
  unfold compileTrait at h
  simp only [List.append_eq_nil_iff] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · by_contra hnone
    rw [Option.not_isSome_iff_eq_none] at hnone
    simp [hnone] at h1
  · by_contra hv
    simp [Bool.not_eq_false] at hv
    simp [hv] at h2
  · by_contra he
    simp [Bool.not_eq_false] at he
    simp [he] at h3

/-- A static effect list contributes exactly its declared effects:
`NoMemoryEffect` is the empty list, and purity still requires the
speculatability conjunct from elsewhere. -/
theorem compileTrait_staticEffects_summary {reg : TraitRegistry}
    {ireg : InterfaceRegistry} {name : String} {effects : List Effect} :
    (compileTrait reg ireg (.staticEffects name effects)).summary.effects
      = .known effects := by
  simp [compileTrait, TraitCompilation.summary]

/-- An environment-side interface registration compiles to its
normalized claim: the registration source weakens what the claim can
support, and no ingestion path strengthens it back. -/
def compileRegistration (c : InterfaceClaim) : InterfaceClaim :=
  c.normalize

theorem compileRegistration_attached_checking_ne_accept
    {c : InterfaceClaim} (h : c.source = .attached) :
    (compileRegistration c).checking ≠ .accept :=
  InterfaceClaim.normalize_attached_checking_ne_accept h

theorem compileRegistration_promised_membership_ne_accept
    {c : InterfaceClaim} (h : c.source = .promised) :
    (compileRegistration c).membership ≠ .accept :=
  InterfaceClaim.normalize_promised_membership_ne_accept h

/-- Compile declared attribute slots, splitting by storage and
preserving presence. A recorded default downgrades: ODS defaults are
unvalidated C++ expressions, so exactness cannot be claimed over one
until the expression is compiled. Optionality alone is exact
structure and does not downgrade. Unresolved presence downgrades by
name; the compiled slot then permits absence, so an instance is never
rejected for omitting an attribute whose presence the declaration
data did not determine. -/
def compileAttrsFrom (start : Nat) : List RawAttrSlot →
    List AttrSlot × List AttrSlot × List String
  | [] => ([], [], [])
  | a :: rest =>
      let (properties, inherentAttrs, reasons) :=
        compileAttrsFrom (start + 1) rest
      let (f, rs) :=
        compileConstraint (.attribute start) a.name a.constraint
      let rs := rs ++ (match a.presence with
        | none => [s!"attribute-presence-unresolved:{a.name}"]
        | some p =>
            if p.defaultValue.isSome then
              [s!"attribute-default-opaque:{a.name}"] else [])
      let slot : AttrSlot :=
        ⟨a.name, a.presence.getD ⟨true, none⟩, f⟩
      match a.storage with
      | .inherentProperty =>
          (slot :: properties, inherentAttrs, rs ++ reasons)
      | .inherentAttribute =>
          (properties, slot :: inherentAttrs, rs ++ reasons)
      | .unclassified =>
          (properties, inherentAttrs,
            rs ++ [s!"attribute-storage-unclassified:{a.name}"] ++ reasons)

/-- Compile declared attribute slots from the first declared position.
The dependency index is the position in the declared attribute list,
before the storage split, so two attributes never share a scope. -/
def compileAttrs (attrs : List RawAttrSlot) :
    List AttrSlot × List AttrSlot × List String :=
  compileAttrsFrom 0 attrs

/-- Compile all declared traits of a raw declaration. -/
def compileTraits (reg : TraitRegistry) (ireg : InterfaceRegistry)
    (traits : List RawTrait) : TraitCompilation :=
  traits.foldl (fun acc t => acc.append (compileTrait reg ireg t)) .empty

/-- Region kind supplied by trait contracts, when every supplied kind
agrees; otherwise unknown. -/
def suppliedRegionKind (c : TraitCompilation) : RegionKind :=
  match c.regionKinds.eraseDups with
  | [k] => k
  | _ => .unknown

/-- Downgrade reasons for a raw declaration against the registries.
Exact classification is defined as this list being empty, so every
reason source must appear here. -/
def interpretReasons (reg : TraitRegistry) (ireg : InterfaceRegistry)
    (raw : RawOpDecl) : List String :=
  let compiled := compileTraits reg ireg raw.traits
  (compileSlots .operand raw.operands).2 ++
    (compileSlots .result raw.results).2 ++
    (compileAttrs raw.attributes).2.2 ++
    (compileRegionSlots (suppliedRegionKind compiled) raw.regions).2 ++
    (compileSuccessorSlots raw.successors).2 ++
    (if raw.regions.isEmpty ∨ suppliedRegionKind compiled ≠ .unknown
     then []
     else if compiled.regionKinds.isEmpty then
       raw.regions.map (fun r => s!"region-kind-unregistered:{r.name}")
     else ["region-kind-conflict"]) ++
    compiled.reasons ++
    raw.hooks.map (fun h => s!"hook:{h}") ++
    (raw.decorators.filterMap (fun
      | .unresolved name => some s!"decorator-unresolved:{name}"
      | .effect _ => none))

/-- Structural traits whose presence imposes a well-formedness
obligation (`Essence.WellFormed.traitObligations`) or terminator
discipline. Their absence matters as much as their presence: an
unrecorded trait is `unknown`, and an unknown segment-size trait
blocks acceptance of every instance. -/
def obligationTraitNames : List String :=
  ["IsolatedFromAbove", "SingleBlock", "NoRegionArguments",
   "AttrSizedOperandSegments", "AttrSizedResultSegments",
   "SameVariadicOperandSize", "SameVariadicResultSize",
   "SameTypeOperands", "SameOperandsAndResultType",
   "SameOperandsShape", "SameOperandsAndResultShape",
   "SameOperandsElementType", "SameOperandsAndResultElementType",
   "Terminator", "NoTerminator"]

/-- Whether every declared trait channel is closed: native and
generator-internal traits and trait lists over them, plus static
effect lists. Predicate, parameterized, interface, and unclassified
traits may carry dependent traits the raw data does not record, so
their presence leaves trait absence undetermined. -/
def traitChannelsClosed : List RawTrait → Bool
  | [] => true
  | .native _ :: rest => traitChannelsClosed rest
  | .genInternal _ :: rest => traitChannelsClosed rest
  | .staticEffects _ _ :: rest => traitChannelsClosed rest
  | .traitList _ members :: rest =>
      traitChannelsClosed members && traitChannelsClosed rest
  | _ :: _ => false

/-- Recorded absence of obligation traits. The ODS trait list of a
declaration is exhaustive for the operation definition, so when
interpretation is exact and every trait channel is closed, an
obligation trait with no recorded claim is absent, not unknown.
Otherwise absence stays unrecorded and therefore unknown: a hook, an
unregistered trait, or an open trait channel could still supply it. -/
def absenceClaims (raw : RawOpDecl) (reasons : List String)
    (summary : MechanismSummary) : List TraitClaim :=
  if reasons.isEmpty && traitChannelsClosed raw.traits then
    (obligationTraitNames.filter (fun name =>
      !(summary.traits.any (fun t => decide (t.id = ⟨"ods", name⟩))))).map
      (fun name => ⟨⟨"ods", name⟩, .reject, "ODS trait list absence"⟩)
  else []

/-- Interpret a raw op declaration against the contract registries.
Returns the declaration and its mechanism summary: the schema formula
conjoins predicate-trait predicates, while trait and interface claims,
effects, and speculatability land in the summary, keeping their
exactness separate. Region kind comes from a registered contract only
when every supplied kind agrees; otherwise it is `unknown` with a named
reason. Classification is `exact` exactly when no reason was recorded. -/
def interpret (reg : TraitRegistry) (ireg : InterfaceRegistry)
    (raw : RawOpDecl) : Declaration × MechanismSummary :=
  let (operands, _) := compileSlots .operand raw.operands
  let (results, _) := compileSlots .result raw.results
  let (properties, inherentAttrs, _) := compileAttrs raw.attributes
  let compiled := compileTraits reg ireg raw.traits
  -- Trait-generated inherent slots (segment sizes) join the schema
  -- unless the declaration already lists the name in either channel;
  -- without them a conforming instance would read as undeclared.
  let inherentAttrs := inherentAttrs ++ compiled.generatedAttrs.filter
    (fun slot => slot.name ∉
      (properties ++ inherentAttrs).map AttrSlot.name)
  let regionKind := suppliedRegionKind compiled
  let (regions, _) := compileRegionSlots regionKind raw.regions
  let (successors, _) := compileSuccessorSlots raw.successors
  let reasons := interpretReasons reg ireg raw
  ({ id := ⟨raw.dialect, raw.mnemonic⟩
     schema := ⟨operands, results, properties, inherentAttrs, regions,
       successors, compiled.formula⟩
     provenance := raw.provenance
     importClass := if reasons.isEmpty then .exact
       else .opaqueBoundary reasons },
   { compiled.summary with
     traits := compiled.summary.traits ++
       absenceClaims raw reasons compiled.summary
     -- Decorator effects are definite per-slot contributions. They
     -- join a known total, so a `NoMemoryEffect` trait contradicted
     -- by a decorator cannot yield accepted purity. They do not
     -- manufacture a known total on their own: without a trait
     -- contribution bounding the remaining channels, the total
     -- stays unknown and only the per-slot record is definite.
     effects := EffectSummary.merge compiled.summary.effects
       (match compiled.summary.effects with
        | .known _ => .known (raw.decorators.filterMap (fun
            | .effect ve => some ve.effect
            | .unresolved _ => none))
        | .unknown _ => .known [])
     valueEffects := raw.decorators.filterMap (fun
       | .effect ve => some ve
       | .unresolved _ => none) })

/-- Assemble a declaration context from raw declarations: each raw
declaration interprets to its declaration and mechanism summary, and
the context carries both, indexed by the same identity. Duplicate
identities are carried, not merged; the context well-formedness
judgment rejects them, so a caller that deduplicates must account for
what it removed. -/
def declarationContextOf (reg : TraitRegistry)
    (ireg : InterfaceRegistry) (raws : List RawOpDecl) :
    DeclarationContext :=
  ⟨⟨raws.map (fun raw => (interpret reg ireg raw).1)⟩,
   ⟨raws.map (fun raw =>
     ⟨(interpret reg ireg raw).1.id, (interpret reg ireg raw).2,
      raw.provenance⟩)⟩⟩

/-- Every raw declaration's identity is present in the assembled
context, with its interpreted summary. -/
theorem declarationContextOf_mem {reg : TraitRegistry}
    {ireg : InterfaceRegistry} {raws : List RawOpDecl}
    {raw : RawOpDecl} (h : raw ∈ raws) :
    (interpret reg ireg raw).1 ∈
      (declarationContextOf reg ireg raws).environment.declarations ∧
    ⟨(interpret reg ireg raw).1.id, (interpret reg ireg raw).2,
      raw.provenance⟩ ∈
      (declarationContextOf reg ireg raws).summaries.entries := by
  exact ⟨List.mem_map.mpr ⟨raw, h, rfl⟩,
    List.mem_map.mpr ⟨raw, h, rfl⟩⟩

/-- Interpretation preserves slot structure: counts and arities are the
declared ones, in order. -/
theorem interpret_operands_length (reg : TraitRegistry)
    (ireg : InterfaceRegistry) (raw : RawOpDecl) :
    (interpret reg ireg raw).1.schema.operands.length
      = raw.operands.length := by
  unfold interpret
  simp [compileSlots]

theorem interpret_results_length (reg : TraitRegistry)
    (ireg : InterfaceRegistry) (raw : RawOpDecl) :
    (interpret reg ireg raw).1.schema.results.length
      = raw.results.length := by
  unfold interpret
  simp [compileSlots]

theorem interpret_regions_length (reg : TraitRegistry)
    (ireg : InterfaceRegistry) (raw : RawOpDecl) :
    (interpret reg ireg raw).1.schema.regions.length
      = raw.regions.length := by
  unfold interpret
  simp [compileRegionSlots]

theorem interpret_successors_length (reg : TraitRegistry)
    (ireg : InterfaceRegistry) (raw : RawOpDecl) :
    (interpret reg ireg raw).1.schema.successors.length
      = raw.successors.length := by
  unfold interpret
  simp [compileSuccessorSlots]

/-- A compiled predicate with no downgrade reason contains no opaque
leaf. Exactness cannot be claimed over an opaque boundary. -/
theorem compilePred_opaqueFree_of_no_reasons {owner : String} {dep : DepScope}
    {p : RawPred} (h : (compilePred owner dep p).2 = []) :
    (compilePred owner dep p).1.opaqueFree = true := by
  induction p with
  | cPred code =>
      by_cases ht : code = "true" ∨ code = "(true)"
      · cases ht <;> simp [compilePred, *, Formula.opaqueFree]
      · by_cases hf : code = "false" ∨ code = "(false)"
        · cases hf <;> simp [compilePred, *, Formula.opaqueFree]
        · simp only [not_or] at ht hf
          simp [compilePred, ht.1, ht.2, hf.1, hf.2] at h
  | and lhs rhs ihl ihr =>
      simp only [compilePred] at h
      have h' := List.append_eq_nil_iff.mp h
      simp [compilePred, Formula.opaqueFree, ihl h'.1, ihr h'.2]
  | or lhs rhs ihl ihr =>
      simp only [compilePred] at h
      have h' := List.append_eq_nil_iff.mp h
      simp [compilePred, Formula.opaqueFree, ihl h'.1, ihr h'.2]
  | neg child ih =>
      simp only [compilePred] at h
      simp [compilePred, Formula.opaqueFree, ih h]
  | substLeaves _ _ child _ =>
      simp [compilePred] at h

/-- Exact classification implies no hook was present: a hook records a
reason, and exact requires the reason list to be empty. -/
theorem interpret_exact_no_hooks {reg : TraitRegistry}
    {ireg : InterfaceRegistry} {raw : RawOpDecl}
    (h : (interpret reg ireg raw).1.importClass = .exact) :
    raw.hooks = [] := by
  by_contra hne
  obtain ⟨hook, hhook⟩ := List.exists_mem_of_ne_nil _ hne
  have hmem : s!"hook:{hook}" ∈ interpretReasons reg ireg raw := by
    unfold interpretReasons
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨hook, hhook, rfl⟩
  cases hr : (interpretReasons reg ireg raw).isEmpty with
  | true =>
      rw [List.isEmpty_iff] at hr
      rw [hr] at hmem
      simp at hmem
  | false => simp [interpret, hr] at h

/-- Exact classification means the full reason list is empty: every
reason source, region and successor constraints included, contributed
nothing. -/
theorem interpret_exact_reasons {reg : TraitRegistry}
    {ireg : InterfaceRegistry} {raw : RawOpDecl}
    (h : (interpret reg ireg raw).1.importClass = .exact) :
    interpretReasons reg ireg raw = [] := by
  cases hr : (interpretReasons reg ireg raw).isEmpty with
  | true => exact List.isEmpty_iff.mp hr
  | false => simp [interpret, hr] at h

/-- A compiled constraint with no downgrade reason contains no opaque
leaf, for every slot kind. -/
theorem compileConstraint_opaqueFree_of_no_reasons {dep : DepScope}
    {slotName : String} {constraint : RawConstraint}
    (h : (compileConstraint dep slotName constraint).2 = []) :
    (compileConstraint dep slotName constraint).1.opaqueFree = true := by
  unfold compileConstraint at h ⊢
  by_cases ha : constraint.name.startsWith "anonymous_"
  · simp [ha] at h
  · simp only [ha, Bool.false_eq_true, ite_false] at h ⊢
    exact compilePred_opaqueFree_of_no_reasons h

/-- Region-constraint reasons reach the declaration reason list: an
uncompiled region predicate cannot be silently dropped on the way to
classification. -/
theorem interpretReasons_region_constraint_mem {reg : TraitRegistry}
    {ireg : InterfaceRegistry} {raw : RawOpDecl} {reason : String}
    (h : reason ∈ (compileRegionSlots
      (suppliedRegionKind (compileTraits reg ireg raw.traits))
      raw.regions).2) :
    reason ∈ interpretReasons reg ireg raw := by
  simp only [interpretReasons, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))

/-- Successor-constraint reasons likewise reach the declaration reason
list. -/
theorem interpretReasons_successor_constraint_mem {reg : TraitRegistry}
    {ireg : InterfaceRegistry} {raw : RawOpDecl} {reason : String}
    (h : reason ∈ (compileSuccessorSlots raw.successors).2) :
    reason ∈ interpretReasons reg ireg raw := by
  simp only [interpretReasons, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))

/-- Exact classification implies every successor constraint compiled
without reasons, hence without an opaque leaf. -/
theorem interpret_exact_successor_constraints {reg : TraitRegistry}
    {ireg : InterfaceRegistry} {raw : RawOpDecl}
    (h : (interpret reg ireg raw).1.importClass = .exact) :
    (compileSuccessorSlots raw.successors).2 = [] := by
  by_contra hne
  obtain ⟨reason, hmem⟩ := List.exists_mem_of_ne_nil _ hne
  have hmem' : reason ∈ interpretReasons reg ireg raw :=
    interpretReasons_successor_constraint_mem hmem
  rw [interpret_exact_reasons h] at hmem'
  simp at hmem'

/-- Exact classification implies every region constraint compiled
without reasons, hence without an opaque leaf. -/
theorem interpret_exact_region_constraints {reg : TraitRegistry}
    {ireg : InterfaceRegistry} {raw : RawOpDecl}
    (h : (interpret reg ireg raw).1.importClass = .exact) :
    (compileRegionSlots
      (suppliedRegionKind (compileTraits reg ireg raw.traits))
      raw.regions).2 = [] := by
  by_contra hne
  obtain ⟨reason, hmem⟩ := List.exists_mem_of_ne_nil _ hne
  have hmem' : reason ∈ interpretReasons reg ireg raw :=
    interpretReasons_region_constraint_mem hmem
  rw [interpret_exact_reasons h] at hmem'
  simp at hmem'

/-- A recorded attribute default reaches the compiled reason list:
presence is preserved, and the unvalidated default expression cannot
be silently absorbed into an exact classification. -/
theorem compileAttrs_default_reason_mem {attrs : List RawAttrSlot}
    {a : RawAttrSlot} (ha : a ∈ attrs)
    (hd : ∃ p, a.presence = some p ∧ p.defaultValue.isSome) :
    s!"attribute-default-opaque:{a.name}" ∈ (compileAttrs attrs).2.2 := by
  have aux : ∀ (start : Nat) {attrs : List RawAttrSlot}
      {a : RawAttrSlot}, a ∈ attrs →
      (∃ p, a.presence = some p ∧ p.defaultValue.isSome) →
      s!"attribute-default-opaque:{a.name}" ∈
        (compileAttrsFrom start attrs).2.2 := by
    intro start attrs a ha hd
    induction attrs generalizing start with
    | nil => simp at ha
    | cons b rest ih =>
        simp only [compileAttrsFrom]
        cases hb : b.storage <;>
          simp only [List.mem_append] <;>
          [skip; skip; skip] <;>
          · cases List.mem_cons.mp ha with
            | inl h =>
                subst h
                left
                obtain ⟨p, hp, hpd⟩ := hd
                simp [hp, hpd]
            | inr h => exact Or.inr (ih _ h)
  exact aux 0 ha hd

/-- Exact classification implies no declared attribute carries a
default: every default is an opaque C++ expression with a named
reason, and exact requires the reason list to be empty. -/
theorem interpret_exact_no_attr_default {reg : TraitRegistry}
    {ireg : InterfaceRegistry} {raw : RawOpDecl}
    (h : (interpret reg ireg raw).1.importClass = .exact)
    {a : RawAttrSlot} (ha : a ∈ raw.attributes) :
    ∀ p, a.presence = some p → p.defaultValue = none := by
  intro p hp
  by_contra hd
  have hsome : ∃ q, a.presence = some q ∧ q.defaultValue.isSome := by
    refine ⟨p, hp, ?_⟩
    cases hv : p.defaultValue with
    | none => exact absurd hv hd
    | some _ => rfl
  have hmem : s!"attribute-default-opaque:{a.name}" ∈
      interpretReasons reg ireg raw := by
    simp only [interpretReasons, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
      (compileAttrs_default_reason_mem ha hsome)))))))
  rw [interpret_exact_reasons h] at hmem
  simp at hmem

/-- An optional attribute with no default is exact structure: absence
is part of the declaration, not a downgrade. -/
example :
    (interpret coreTraitRegistry coreInterfaceRegistry
      { dialect := "example", mnemonic := "op"
        operands := [], results := []
        attributes := [⟨"arg_attrs", .inherentAttribute, some ⟨true, none⟩,
          ⟨"DictArrayAttr", .cPred "(true)"⟩⟩]
        regions := [], successors := [], traits := [], hooks := []
        provenance := "example" }
      ).1.importClass = .exact := by
  decide +kernel

/-- A unit-style attribute — optional, with the documented `false`
default — preserves both presence axes in the schema and downgrades
until the default expression is compiled. -/
example :
    let decl := (interpret coreTraitRegistry coreInterfaceRegistry
      { dialect := "example", mnemonic := "op"
        operands := [], results := []
        attributes := [⟨"no_inline", .inherentAttribute,
          some ⟨true, some "false"⟩, ⟨"UnitAttr", .cPred "(true)"⟩⟩]
        regions := [], successors := [], traits := [], hooks := []
        provenance := "example" }).1
    decl.importClass ≠ .exact ∧
      decl.schema.inherentAttrs.map AttrSlot.presence
        = [⟨true, some "false"⟩] := by
  decide +kernel

/-- The `Pure` package, as declared upstream, compiles to accepted
purity with no downgrade reason: speculatability from the impl-trait
contract, empty known effects from the static effect list. Neither
conjunct alone would suffice. -/
example :
    let compiled := compileTrait coreTraitRegistry coreInterfaceRegistry
      (.traitList "Pure"
        [.traitList "AlwaysSpeculatable"
           [.interfaceTrait ⟨.op, ⟨"mlir", "ConditionallySpeculatable"⟩⟩
              false false,
            .native "AlwaysSpeculatableImplTrait"],
         .staticEffects "NoMemoryEffect" []])
    compiled.reasons = [] ∧ compiled.summary.pureVerdict = .accept := by
  simp only [compileTrait, compileTrait.compileContract, coreTraitRegistry,
    coreInterfaceRegistry, TraitRegistry.lookup, InterfaceRegistry.lookup,
    List.foldl,
    TraitCompilation.append, TraitCompilation.summary,
    MechanismSummary.pureVerdict, EffectSummary.noMemoryEffect,
    TraitCompilation.empty]
  decide

/-- Resolved decorators land in the summary's per-slot record. -/
theorem interpret_valueEffects {reg : TraitRegistry}
    {ireg : InterfaceRegistry} {raw : RawOpDecl} :
    (interpret reg ireg raw).2.valueEffects =
      raw.decorators.filterMap (fun
        | .effect ve => some ve
        | .unresolved _ => none) := rfl

/-- A decorator effect joins a known total: a `NoMemoryEffect` trait
contradicted by a decorator cannot yield accepted purity. Without a
known trait total the summary total stays as the trait compilation
left it; decorators alone do not manufacture a known total. -/
theorem interpret_effects_of_known {reg : TraitRegistry}
    {ireg : InterfaceRegistry} {raw : RawOpDecl}
    {effects : List Effect}
    (h : (compileTraits reg ireg raw.traits).summary.effects =
      .known effects) :
    (interpret reg ireg raw).2.effects =
      .known (effects ++ raw.decorators.filterMap (fun
        | .effect ve => some ve.effect
        | .unresolved _ => none)) := by
  unfold interpret
  simp [h, EffectSummary.merge]

theorem interpret_pure_ne_accept_of_decorator {reg : TraitRegistry}
    {ireg : InterfaceRegistry} {raw : RawOpDecl}
    {effects : List Effect} {ve : ValueEffect}
    (h : (compileTraits reg ireg raw.traits).summary.effects =
      .known effects)
    (hmem : RawDecorator.effect ve ∈ raw.decorators) :
    (interpret reg ireg raw).2.pureVerdict ≠ .accept := by
  intro hacc
  rw [MechanismSummary.pureVerdict_accept_iff,
    interpret_effects_of_known h] at hacc
  have : ve.effect ∈ effects ++ raw.decorators.filterMap (fun
      | .effect ve => some ve.effect
      | .unresolved _ => none) :=
    List.mem_append_right _ (List.mem_filterMap.mpr ⟨.effect ve, hmem, rfl⟩)
  have hempty : effects ++ raw.decorators.filterMap (fun
        | .effect ve => some ve.effect
        | .unresolved _ => none) = [] := by
    injection hacc.2
  rw [hempty] at this
  cases this

/-- An unresolved decorator records a named reason, so exact
classification is impossible while it is present. -/
theorem interpretReasons_unresolved_decorator_mem
    {reg : TraitRegistry} {ireg : InterfaceRegistry}
    {raw : RawOpDecl} {name : String}
    (h : RawDecorator.unresolved name ∈ raw.decorators) :
    s!"decorator-unresolved:{name}" ∈ interpretReasons reg ireg raw := by
  unfold interpretReasons
  apply List.mem_append_right
  exact List.mem_filterMap.mpr ⟨.unresolved name, h, rfl⟩

/-- Recursive memory effects downgrade classification while contributing
an explicit unknown effect summary: purity is blocked, not defaulted. -/
example :
    let compiled := compileTrait coreTraitRegistry coreInterfaceRegistry
      (.native "RecursiveMemoryEffects")
    compiled.reasons ≠ [] ∧
      compiled.summary.effects = .unknown "recursive-memory-effects" ∧
      compiled.summary.pureVerdict ≠ .accept := by
  simp only [compileTrait, compileTrait.compileContract, coreTraitRegistry,
    TraitRegistry.lookup, TraitCompilation.summary,
    MechanismSummary.pureVerdict, EffectSummary.noMemoryEffect,
    TraitCompilation.empty]
  decide

/-- An unconstrained successor, arriving as the emitted constant-true
leaf, does not block exact classification. -/
example :
    (interpret coreTraitRegistry coreInterfaceRegistry
      { dialect := "example", mnemonic := "br"
        operands := [], results := [], attributes := [], regions := []
        successors := [⟨"dest", .single, ⟨"AnySuccessor", .cPred "(true)"⟩⟩]
        traits := [], hooks := [], provenance := "example" }
      ).1.importClass = .exact := by
  decide +kernel

/-- An opaque successor predicate downgrades classification even when
nothing else does: the constraint is accounted, not dropped. -/
example :
    (interpret coreTraitRegistry coreInterfaceRegistry
      { dialect := "example", mnemonic := "br"
        operands := [], results := [], attributes := [], regions := []
        successors := [⟨"dest", .single,
          ⟨"CustomSuccessor", .cPred "(checkSuccessor($_self))"⟩⟩]
        traits := [], hooks := [], provenance := "example" }
      ).1.importClass ≠ .exact := by
  decide +kernel

/-- A sized-region predicate, under the anonymous name ODS gives the
instantiated constraint, compiles to its structured bound with no
downgrade reason; the `OrLess` form likewise. A look-alike predicate
with a computed bound does not match the pattern and stays opaque. -/
example :
    compileRegionSlots .unknown
        [⟨"thenRegion", .single,
          ⟨"anonymous_1", .cPred "(::llvm::hasNItems($_self, 1))"⟩⟩,
         ⟨"elseRegion", .single,
          ⟨"anonymous_2",
            .cPred "(::llvm::hasNItemsOrLess($_self, 1))"⟩⟩] =
      ([⟨"thenRegion", .single, .unknown, .exactly 1, .top⟩,
        ⟨"elseRegion", .single, .unknown, .atMost 1, .top⟩], []) := by
  rfl

example :
    (compileRegionSlots .unknown
      [⟨"region", .single,
        ⟨"anonymous_1", .cPred "(::llvm::hasNItems($_self, n))"⟩⟩]).2
      ≠ [] := by
  simp [compileRegionSlots, compileRegionSlot, parseBlockCount,
    compileConstraint, compilePred]

/-- A segment-size trait generates its inherent attribute slot in the
interpreted schema, so carrying `operandSegmentSizes` is declared
presence, not an undeclared attribute. -/
example :
    "operandSegmentSizes" ∈
      ((interpret coreTraitRegistry coreInterfaceRegistry
        ⟨"example", "op", [], [], [], [], [],
          [.native "AttrSizedOperandSegments"], [], "example", []⟩).1.schema
        |>.inherentAttrs |>.map AttrSlot.name) := by
  simp [interpret, compileTraits, compileTrait,
    compileTrait.compileContract, TraitRegistry.lookup,
    coreTraitRegistry, compileAttrs, compileAttrsFrom,
    TraitCompilation.append,
    TraitCompilation.empty, TraitContract.plain]

/-! Specification examples: dependency scopes do not collide. -/

/-- The same uncompiled constraint on the first operand and the first
result records different scopes, each widened to the whole operation
because the leaf may mention `$_op`. -/
example :
    (compileSlots .operand
      [⟨"lhs", .single, ⟨"AnyType", .cPred "(check($_self))"⟩⟩]).1 =
      [⟨"lhs", .single,
        .opaque ⟨"AnyType:cpred", [.operand 0, .wholeOp],
          "(check($_self))"⟩⟩] := rfl

example :
    (compileSlots .result
      [⟨"out", .single, ⟨"AnyType", .cPred "(check($_self))"⟩⟩]).1 =
      [⟨"out", .single,
        .opaque ⟨"AnyType:cpred", [.result 0, .wholeOp],
          "(check($_self))"⟩⟩] := rfl

/-- Attribute scopes follow declared position across the storage
split: the second declared attribute is `attribute 1` even when it
lands in a different channel than the first. -/
example :
    (compileAttrs
      [⟨"predicate", .inherentAttribute, some ⟨false, none⟩,
        ⟨"I64Attr", .cPred "(check($_self))"⟩⟩,
       ⟨"segment_sizes", .inherentProperty, some ⟨false, none⟩,
        ⟨"DenseI32ArrayAttr", .cPred "(check($_self))"⟩⟩]).1 =
      [⟨"segment_sizes", ⟨false, none⟩,
        .opaque ⟨"DenseI32ArrayAttr:cpred", [.attribute 1, .wholeOp],
          "(check($_self))"⟩⟩] := rfl

/-- A predicate trait is a whole-operation dependency: its predicate
has no single slot to attach to. -/
example :
    (compileTrait coreTraitRegistry coreInterfaceRegistry
      (.pred "CustomTrait" (.cPred "($_op.getNumOperands() > 0)"))).formula =
      .opaque ⟨"CustomTrait:cpred", [.wholeOp],
        "($_op.getNumOperands() > 0)"⟩ := by
  have h : parseAllMatch "($_op.getNumOperands() > 0)" = none := by
    decide
  simp only [compileTrait, h]
  rfl

#print axioms interpret_operands_length
#print axioms compilePred_opaqueFree_of_no_reasons
#print axioms interpret_exact_region_constraints
#print axioms interpret_exact_successor_constraints
#print axioms interpretReasons_region_constraint_mem
#print axioms interpretReasons_successor_constraint_mem
#print axioms compileTrait_native_no_reasons
#print axioms compileTrait_interface_no_reasons
#print axioms TraitCompilation.summary_pure_ne_accept_of_no_effects
#print axioms interpret_exact_no_hooks
#print axioms compileAttrs_default_reason_mem
#print axioms interpret_exact_no_attr_default
#print axioms compileRegionSlot_sized
/-- A non-empty reason list records no trait absence: absence is not
borrowed from an opaque declaration. -/
theorem absenceClaims_of_reasons {raw : RawOpDecl}
    {reasons : List String} {summary : MechanismSummary}
    (h : reasons ≠ []) : absenceClaims raw reasons summary = [] := by
  simp [absenceClaims, h]

/-- Exact interpretation over closed trait channels records an
obligation trait with no claim as absent. -/
theorem absenceClaims_mem {raw : RawOpDecl} {summary : MechanismSummary}
    {name : String} (hclosed : traitChannelsClosed raw.traits = true)
    (hname : name ∈ obligationTraitNames)
    (hclaim : ∀ t ∈ summary.traits, t.id ≠ ⟨"ods", name⟩) :
    ⟨⟨"ods", name⟩, .reject, "ODS trait list absence"⟩ ∈
      absenceClaims raw [] summary := by
  simp only [absenceClaims, hclosed, List.isEmpty_nil, Bool.true_and,
    if_true]
  apply List.mem_map.mpr
  refine ⟨name, List.mem_filter.mpr ⟨hname, ?_⟩, rfl⟩
  simp [List.any_eq_false]
  exact hclaim

#print axioms declarationContextOf_mem
#print axioms absenceClaims_mem
#print axioms absenceClaims_of_reasons

end Essence
