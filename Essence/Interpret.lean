import Mathlib.Tactic
import Essence.Trait
import Essence.Function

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

Exactness is two-axis (`Exactness`): declaration-exact records that
the declaration was captured faithfully, body-modeled that the bodies
behind declared names are modeled. Unqualified `exact` is both, and
holds only when the reason list is empty, which implies the schema
formula contains no opaque leaf. Ingestion does not solve constraints;
it only compiles declarations to data.
-/

namespace Essence

/-- Raw ODS predicate tree as emitted by ingestion. `cPred` is the C++
escape leaf; `substLeaves` and `concat` rewrite leaf text
(`Constraints.td`) and compile by interpreting the rewrite. -/
inductive RawPred where
  | cPred (code : String)
  | and (lhs rhs : RawPred)
  | or (lhs rhs : RawPred)
  | neg (child : RawPred)
  | substLeaves (pattern replacement : String) (child : RawPred)
  | concat (pre suf : String) (child : RawPred)
deriving Repr

/-- A leaf-text rewrite accumulated from `SubstLeaves` / `Concat`. -/
inductive LeafRewrite where
  | subst (pattern replacement : String)
  | concat (pre suf : String)
deriving Repr

def LeafRewrite.apply : LeafRewrite → String → String
  | .subst pattern replacement, code => code.replace pattern replacement
  | .concat pre suf, code => pre ++ code ++ suf

/-- Raw constraint on a slot: identity plus predicate tree. An anonymous
constraint's generated name carries no semantics; the slot name and the
predicate structure are its identity. -/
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
  /-- A trait with its declared dependent traits (`dependentTraits`
  in `OpBase.td` / `Interfaces.td`): traits verified before this one
  and generated into the operation definition alongside it. Their
  presence is declaration structure, captured recursively; without
  this capture, trait absence is undetermined. -/
  | withDependents (trait : RawTrait) (dependents : List RawTrait)
deriving Repr

namespace RawTrait

def isNative : RawTrait → Bool
  | .native _ => true
  | _ => false

end RawTrait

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
  /-- Whether ingestion captured the complete trait list, dependent
  traits included, with every trait classified. Only then is trait
  absence a declaration fact; the default records no such claim. -/
  traitsComplete : Bool := false
  /-- Whether the declaration source carries structured-operation
  semantics beyond the slot schema. When it does and the semantics
  was not captured, that loss is a named declaration-axis reason;
  the interface claim alone does not imply it, since a generic
  structured operation carries its semantics in instance
  attributes. -/
  structuredDeclared : Bool := false
  /-- Captured structured-operation semantics, carried into the
  kernel declaration. -/
  structured : Option Linalg.DeclSemantics := none
  /-- Operand slot named by an exact `getDpsInitsMutable` definition
  in the declaration's `extraClassDeclaration`, when ingestion
  captured one. The hook body stays a body-axis reason; only the
  designated slot is declaration evidence. -/
  dpsInitSlot : Option String := none
  /-- Captured declarative assembly format text, when the declaration
  carries one. The format is declaration data: its directives name
  declared slots. A `custom<...>` directive instead names a C++
  parser/printer body, which stays a body-axis reason. -/
  assemblyFormat : Option String := none
  /-- Captured `extraClassDeclaration` text, when the declaration
  carries one. The text is audited for WF-relevant members
  (`Essence.extraClassAuditReason`); `none` with the hook present
  records uncaptured text and keeps the generic WF-blocking
  reason. -/
  extraClassDeclaration : Option String := none
  /-- Captured `extraClassDefinition` text, likewise. -/
  extraClassDefinition : Option String := none
  /-- Generated C++ class name, when ingestion captured it; placement
  traits name parents by this name. -/
  cppClassName : Option String := none
deriving Repr

/-- Whether a formula contains no opaque leaf. -/
def Formula.opaqueFree : Formula → Bool
  | .top => true
  | .bot => true
  | .eq _ _ => true
  | .check _ _ => true
  | .opaque _ => false
  | .and f g => f.opaqueFree && g.opaqueFree
  | .or f g => f.opaqueFree && g.opaqueFree
  | .not f => f.opaqueFree
  | .agree f g => f.opaqueFree && g.opaqueFree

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

/-- Collapse whitespace runs: ODS emits some predicate text with
line breaks (`HasAnyRankOfPred`), and the break position is not
declaration structure. -/
def collapseWs (code : String) : String :=
  String.ofList ((code.toList.foldl
    (fun (acc : List Char × Bool) c =>
      if c.isWhitespace then
        if acc.2 then acc else (acc.1 ++ [' '], true)
      else (acc.1 ++ [c], false)) ([], false)).1)

/-- Strip one pair of parentheses wrapping the whole text, when the
first parenthesis matches the last character. -/
def stripOuterParens (code : String) : String :=
  let chars := code.toList
  match chars with
  | '(' :: _ =>
      let rec depth : List Char → Int → Bool
        | [], d => d = 0
        | _ :: [], d => d = 1
        | '(' :: rest, d => depth rest (d + 1)
        | ')' :: rest, d => d > 1 && depth rest (d - 1)
        | _ :: rest, d => depth rest d
      if chars.getLast? = some ')' && depth chars 0 then
        String.ofList (chars.drop 1 |>.dropLast)
      else code
  | _ => code

/-- Trim spaces from both ends. -/
def trimSpaces (code : String) : String :=
  String.ofList ((code.toList.dropWhile (· = ' ')).reverse.dropWhile
    (· = ' ') |>.reverse)

/-- Text between an exact prefix and suffix, when both match. -/
def betweenText (pre suf code : String) : Option String :=
  if pre.toList.isPrefixOf code.toList &&
      suf.toList.isSuffixOf code.toList &&
      code.length ≥ pre.length + suf.length then
    some (String.ofList
      ((code.toList.drop pre.length).reverse.drop
        suf.length).reverse)
  else none

/-- Natural literal text, digits only. -/
def natText (text : String) : Option Nat :=
  if !text.isEmpty && text.toList.all Char.isDigit then
    text.toNat?
  else none

/-- Integer literal text with optional sign. -/
def intLiteralText (text : String) : Option Int :=
  if "-".toList.isPrefixOf text.toList then
    (natText (String.ofList (text.toList.drop 1))).map (fun n => -(n : Int))
  else (natText text).map (fun n => (n : Int))

/-- Recognize a compilable `CPred` leaf family by exact text
reconstruction over the self name ODS substituted (`$_self`, or
`elementType` / `attr` inside the container lambdas). A look-alike
leaf — an interface class, an extra conjunct, a computed bound —
does not match and stays opaque. Fuel bounds lambda nesting. -/
def parseTermPredFuel : Nat → String → String → Option TermPred
  | 0, _, _ => none
  | fuel + 1, self, code =>
      let code := stripOuterParens (stripOuterParens (trimSpaces (collapseWs code)))
      -- Negation inside a projection lambda
      -- (`!elementType.isInteger(0)`): only when the inner leaf
      -- itself compiles, so `!llvm::is_contained(...)` below is
      -- not captured here.
      match (if "!".toList.isPrefixOf code.toList then
          (parseTermPredFuel fuel self
            (String.ofList (code.toList.drop 1))).map TermPred.not
        else none) with
      | some pred => some pred
      | none =>
      -- Shaped-element lambda (`ShapedContainerType`).
      match betweenText "[](::mlir::Type elementType) { return "
          "; }(::llvm::cast<::mlir::ShapedType>($_self).getElementType())"
          code with
      | some inner =>
          (parseTermPredFuel fuel "elementType" inner).map .shapedElement
      | none =>
      -- Array-element quantification (`ArrayAttrOf`).
      match betweenText
          "::llvm::all_of(::llvm::cast<::mlir::ArrayAttr>(attr), [&](::mlir::Attribute attr) { return attr && ("
          "); })" code <|>
          betweenText
          ("::llvm::all_of(::llvm::cast<::mlir::ArrayAttr>(" ++
            self ++
            "), [&](::mlir::Attribute attr) { return attr && (")
          "); })" code with
      | some inner =>
          (parseTermPredFuel fuel "attr" inner).map .arrayAll
      | none =>
      -- Class membership, including projection forms.
      match betweenText "::llvm::isa<" (">(" ++ self ++ ")") code with
      | some className =>
          if TermPred.classRegistered className then
            some (.isaClass className)
          else none
      | none =>
      match betweenText "::llvm::isa<"
          (">(::llvm::cast<::mlir::ComplexType>(" ++ self ++
            ").getElementType())") code with
      | some className =>
          if TermPred.classRegistered className then
            some (.complexElement (.isaClass className))
          else none
      | none =>
      match betweenText "::llvm::isa<"
          (">(::llvm::cast<::mlir::TypeAttr>(" ++ self ++
            ").getValue())") code with
      | some className =>
          if TermPred.classRegistered className then
            some (.typeAttrValue (.isaClass className))
          else none
      | none =>
      match betweenText "::llvm::isa<"
          (">(::llvm::cast<::mlir::IntegerAttr>(" ++ self ++
            ").getType())") code with
      | some className =>
          if TermPred.classRegistered className then
            some (.intAttrType (.isaClass className))
          else none
      | none =>
      -- Integer-kind queries.
      if code = self ++ ".isSignlessInteger()" then
        some (.signlessInteger none)
      else if code = self ++ ".isSignedInteger()" then
        some (.signedInteger none)
      else if code = self ++ ".isUnsignedInteger()" then
        some (.unsignedInteger none)
      else if code = self ++ ".isSignlessIntOrIndex()" then
        some .signlessIntOrIndex
      else if code = self ++
          ".hasTrait<::mlir::ValueSemantics>()" then
        some .hasValueSemantics
      else if code =
          "::llvm::cast<::mlir::VectorType>(" ++ self ++
            ").getScalableDims().back()" then
        some .trailingScalable
      else if code =
          "!llvm::is_contained(::llvm::cast<::mlir::VectorType>(" ++
            self ++ ").getScalableDims().drop_back(), true)" then
        some .noNonTrailingScalable
      else if code =
          "::llvm::cast<::mlir::VectorType>(" ++ self ++
            ").allDimsScalable()" then
        some .allDimsScalable
      else
        match betweenText (self ++ ".isSignlessInteger(") ")" code with
        | some width => (natText width).map
            (fun w => .signlessInteger (some w))
        | none =>
        match betweenText (self ++ ".isSignedInteger(") ")" code with
        | some width => (natText width).map
            (fun w => .signedInteger (some w))
        | none =>
        match betweenText (self ++ ".isUnsignedInteger(") ")" code with
        | some width => (natText width).map
            (fun w => .unsignedInteger (some w))
        | none =>
        match betweenText (self ++ ".isInteger(") ")" code with
        | some width => (natText width).map .integer
        | none =>
        -- Integer-attribute projections.
        if code = "::llvm::cast<::mlir::IntegerAttr>(" ++ self ++
            ").getValue().isStrictlyPositive()" then
          some .intAttrPositive
        else if code = "::llvm::cast<::mlir::IntegerAttr>(" ++ self ++
            ").getValue().isPowerOf2()" then
          some .intAttrPowerOfTwo
        else if code = "::llvm::cast<::mlir::IntegerAttr>(" ++ self ++
            ").getValue().isNegative()" then
          some .intAttrNegative
        else
          match betweenText
              ("::llvm::cast<::mlir::IntegerAttr>(" ++ self ++
                ").getType().isSignlessInteger(") ")" code with
          | some width => (natText width).map
              (fun w => .intAttrType (.signlessInteger (some w)))
          | none =>
          match betweenText
              ("::llvm::cast<::mlir::IntegerAttr>(" ++ self ++
                ").getType().isUnsignedInteger(") ")" code with
          | some width => (natText width).map
              (fun w => .intAttrType (.unsignedInteger (some w)))
          | none =>
          -- Dense integer elements projections
          -- (`RankedI64ElementsAttr<dims>` and its base classes).
          match betweenText
              ("::llvm::cast<::mlir::DenseIntElementsAttr>(" ++ self ++
                ").getType().getElementType().isSignlessInteger(")
              ")" code with
          | some width => (natText width).map
              (fun w => .denseElementsElement
                (.signlessInteger (some w)))
          | none =>
          match betweenText
              ("::llvm::cast<::mlir::DenseIntElementsAttr>(" ++ self ++
                ").getType().getElementType().isInteger(")
              ")" code with
          | some width => (natText width).map
              (fun w => .denseElementsElement (.integer w))
          | none =>
          match betweenText
              ("::llvm::cast<::mlir::DenseIntElementsAttr>(" ++ self ++
                ").getType().getShape() == "
                ++ "::mlir::ArrayRef<int64_t>({")
              "})" code with
          | some dims => (parseDimsText dims).map .denseElementsShape
          | none =>
          match betweenText
              ("::llvm::cast<::mlir::IntegerAttr>(" ++ self ++
                ").getInt() >= ") "" code with
          | some bound => (intLiteralText bound).map
              .intAttrAtLeast
          | none =>
          match betweenText
              ("::llvm::cast<::mlir::IntegerAttr>(" ++ self ++
                ").getInt() <= ") "" code with
          | some bound => (intLiteralText bound).map .intAttrAtMost
          | none =>
          -- Rank and shape queries.
          if code = "::llvm::cast<::mlir::ShapedType>(" ++ self ++
              ").hasRank()" then
            some .hasRank
          else if code = "::llvm::cast<::mlir::ShapedType>(" ++ self ++
              ").hasStaticShape()" then
            some .hasStaticShape
          else
            match parseArrayCmp self code with
            | some pred => some pred
            | none => parseRankCmp self code
where
  /-- `ArrayAttr` size and nth-integer-element comparisons
  (`CommonAttrConstraints.td`): exact text reconstruction, so a
  computed count or index stays opaque. -/
  parseArrayCmp (self code : String) : Option TermPred :=
    let size := "::llvm::cast<::mlir::ArrayAttr>(" ++ self ++
      ").size()"
    match betweenText (size ++ " == ") "" code with
    | some count => (natText count).map .arraySizeEq
    | none =>
    match betweenText (size ++ " >= ") "" code with
    | some count => (natText count).map .arraySizeAtLeast
    | none =>
    match betweenText (size ++ " <= ") "" code with
    | some count => (natText count).map .arraySizeAtMost
    | none =>
    match betweenText (size ++ " > ") "" code with
    | some count => (natText count).map .arraySizeAbove
    | none =>
    let nth := "::llvm::cast<::mlir::IntegerAttr>(" ++
      "::llvm::cast<::mlir::ArrayAttr>(" ++ self ++ ")["
    match parseNth nth " == " code with
    | some (index, value) => some (.arrayNthIntEq index value)
    | none =>
    match parseNth nth " >= " code with
    | some (index, value) => some (.arrayNthIntAtLeast index value)
    | none =>
    match parseNth nth " <= " code with
    | some (index, value) => some (.arrayNthIntAtMost index value)
    | none => none
  parseNth (nth op code : String) : Option (Nat × Int) :=
    match betweenText nth "" code with
    | none => none
    | some rest =>
        match rest.splitOn ("]).getInt()" ++ op) with
        | [index, value] =>
            match natText index, intLiteralText value with
            | some i, some v => some (i, v)
            | _, _ => none
        | _ => none
  parseDimsText (text : String) : Option (List Int) :=
    if text.isEmpty then some []
    else (text.splitOn ", ").mapM intLiteralText
  parseRankCmp (self code : String) : Option TermPred :=
    let shaped := "::llvm::cast<::mlir::ShapedType>(" ++ self ++
      ").getRank()"
    let vector := "::llvm::cast<::mlir::VectorType>(" ++ self ++
      ").getRank()"
    match betweenText (shaped ++ " == ") "" code with
    | some rank => (natText rank).map (.rankEq false)
    | none =>
    match betweenText (vector ++ " == ") "" code with
    | some rank => (natText rank).map (.rankEq true)
    | none =>
    match betweenText (shaped ++ " >= ") "" code with
    | some rank => (natText rank).map (.rankAtLeast false)
    | none =>
    match betweenText (vector ++ " >= ") "" code with
    | some rank => (natText rank).map (.rankAtLeast true)
    | none =>
    match betweenText (shaped ++ " > ") "" code with
    | some rank => (natText rank).map (.rankAbove false)
    | none =>
    match betweenText (vector ++ " > ") "" code with
    | some rank => (natText rank).map (.rankAbove true)
    | none => none

/-- Recognize a compilable `CPred` leaf over `$_self`. -/
def parseTermPred (code : String) : Option TermPred :=
  parseTermPredFuel (code.length + 1) "$_self" code

/-- A compilable leaf, possibly negated in the leaf text itself
(`!$_self.isInteger(0)`): negation is formula structure, and
unknown under negation stays unknown. -/
def parseTermPredFormula (code : String) : Option Formula :=
  match parseTermPred code with
  | some pred => some (.check pred (.var 0))
  | none =>
      let stripped := stripOuterParens (stripOuterParens
        (trimSpaces (collapseWs code)))
      if "!".toList.isPrefixOf stripped.toList then
        (parseTermPred (String.ofList (stripped.toList.drop 1))).map
          (fun pred => .not (.check pred (.var 0)))
      else none

/-- A recognized leaf formula contains no opaque leaf: it is a
structured check, possibly negated. -/
theorem parseTermPredFormula_opaqueFree {code : String}
    {formula : Formula}
    (h : parseTermPredFormula code = some formula) :
    formula.opaqueFree = true := by
  unfold parseTermPredFormula at h
  split at h
  · simp at h; rw [← h]; rfl
  · simp only [] at h
    split at h
    · cases h' : parseTermPred
          (String.ofList
            ((stripOuterParens (stripOuterParens
              (trimSpaces (collapseWs code)))).toList.tail)) with
      | some pred =>
          simp [h'] at h
          obtain ⟨_, _, rfl⟩ := h
          rfl
      | none => simp [h'] at h
    · simp at h

/-- Compile a predicate tree under accumulated `SubstLeaves`
rewrites (`Constraints.td`): each rewrite is plain substitution on
leaf text, captured as declaration structure; the rewritten leaf
then compiles or downgrades on its own body. An empty pattern
records no rewrite and stays opaque by name. -/
def compilePredWith (subs : List LeafRewrite)
    (owner : String) (dep : DepScope) :
    RawPred → Formula × List String
  | .cPred code =>
      -- Rewrites apply innermost first: a `SubstLeaves` inside a
      -- `Concat` rewrites the leaf, then the concat wraps it, so
      -- the concat's own text is not substituted (`Constraints.td`;
      -- the `ShapedContainerType` lambda suffix keeps `$_self`).
      let code := subs.reverse.foldl (fun c r => r.apply c) code
      if code = "true" ∨ code = "(true)" then (.top, [])
      else if code = "false" ∨ code = "(false)" then (.bot, [])
      -- `IsTokenTypePred` (`CommonTypeConstraints.td`) is exact
      -- structure: the slot term is the builtin token type.
      -- Variable `0` is the satisfaction judgment's `selfVar`, the
      -- ODS `$_self` binding. `AnyType` is its negation, so token
      -- exclusion compiles through the `Neg` combinator rather
      -- than staying an opaque leaf.
      else if code = "::llvm::isa<::mlir::TokenType>($_self)" ∨
          code = "(::llvm::isa<::mlir::TokenType>($_self))" then
        (.eq (.var 0) tokenType, [])
      else
        match parseTermPredFormula code with
        | some formula => (formula, [])
        | none =>
            (.opaque ⟨s!"{owner}:cpred", opaqueDeps dep, code⟩,
             [s!"cpred-leaf:{owner}"])
  | .and lhs rhs =>
      let (f, r₁) := compilePredWith subs owner dep lhs
      let (g, r₂) := compilePredWith subs owner dep rhs
      (.and f g, r₁ ++ r₂)
  | .or lhs rhs =>
      let (f, r₁) := compilePredWith subs owner dep lhs
      let (g, r₂) := compilePredWith subs owner dep rhs
      (.or f g, r₁ ++ r₂)
  | .neg child =>
      let (f, rs) := compilePredWith subs owner dep child
      (.not f, rs)
  | .substLeaves pattern replacement child =>
      if pattern.isEmpty then
        let (_, rs) := compilePredWith subs owner dep child
        (.opaque ⟨s!"{owner}:subst-leaves", opaqueDeps dep, owner⟩,
         s!"subst-leaves:{owner}" :: rs)
      else compilePredWith (subs ++ [.subst pattern replacement])
        owner dep child
  | .concat pre suf child =>
      compilePredWith (subs ++ [.concat pre suf]) owner dep child

def compilePred (owner : String) (dep : DepScope) :
    RawPred → Formula × List String :=
  compilePredWith [] owner dep

/-- Compile one named constraint. An anonymous constraint name is a
TableGen-generated instantiation name, not declaration identity: the
slot name and predicate structure identify the constraint, as with a
sized region's bound. Every slot kind compiles through here, so no
declared constraint is dropped for want of a compilation path. -/
def compileConstraint (dep : DepScope) (_slotName : String)
    (constraint : RawConstraint) : Formula × List String :=
  compilePred constraint.name dep constraint.pred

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
  | tensorDims
deriving DecidableEq, Repr

namespace AllMatchKind

/-- ODS class name of the predicate trait. -/
def traitName : AllMatchKind → String
  | .rank => "AllRanksMatch"
  | .elementType => "AllElementTypesMatch"
  | .shape => "AllShapesMatch"
  | .type => "AllTypesMatch"
  | .tensorDims => "SameInputOutputTensorDims"

/-- ODS class name of the variadic form over one named slot. -/
def variadicTraitName : AllMatchKind → String
  | .rank => "VariadicAllRanksMatch"
  | .elementType => "VariadicAllElementTypesMatch"
  | .shape => "VariadicAllShapesMatch"
  | .type => "VariadicAllTypesMatch"
  | .tensorDims => "VariadicSameInputOutputTensorDims"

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
  | .tensorDims =>
      "(::llvm::isa<::mlir::TensorType>($" ++ name ++
        ".getType()) ? ::llvm::cast<::mlir::TensorType>($" ++ name ++
        ".getType()).getShape() : ::llvm::ArrayRef<int64_t>{})"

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
  | .tensorDims => "(::llvm::isa<::mlir::TensorType>($"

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
    parseAllMatchKind .tensorDims code <|>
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
              cases ht : parseAllMatchKind .tensorDims code with
              | some p =>
                  rw [ht] at h
                  obtain rfl : p = (kind, names) := Option.some.inj h
                  have hk := (parseAllMatchKind_sound ht).1
                  subst hk
                  exact ⟨(parseAllMatchKind_sound ht).2.1,
                    (parseAllMatchKind_sound ht).2.2⟩
              | none =>
                  rw [ht] at h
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
  | .tensorDims =>
      "(::llvm::isa<::mlir::TensorType>(v.getType()) ? " ++
        "::llvm::cast<::mlir::TensorType>(v.getType()).getShape() " ++
        ": ::llvm::ArrayRef<int64_t>{})"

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

/-- `TypesMatchWith` obligations (`OpBase.td`, pinned snapshot)
recognized in predicate-trait position: the identity transform
(carried types equal), the element transform over a shaped or
complex container class (element type of the left slot equals the
right slot's carried type), and the `getI1SameShape` transform
(the right slot carries `i1`, or the left slot's shape with `i1`
element). Other transforms and comparators — range/domain
projections, optional forms — stay opaque leaves. -/
inductive TypesMatchKind where
  | element
  | type
  | bufferization
  | i1SameShape
deriving DecidableEq, Repr

namespace TypesMatchKind

def claimId (kind : TypesMatchKind) (lhs rhs : String) : CtorId :=
  ⟨"ods", "TypesMatchWith:" ++
    (match kind with
     | .element => "element" | .type => "type"
     | .bufferization => "bufferization"
     | .i1SameShape => "i1SameShape") ++
    ":" ++ lhs ++ "," ++ rhs⟩

end TypesMatchKind

/-- Container classes whose `getElementType()` projection the
kernel decides over carried type terms. -/
def typesMatchElementClasses : List String :=
  ["MemRefType", "TensorType", "ComplexType", "ShapedType",
   "VectorType", "RankedTensorType", "BaseMemRefType"]

/-- Exact `CPred` texts ODS emits for a recognized `TypesMatchWith`
over the given slot names. -/
def typesMatchPredTexts (kind : TypesMatchKind)
    (lhs rhs : String) : List String :=
  match kind with
  | .type =>
      ["(std::equal_to<>()($" ++ lhs ++ ".getType(), $" ++ rhs ++
        ".getType()))"]
  | .bufferization =>
      ["(::mlir::bufferization::detail::typesMatchAfterBufferization($_op, $" ++
        lhs ++ ", $" ++ rhs ++ "))"]
  | .i1SameShape =>
      ["(std::equal_to<>()(::getI1SameShape($" ++ lhs ++
        ".getType()), $" ++ rhs ++ ".getType()))"]
  | .element =>
      typesMatchElementClasses.flatMap (fun cls =>
        ["(std::equal_to<>()(::llvm::cast<" ++ cls ++ ">($" ++ lhs ++
           ".getType()).getElementType(), $" ++ rhs ++
           ".getType()))",
         "(std::equal_to<>()(cast<" ++ cls ++ ">($" ++ lhs ++
           ".getType()).getElementType(), $" ++ rhs ++
           ".getType()))",
         "(std::equal_to<>()(::llvm::cast<::mlir::" ++ cls ++ ">($" ++
           lhs ++ ".getType()).getElementType(), $" ++ rhs ++
           ".getType()))"])

/-- Recognize a `TypesMatchWith` leaf by reconstruction: slot names
are read at `$` occurrences, then the whole leaf must equal an
exact emitted text for those names. -/
def parseTypesMatchWith (code : String) :
    Option (TypesMatchKind × String × String) :=
  match scanAllMatchOccurrences "$".toList (code.toList.length + 1)
      code.toList with
  | ["_op", lhs, rhs] =>
      if lhs.isEmpty || rhs.isEmpty then none
      else if code ∈ typesMatchPredTexts .bufferization lhs rhs then
        some (.bufferization, lhs, rhs)
      else none
  | [lhs, rhs] =>
      if lhs.isEmpty || rhs.isEmpty then none
      else if code ∈ typesMatchPredTexts .element lhs rhs then
        some (.element, lhs, rhs)
      else if code ∈ typesMatchPredTexts .type lhs rhs then
        some (.type, lhs, rhs)
      else if code ∈ typesMatchPredTexts .bufferization lhs rhs then
        some (.bufferization, lhs, rhs)
      else if code ∈ typesMatchPredTexts .i1SameShape lhs rhs then
        some (.i1SameShape, lhs, rhs)
      else none
  | _ => none

theorem parseTypesMatchWith_sound {code : String}
    {kind : TypesMatchKind} {lhs rhs : String}
    (h : parseTypesMatchWith code = some (kind, lhs, rhs)) :
    code ∈ typesMatchPredTexts kind lhs rhs := by
  unfold parseTypesMatchWith at h
  split at h
  · split at h
    · simp at h
    · split at h
      · obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj h
        rename_i hmem
        exact hmem
      · simp at h
  · split at h
    · simp at h
    · split at h
      · obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj h
        rename_i hmem
        exact hmem
      · split at h
        · obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj h
          rename_i hmem
          exact hmem
        · split at h
          · obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj h
            rename_i hmem
            exact hmem
          · split at h
            · obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj h
              rename_i hmem
              exact hmem
            · simp at h
  · simp at h

#guard parseTypesMatchWith
    "(std::equal_to<>()(::llvm::cast<MemRefType>($memref.getType()).getElementType(), $result.getType()))" ==
  some (.element, "memref", "result")

#guard parseTypesMatchWith
    "(std::equal_to<>()($lhs.getType(), $rhs.getType()))" ==
  some (.type, "lhs", "rhs")

#guard parseTypesMatchWith
    "(std::equal_to<>()(::getI1SameShape($input.getType()), $result.getType()))" ==
  some (.i1SameShape, "input", "result")

/- A look-alike projection is a different predicate. -/
#guard parseTypesMatchWith
    "(std::equal_to<>()(getI1SameShape($input.getType()), $result.getType()))" ==
  none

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

#guard parseAllMatch (allMatchPredText .tensorDims ["in", "out"]) ==
  some (.tensorDims, ["in", "out"])

#guard parseVariadicAllMatch
    (variadicAllMatchPredText .type "args") == some (.type, "args")

#guard parseVariadicAllMatch
    (variadicAllMatchPredText .rank "inputs") ==
  some (.rank, "inputs")

#guard parseVariadicAllMatch
    "(::llvm::all_equal(::llvm::map_range($args, [](::mlir::Value v) { return v.getType().getTypeID(); })))" ==
  none

#guard parseTermPred "(::llvm::isa<::mlir::FloatType>($_self))" ==
  some (.isaClass "::mlir::FloatType")

/- Interface membership is registration, not identity: the leaf
stays opaque. -/
#guard parseTermPred
    "(::llvm::isa<::mlir::transform::TransformHandleTypeInterface>($_self))" ==
  none

/- `DLTIQueryAttr`'s predicate leaf compiles as a definite-instance
interface fragment: declared DLTI spec/map attributes accept, every
other term is unknown because registration may supply further
implementers. -/
#guard parseTermPred
    "(::llvm::isa<::mlir::DLTIQueryInterface>($_self))" ==
  some (.isaClass "::mlir::DLTIQueryInterface")

#guard (TermPred.isaClass "::mlir::DLTIQueryInterface").verdict
    (.ctor .attr ⟨"dlti", "map"⟩ []) == .accept

#guard (TermPred.isaClass "::mlir::DLTIQueryInterface").verdict
    (.ctor .attr ⟨"dlti", "dl_entry"⟩ []) == .unknown

#guard (TermPred.isaClass "::mlir::DLTIQueryInterface").verdict
    (.str "little") == .unknown

#guard parseTermPred
    "[](::mlir::Type elementType) { return (::llvm::isa<::mlir::FloatType>(elementType)); }(::llvm::cast<::mlir::ShapedType>($_self).getElementType())" ==
  some (.shapedElement (.isaClass "::mlir::FloatType"))

#guard parseTermPred "($_self.isSignlessInteger(32))" ==
  some (.signlessInteger (some 32))

/- The `RankedI64ElementsAttr<[2]>` predicate leaves compile to
structured checks; a computed dimension stays opaque. -/
#guard parseTermPred
    "(::llvm::cast<::mlir::DenseIntElementsAttr>($_self).getType().getElementType().isSignlessInteger(64))" ==
  some (.denseElementsElement (.signlessInteger (some 64)))

#guard parseTermPred
    "(::llvm::cast<::mlir::DenseIntElementsAttr>($_self).getType().getShape() == ::mlir::ArrayRef<int64_t>({2}))" ==
  some (.denseElementsShape [2])

#guard parseTermPred
    "(::llvm::cast<::mlir::DenseIntElementsAttr>($_self).getType().getShape() == ::mlir::ArrayRef<int64_t>({$_op}))" ==
  none

#guard (TermPred.denseElementsShape [2]).verdict
    (.ctor .attr ⟨"builtin", "dense"⟩
      [.ctor .attr ⟨"builtin", "denseArray"⟩ [.int 1, .int 1],
       .ctor .type ⟨"builtin", "tensor"⟩
         [.ctor .type ⟨"builtin", "shape"⟩ [.int 2],
          .ctor .type ⟨"builtin", "i64"⟩ []]]) == .accept

#guard (TermPred.denseElementsShape [2]).verdict
    (.ctor .attr ⟨"builtin", "dense"⟩
      [.int 1,
       .ctor .type ⟨"builtin", "tensor"⟩
         [.ctor .type ⟨"builtin", "shape"⟩ [.int 1],
          .ctor .type ⟨"builtin", "i64"⟩ []]]) == .reject

/- No carried type: the projection is undecided, not rejected. -/
#guard (TermPred.denseElementsShape [2]).verdict
    (.ctor .attr ⟨"builtin", "dense"⟩ [.int 1]) == .unknown

#guard match parseTermPredFormula "(!$_self.isInteger(0))" with
  | some (.check (.not (.integer 0)) (.var 0)) => true
  | _ => false

#guard parseTermPred
    "::llvm::all_of(::llvm::cast<::mlir::ArrayAttr>(attr), [&](::mlir::Attribute attr) { return attr && ((::llvm::isa<::mlir::DictionaryAttr>(attr))); })" ==
  some (.arrayAll (.isaClass "::mlir::DictionaryAttr"))

/- `ArrayCount`/`ArrayMinCount`/`ArrayMaxCount` and the
`IntArrayNthElem*` leaves compile; a computed count stays opaque. -/
#guard parseTermPred
    "(::llvm::cast<::mlir::ArrayAttr>($_self).size() == 2)" ==
  some (.arraySizeEq 2)

#guard parseTermPred
    "(::llvm::cast<::mlir::ArrayAttr>($_self).size() >= 1)" ==
  some (.arraySizeAtLeast 1)

#guard parseTermPred
    "(::llvm::cast<::mlir::ArrayAttr>($_self).size() <= 3)" ==
  some (.arraySizeAtMost 3)

#guard parseTermPred
    "(::llvm::cast<::mlir::ArrayAttr>($_self).size() > 0)" ==
  some (.arraySizeAbove 0)

#guard parseTermPred
    "(::llvm::cast<::mlir::ArrayAttr>($_self).size() == $_op)" ==
  none

#guard parseTermPred
    "(::llvm::cast<::mlir::IntegerAttr>(::llvm::cast<::mlir::ArrayAttr>($_self)[1]).getInt() == -4)" ==
  some (.arrayNthIntEq 1 (-4))

#guard parseTermPred
    "(::llvm::cast<::mlir::IntegerAttr>(::llvm::cast<::mlir::ArrayAttr>($_self)[0]).getInt() >= 2)" ==
  some (.arrayNthIntAtLeast 0 2)

#guard parseTermPred
    "(::llvm::cast<::mlir::IntegerAttr>(::llvm::cast<::mlir::ArrayAttr>($_self)[0]).getInt() <= 2)" ==
  some (.arrayNthIntAtMost 0 2)

#guard (TermPred.arraySizeEq 2).verdict
    (.ctor .attr ⟨"builtin", "array"⟩ [.int 1, .int 2]) == .accept

#guard (TermPred.arraySizeAtLeast 3).verdict
    (.ctor .attr ⟨"builtin", "array"⟩ [.int 1, .int 2]) == .reject

/- Off an array term the cast projection is undecided; the
`isa<ArrayAttr>` guard decides the composite. -/
#guard (TermPred.arraySizeEq 2).verdict (.int 2) == .unknown

#guard (TermPred.arrayNthIntEq 1 (-4)).verdict
    (.ctor .attr ⟨"builtin", "array"⟩ [.int 1, .int (-4)]) ==
  .accept

/- Out-of-range index and non-integer element are undecided, not
rejected: the size guard conjunct decides upstream. -/
#guard (TermPred.arrayNthIntEq 5 0).verdict
    (.ctor .attr ⟨"builtin", "array"⟩ [.int 1]) == .unknown

#guard (TermPred.arrayNthIntAtLeast 0 2).verdict
    (.ctor .attr ⟨"builtin", "array"⟩ [.str "x"]) == .unknown

#guard (TermPred.isaClass "::mlir::FloatType").verdict
    (.ctor .type ⟨"builtin", "f32"⟩ []) == .accept

#guard (TermPred.isaClass "::mlir::FloatType").verdict
    (.ctor .type ⟨"builtin", "i32"⟩ []) == .reject

#guard (TermPred.shapedElement
    (.isaClass "::mlir::FloatType")).verdict
    (.ctor .type ⟨"builtin", "tensor"⟩
      [.ctor .type ⟨"builtin", "shape"⟩ [.int 4],
       .ctor .type ⟨"builtin", "f32"⟩ []]) == .accept

/- Element projection of a scalar is undecided, not rejected: the
container guard decides the composite upstream. -/
#guard (TermPred.shapedElement
    (.isaClass "::mlir::FloatType")).verdict
    (.ctor .type ⟨"builtin", "i32"⟩ []) == .unknown

#guard TermPred.hasValueSemantics.verdict
    (.ctor .type ⟨"builtin", "i32"⟩ []) == .reject

/-- Operand index carried by a `SubstLeaves` shaped-type conjunct of
`TCopVTEtIsSameAs` (`OpBase.td`, pinned snapshot): the rewrite binds
`$_self` to that operand's type and the leaf is exactly
`IsShapedTypePred`. Anything else resolves nothing. -/
def operandShapedIndex : RawPred → Option Nat
  | .substLeaves "$_self" replacement
      (.cPred "(::llvm::isa<::mlir::ShapedType>($_self))") =>
      (betweenText "$_op.getOperand(" ").getType()" replacement).bind
        natText
  | _ => none

/-- Recognize the `TCopVTEtIsSameAs<i, j>` predicate trait
(`OpBase.td`, pinned snapshot) by exact reconstruction of its
`And` tree: the operand-count guard, the two shaped-type conjuncts,
and the element-type equality leaf must all be the emitted forms
for the same indices. A look-alike tree — a different guard, a
missing shaped conjunct, a computed index — does not match and
stays opaque. The obligation is over operand positions, so the
claim identity carries the indices. -/
def parseOperandElementSameAs : RawPred → Option (Nat × Nat)
  | .and (.and (.and (.cPred guard) lhs) rhs) (.cPred equality) =>
      match operandShapedIndex lhs, operandShapedIndex rhs with
      | some i, some j =>
          if guard = s!"($_op.getNumOperands() > {max i j})" &&
              equality =
                s!"(::mlir::getElementTypeOrSelf($_op.getOperand({i})) == ::mlir::getElementTypeOrSelf($_op.getOperand({j})))" then
            some (i, j)
          else none
      | _, _ => none
  | _ => none

/-- Claim identity for a recognized operand element-type obligation. -/
def operandElementSameClaimId (i j : Nat) : CtorId :=
  ⟨"ods", s!"TCopVTEtIsSameAs:{i},{j}"⟩

#guard parseOperandElementSameAs
    (.and (.and (.and
      (.cPred "($_op.getNumOperands() > 1)")
      (.substLeaves "$_self" "$_op.getOperand(0).getType()"
        (.cPred "(::llvm::isa<::mlir::ShapedType>($_self))")))
      (.substLeaves "$_self" "$_op.getOperand(1).getType()"
        (.cPred "(::llvm::isa<::mlir::ShapedType>($_self))")))
      (.cPred "(::mlir::getElementTypeOrSelf($_op.getOperand(0)) == ::mlir::getElementTypeOrSelf($_op.getOperand(1)))"))
    == some (0, 1)

/- A guard naming the wrong bound is a different predicate. -/
#guard parseOperandElementSameAs
    (.and (.and (.and
      (.cPred "($_op.getNumOperands() > 0)")
      (.substLeaves "$_self" "$_op.getOperand(0).getType()"
        (.cPred "(::llvm::isa<::mlir::ShapedType>($_self))")))
      (.substLeaves "$_self" "$_op.getOperand(1).getType()"
        (.cPred "(::llvm::isa<::mlir::ShapedType>($_self))")))
      (.cPred "(::mlir::getElementTypeOrSelf($_op.getOperand(0)) == ::mlir::getElementTypeOrSelf($_op.getOperand(1)))"))
    == none

/-- Slot name carried by a `SubstLeaves` conjunct binding `$_self`
to `$name.getType()` with exactly the given leaf. Anything else
resolves nothing. -/
def substSlotName (leaf : String) : RawPred → Option String
  | .substLeaves "$_self" replacement (.cPred code) =>
      if code = leaf then
        match betweenText "$" ".getType()" replacement with
        | some name =>
            if name.isEmpty || name.toList.any
                (fun ch => !(ch.isAlphanum || ch == '_')) then none
            else some name
        | none => none
      else none
  | _ => none

/-- Recognize `BooleanConditionOrMatchingShape<condition, result>`
(`ArithOps.td`, pinned snapshot) by exact reconstruction of its
`Or` tree: the condition is signless `i1`, or both slots are
shaped with matching shapes. A look-alike tree — a different
width, a missing shaped conjunct, a shape leaf over other slots —
does not match and stays opaque. The obligation is over named
slots, so the claim identity carries both names. -/
def parseBooleanCondition : RawPred → Option (String × String)
  | .or isI1 (.and (.and shapedCond shapedResult) (.cPred shapeEq)) =>
      match substSlotName "($_self.isSignlessInteger(1))" isI1,
          substSlotName "(::llvm::isa<::mlir::ShapedType>($_self))"
            shapedCond,
          substSlotName "(::llvm::isa<::mlir::ShapedType>($_self))"
            shapedResult with
      | some condition, some condition', some result =>
          if condition = condition' && shapeEq =
              "((::llvm::cast<::mlir::ShapedType>($" ++ condition ++
              ".getType()).getShape()) == " ++
              "(::llvm::cast<::mlir::ShapedType>($" ++ result ++
              ".getType()).getShape()) && " ++
              "(::llvm::cast<::mlir::ShapedType>($" ++ result ++
              ".getType()).getShape()) == " ++
              "(::llvm::cast<::mlir::ShapedType>($" ++ condition ++
              ".getType()).getShape()))" then
            some (condition, result)
          else none
      | _, _, _ => none
  | _ => none

/-- Claim identity for a recognized boolean-condition obligation. -/
def booleanConditionClaimId (condition result : String) : CtorId :=
  ⟨"ods", s!"BooleanConditionOrMatchingShape:{condition},{result}"⟩

#guard parseBooleanCondition
    (.or
      (.substLeaves "$_self" "$condition.getType()"
        (.cPred "($_self.isSignlessInteger(1))"))
      (.and
        (.and
          (.substLeaves "$_self" "$condition.getType()"
            (.cPred "(::llvm::isa<::mlir::ShapedType>($_self))"))
          (.substLeaves "$_self" "$result.getType()"
            (.cPred "(::llvm::isa<::mlir::ShapedType>($_self))")))
        (.cPred "((::llvm::cast<::mlir::ShapedType>($condition.getType()).getShape()) == (::llvm::cast<::mlir::ShapedType>($result.getType()).getShape()) && (::llvm::cast<::mlir::ShapedType>($result.getType()).getShape()) == (::llvm::cast<::mlir::ShapedType>($condition.getType()).getShape()))")))
    == some ("condition", "result")

/- A wider integer condition is a different predicate. -/
#guard parseBooleanCondition
    (.or
      (.substLeaves "$_self" "$condition.getType()"
        (.cPred "($_self.isSignlessInteger(8))"))
      (.and
        (.and
          (.substLeaves "$_self" "$condition.getType()"
            (.cPred "(::llvm::isa<::mlir::ShapedType>($_self))"))
          (.substLeaves "$_self" "$result.getType()"
            (.cPred "(::llvm::isa<::mlir::ShapedType>($_self))")))
        (.cPred "((::llvm::cast<::mlir::ShapedType>($condition.getType()).getShape()) == (::llvm::cast<::mlir::ShapedType>($result.getType()).getShape()) && (::llvm::cast<::mlir::ShapedType>($result.getType()).getShape()) == (::llvm::cast<::mlir::ShapedType>($condition.getType()).getShape()))")))
    == none

/-- Placement obligation recognized in parameterized-native trait
position: `HasParent` / `HasAncestor` (`OpBase.td`, pinned snapshot)
name parent or ancestor operations by C++ class name. Ingestion
captures the instantiated trait text (`HasParent<FuncOp>::Impl`, or a
comma-separated class list for the one-of forms) and qualifies the
class names against the owning operation's C++ namespace, where the
generated trait text resolves them; the claim identity carries the
qualified class names, since the obligation is over those classes
and no others. Well-formedness resolves class names against captured
qualified declaration class names; an unresolved class is unknown,
never a guessed operation identity. The TableGen def name is not
the generated class name (`Async_ExecuteOp` generates
`::mlir::async::ExecuteOp`), and capturing it rejects correctly
placed instances. -/
inductive PlacementKind where
  | parent
  | ancestor
deriving DecidableEq, Repr

namespace PlacementKind

def traitName : PlacementKind → String
  | .parent => "HasParent"
  | .ancestor => "HasAncestor"

def claimId (kind : PlacementKind) (classes : List String) : CtorId :=
  ⟨"ods", kind.traitName ++ ":" ++ ",".intercalate classes⟩

end PlacementKind

/-- Parse instantiated placement trait text. The class list is a
comma-separated list of (possibly namespace-qualified) C++ class
names; anything else — empty, containing template or call syntax —
resolves nothing and stays a named downgrade. -/
def parsePlacement (params : String) :
    Option (PlacementKind × List String) :=
  let parseClasses (text : String) : Option (List String) :=
    let classes := (text.splitOn ",").map trimSpaces
    if classes.isEmpty || classes.any (fun c =>
        c.isEmpty || c.toList.any (fun ch =>
          !(ch.isAlphanum || ch == '_' || ch == ':'))) then
      none
    else some classes
  match betweenText "HasParent<" ">::Impl" params with
  | some inner => (parseClasses inner).map (.parent, ·)
  | none =>
      match betweenText "HasAncestor<" ">::Impl" params with
      | some inner => (parseClasses inner).map (.ancestor, ·)
      | none => none

#guard parsePlacement "HasParent<FuncOp>::Impl" ==
  some (.parent, ["FuncOp"])
#guard parsePlacement "HasParent<ReduceOp, FunctionLibraryOp>::Impl" ==
  some (.parent, ["ReduceOp", "FunctionLibraryOp"])
#guard parsePlacement "HasAncestor<pdl::RewriteOp>::Impl" ==
  some (.ancestor, ["pdl::RewriteOp"])
#guard parsePlacement "HasParent<>::Impl" == none
#guard parsePlacement "HasParent<FuncOp>" == none

/-- Parse a placement claim identity back to its kind and classes. -/
def parsePlacementClaimId (id : CtorId) :
    Option (PlacementKind × List String) :=
  if id.dialect != "ods" then none
  else
    match betweenText "HasParent:" "" id.name with
    | some rest =>
        if rest.isEmpty then none
        else some (.parent, rest.splitOn ",")
    | none =>
        match betweenText "HasAncestor:" "" id.name with
        | some rest =>
            if rest.isEmpty then none
            else some (.ancestor, rest.splitOn ",")
        | none => none

#guard parsePlacementClaimId ⟨"ods", "HasParent:FuncOp"⟩ ==
  some (.parent, ["FuncOp"])
#guard parsePlacementClaimId ⟨"ods", "HasAncestor:A,B"⟩ ==
  some (.ancestor, ["A", "B"])
#guard parsePlacementClaimId ⟨"ods", "Terminator"⟩ == none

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
      match parsePlacement params with
      | some (kind, classes) =>
          -- The obligation is enforced by well-formedness over the
          -- ancestor chain; registration without that enforcement
          -- would let a misplaced instance accept.
          { TraitCompilation.empty with
            claims := [⟨kind.claimId classes, .accept, "OpBase.td"⟩] }
      | none =>
          compileContract reg name
            s!"param-native-trait-contract:{name}<{params}>"
  | .genInternal name =>
      compileContract reg name s!"gen-internal-trait-contract:{name}"
  | .pred name pred =>
      match parseBooleanCondition pred with
      | some (condition, result) =>
          -- The obligation is enforced by well-formedness over the
          -- two named slots' carried types; the principal formula
          -- stays constant-true, as with the all-match obligations.
          { TraitCompilation.empty with
            claims := [⟨booleanConditionClaimId condition result,
              .accept, "ArithOps.td"⟩] }
      | none =>
      match parseOperandElementSameAs pred with
      | some (i, j) =>
          -- The obligation is enforced by well-formedness over the
          -- two operand positions' carried types; the principal
          -- formula stays constant-true, as with the all-match
          -- obligations.
          { TraitCompilation.empty with
            claims := [⟨operandElementSameClaimId i j, .accept,
              "OpBase.td"⟩] }
      | none =>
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
          match parseTypesMatchWith code with
          | some (kind, lhs, rhs) =>
              { TraitCompilation.empty with
                claims := [⟨kind.claimId lhs rhs, .accept,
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
  | .traitList name members =>
      -- `ReturnLike` (`ControlFlowInterfaces.td`, pinned snapshot)
      -- is a trait list over `RegionBranchTerminatorOpInterface` and
      -- an anonymous native trait whose verifier static-asserts
      -- terminator, zero results, and zero successors. The list name
      -- is the identity of that native member; compiling it under
      -- its anonymous instantiation name would downgrade a modeled
      -- obligation.
      members.foldl (fun acc t => acc.append
        (if name == "ReturnLike" && t.isNative then
           compileContract reg "ReturnLike"
             "native-trait-contract:ReturnLike"
         else compileTrait reg ireg t)) .empty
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
          (if hasVerify &&
              !(contract.map InterfaceContract.verifyModeled
                |>.getD false) then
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
  | .withDependents trait dependents =>
      (compileTrait reg ireg trait).append
        (dependents.foldl
          (fun acc t => acc.append (compileTrait reg ireg t)) .empty)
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
registered contract, no opaque verifier body (absent or modeled),
and unconditional membership. -/
theorem compileTrait_interface_no_reasons {reg : TraitRegistry}
    {ireg : InterfaceRegistry} {id : InterfaceId}
    {hasVerify extraClassOf : Bool}
    (h : (compileTrait reg ireg
      (.interfaceTrait id hasVerify extraClassOf)).reasons = []) :
    (ireg.lookup id).isSome ∧
      (hasVerify = false ∨
        (ireg.lookup id).map InterfaceContract.verifyModeled
          = some true) ∧
      extraClassOf = false := by
  unfold compileTrait at h
  simp only [List.append_eq_nil_iff] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · by_contra hnone
    rw [Option.not_isSome_iff_eq_none] at hnone
    simp [hnone] at h1
  · by_cases hv : hasVerify = false
    · exact Or.inl hv
    · right
      by_contra hm
      simp only [Bool.not_eq_false] at hv
      have : ((ireg.lookup id).map
          InterfaceContract.verifyModeled |>.getD false) = false := by
        cases hc : ireg.lookup id with
        | none => simp
        | some c =>
            simp only [Option.map_some, Option.getD_some]
            cases hvm : c.verifyModeled with
            | false => rfl
            | true => exact absurd (by simp [hc, hvm]) hm
      simp [hv, this] at h2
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

/- Whether every declared trait channel is closed: every trait is
classified and its dependent traits are captured recursively, so no
trait can enter the operation definition unrecorded. An unclassified
trait leaves absence undetermined, since its class — and therefore
its dependent traits — was not determined. -/
mutual
def traitClosed : RawTrait → Bool
  | .other _ => false
  | .traitList _ members => traitChannelsClosed members
  | .withDependents trait dependents =>
      traitClosed trait && traitChannelsClosed dependents
  | _ => true

def traitChannelsClosed : List RawTrait → Bool
  | [] => true
  | t :: rest => traitClosed t && traitChannelsClosed rest
end

/-- Region kind supplied by trait contracts, when every supplied kind
agrees; otherwise unknown. -/
def suppliedRegionKind (c : TraitCompilation) : RegionKind :=
  match c.regionKinds.eraseDups with
  | [k] => k
  | _ => .unknown

/-- Whether the compiled traits claim `RegionKindInterface`
membership other than by recorded absence. -/
def claimsRegionKindInterface (c : TraitCompilation) : Bool :=
  c.interfaces.any (fun claim =>
    decide (claim.interface =
      ⟨.op, ⟨"mlir", "RegionKindInterface"⟩⟩) &&
    claim.membership ≠ .reject)

/-- Region kind from declaration evidence. A graph trait determines
graph. Otherwise, when ingestion captured the complete trait list
over closed channels and no `RegionKindInterface` membership is
claimed, the registered operation definition carries no such
interface, and upstream assumes its regions are SSACFG
(`RegionKindInterface.h`). That is evidence, not a default: an
incomplete or unclassified trait list, or a claimed interface whose
`getRegionKind` body is unmodeled, leaves the kind unknown. External
attachment is an environment fact recorded at the registration
layer, not declaration data. -/
def regionKindEvidence (raw : RawOpDecl) (c : TraitCompilation) :
    RegionKind :=
  match suppliedRegionKind c with
  | .graph => .graph
  | .ssacfg => .ssacfg
  | .unknown =>
      if raw.traitsComplete && traitChannelsClosed raw.traits &&
          !claimsRegionKindInterface c then .ssacfg else .unknown

/-- Recorded absence of `RegionKindInterface` membership, when the
SSACFG evidence above rests on it. -/
def regionKindAbsenceClaim (raw : RawOpDecl)
    (c : TraitCompilation) : List InterfaceClaim :=
  if regionKindEvidence raw c = .ssacfg &&
      suppliedRegionKind c = .unknown then
    [⟨⟨.op, ⟨"mlir", "RegionKindInterface"⟩⟩, .declared, .reject,
      .reject, .reject,
      "RegionKindInterface.h registered-op rule"⟩]
  else []

/-- Recorded absence of `DestinationStyleOpInterface` membership:
complete capture over closed trait channels with no such claim is
declaration evidence the operation definition does not implement
it, so its checking obligation is discharged by absence rather
than left unknown for every operation. An externally attached
claim still conflicts with the recorded absence by consensus and
leaves membership unknown. -/
def destinationStyleAbsenceClaim (raw : RawOpDecl)
    (c : TraitCompilation) : List InterfaceClaim :=
  if raw.traitsComplete && traitChannelsClosed raw.traits &&
      !(c.interfaces.any (fun claim =>
        decide (claim.interface =
          ⟨.op, ⟨"mlir", "DestinationStyleOpInterface"⟩⟩) &&
        claim.membership ≠ .reject)) then
    [⟨⟨.op, ⟨"mlir", "DestinationStyleOpInterface"⟩⟩, .declared,
      .reject, .reject, .reject, "ODS trait list absence"⟩]
  else []

/-- SSACFG evidence requires complete closed trait capture: an
incomplete list leaves the kind unknown, never defaulted. -/
theorem regionKindEvidence_unknown_of_incomplete {raw : RawOpDecl}
    {c : TraitCompilation} (h : raw.traitsComplete = false)
    (hs : suppliedRegionKind c = .unknown) :
    regionKindEvidence raw c = .unknown := by
  simp [regionKindEvidence, hs, h]

/-- A claimed `RegionKindInterface` blocks SSACFG evidence: its
`getRegionKind` body, not absence, determines the kind. -/
theorem regionKindEvidence_unknown_of_claimed {raw : RawOpDecl}
    {c : TraitCompilation} (h : claimsRegionKindInterface c = true)
    (hs : suppliedRegionKind c = .unknown) :
    regionKindEvidence raw c = .unknown := by
  simp [regionKindEvidence, hs, h]

/-- Complete capture over closed trait channels, dependent traits
included, with no `RegionKindInterface` claim is positive SSACFG
evidence, and the absence it rests on is recorded. Generated
declarations carry the same evidence when their template trait
list, dependent traits and `implements` interfaces included, is
captured completely; an unclassified entry breaks the chain. -/
theorem regionKindEvidence_ssacfg_of_complete {raw : RawOpDecl}
    {c : TraitCompilation} (hcomplete : raw.traitsComplete = true)
    (hclosed : traitChannelsClosed raw.traits = true)
    (hclaim : claimsRegionKindInterface c = false)
    (hs : suppliedRegionKind c = .unknown) :
    regionKindEvidence raw c = .ssacfg ∧
      regionKindAbsenceClaim raw c =
        [⟨⟨.op, ⟨"mlir", "RegionKindInterface"⟩⟩, .declared, .reject,
          .reject, .reject,
          "RegionKindInterface.h registered-op rule"⟩] := by
  constructor
  · simp [regionKindEvidence, hs, hcomplete, hclosed, hclaim]
  · simp [regionKindAbsenceClaim, regionKindEvidence, hs, hcomplete,
      hclosed, hclaim]

/- A captured `SubstLeaves`/`Concat` rewrite compiles the rewritten
leaf on its own body: no declaration-axis reason remains. -/
#guard (compilePred "DictArrayAttr" .wholeOp
  (.concat "all_of(" ");"
    (.substLeaves "$_self" "attr"
      (.cPred "(isa<DictionaryAttr>($_self))")))).2
  == ["cpred-leaf:DictArrayAttr"]

/-- Which exactness axis a downgrade reason belongs to. A body reason
records a declared name whose body is not modeled: hook, verifier,
interface, native-trait, and C++ predicate bodies, and attribute
defaults whose text is carried verbatim. Every other reason records
declaration structure ingestion lost or could not determine, and an
unrecognized reason fails closed onto the declaration axis. -/
def reasonIsBody (reason : String) : Bool :=
  ["hook:", "cpred-leaf:", "native-trait-contract:",
   "param-native-trait-contract:", "gen-internal-trait-contract:",
   "trait-contract-opaque:", "interface-contract-unregistered:",
   "interface-verify-opaque:", "interface-membership-conditional:",
   "attribute-default-opaque:", "static-effect-parameters-opaque:",
   "parameter-default-opaque:", "parameter-hook:"].any
    (fun pfx => reason.startsWith pfx)

/-- Two-axis exactness from a downgrade reason list: each axis is at
its top exactly when no reason of its kind was recorded. -/
def exactnessOfReasons (reasons : List String) : Exactness where
  declaration :=
    match reasons.filter (fun r => !reasonIsBody r) with
    | [] => .exact
    | rs => .inexact rs
  body :=
    match reasons.filter reasonIsBody with
    | [] => .modeled
    | rs => .unmodeled rs

theorem exactnessOfReasons_declaration_exact {reasons : List String} :
    (exactnessOfReasons reasons).declaration = .exact ↔
      reasons.filter (fun r => !reasonIsBody r) = [] := by
  unfold exactnessOfReasons
  cases h : reasons.filter (fun r => !reasonIsBody r) <;> simp [h]

theorem exactnessOfReasons_body_modeled {reasons : List String} :
    (exactnessOfReasons reasons).body = .modeled ↔
      reasons.filter reasonIsBody = [] := by
  unfold exactnessOfReasons
  cases h : reasons.filter reasonIsBody <;> simp [h]

/-- Unqualified exactness is the empty reason list: both axes at
their top, no reason of either kind. -/
theorem exactnessOfReasons_isExact_iff {reasons : List String} :
    (exactnessOfReasons reasons).isExact = true ↔ reasons = [] := by
  rw [Exactness.isExact_iff, exactnessOfReasons_declaration_exact,
    exactnessOfReasons_body_modeled]
  constructor
  · intro h
    cases reasons with
    | nil => rfl
    | cons r rs =>
        by_cases hb : reasonIsBody r = true <;>
          simp [hb] at h
  · intro h
    simp [h]

/- A hook alone leaves the declaration axis exact and the body axis
unmodeled: hook existence is a declaration fact, its body is not. -/
#guard exactnessOfReasons ["hook:hasVerifier"] ==
  ⟨.exact, .unmodeled ["hook:hasVerifier"]⟩

/- An anonymous constraint alone leaves the body axis modeled and
the declaration axis inexact: identity was not captured. -/
#guard exactnessOfReasons ["anonymous-constraint:body"] ==
  ⟨.inexact ["anonymous-constraint:body"], .modeled⟩

/-- Whether an index-attribute argument's generated slot is captured
in the raw schema: the generator template declares
`DefaultValuedOptionalAttr<RankedI64ElementsAttr<[size]>, "{defaults}">`
as an inherent attribute, where `size` is the index-attribute map's
result count and the defaults are the argument's default indices.
Name, storage, presence, default text, and constraint identity must
all match; a slot that merely shares the name captures nothing. -/
def indexAttrSlotCaptured (raw : RawOpDecl)
    (arg : Linalg.DeclArg) : Bool :=
  match arg.indexAttrMap with
  | none => false
  | some map =>
      arg.defaultIndices.length = map.results.length &&
      raw.attributes.any (fun slot =>
        slot.name = arg.name &&
        slot.storage = .inherentAttribute &&
        slot.constraint.name =
          s!"RankedI64ElementsAttr<[{map.results.length}]>" &&
        match slot.presence with
        | some p =>
            p.mayBeAbsent &&
            p.defaultValue = some
              ("{ " ++ String.intercalate ", "
                (arg.defaultIndices.map toString) ++ " }")
        | none => false)

/-- The structured-semantics downgrade component: declared
structured semantics that was not captured. Captured semantics
carried in the declaration dissolves it, as does a captured
generated index-attribute slot; an uncaptured slot stays named. -/
def structuredReason (raw : RawOpDecl) : List String :=
  (if raw.structuredDeclared && raw.structured.isNone then
     ["structured-op-semantics:indexing-maps-iterator-types-assignments"]
   else []) ++
  (match raw.structured with
   | none => []
   | some d => (d.args.filter
       (fun a => a.kind = .indexAttr &&
         !indexAttrSlotCaptured raw a)).map
       (fun a => s!"structured-index-attr-slot:{a.name}"))

theorem structuredReason_of_carried {raw : RawOpDecl}
    {d : Linalg.DeclSemantics}
    (hcarried : raw.structured = some d)
    (hindex : d.args.filter (fun a => a.kind = .indexAttr) = []) :
    structuredReason raw = [] := by
  have hnone : d.args.filter
      (fun a => a.kind = .indexAttr &&
        !indexAttrSlotCaptured raw a) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    simp only [Bool.and_eq_true, Bool.not_eq_true,
      decide_eq_true_eq]
    intro hk
    have : a ∈ d.args.filter (fun a => a.kind = .indexAttr) :=
      List.mem_filter.mpr ⟨ha, by simp [hk]⟩
    simp [hindex] at this
  simp [structuredReason, hcarried, hnone]

/-- Captured generated index-attribute slots dissolve their
declaration-axis reason component. -/
theorem structuredReason_of_index_slots_captured
    {raw : RawOpDecl} {d : Linalg.DeclSemantics}
    (hcarried : raw.structured = some d)
    (hcaptured : ∀ a ∈ d.args, a.kind = .indexAttr →
      indexAttrSlotCaptured raw a = true) :
    structuredReason raw = [] := by
  have hnone : d.args.filter
      (fun a => a.kind = .indexAttr &&
        !indexAttrSlotCaptured raw a) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨hk, hnot⟩
    simp [hcaptured a ha hk] at hnot
  simp [structuredReason, hcarried, hnone]

/-- An uncaptured generated index-attribute slot stays a named
declaration-axis reason, never a silent drop. -/
theorem structuredReason_index_slot_uncaptured
    {raw : RawOpDecl} {d : Linalg.DeclSemantics}
    {arg : Linalg.DeclArg}
    (hcarried : raw.structured = some d)
    (hmem : arg ∈ d.args) (hkind : arg.kind = .indexAttr)
    (huncaptured : indexAttrSlotCaptured raw arg = false) :
    s!"structured-index-attr-slot:{arg.name}" ∈
      structuredReason raw := by
  simp only [structuredReason, hcarried]
  apply List.mem_append_right
  apply List.mem_map.mpr
  exact ⟨arg, List.mem_filter.mpr
    ⟨hmem, by simp [hkind, huncaptured]⟩, rfl⟩

/-- The captured destination-style init slot, when it names exactly
one declared operand slot. A captured name matching no slot or
several is not evidence and supplies nothing. -/
def dpsInitSlotOf (raw : RawOpDecl) : Option String :=
  match raw.dpsInitSlot with
  | some name =>
      if (raw.operands.filter (fun s => s.name = name)).length = 1
      then some name else none
  | none => none

/-- Downgrade reasons for a raw declaration against the registries.
Unqualified exact classification is defined as this list being empty,
so every reason source must appear here. -/
def interpretReasons (reg : TraitRegistry) (ireg : InterfaceRegistry)
    (raw : RawOpDecl) : List String :=
  let compiled := compileTraits reg ireg raw.traits
  (compileSlots .operand raw.operands).2 ++
    (compileSlots .result raw.results).2 ++
    (compileAttrs raw.attributes).2.2 ++
    (compileRegionSlots (regionKindEvidence raw compiled) raw.regions).2 ++
    (compileSuccessorSlots raw.successors).2 ++
    (if raw.regions.isEmpty ∨ regionKindEvidence raw compiled ≠ .unknown
     then []
     else if compiled.regionKinds.isEmpty then
       raw.regions.map (fun r => s!"region-kind-unregistered:{r.name}")
     else ["region-kind-conflict"]) ++
    compiled.reasons ++
    (raw.hooks.filter (fun h =>
      !(verifierHookModeled raw.dialect raw.mnemonic h) &&
      !((h = "extraClassDeclaration" &&
          raw.extraClassDeclaration.isSome) ||
        (h = "extraClassDefinition" &&
          raw.extraClassDefinition.isSome)))).map
      (fun h => s!"hook:{h}") ++
    (match raw.extraClassDeclaration with
     | some text => [extraClassAuditReason "extraClassDeclaration" text]
     | none => []) ++
    (match raw.extraClassDefinition with
     | some text => [extraClassAuditReason "extraClassDefinition" text]
     | none => []) ++
    (raw.decorators.filterMap (fun
      | .unresolved name => some s!"decorator-unresolved:{name}"
      | .effect _ => none)) ++
    structuredReason raw ++
    (match raw.dpsInitSlot with
     | some name =>
         if dpsInitSlotOf raw = some name then []
         else [s!"dps-init-slot-unresolved:{name}"]
     | none => []) ++
    (match raw.assemblyFormat with
     | some format =>
         if (format.splitOn "custom<").length > 1
         then ["hook:assemblyFormat-custom"] else []
     | none => [])

/- A captured declarative assembly format is declaration data and
records no downgrade reason; a custom directive names a C++
parser/printer body and downgrades on the body axis. -/
example :
    let raw : RawOpDecl :=
      { dialect := "example", mnemonic := "op"
        operands := [], results := [], attributes := []
        regions := [], successors := [], traits := [], hooks := []
        provenance := "example"
        assemblyFormat := some "`(` $input `)` attr-dict" }
    interpretReasons coreTraitRegistry coreInterfaceRegistry raw = [] := by
  native_decide

example :
    let raw : RawOpDecl :=
      { dialect := "example", mnemonic := "op"
        operands := [], results := [], attributes := []
        regions := [], successors := [], traits := [], hooks := []
        provenance := "example"
        assemblyFormat := some "custom<SomeParser>($input)" }
    interpretReasons coreTraitRegistry coreInterfaceRegistry raw =
      ["hook:assemblyFormat-custom"] := by
  native_decide

/- Captured extra-class text is audited: accessor-only text is a
non-WF body reason, a declared verifier blocks by name, and
uncaptured text keeps the generic WF-blocking hook reason. -/
example :
    let raw : RawOpDecl :=
      { dialect := "example", mnemonic := "op"
        operands := [], results := [], attributes := []
        regions := [], successors := [], traits := []
        hooks := ["extraClassDeclaration"]
        provenance := "example"
        extraClassDeclaration :=
          some "Value getViewSource() { return getSource(); }" }
    interpretReasons coreTraitRegistry coreInterfaceRegistry raw =
      ["hook:extraClassDeclaration:audited-nonwf"] := by
  native_decide

example :
    let raw : RawOpDecl :=
      { dialect := "example", mnemonic := "op"
        operands := [], results := [], attributes := []
        regions := [], successors := [], traits := []
        hooks := ["extraClassDeclaration"]
        provenance := "example"
        extraClassDeclaration := some "LogicalResult verify();" }
    interpretReasons coreTraitRegistry coreInterfaceRegistry raw =
      ["hook:extraClassDeclaration:wf:verify"] := by
  native_decide

example :
    let raw : RawOpDecl :=
      { dialect := "example", mnemonic := "op"
        operands := [], results := [], attributes := []
        regions := [], successors := [], traits := []
        hooks := ["extraClassDeclaration"]
        provenance := "example" }
    interpretReasons coreTraitRegistry coreInterfaceRegistry raw =
      ["hook:extraClassDeclaration"] := by
  native_decide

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
   "Elementwise", "Terminator", "NoTerminator", "ReturnLike",
   "AffineScope", "AutomaticAllocationScope"]


/-- Recorded absence of obligation traits. Trait presence is fixed
by the generated operation definition, whose trait list is the ODS
trait list with dependent traits included; hooks and external
interface registration do not supply trait markings. So when
ingestion captured that list completely over closed channels, an
obligation trait with no recorded claim is absent, not unknown —
regardless of body-axis reasons, which record unmodeled bodies, not
uncaptured markings. Otherwise absence stays unrecorded and
therefore unknown. -/
def absenceClaims (raw : RawOpDecl)
    (summary : MechanismSummary) : List TraitClaim :=
  if raw.traitsComplete && traitChannelsClosed raw.traits then
    (obligationTraitNames.filter (fun name =>
      !(summary.traits.any (fun t => decide (t.id = ⟨"ods", name⟩))))).map
      (fun name => ⟨⟨"ods", name⟩, .reject, "ODS trait list absence"⟩)
  else []

/-- Interpret a raw op declaration against the contract registries.
Returns the declaration and its mechanism summary: the schema formula
conjoins predicate-trait predicates, while trait and interface claims,
effects, and speculatability land in the summary, keeping their
exactness separate. Region kind comes from declaration evidence
(`regionKindEvidence`); without it, it is `unknown` with a named
reason. Exactness is two-axis over the recorded reasons; unqualified
`exact` holds exactly when no reason was recorded. -/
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
  let regionKind := regionKindEvidence raw compiled
  let (regions, _) := compileRegionSlots regionKind raw.regions
  let (successors, _) := compileSuccessorSlots raw.successors
  let reasons := interpretReasons reg ireg raw
  ({ id := ⟨raw.dialect, raw.mnemonic⟩
     schema := ⟨operands, results, properties, inherentAttrs, regions,
       successors, compiled.formula⟩
     provenance := raw.provenance
     exactness := exactnessOfReasons reasons
     structured := raw.structured
     dpsInitSlot := dpsInitSlotOf raw
     cppClassName := raw.cppClassName },
   { compiled.summary with
     interfaces := compiled.summary.interfaces ++
       regionKindAbsenceClaim raw compiled ++
       destinationStyleAbsenceClaim raw compiled
     traits := compiled.summary.traits ++
       absenceClaims raw compiled.summary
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

/-- Captured structured semantics is carried into the kernel
declaration unchanged; interpretation does not drop it. -/
theorem interpret_structured (reg : TraitRegistry)
    (ireg : InterfaceRegistry) (raw : RawOpDecl) :
    (interpret reg ireg raw).1.structured = raw.structured := rfl

/-- Declared structured semantics that was not captured is a named
declaration-axis reason, never a silent drop. -/
theorem interpretReasons_structured_missing
    (reg : TraitRegistry) (ireg : InterfaceRegistry)
    {raw : RawOpDecl} (hdecl : raw.structuredDeclared = true)
    (hmissing : raw.structured = none) :
    "structured-op-semantics:indexing-maps-iterator-types-assignments"
      ∈ interpretReasons reg ireg raw := by
  unfold interpretReasons
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  simp [structuredReason, hdecl, hmissing]

/-- Captured structured semantics dissolves that reason component:
the data is in the declaration, so the declaration axis no longer
records its loss. Body-axis reasons are unaffected. -/
theorem interpretReasons_structured_carried
    {raw : RawOpDecl} {d : Linalg.DeclSemantics}
    (hcarried : raw.structured = some d)
    (hindex : d.args.filter (fun a => a.kind = .indexAttr) = []) :
    structuredReason raw = [] :=
  structuredReason_of_carried hcarried hindex

/-- A compiled predicate with no downgrade reason contains no opaque
leaf. Exactness cannot be claimed over an opaque boundary. -/
theorem compilePredWith_opaqueFree_of_no_reasons
    {subs : List LeafRewrite} {owner : String} {dep : DepScope}
    {p : RawPred} (h : (compilePredWith subs owner dep p).2 = []) :
    (compilePredWith subs owner dep p).1.opaqueFree = true := by
  induction p generalizing subs with
  | cPred code =>
      simp only [compilePredWith, List.foldl_reverse] at h ⊢
      generalize List.foldr (fun x y => x.apply y) code subs =
        rewritten at h ⊢
      by_cases ht : rewritten = "true" ∨ rewritten = "(true)"
      · rw [if_pos ht]; rfl
      · rw [if_neg ht] at h ⊢
        by_cases hf : rewritten = "false" ∨ rewritten = "(false)"
        · rw [if_pos hf]; rfl
        · rw [if_neg hf] at h ⊢
          by_cases hk : rewritten =
              "::llvm::isa<::mlir::TokenType>($_self)" ∨
              rewritten =
              "(::llvm::isa<::mlir::TokenType>($_self))"
          · rw [if_pos hk]; rfl
          · rw [if_neg hk] at h ⊢
            cases hp : parseTermPredFormula rewritten with
            | none => simp [hp] at h
            | some formula =>
                have := parseTermPredFormula_opaqueFree hp
                simp [hp, this]
  | and lhs rhs ihl ihr =>
      simp only [compilePredWith] at h ⊢
      have h' := List.append_eq_nil_iff.mp h
      simp [Formula.opaqueFree, ihl h'.1, ihr h'.2]
  | or lhs rhs ihl ihr =>
      simp only [compilePredWith] at h ⊢
      have h' := List.append_eq_nil_iff.mp h
      simp [Formula.opaqueFree, ihl h'.1, ihr h'.2]
  | neg child ih =>
      simp only [compilePredWith] at h ⊢
      simp [Formula.opaqueFree, ih h]
  | substLeaves pattern replacement child ih =>
      simp only [compilePredWith] at h ⊢
      by_cases he : pattern.isEmpty
      · simp [he] at h
      · simp only [he, Bool.false_eq_true, ite_false] at h ⊢
        exact ih h
  | concat pre suf child ih =>
      simp only [compilePredWith] at h ⊢
      exact ih h

theorem compilePred_opaqueFree_of_no_reasons {owner : String} {dep : DepScope}
    {p : RawPred} (h : (compilePred owner dep p).2 = []) :
    (compilePred owner dep p).1.opaqueFree = true :=
  compilePredWith_opaqueFree_of_no_reasons h

/-- Exact classification means the full reason list is empty: every
reason source, region and successor constraints included, contributed
nothing. -/
theorem interpret_exact_reasons {reg : TraitRegistry}
    {ireg : InterfaceRegistry} {raw : RawOpDecl}
    (h : (interpret reg ireg raw).1.importClass = .exact) :
    interpretReasons reg ireg raw = [] := by
  unfold Declaration.importClass Exactness.importClass at h
  split at h
  · rename_i hexact
    exact exactnessOfReasons_isExact_iff.mp hexact
  · simp at h

/-- Exact classification implies every present hook is accounted
for: a modeled verifier hook, or captured extra-class text whose
audit reason is itself absent only when no such text was captured.
An unmodeled, uncaptured hook records a reason, and exact requires
the reason list to be empty. -/
theorem interpret_exact_hooks_accounted {reg : TraitRegistry}
    {ireg : InterfaceRegistry} {raw : RawOpDecl}
    (h : (interpret reg ireg raw).1.importClass = .exact)
    {hook : String} (hhook : hook ∈ raw.hooks) :
    verifierHookModeled raw.dialect raw.mnemonic hook = true ∨
      (hook = "extraClassDeclaration" &&
        raw.extraClassDeclaration.isSome) ||
      (hook = "extraClassDefinition" &&
        raw.extraClassDefinition.isSome) := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hmodeled, hcap⟩ := hcon
  have hmem : s!"hook:{hook}" ∈ interpretReasons reg ireg raw := by
    have hfilter : hook ∈ raw.hooks.filter (fun h =>
        !(verifierHookModeled raw.dialect raw.mnemonic h) &&
        !((h = "extraClassDeclaration" &&
            raw.extraClassDeclaration.isSome) ||
          (h = "extraClassDefinition" &&
            raw.extraClassDefinition.isSome))) :=
      List.mem_filter.mpr ⟨hhook, by
        simp only [Bool.and_eq_true, Bool.not_eq_true]
        exact ⟨by simpa using hmodeled, by simp [hcap]⟩⟩
    unfold interpretReasons
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _
        (List.mem_map.mpr ⟨hook, hfilter, rfl⟩)))))))
  exact List.ne_nil_of_mem hmem (interpret_exact_reasons h)

/-- A compiled constraint with no downgrade reason contains no opaque
leaf, for every slot kind. -/
theorem compileConstraint_opaqueFree_of_no_reasons {dep : DepScope}
    {slotName : String} {constraint : RawConstraint}
    (h : (compileConstraint dep slotName constraint).2 = []) :
    (compileConstraint dep slotName constraint).1.opaqueFree = true := by
  exact compilePred_opaqueFree_of_no_reasons h

/-- Region-constraint reasons reach the declaration reason list: an
uncompiled region predicate cannot be silently dropped on the way to
classification. -/
theorem interpretReasons_region_constraint_mem {reg : TraitRegistry}
    {ireg : InterfaceRegistry} {raw : RawOpDecl} {reason : String}
    (h : reason ∈ (compileRegionSlots
      (regionKindEvidence raw (compileTraits reg ireg raw.traits))
      raw.regions).2) :
    reason ∈ interpretReasons reg ireg raw := by
  unfold interpretReasons
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))))))))

/-- Successor-constraint reasons likewise reach the declaration reason
list. -/
theorem interpretReasons_successor_constraint_mem {reg : TraitRegistry}
    {ireg : InterfaceRegistry} {raw : RawOpDecl} {reason : String}
    (h : reason ∈ (compileSuccessorSlots raw.successors).2) :
    reason ∈ interpretReasons reg ireg raw := by
  unfold interpretReasons
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))))))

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
      (regionKindEvidence raw (compileTraits reg ireg raw.traits))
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
    unfold interpretReasons
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (compileAttrs_default_reason_mem ha hsome))))))))))))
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
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_filterMap.mpr
    ⟨RawDecorator.unresolved name, h, rfl⟩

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
      ≠ [] := by decide

/-- A segment-size trait generates its inherent attribute slot in the
interpreted schema, so carrying `operandSegmentSizes` is declared
presence, not an undeclared attribute. -/
example :
    "operandSegmentSizes" ∈
      ((interpret coreTraitRegistry coreInterfaceRegistry
        ⟨"example", "op", [], [], [], [], [],
          [.native "AttrSizedOperandSegments"], [], "example", [],
          false, false, none, none, none, none, none, none⟩).1.schema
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
#print axioms interpret_exact_hooks_accounted
#print axioms compileAttrs_default_reason_mem
#print axioms interpret_exact_no_attr_default
#print axioms compileRegionSlot_sized
/-- Incomplete trait capture records no trait absence: absence is
not borrowed from an uncaptured trait list. -/
theorem absenceClaims_of_incomplete {raw : RawOpDecl}
    {summary : MechanismSummary}
    (h : raw.traitsComplete = false) :
    absenceClaims raw summary = [] := by
  simp [absenceClaims, h]

/-- An unclassified trait channel records no trait absence. -/
theorem absenceClaims_of_open {raw : RawOpDecl}
    {summary : MechanismSummary}
    (h : traitChannelsClosed raw.traits = false) :
    absenceClaims raw summary = [] := by
  simp [absenceClaims, h]

/-- Complete capture over closed trait channels records an
obligation trait with no claim as absent. -/
theorem absenceClaims_mem {raw : RawOpDecl} {summary : MechanismSummary}
    {name : String} (hcomplete : raw.traitsComplete = true)
    (hclosed : traitChannelsClosed raw.traits = true)
    (hname : name ∈ obligationTraitNames)
    (hclaim : ∀ t ∈ summary.traits, t.id ≠ ⟨"ods", name⟩) :
    ⟨⟨"ods", name⟩, .reject, "ODS trait list absence"⟩ ∈
      absenceClaims raw summary := by
  simp only [absenceClaims, hcomplete, hclosed, Bool.true_and, if_true]
  apply List.mem_map.mpr
  refine ⟨name, List.mem_filter.mpr ⟨hname, ?_⟩, rfl⟩
  simp [List.any_eq_false]
  exact hclaim


/-- A dependent trait is present by declaration, and complete trait
capture records obligation-trait absence even when a hook leaves the
body axis unmodeled: the hook does not supply trait markings. -/
example :
    let raw : RawOpDecl :=
      { dialect := "example", mnemonic := "op"
        operands := [], results := [], attributes := []
        regions := [], successors := []
        traits := [.withDependents
          (.interfaceTrait ⟨.op, ⟨"mlir", "DataLayoutOpInterface"⟩⟩
            true false)
          [.native "IsolatedFromAbove"]]
        hooks := ["hasVerifier"], provenance := "example"
        traitsComplete := true }
    let summary := (interpret coreTraitRegistry coreInterfaceRegistry raw).2
    summary.traitVerdict ⟨"ods", "IsolatedFromAbove"⟩ = .accept ∧
      summary.traitVerdict ⟨"ods", "Terminator"⟩ = .reject := by
  simp only [interpret, compileTraits, compileTrait,
    compileTrait.compileContract, TraitRegistry.lookup,
    InterfaceRegistry.lookup, coreTraitRegistry, coreInterfaceRegistry,
    List.foldl, TraitCompilation.append, TraitCompilation.empty,
    TraitCompilation.summary, absenceClaims, traitChannelsClosed,
    traitClosed, obligationTraitNames, MechanismSummary.traitVerdict,
    Verdict.consensus]
  decide

#print axioms declarationContextOf_mem
#print axioms absenceClaims_mem
#print axioms absenceClaims_of_incomplete

end Essence
