import Essence.Conformance
import Essence.Interpret

/-!
# Type and attribute declaration interpretation

ODS `TypeDef` / `AttrDef` declarations compile to term-constructor
declarations: a dialect-qualified identity, a term sort, and declared
parameters with sort discipline. This is the registry validation that
`Essence/Term.lean` deliberately leaves to the declaration environment:
whether a constructor is declared, and with what parameter sorts.

Parameter sorts come from the ODS parameter's C++ type string
(`AttrOrTypeParameter.cppType`, `AttrTypeBase.td`). Only a small,
explicit vocabulary compiles to kernel sorts — MLIR `Type` / `Attribute`
terms, fixed-width integers, `bool`, strings, and `ArrayRef` /
`SmallVector` / `std::vector` lists thereof. Every other C++ type
(enum classes, `APInt` / `APFloat` with their width semantics, dialect
C++ classes, affine objects) is an opaque parameter sort carrying the
verbatim string and a named downgrade reason; it is never guessed into
a kernel sort. Parameter defaults are unvalidated C++ expressions, and
parameter allocator/comparator/parser/printer code is a hook: both
downgrade, as attribute defaults and op hooks do.

Traits in type/attribute position have no registered contract registry
yet, so native, parameterized, and generator-internal traits downgrade
by name and declared interfaces downgrade as unregistered contracts;
predicate traits compile their predicate tree. `exact` holds only when
the reason list is empty, the same standard as op interpretation.

Enum declarations (`EnumInfo`, `EnumAttr.td`) are fully structured —
symbol, value, string form, and width per case — and compile to enum
declaration data. An enum is not itself a term constructor; the
attribute constructor that carries it is a separate `AttrDef`.
-/

namespace Essence

/-- Sort discipline of a declared term-constructor parameter. `opaqueCpp`
carries the verbatim ODS C++ type string for parameters the kernel sort
vocabulary does not cover. -/
inductive ParamSort where
  | typeTerm
  | attrTerm
  | integer
  | boolean
  | string
  | listOf (elem : ParamSort)
  | opaqueCpp (cppType : String)
deriving DecidableEq, Repr

/-- Whether a parameter sort is kernel-exact. A list of opaque elements
is opaque: exactness does not borrow through the list constructor. -/
def ParamSort.isExact : ParamSort → Bool
  | .opaqueCpp _ => false
  | .listOf elem => elem.isExact
  | _ => true

/-- Classify an ODS parameter C++ type string into a kernel sort. The
vocabulary is explicit and small; anything outside it is opaque with
the string preserved. `ArrayRef` / `SmallVector` / `std::vector`
wrappers recurse, bounded by fuel so recognition is kernel-reducible. -/
def classifyCppType : Nat → String → ParamSort
  | 0, cpp => .opaqueCpp cpp
  | fuel + 1, cpp =>
      match cpp with
      | "Type" | "::mlir::Type" | "mlir::Type" => .typeTerm
      | "Attribute" | "::mlir::Attribute" | "mlir::Attribute" => .attrTerm
      | "bool" => .boolean
      | "::llvm::StringRef" | "StringRef" | "std::string" => .string
      | "int" | "unsigned" | "int8_t" | "int16_t" | "int32_t" | "int64_t"
      | "uint8_t" | "uint16_t" | "uint32_t" | "uint64_t" => .integer
      | "::llvm::APInt" => .opaqueCpp cpp
      | _ =>
          -- Character-list matching, so recognition is
          -- kernel-reducible and examples check by computation.
          let wrappers := ["::llvm::ArrayRef<", "ArrayRef<",
            "::llvm::SmallVector<", "SmallVector<", "std::vector<"]
          match wrappers.find?
              (fun w => w.toList.isPrefixOf cpp.toList) with
          | some w =>
              if cpp.toList.getLast? = some '>' then
                .listOf (classifyCppType fuel (String.ofList
                  ((cpp.toList.drop w.toList.length).dropLast)))
              else .opaqueCpp cpp
          | none => .opaqueCpp cpp

/-- Integer parameter types compile to the integer sort; the `APInt`
case above is deliberately opaque because its width semantics are not
the kernel integer sort. -/
def classifyParamType (cpp : String) : ParamSort :=
  match cpp with
  | "int" | "unsigned" | "int8_t" | "int16_t" | "int32_t" | "int64_t"
  | "uint8_t" | "uint16_t" | "uint32_t" | "uint64_t" => .integer
  | _ => classifyCppType 8 cpp

/-- Raw declared parameter of a type/attribute definition: name, ODS
C++ type string, optional default expression, and hook existence
(allocator / comparator / parser / printer code). Hook contents are
unreachable; existence alone downgrades. -/
structure RawTermParam where
  name : String
  cppType : String
  defaultValue : Option String
  hooks : List String
deriving Repr

/-- A compiled term-constructor parameter. -/
structure TermParam where
  name : String
  sort : ParamSort
  defaultValue : Option String
deriving Repr

/-- Raw type/attribute declaration as emitted by ingestion. Identity is
the dialect and mnemonic of the `typeName` / `attrName` field; the C++
class name is recorded but is not identity. -/
structure RawTermDecl where
  sort : TermSort
  dialect : String
  mnemonic : String
  cppClassName : String
  baseCppClass : String
  params : List RawTermParam
  traits : List RawTrait
  hooks : List String
  provenance : String
deriving Repr

/-- A term-constructor declaration: identity, sort, parameter sorts, and
the predicate-trait formula. Mechanism claims from traits are not
fields here, for the same reason op schemas carry none. -/
structure TermDecl where
  id : CtorId
  sort : TermSort
  params : List TermParam
  formula : Formula
  provenance : String
  exactness : Exactness
deriving Repr

namespace TermDecl

/-- Derived single-axis classification; see `Exactness.importClass`. -/
def importClass (d : TermDecl) : ImportClass :=
  d.exactness.importClass

end TermDecl

/-- Compile one parameter. An opaque sort, a recorded default, and each
parameter hook record a named reason. -/
def compileTermParam (param : RawTermParam) : TermParam × List String :=
  let sort := classifyParamType param.cppType
  (⟨param.name, sort, param.defaultValue⟩,
   (if sort.isExact then []
    else [s!"parameter-sort-opaque:{param.name}:{param.cppType}"]) ++
   (if param.defaultValue.isSome then
      [s!"parameter-default-opaque:{param.name}"] else []) ++
   param.hooks.map (fun h => s!"parameter-hook:{param.name}:{h}"))

/-- Compile one trait in type/attribute position. No contract registry
covers these traits yet, so native and interface claims downgrade by
name; predicate traits compile their predicate, trait lists recurse. -/
def compileTermTrait : RawTrait → Formula × List String
  | .native name => (.top, [s!"native-trait-contract:{name}"])
  | .paramNative name params =>
      (.top, [s!"param-native-trait-contract:{name}<{params}>"])
  | .genInternal name => (.top, [s!"gen-internal-trait-contract:{name}"])
  | .pred name pred => compilePred name .wholeTerm pred
  | .traitList _ members =>
      members.foldl (fun acc t =>
        let (f, rs) := compileTermTrait t
        (.and acc.1 f, acc.2 ++ rs)) (.top, [])
  | .staticEffects name _ => (.top, [s!"unclassified-trait:{name}"])
  | .interfaceTrait id hasVerify extraClassOf =>
      (.top,
       [s!"interface-contract-unregistered:{id.id.name}"] ++
       (if hasVerify then [s!"interface-verify-opaque:{id.id.name}"]
        else []) ++
       (if extraClassOf then
          [s!"interface-membership-conditional:{id.id.name}"] else []))
  | .other name => (.top, [s!"unclassified-trait:{name}"])
  | .withDependents trait dependents =>
      dependents.foldl (fun acc t =>
        let (f, rs) := compileTermTrait t
        (.and acc.1 f, acc.2 ++ rs)) (compileTermTrait trait)

/-- Downgrade reasons for a raw term declaration. Exact classification
is defined as this list being empty, so every reason source must appear
here: unresolved identity, a non-`Type`/`Attribute` C++ base class
(whose semantics the kernel does not model), parameter sorts, defaults
and hooks, traits, and declaration hooks. -/
def termDeclReasons (raw : RawTermDecl) : List String :=
  (if raw.dialect.isEmpty || raw.mnemonic.isEmpty then
     ["identity-not-dialect-qualified"] else []) ++
  (if raw.baseCppClass == "::mlir::Type" ||
      raw.baseCppClass == "::mlir::Attribute" then []
   else [s!"base-class-opaque:{raw.baseCppClass}"]) ++
  (raw.params.map compileTermParam).flatMap Prod.snd ++
  (raw.traits.map compileTermTrait).flatMap Prod.snd ++
  raw.hooks.map (fun h => s!"hook:{h}")

/-- Interpret a raw type/attribute declaration. Exactness is two-axis
over the recorded reasons. -/
def interpretTermDecl (raw : RawTermDecl) : TermDecl :=
  let reasons := termDeclReasons raw
  { id := ⟨raw.dialect, raw.mnemonic⟩
    sort := raw.sort
    params := (raw.params.map compileTermParam).map Prod.fst
    formula := (raw.traits.map compileTermTrait).foldl
      (fun acc fr => .and acc fr.1) .top
    provenance := raw.provenance
    exactness := exactnessOfReasons reasons }

/-- Exact classification means the full reason list is empty. -/
theorem interpretTermDecl_exact_reasons {raw : RawTermDecl}
    (h : (interpretTermDecl raw).importClass = .exact) :
    termDeclReasons raw = [] := by
  unfold TermDecl.importClass Exactness.importClass at h
  split at h
  · rename_i hexact
    exact exactnessOfReasons_isExact_iff.mp hexact
  · simp at h

/-- Exact classification implies every parameter sort is kernel-exact:
an opaque C++ parameter cannot hide inside an exact declaration. -/
theorem interpretTermDecl_exact_params {raw : RawTermDecl}
    (h : (interpretTermDecl raw).importClass = .exact)
    {param : RawTermParam} (hm : param ∈ raw.params) :
    (classifyParamType param.cppType).isExact = true := by
  by_contra hne
  have hreason :
      s!"parameter-sort-opaque:{param.name}:{param.cppType}" ∈
        termDeclReasons raw := by
    unfold termDeclReasons
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    exact ⟨compileTermParam param, List.mem_map.mpr ⟨param, hm, rfl⟩,
      by simp [compileTermParam, hne]⟩
  rw [interpretTermDecl_exact_reasons h] at hreason
  simp at hreason

/-- Exact classification implies no declaration hook was present. -/
theorem interpretTermDecl_exact_no_hooks {raw : RawTermDecl}
    (h : (interpretTermDecl raw).importClass = .exact) :
    raw.hooks = [] := by
  by_contra hne
  obtain ⟨hook, hhook⟩ := List.exists_mem_of_ne_nil _ hne
  have hreason : s!"hook:{hook}" ∈ termDeclReasons raw := by
    unfold termDeclReasons
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨hook, hhook, rfl⟩
  rw [interpretTermDecl_exact_reasons h] at hreason
  simp at hreason

/-- Term-constructor registry: the environment against which constructor
identity and parameter sorts are resolved. Membership is an environment
fact, not a property of a name. -/
structure TermRegistry where
  decls : List TermDecl
deriving Repr

namespace TermRegistry

def lookup (reg : TermRegistry) (sort : TermSort) (id : CtorId) :
    Option TermDecl :=
  reg.decls.find? (fun d => d.sort == sort && d.id == id)

theorem lookup_sound {reg : TermRegistry} {sort : TermSort} {id : CtorId}
    {d : TermDecl} (h : reg.lookup sort id = some d) :
    d.sort = sort ∧ d.id = id ∧ d ∈ reg.decls := by
  unfold lookup at h
  have hsome := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at hsome
  exact ⟨hsome.1, hsome.2, List.mem_of_find?_eq_some h⟩

/-- Duplicate constructor identity is a registry defect, rejected
rather than resolved by first match. -/
def verdict (reg : TermRegistry) : Verdict :=
  if (reg.decls.map (fun d => (d.sort, d.id))).Nodup then .accept
  else .reject

end TermRegistry

mutual

/-- Parameter conformance of one actual term against a declared
parameter sort. A list parameter is `unknown`: the kernel term language
has no list form yet, so conformance cannot be decided, only recorded.
An opaque parameter sort is likewise `unknown`, never accept. -/
def paramVerdict (reg : TermRegistry) : Nat → ParamSort → Term → Verdict
  | _, .integer, .int _ => .accept
  | _, .integer, .var _ => .unknown
  | _, .integer, _ => .reject
  | _, .boolean, .int n => if n = 0 || n = 1 then .accept else .reject
  | _, .boolean, .var _ => .unknown
  | _, .boolean, _ => .reject
  | _, .string, .str _ => .accept
  | _, .string, .var _ => .unknown
  | _, .string, _ => .reject
  | fuel, .typeTerm, term => termVerdict reg fuel .type term
  | fuel, .attrTerm, term => termVerdict reg fuel .attr term
  | _, .listOf _, _ => .unknown
  | _, .opaqueCpp _, _ => .unknown

/-- Constructor conformance: the constructor must be declared in the
registry at the expected sort, with matching parameter count and
per-parameter sort conformance. An undeclared constructor is `unknown`
— unregistered is not illegal — while a count mismatch against a
declared constructor rejects. Fuel exhaustion is `unknown`. -/
def termVerdict (reg : TermRegistry) : Nat → TermSort → Term → Verdict
  | 0, _, _ => .unknown
  | _ + 1, _, .var _ => .unknown
  | _ + 1, _, .int _ => .reject
  | _ + 1, _, .str _ => .reject
  | fuel + 1, expected, .ctor sort id params =>
      if sort != expected then .reject
      else match reg.lookup sort id with
        | none => .unknown
        | some decl =>
            if params.length != decl.params.length then .reject
            else allVerdict ((decl.params.zip params).map
              (fun (declared, actual) =>
                paramVerdict reg fuel declared.sort actual))

end

/-- An undeclared constructor judges `unknown`, never accept or reject. -/
theorem termVerdict_undeclared_unknown {reg : TermRegistry} {fuel : Nat}
    {sort : TermSort} {id : CtorId} {params : List Term}
    (h : reg.lookup sort id = none) :
    termVerdict reg (fuel + 1) sort (.ctor sort id params) = .unknown := by
  simp [termVerdict, h]

/-- Accepted constructor conformance implies the constructor is
declared with matching parameter count. -/
theorem termVerdict_accept_declared {reg : TermRegistry} {fuel : Nat}
    {sort : TermSort} {id : CtorId} {params : List Term}
    (h : termVerdict reg (fuel + 1) sort (.ctor sort id params)
      = .accept) :
    ∃ decl, reg.lookup sort id = some decl ∧
      params.length = decl.params.length := by
  unfold termVerdict at h
  simp only [bne_self_eq_false, Bool.false_eq_true, ite_false] at h
  cases hlookup : reg.lookup sort id with
  | none => simp [hlookup] at h
  | some decl =>
      rw [hlookup] at h
      by_cases hlen : params.length != decl.params.length
      · simp [hlen] at h
      · exact ⟨decl, rfl, by simpa using hlen⟩

/-- One enum case: C++ symbol, discriminator value, string form, and
width (`EnumCase` in `EnumAttr.td`). -/
structure EnumCaseDecl where
  symbol : String
  value : Int
  str : String
  width : Nat
deriving DecidableEq, Repr

/-- Raw enum declaration as emitted by ingestion. `bitEnum` records the
bit-enum family, whose cases are bit masks rather than discriminators. -/
structure RawEnumDecl where
  name : String
  cppNamespace : String
  bitwidth : Nat
  bitEnum : Bool
  cases : List EnumCaseDecl
  hooks : List String
  provenance : String
deriving Repr

/-- A compiled enum declaration. -/
structure EnumDecl where
  name : String
  cppNamespace : String
  bitwidth : Nat
  bitEnum : Bool
  cases : List EnumCaseDecl
  provenance : String
  exactness : Exactness
deriving Repr

namespace EnumDecl

/-- Derived single-axis classification; see `Exactness.importClass`. -/
def importClass (d : EnumDecl) : ImportClass :=
  d.exactness.importClass

end EnumDecl

/-- Downgrade reasons for a raw enum declaration: hooks (parser/printer
code on the `EnumAttrInfo` form), an empty case list, duplicate symbols
or string forms, and case widths disagreeing with the declared
bitwidth. Duplicate values are not a reason: bit-enum groups alias
values by design, and discriminator uniqueness is a C++-side claim the
declaration alone does not settle. -/
def enumDeclReasons (raw : RawEnumDecl) : List String :=
  raw.hooks.map (fun h => s!"hook:{h}") ++
  (if raw.cases.isEmpty then ["enum-no-cases"] else []) ++
  (if (raw.cases.map EnumCaseDecl.symbol).Nodup then []
   else ["enum-duplicate-symbol"]) ++
  (if (raw.cases.map EnumCaseDecl.str).Nodup then []
   else ["enum-duplicate-string-form"]) ++
  (if raw.cases.all (fun c => c.width == raw.bitwidth) then []
   else ["enum-case-width-mismatch"])

def interpretEnumDecl (raw : RawEnumDecl) : EnumDecl :=
  let reasons := enumDeclReasons raw
  { name := raw.name
    cppNamespace := raw.cppNamespace
    bitwidth := raw.bitwidth
    bitEnum := raw.bitEnum
    cases := raw.cases
    provenance := raw.provenance
    exactness := exactnessOfReasons reasons }

theorem interpretEnumDecl_exact_reasons {raw : RawEnumDecl}
    (h : (interpretEnumDecl raw).importClass = .exact) :
    enumDeclReasons raw = [] := by
  unfold EnumDecl.importClass Exactness.importClass at h
  split at h
  · rename_i hexact
    exact exactnessOfReasons_isExact_iff.mp hexact
  · simp at h

/-! Specification examples. -/

/-- A parameterless type with no traits or hooks is exact. -/
example :
    (interpretTermDecl
      { sort := .type, dialect := "builtin", mnemonic := "none"
        cppClassName := "NoneType", baseCppClass := "::mlir::Type"
        params := [], traits := [], hooks := []
        provenance := "example" }).importClass = .exact := by
  decide +kernel

/-- An integer-width parameter compiles to the integer sort; an
`APInt` parameter stays opaque and downgrades. -/
example :
    classifyParamType "unsigned" = .integer ∧
    classifyParamType "::llvm::ArrayRef<int64_t>"
      = .listOf .integer ∧
    (classifyParamType "::llvm::APInt").isExact = false := by
  decide +kernel

example :
    (interpretTermDecl
      { sort := .attr, dialect := "example", mnemonic := "value"
        cppClassName := "ValueAttr", baseCppClass := "::mlir::Attribute"
        params := [⟨"value", "::llvm::APInt", none, []⟩]
        traits := [], hooks := [], provenance := "example" }
      ).importClass ≠ .exact := by
  decide +kernel

/-- A plain enum with structured cases is exact; a parser hook
downgrades it. -/
example :
    (interpretEnumDecl
      { name := "CmpPredicate", cppNamespace := "::mlir::arith"
        bitwidth := 64, bitEnum := false
        cases := [⟨"eq", 0, "eq", 64⟩, ⟨"ne", 1, "ne", 64⟩]
        hooks := [], provenance := "example" }).importClass = .exact ∧
    (interpretEnumDecl
      { name := "CmpPredicate", cppNamespace := "::mlir::arith"
        bitwidth := 64, bitEnum := false
        cases := [⟨"eq", 0, "eq", 64⟩]
        hooks := ["parameterParser"], provenance := "example" }
      ).importClass ≠ .exact := by
  decide +kernel

/-- Registry conformance: declared constructor with conforming
parameters accepts, count mismatch rejects, undeclared is unknown. -/
example :
    let reg : TermRegistry :=
      ⟨[interpretTermDecl
        { sort := .type, dialect := "builtin", mnemonic := "integer"
          cppClassName := "IntegerType", baseCppClass := "::mlir::Type"
          params := [⟨"width", "unsigned", none, []⟩]
          traits := [], hooks := [], provenance := "example" }]⟩
    termVerdict reg 4 .type
        (.ctor .type ⟨"builtin", "integer"⟩ [.int 32]) = .accept ∧
      termVerdict reg 4 .type
        (.ctor .type ⟨"builtin", "integer"⟩ []) = .reject ∧
      termVerdict reg 4 .type
        (.ctor .type ⟨"example", "widget"⟩ []) = .unknown := by
  simp [termVerdict, paramVerdict, TermRegistry.lookup,
    interpretTermDecl, compileTermParam, classifyParamType,
    allVerdict, Verdict.and]

#print axioms interpretTermDecl_exact_params
#print axioms interpretTermDecl_exact_no_hooks
#print axioms TermRegistry.lookup_sound
#print axioms termVerdict_undeclared_unknown
#print axioms termVerdict_accept_declared
#print axioms interpretEnumDecl_exact_reasons

end Essence
