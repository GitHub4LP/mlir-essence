import Essence.WellFormed
import Essence.Legality
import Essence.Interpret
import Essence.Symbol

/-!
# Generic-form exchange and elaboration

The generic form is the exchange standard (LangRef, Operations): an
operation identity, operands, typed results, attributes, successors, and
regions, without custom syntax. This module defines the raw exchange
data an importer produces and its elaboration into a kernel `Graph`.

Elaboration is accounting, not interpretation. What the exchange form
does not determine is recorded as a named `ExchangeUnknown`, never
guessed:

- a type or attribute value arrives as text and is parsed into a
  structured term by `parseType` / `parseAttrValue`; text outside the
  parsed grammar (affine objects, dense elements, dictionaries,
  locations, dialect parameter forms the grammar does not cover) keeps
  its structure unknown, encoded as a ground constructor whose identity
  is the text, so equality of texts is preserved and nothing more is
  claimed;
- properties are separated from the merged attribute dictionary by the
  generic form's `<{...}>` segment; the remaining attributes merge
  inherent and discardable storage. A declaration in the context
  separates the channels by declared storage — a declared inherent
  name is inherent wherever it arrives, a declared property name is a
  property, an undeclared name outside the property segment is
  discardable — while without a declaration, or where a name is
  declared in both channels, the channel stays unknown;
- a region kind is unknown unless declaration evidence supplies it:
  the declaration's region slots carry the kind a registered trait
  contract determined at interpretation (such as `HasOnlyGraphRegion`),
  or the importer recorded such evidence. Absence of evidence
  determines nothing, since an operation may implement
  `RegionKindInterface` in C++ without declaring it; recorded and
  declared kinds that disagree are unknown, never silently aligned;
- an operation with no declaration in the context, or whose
  declaration is not `exact`, is a named declaration-boundary unknown:
  its schema structure still judges conformance, but acceptance would
  borrow the opaque declaration boundary;
- successor operand pairing is segmented in the kernel from the
  declaration: a registered successor-operand contract states which
  declared operand slots forward to which successor slots, and the
  operand runs themselves are determined by the declared arities and
  segment-size attributes (`AttrSizedOperandSegments` and
  variadic-of-variadic segment attributes, `OpBase.td`). Which
  operands forward is interface behavior upstream
  (`BranchOpInterface.getSuccessorOperands`,
  `ControlFlowInterfaces.td`), not a consequence of the slot lists,
  so an operation without a registered contract keeps its pairing
  unknown rather than inheriting a trailing-operand convention;
- an operation name without a dialect qualifier is malformed exchange
  data, recorded rather than repaired.

The exchange verdict is three-valued. Definite identity-level
violations that elaboration preserves — duplicate definitions,
undefined uses, a successor naming a foreign block, residual
unrealized conversion casts — reject even beside exchange unknowns,
because they need no interpretation to see. An elaboration unknown
that could change what the graph is (unparsed structure, unseparated
channel, unpaired successor operands, malformed name) makes the
verdict `unknown`: the graph judgment is not authoritative over a
graph whose elaboration is incomplete in that way. Two unknown kinds
do not block a definite graph rejection. A declaration-boundary
unknown does not, since schema structure is exact whether or not the
declaration is. An unknown region kind does not either: every
kind-dependent component of the graph judgment (dominance, kind
agreement, graph-region shape) yields `unknown`, never `reject`,
under an unknown kind, so a rejection is carried by a
kind-independent component and resolving the kind cannot withdraw
it. Acceptance requires no unknown at all, so a missing or
non-`exact` declaration and an unknown region kind each block it by
name.

Symbol resolution and callable signature agreement are composed into
the exchange verdict as an environment judgment over the elaborated
graph: the module body is a symbol table (`SymbolTable` on
`builtin.module`, `BuiltinOps.td`), a symbol definition is an
operation whose declaration declares `sym_name` and whose instance
carries it as a string, and symbol references resolve against the
nearest enclosing table through `Essence.Symbol`. A table is
complete only when every operation in it has a declaration, so
absence from an incomplete table is unknown, not rejection. The
callable contract registered here is `func.func` / `func.call`
(`FuncOps.td`): the `function_type` signature must agree with the
body's entry arguments and `func.return` operands, and a call's
operand and result types must agree with the callee signature.
Other callable and symbol-table mechanisms keep their scope or
signature unknown rather than borrowing this contract.
-/

namespace Essence

namespace Exchange

/-- A named reason elaboration could not determine part of the graph.
Each constructor carries the operation or site it belongs to; an
unknown without identity would be a silent drop. -/
inductive Unknown where
  | typeStructure (site : String) (text : String)
  | attributeStructure (op : String) (name : String) (text : String)
  | attributeChannel (op : String) (name : String)
  | regionKind (op : String)
  | successorPairing (op : String)
  | malformedName (name : String)
  | declarationMissing (op : String)
  | declarationNotExact (op : String)
deriving DecidableEq, Repr

/-- Whether an unknown is a declaration-boundary unknown rather than
an elaboration unknown. The distinction decides what the graph
judgment may still conclude: definite violations reject beside a
declaration boundary, but nothing rejects or accepts beside an
incomplete elaboration. -/
def Unknown.isDeclarationBoundary : Unknown → Bool
  | .declarationMissing _ => true
  | .declarationNotExact _ => true
  | _ => false

/-- Whether an unknown blocks a definite graph rejection. Unknowns
that could change what the elaborated graph is block it; a
declaration boundary and an unknown region kind do not, for the
reasons stated in the module documentation. Every unknown blocks
acceptance regardless. -/
def Unknown.blocksDefiniteReject : Unknown → Bool
  | .declarationMissing _ => false
  | .declarationNotExact _ => false
  | .regionKind _ => false
  | _ => true

mutual

/-- Raw generic-form operation: identity as text, value identities,
typed results as type text, properties and remaining attributes as
name/value text, successors with their paired operands, and nested
regions. Properties are the `<{...}>` segment of the generic form;
attributes are the merged inherent/discardable remainder. -/
structure RawOperation where
  name : String
  operands : List ValueId
  results : List (ValueId × String)
  properties : List (String × String)
  attributes : List (String × String)
  successors : List (BlockId × List ValueId)
  successorPairingUnknown : Bool
  regions : List RawRegion

structure RawBlock where
  id : BlockId
  args : List (ValueId × String)
  ops : List RawOperation

/-- Raw region. `kindText` is `none` when no declaration evidence
supplies a kind; elaboration then records the kind unknown. -/
structure RawRegion where
  kindText : Option String
  blocks : List RawBlock

end

/-- Split a generic-form operation name into dialect and mnemonic. A
name with no qualifier, or an empty part, is malformed. -/
def splitName (name : String) : Option CtorId :=
  match name.splitOn "." with
  | dialect :: rest =>
      let mnemonic := String.intercalate "." rest
      if dialect.isEmpty || mnemonic.isEmpty then none
      else some ⟨dialect, mnemonic⟩
  | [] => none

/-- Opaque type term: identity is the exchange text. Equality of texts
is preserved; type structure is not claimed. Used only when
`parseType` does not cover the text. -/
def typeTerm (text : String) : Term :=
  .ctor .type ⟨"exchange.type", text⟩ []

/-- Opaque attribute term, likewise. -/
def attrTerm (text : String) : Term :=
  .ctor .attr ⟨"exchange.attr", text⟩ []

/-! ## Type and attribute text parsing

The grammar covers the builtin type forms and dialect-qualified
constructors with parameters that are themselves types, attributes,
integers, strings, or bare identifiers. It is deliberately partial:
anything outside it returns `none` and elaboration records the
structure unknown instead of approximating it. Parsing is syntactic
accounting, not declaration checking — whether a constructor is
declared, and with what parameter sorts, is the declaration
environment's judgment. -/


/-- Whitespace trim on character lists, avoiding slice-valued string
operations in elaboration data. -/
def trimS (s : String) : String :=
  String.mk ((s.toList.dropWhile Char.isWhitespace).reverse
    |>.dropWhile Char.isWhitespace |>.reverse)

def startsWithS (s pat : String) : Bool :=
  s.toList.take pat.toList.length == pat.toList

def endsWithS (s pat : String) : Bool :=
  s.toList.reverse.take pat.toList.length == pat.toList.reverse

def dropS (s : String) (n : Nat) : String :=
  String.mk (s.toList.drop n)

def dropRightS (s : String) (n : Nat) : String :=
  String.mk ((s.toList.reverse.drop n).reverse)

/-- Split on a separator at bracket depth zero, respecting string
literals. Brackets are `<>()[]{}`. -/
def splitTop (sep : Char) (s : String) : List String :=
  go s.toList 0 false [] []
where
  go : List Char → Nat → Bool → List Char → List String → List String
    | [], _, _, acc, out => out ++ [String.mk acc.reverse]
    | '\\' :: c :: rest, depth, true, acc, out =>
        go rest depth true (c :: '\\' :: acc) out
    | '"' :: rest, depth, inStr, acc, out =>
        go rest depth (!inStr) ('"' :: acc) out
    | '-' :: '>' :: rest, depth, false, acc, out =>
        -- An arrow is not a bracket; its `>` must not close a `<`.
        if sep = '-' then
          go ('>' :: rest) depth false [] (out ++ [String.mk acc.reverse])
        else go rest depth false ('>' :: '-' :: acc) out
    | c :: rest, depth, false, acc, out =>
        if c = sep && depth = 0 then
          go rest depth false [] (out ++ [String.mk acc.reverse])
        else if c = '<' || c = '(' || c = '[' || c = '{' then
          go rest (depth + 1) false (c :: acc) out
        else if c = '>' || c = ')' || c = ']' || c = '}' then
          go rest (depth - 1) false (c :: acc) out
        else go rest depth false (c :: acc) out
    | c :: rest, depth, true, acc, out =>
        go rest depth true (c :: acc) out

/-- The inside of `name<...>` when the text is exactly that shape. -/
def angleInner (name : String) (s : String) : Option String :=
  let pfx := name ++ "<"
  if startsWithS s pfx && endsWithS s ">" then
    some (dropRightS (dropS s pfx.length) 1)
  else none

/-- Head identifier of a constructor text and the remaining text. -/
def takeIdent (s : String) : String × String :=
  let cs := s.toList
  let head := cs.takeWhile (fun c =>
    c.isAlphanum || c = '.' || c = '_' || c = '-')
  (String.mk head, String.mk (cs.drop head.length))

def isNatText (s : String) : Bool :=
  !s.isEmpty && s.toList.all Char.isDigit

def intText (s : String) : Option Int :=
  if startsWithS s "-" then
    (dropS s 1).toNat?.map (fun n => -(n : Int))
  else s.toNat?.map (fun n => (n : Int))

/-- A numeric literal token: integer, decimal, or hexadecimal float
spelling. The token is kept verbatim where its value is not an
integer; no floating-point value is claimed. -/
def isNumericText (s : String) : Bool :=
  let body := if startsWithS s "-" || startsWithS s "+" then dropS s 1
    else s
  !body.isEmpty && body.toList.any Char.isDigit &&
    body.toList.all (fun c =>
      c.isDigit || c = '.' || c = 'e' || c = 'E' || c = 'x' ||
      c = 'X' || c = 'p' || c = 'P' || c = '+' || c = '-' ||
      ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F'))

/-- Dynamic dimension marker in a shaped type. -/
def dynamicDim : Term := .ctor .type ⟨"builtin", "dynamic"⟩ []

/-- Unranked marker in a shaped type. -/
def unrankedDim : Term := .ctor .type ⟨"builtin", "unranked"⟩ []

mutual

/-- Parse a type text into a structured term, or `none` when the
grammar does not cover it. Fuel bounds recursion on nested
constructors. -/
def parseTypeFuel : Nat → String → Option Term
  | 0, _ => none
  | fuel + 1, s =>
      let s := trimS s
      if startsWithS s "(" then
        -- Function type `(inputs) -> outputs`, or a parenthesized
        -- tuple of result types.
        match splitTop '-' s with
        | [inputs, rest] =>
            if startsWithS rest ">" then
              let outputs := trimS (dropS rest 1)
              let inputInner :=
                if startsWithS (trimS inputs) "(" && endsWithS (trimS inputs) ")"
                then some (dropRightS (dropS (trimS inputs) 1) 1) else none
              match inputInner with
              | none => none
              | some inner =>
                  let inputTexts :=
                    if (trimS inner).isEmpty then []
                    else splitTop ',' inner
                  match inputTexts.mapM (parseTypeFuel fuel) with
                  | none => none
                  | some inputTerms =>
                      let outputTexts :=
                        if startsWithS outputs "(" && endsWithS outputs ")"
                        then
                          let oinner := dropRightS (dropS outputs 1) 1
                          if (trimS oinner).isEmpty then []
                          else splitTop ',' oinner
                        else [outputs]
                      match outputTexts.mapM (parseTypeFuel fuel) with
                      | none => none
                      | some outputTerms =>
                          some (.ctor .type ⟨"builtin", "function"⟩
                            (inputTerms ++
                              [.ctor .type ⟨"builtin", "results"⟩
                                outputTerms]))
            else none
        | _ => none
      else if startsWithS s "!" then
        -- Dialect-qualified type constructor.
        let (name, rest) := takeIdent (dropS s 1)
        match splitName name with
        | none => none
        | some id =>
            if rest.isEmpty then some (.ctor .type id [])
            else match angleInner name (dropS s 1) with
              | none => none
              | some inner =>
                  match (splitTop ',' inner).mapM
                      (parseParamFuel fuel) with
                  | none => none
                  | some params => some (.ctor .type id params)
      else
        let (name, rest) := takeIdent s
        if rest.isEmpty then
          -- Scalar builtin types.
          if name = "index" || name = "none" || name = "bf16" then
            some (.ctor .type ⟨"builtin", name⟩ [])
          else if (startsWithS name "i" || startsWithS name "f") &&
              isNatText (dropS name 1) then
            some (.ctor .type ⟨"builtin", name⟩ [])
          else none
        else match angleInner name s with
          | none => none
          | some inner =>
              if name = "complex" || name = "tuple" then
                match (splitTop ',' inner).mapM (parseTypeFuel fuel) with
                | none => none
                | some params =>
                    some (.ctor .type ⟨"builtin", name⟩ params)
              else if name = "tensor" || name = "memref" ||
                  name = "vector" then
                match splitTop ',' inner with
                | [] => none
                | shaped :: extra =>
                    let parts := splitTop 'x' shaped
                    let dimTexts := parts.dropLast
                    let elemText := parts.getLast?.getD ""
                    let dims : Option (List Term) :=
                      dimTexts.mapM (fun d =>
                        let d := (trimS d)
                        if d = "?" then some dynamicDim
                        else if d = "*" then some unrankedDim
                        else (intText d).map Term.int)
                    match dims, parseTypeFuel fuel elemText,
                        extra.mapM (parseParamFuel fuel) with
                    | some dims, some elem, some extraTerms =>
                        -- Unambiguous shaped encoding: dimension
                        -- list, element type, then extra parameters.
                        -- A flat parameter list could not separate
                        -- dimensions from element and extras.
                        some (.ctor .type ⟨"builtin", name⟩
                          (.ctor .type ⟨"builtin", "shape"⟩ dims ::
                            elem :: extraTerms))
                    | _, _, _ => none
              else none

/-- Parse a constructor parameter: a type, attribute, integer,
string, dynamic marker, or bare identifier. -/
def parseParamFuel : Nat → String → Option Term
  | 0, _ => none
  | fuel + 1, s =>
      let s := trimS s
      if s = "?" then some dynamicDim
      else if startsWithS s "\"" && endsWithS s "\"" && s.length ≥ 2 then
        some (.str (dropRightS (dropS s 1) 1))
      else match intText s with
        | some n => some (.int n)
        | none =>
            match parseAttrFuel fuel s with
            | some t => some t
            | none =>
                match parseTypeFuel fuel s with
                | some t => some t
                | none =>
                    let (name, rest) := takeIdent s
                    if !name.isEmpty && rest.isEmpty then
                      some (.str name)
                    else none

/-- Parse an attribute value text into a structured term, or `none`
when the grammar does not cover it. -/
def parseAttrFuel : Nat → String → Option Term
  | 0, _ => none
  | fuel + 1, s =>
      let s := trimS s
      if startsWithS s "array<i32:" && endsWithS s ">" then
        -- Dense i32 array, the segment-size attribute encoding
        -- (`operandSegmentSizes`, `OpBase.td`). Only the i32 form
        -- decodes; other element types stay unparsed.
        let inner := trimS (dropRightS (dropS s "array<i32:".length) 1)
        let elems :=
          if inner.isEmpty then [] else splitTop ',' inner
        match elems.mapM (fun e => intText (trimS e)) with
        | some ns =>
            some (.ctor .attr denseI32ArrayId (ns.map Term.int))
        | none => none
      else if startsWithS s "#" then
        let (name, rest) := takeIdent (dropS s 1)
        match splitName name with
        | none => none
        | some id =>
            if rest.isEmpty then some (.ctor .attr id [])
            else match angleInner name (dropS s 1) with
              | none => none
              | some inner =>
                  match (splitTop ',' inner).mapM
                      (parseParamFuel fuel) with
                  | none => none
                  | some params => some (.ctor .attr id params)
      else if startsWithS s "@" then
        let (name, rest) := takeIdent (dropS s 1)
        if !name.isEmpty && rest.isEmpty then
          some (.ctor .symbolRef ⟨"builtin", "symbol"⟩ [.str name])
        else none
      else if startsWithS s "\"" && endsWithS s "\"" && s.length ≥ 2 then
        some (.str (dropRightS (dropS s 1) 1))
      else if s = "true" || s = "false" then
        some (.ctor .attr ⟨"builtin", "bool"⟩ [.str s])
      else if s = "unit" then
        some (.ctor .attr ⟨"builtin", "unit"⟩ [])
      else if startsWithS s "[" && endsWithS s "]" then
        let inner := dropRightS (dropS s 1) 1
        let elems :=
          if (trimS inner).isEmpty then [] else splitTop ',' inner
        match elems.mapM (parseAttrFuel fuel) with
        | none => none
        | some terms =>
            some (.ctor .attr ⟨"builtin", "array"⟩ terms)
      else
        match splitTop ':' s with
        | [value] =>
            if isNumericText (trimS value) then
              match intText (trimS value) with
              | some n => some (.int n)
              | none =>
                  some (.ctor .attr ⟨"builtin", "float"⟩
                    [.str (trimS value)])
            else parseTypeFuel fuel s
        | [value, ty] =>
            if isNumericText (trimS value) then
              match parseTypeFuel fuel ty with
              | none => none
              | some tyTerm =>
                  let valueTerm := match intText (trimS value) with
                    | some n => Term.int n
                    | none => .ctor .attr ⟨"builtin", "float"⟩
                        [.str (trimS value)]
                  some (.ctor .attr ⟨"builtin", "typedLiteral"⟩
                    [valueTerm, tyTerm])
            else none
        | _ => none

end

/-- Parse a type text. Fuel is derived from the text length, so
nesting depth beyond the text itself is impossible. -/
def parseType (s : String) : Option Term :=
  parseTypeFuel (s.length + 1) s

/-- Parse an attribute value text, likewise. -/
def parseAttrValue (s : String) : Option Term :=
  parseAttrFuel (s.length + 1) s

/-- Elaborate a type text: structured when parsed, opaque with a
named unknown otherwise. -/
def elaborateType (site : String) (text : String) :
    Term × List Unknown :=
  match parseType text with
  | some t => (t, [])
  | none => (typeTerm text, [Unknown.typeStructure site text])

/-- Elaborate an attribute value text, likewise. -/
def elaborateAttrValue (op name text : String) :
    Term × List Unknown :=
  match parseAttrValue text with
  | some t => (t, [])
  | none => (attrTerm text, [Unknown.attributeStructure op name text])

/-- Declaration-boundary unknowns for one operation identity in a
context: missing and non-`exact` declarations are named, never
silently treated as exact or absent. -/
def declarationUnknowns (ctx : DeclarationContext) (name : String)
    (id : Option CtorId) : List Unknown :=
  match id with
  | none => []
  | some id =>
      match ctx.environment.lookup id with
      | none => [Unknown.declarationMissing name]
      | some d =>
          if d.importClass = .exact then []
          else [Unknown.declarationNotExact name]

/-- Region kinds a declaration supplies for an instance's regions, in
instance order. Declared slots align positionally when counts agree;
a single variadic slot supplies its kind to every region it expands
to. Any other shape supplies nothing: guessing a binding would
manufacture a kind. -/
def suppliedRegionKinds (decl : Option Declaration) (count : Nat) :
    List (Option RegionKind) :=
  let kindOf (slot : RegionSlot) : Option RegionKind :=
    if slot.kind = .unknown then none else some slot.kind
  match decl with
  | none => List.replicate count none
  | some d =>
      if d.schema.regions.length = count then
        d.schema.regions.map kindOf
      else match d.schema.regions with
        | [slot] =>
            if slot.arity = .variadic then
              List.replicate count (kindOf slot)
            else List.replicate count none
        | _ => List.replicate count none

/-- Separate attribute channels by declared storage. Entries arrive
from the generic form's property segment or from the merged
inherent/discardable dictionary. A declared inherent name is inherent
wherever it arrives (segment-size attributes arrive as properties);
a declared property name is a property; an undeclared name outside
the property segment is discardable, the open instance channel; an
undeclared name inside the segment stays a property, where
conformance judges it. A name declared in both channels, and every
merged entry without a declaration, keeps its channel unknown. -/
def separateAttrs (decl : Option Declaration) (op : String)
    (properties attributes : List (String × Term)) :
    List (String × Term) × List (String × Term) ×
      List (String × Term) × List Unknown :=
  match decl with
  | none =>
      (properties, [], attributes,
       attributes.map (fun a => Unknown.attributeChannel op a.1))
  | some d =>
      let pnames := d.schema.properties.map AttrSlot.name
      let inames := d.schema.inherentAttrs.map AttrSlot.name
      let entries := properties.map (fun a => (a, true)) ++
        attributes.map (fun a => (a, false))
      let channel (a : String × Term) (fromProperties : Bool) :
          Nat :=
        let inP := pnames.contains a.1
        let inI := inames.contains a.1
        if inI && !inP then 1
        else if inP && !inI then 0
        else if inP && inI then if fromProperties then 0 else 2
        else if fromProperties then 0 else 2
      (entries.filterMap (fun e =>
          if channel e.1 e.2 = 0 then some e.1 else none),
       entries.filterMap (fun e =>
          if channel e.1 e.2 = 1 then some e.1 else none),
       entries.filterMap (fun e =>
          if channel e.1 e.2 = 2 then some e.1 else none),
       entries.filterMap (fun e =>
          if pnames.contains e.1.1 && inames.contains e.1.1 then
            some (Unknown.attributeChannel op e.1.1)
          else none))


/-! ## Declaration-driven successor operand segmentation

Which operands forward to a successor is `BranchOpInterface`
behavior upstream, not determined by the operand and successor slot
lists alone. A contract therefore states, per declared successor
slot, which declared operand slot forwards to it. The contract is
trusted-base data with provenance, like a trait contract; it applies
only when the declaration's slot shapes match it exactly, and an
operation without one keeps its pairing unknown. The operand runs
are then determined by the declaration: segment-size attributes
where the `AttrSizedOperandSegments` trait is accepted, otherwise
the unique count binding. -/

/-- Where one successor slot's forwarded operands come from: a whole
variadic operand slot, or a variadic-of-variadic operand slot split
by its named segment attribute across a variadic successor slot. -/
inductive SuccessorOperandSource where
  | slot (operandSlot : Nat)
  | segmented (operandSlot : Nat) (segmentAttr : String)
deriving DecidableEq, Repr

/-- Registered successor-operand contracts, by operation identity.
Each entry rests on the operation's ODS declaration at the pinned
snapshot: `cf.br` forwards its only variadic operand slot;
`cf.cond_br` forwards the two variadic slots after the condition;
`cf.switch` forwards the default slot and splits the
variadic-of-variadic case slot by `case_operand_segments`
(`ControlFlowOps.td`). A successor-bearing operation whose
declaration states no forwarding shape — no declared
`BranchOpInterface` and no forwarding operand slot, as with
`async.coro.suspend` (`AsyncOps.td`) — is deliberately not
registered: its pairing is unknown, not empty, since neither the
declaration nor the interface determines which operands, if any,
correspond to successor block arguments. The breadth run
reconciles this registry against every successor-bearing
in-scope declaration and names the unregistered. -/
def successorOperandContracts :
    List (CtorId × List SuccessorOperandSource) :=
  [(⟨"cf", "br"⟩, [.slot 0]),
   (⟨"cf", "cond_br"⟩, [.slot 1, .slot 2]),
   (⟨"cf", "switch"⟩,
    [.slot 1, .segmented 2 "case_operand_segments"])]

/-- Split a list into consecutive runs of the given sizes. -/
def splitBySizes : List Nat → List α → Option (List (List α))
  | [], [] => some []
  | [], _ :: _ => none
  | n :: ns, items =>
      if items.length < n then none
      else (splitBySizes ns (items.drop n)).map
        ((items.take n) :: ·)

/-- Segment sizes carried by one named inherent attribute, when
exactly one entry carries a decodable dense i32 array. -/
def segmentSizesOf (inherent : List (String × Term)) (name : String) :
    Option (List Int) :=
  match inherent.filter (fun p => p.1 = name) with
  | [(_, term)] => segmentSizes? term
  | _ => none

/-- Whether a segment size respects a declared slot arity. -/
def aritySizeOk : SlotArity → Int → Bool
  | .single, n => n = 1
  | .optional, n => 0 ≤ n && n ≤ 1
  | .variadic, n => 0 ≤ n
  | .variadicOfVariadic _, n => 0 ≤ n

/-- The run of actual operands each declared operand slot expands
to, when the declaration determines it: segment sizes under an
accepted `AttrSizedOperandSegments` claim, validated against the
declared slots and the actual count, or the unique count binding
when no segment-sized slot is involved. Anything else — an
undecided trait claim, undecodable or inconsistent sizes, several
count bindings — determines nothing. -/
def operandSlotRuns (ctx : DeclarationContext) (decl : Declaration)
    (inherent : List (String × Term)) (operands : List ValueId) :
    Option (List (List ValueId)) :=
  if ctx.traitVerdict decl.id
      WellFormed.attrSizedOperandSegmentsTraitId = .accept then
    match segmentSizesOf inherent "operandSegmentSizes" with
    | some sizes =>
        if sizes.length = decl.schema.operands.length &&
            sizes.sum = (operands.length : Int) &&
            (decl.schema.operands.zip sizes).all
              (fun p => aritySizeOk p.1.arity p.2) then
          splitBySizes (sizes.map Int.toNat) operands
        else none
    | none => none
  else
    match slotRunBindings PortSlot.arity decl.schema.operands
        operands with
    | [runs] =>
        if hasSegmentSlot (decl.schema.operands.map PortSlot.arity)
        then none else some runs
    | _ => none

/-- Pair successor operands from the declaration. The contract must
cover every declared successor slot with matching shapes — a whole
variadic operand slot for a single successor slot, a segmented
variadic-of-variadic slot for a trailing variadic successor slot —
and the actual successor count must match the declared expansion.
Any mismatch determines nothing. -/
def segmentSuccessors (ctx : DeclarationContext)
    (decl : Declaration) (inherent : List (String × Term))
    (operands : List ValueId)
    (successors : List (BlockId × List ValueId)) :
    Option (List (BlockId × List ValueId)) :=
  match successorOperandContracts.find?
      (fun c => c.1 = decl.id) with
  | none => none
  | some (_, sources) =>
      if sources.length ≠ decl.schema.successors.length then none
      else match operandSlotRuns ctx decl inherent operands with
        | none => none
        | some runs =>
            let rec expand :
                List SuccessorSlot → List SuccessorOperandSource →
                  List (BlockId × List ValueId) →
                  Option (List (BlockId × List ValueId))
              | [], [], [] => some []
              | slot :: slots, .slot i :: sources, succ :: rest =>
                  if slot.arity ≠ .single then none
                  else match runs[i]? with
                    | some run =>
                        if (decl.schema.operands[i]?.map
                            PortSlot.arity) ≠ some .variadic then none
                        else (expand slots sources rest).map
                          ((succ.1, run) :: ·)
                    | none => none
              | [slot], [.segmented i attr], succs =>
                  if slot.arity ≠ .variadic then none
                  else match runs[i]?,
                      segmentSizesOf inherent attr with
                    | some run, some sizes =>
                        if sizes.length ≠ succs.length ||
                            sizes.any (· < 0) ||
                            sizes.sum ≠ (run.length : Int) ||
                            !(match decl.schema.operands[i]?.map
                                PortSlot.arity with
                              | some (.variadicOfVariadic _) => true
                              | _ => false) then none
                        else (splitBySizes (sizes.map Int.toNat)
                            run).map (fun parts =>
                          (succs.map Prod.fst).zip parts)
                    | _, _ => none
              | _, _, _ => none
            expand decl.schema.successors sources successors

/-- A registered contract determines the pairing of every successor
it covers: the paired operands are exactly the declared operand
runs, in successor order, with no operand invented or dropped
beyond the non-forwarding slots the contract excludes. -/
theorem segmentSuccessors_none_of_no_contract
    {ctx : DeclarationContext} {decl : Declaration}
    {inherent : List (String × Term)} {operands : List ValueId}
    {successors : List (BlockId × List ValueId)}
    (h : successorOperandContracts.find?
      (fun c => c.1 = decl.id) = none) :
    segmentSuccessors ctx decl inherent operands successors =
      none := by
  simp [segmentSuccessors, h]

mutual

def elaborateOperation (ctx : DeclarationContext) :
    RawOperation → Operation × List Unknown
  | ⟨name, operands, results, properties, attributes, successors,
      pairingUnknown, regions⟩ =>
      let id := splitName name
      let declaration : Option Declaration := id.bind (fun i => ctx.environment.lookup i)
      let (declId, nameUnknowns) := match id with
        | some i => (i, [])
        | none => (⟨"", name⟩, [Unknown.malformedName name])
      let resultTerms := results.map
        (fun r => (r.1, elaborateType name r.2))
      let propertyTerms := properties.map
        (fun a => (a.1, elaborateAttrValue name a.1 a.2))
      let attributeTerms := attributes.map
        (fun a => (a.1, elaborateAttrValue name a.1 a.2))
      let (props, inherent, discardable, channelUnknowns) :=
        separateAttrs declaration name
          (propertyTerms.map (fun a => (a.1, a.2.1)))
          (attributeTerms.map (fun a => (a.1, a.2.1)))
      let regionKinds := suppliedRegionKinds declaration regions.length
      let elaboratedRegions :=
        elaborateRegions ctx name regionKinds regions
      -- Pairing is segmented from the declaration, never taken from
      -- the importer: a pairing the importer derived from target
      -- argument counts would borrow upstream verification. When
      -- segmentation determines nothing, successor operands are
      -- emptied and the pairing is a named unknown — unless the
      -- segment sizes themselves definitely reject, in which case
      -- the instance is invalid rather than undetermined and the
      -- graph judgment's rejection is not blocked by a pairing
      -- unknown manufactured from that invalidity.
      let segmented := declaration.bind (fun d : Declaration =>
        segmentSuccessors ctx d inherent operands successors)
      let (pairedSuccessors, pairingUnknowns) :
          List (BlockId × List ValueId) × List Unknown :=
        match segmented with
        | some paired => (paired, [])
        | none =>
            if successors.isEmpty then (successors, [])
            else (successors.map (fun succ : BlockId × List ValueId => (succ.1, [])),
              match declaration with
              | some (d : Declaration) =>
                  if ctx.traitVerdict d.id
                        WellFormed.attrSizedOperandSegmentsTraitId =
                      Verdict.accept &&
                      segmentSizesVerdict inherent
                        "operandSegmentSizes"
                        (some d.schema.operands.length)
                        operands.length = Verdict.reject then []
                  else [Unknown.successorPairing name]
              | none => [Unknown.successorPairing name])
      (⟨declId, operands,
        resultTerms.map (fun r => (r.1, r.2.1)),
        props, inherent, discardable,
        pairedSuccessors,
        elaboratedRegions.map Prod.fst⟩,
       nameUnknowns
         ++ declarationUnknowns ctx name id
         ++ resultTerms.flatMap (fun r => r.2.2)
         ++ propertyTerms.flatMap (fun a => a.2.2)
         ++ attributeTerms.flatMap (fun a => a.2.2)
         ++ channelUnknowns
         ++ pairingUnknowns
         ++ elaboratedRegions.flatMap Prod.snd)


def elaborateRegions (ctx : DeclarationContext) (owner : String) :
    List (Option RegionKind) → List RawRegion →
      List (Region × List Unknown)
  | k :: kinds, r :: rest =>
      elaborateRegion ctx owner k r ::
        elaborateRegions ctx owner kinds rest
  | [], r :: rest =>
      elaborateRegion ctx owner none r ::
        elaborateRegions ctx owner [] rest
  | _, [] => []

def elaborateBlock (ctx : DeclarationContext) :
    RawBlock → Block × List Unknown
  | ⟨id, args, ops⟩ =>
      let argTerms := args.map
        (fun a => (a.1, elaborateType "block" a.2))
      (⟨id, argTerms.map (fun a => (a.1, a.2.1)),
        (ops.map (elaborateOperation ctx)).map Prod.fst⟩,
       argTerms.flatMap (fun a => a.2.2)
         ++ (ops.map (elaborateOperation ctx)).flatMap Prod.snd)


def elaborateRegion (ctx : DeclarationContext) (owner : String)
    (suppliedKind : Option RegionKind) :
    RawRegion → Region × List Unknown
  | ⟨kindText, blocks⟩ =>
      let (kind, kindUnknowns) := match kindText with
        | some "ssacfg" =>
            match suppliedKind with
            | some .graph =>
                (RegionKind.unknown, [Unknown.regionKind owner])
            | _ => (RegionKind.ssacfg, [])
        | some "graph" =>
            match suppliedKind with
            | some .ssacfg =>
                (RegionKind.unknown, [Unknown.regionKind owner])
            | _ => (RegionKind.graph, [])
        | some _ => (RegionKind.unknown, [Unknown.regionKind owner])
        | none =>
            match suppliedKind with
            | some k => (k, [])
            | none => (RegionKind.unknown, [Unknown.regionKind owner])
      (⟨kind, (blocks.map (elaborateBlock ctx)).map Prod.fst⟩,
       kindUnknowns
         ++ (blocks.map (elaborateBlock ctx)).flatMap Prod.snd)


end

/-- Elaborate a raw module region into a graph with empty boundary:
module-level values are definitions inside the region, not boundary
ports. The container is `builtin.module`: its declaration supplies
the body region kind and its own declaration boundary is named like
any other operation's. -/
def elaborateGraph (ctx : DeclarationContext) (r : RawRegion) :
    Graph × List Unknown :=
  let decl := ctx.environment.lookup ⟨"builtin", "module"⟩
  let supplied := (suppliedRegionKinds decl 1).head?.join
  let (body, unknowns) :=
    elaborateRegion ctx "builtin.module" supplied r
  (⟨⟨[], []⟩, body⟩,
   declarationUnknowns ctx "builtin.module"
     (some ⟨"builtin", "module"⟩) ++ unknowns)

mutual

def regionOps : Region → List Operation
  | ⟨_, blocks⟩ => blocks.flatMap blockOps

def blockOps : Block → List Operation
  | ⟨_, _, ops⟩ => ops.flatMap opOps

def opOps : Operation → List Operation
  | ⟨decl, operands, results, properties, inherent, discardable,
      successors, regions⟩ =>
      ⟨decl, operands, results, properties, inherent, discardable,
        successors, regions⟩ :: regions.flatMap regionOps

end


/-! ## Symbol and signature environment judgment

The module body is a symbol table; nested `builtin.module`
operations open a new table. A symbol definition is declaration-
driven: the declaration declares `sym_name` and the instance
carries it as a string. Visibility defaults to public and an
invalid visibility string rejects. A table is complete only when
every operation in it has a declaration and every declared
`sym_name` is carried as a string, so absence from an incomplete
table is unknown through `Essence.Symbol`, never rejection.

The registered callable contract is `func.func` / `func.call`
(`FuncOps.td` at the pinned snapshot): `function_type` is the
signature, the body entry arguments and `func.return` operands
must agree with it, and a call's operand and result types must
agree with the resolved callee's signature. A symbol-defining
operation with a nonempty region other than `func.func` may open
a nested symbol table this judgment does not model, so references
inside it are unknown rather than resolved against the outer
table. -/

/-- Symbol references carried by a term, fuel-bounded. -/
def termSymbolRefs : Nat → Term → List String
  | 0, _ => []
  | _ + 1, .ctor .symbolRef _ [.str name] => [name]
  | fuel + 1, .ctor _ _ params =>
      params.flatMap (termSymbolRefs fuel)
  | _, _ => []

/-- An inherent-channel attribute of an operation instance:
properties and inherent attributes are the declaration's channels;
a discardable attribute defines no symbol and carries no
signature. -/
def attrOf (op : Operation) (name : String) : Option Term :=
  ((op.properties ++ op.inherentAttrs).find?
    (fun a => a.1 = name)).map Prod.snd

/-- Whether the operation's declaration declares an attribute slot
of this name in either inherent storage form. -/
def declaresAttr (ctx : DeclarationContext) (op : Operation)
    (name : String) : Bool :=
  match ctx.environment.lookup op.decl with
  | some d =>
      (d.schema.properties ++ d.schema.inherentAttrs).any
        (fun slot => slot.name = name)
  | none => false

/-- Declared visibility of a symbol instance; absence is public. -/
def visibilityOf (op : Operation) : Option Visibility :=
  match attrOf op "sym_visibility" with
  | none => some .visPublic
  | some (.str "public") => some .visPublic
  | some (.str "private") => some .visPrivate
  | some (.str "nested") => some .visNested
  | some _ => none

/-- An invalid visibility string rejects; a non-string visibility
value is unknown, since its structure is the declaration's opaque
constraint to decide. -/
def visibilityVerdict (op : Operation) : Verdict :=
  match attrOf op "sym_visibility" with
  | none => .accept
  | some (.str v) =>
      if v = "public" || v = "private" || v = "nested"
      then .accept else .reject
  | some _ => .unknown

/-- The `func.func` signature carried by `function_type`, as input
and result type terms. Any other shape determines no signature. -/
def functionSignature (op : Operation) :
    Option (List Term × List Term) :=
  match attrOf op "function_type" with
  | some (.ctor .type id params) =>
      if id ≠ ⟨"builtin", "function"⟩ then none
      else match params.getLast? with
        | some (.ctor .type rid results) =>
            if rid = ⟨"builtin", "results"⟩
            then some (params.dropLast, results) else none
        | _ => none
  | _ => none

/-- One symbol definition found in a table region. -/
structure SymbolInfo where
  name : String
  visibility : Visibility
  kind : SymbolKind
  signature : Option (List Term × List Term)
deriving Repr

/-- The symbol an operation defines, when its declaration declares
`sym_name` and the instance carries it as a string with valid
visibility. An operation with regions but no block in any of them
is a declaration; the `func.func` external form is the registered
instance of that shape. -/
def symbolInfoOf (ctx : DeclarationContext) (op : Operation) :
    Option SymbolInfo :=
  if !declaresAttr ctx op "sym_name" then none
  else match attrOf op "sym_name", visibilityOf op with
    | some (.str name), some visibility =>
        some ⟨name, visibility,
          if op.regions.any (fun r => !r.blocks.isEmpty)
          then .definition
          else if op.regions.isEmpty then .definition
          else .declaration,
          if op.decl = ⟨"func", "func"⟩
          then functionSignature op else none⟩
    | _, _ => none

/-- The symbol table of a region's operations and the definitions
found in it. Completeness requires every operation to have a
declaration and every declared `sym_name` to be carried as a
string; otherwise an unrecorded definition may exist and absence
is unknown. -/
def tableOf (ctx : DeclarationContext) (ops : List Operation) :
    SymbolTable × List SymbolInfo :=
  let infos := ops.filterMap (symbolInfoOf ctx)
  (⟨infos.map (fun info =>
      ⟨info.name, info.visibility, info.kind, none⟩),
    ops.all (fun op =>
      (ctx.environment.lookup op.decl).isSome &&
        (!declaresAttr ctx op "sym_name" ||
          (symbolInfoOf ctx op).isSome))⟩,
   infos)

/-- Agreement of two carried type terms. -/
def termEqVerdict (a b : Term) : Verdict :=
  if a.beq b then .accept
  else if a.isGround && b.isGround then .reject
  else .unknown

/-- Agreement of two type lists, count included. -/
def typesMatchVerdict (actual expected : List Term) : Verdict :=
  if actual.length ≠ expected.length then .reject
  else allVerdict ((actual.zip expected).map
    (fun p => termEqVerdict p.1 p.2))

/-- Agreement of operand types with a signature's inputs. -/
def operandTypesMatchVerdict (types : List (ValueId × Term))
    (operands : List ValueId) (expected : List Term) : Verdict :=
  if operands.length ≠ expected.length then .reject
  else allVerdict ((operands.zip expected).map
    (fun p => Typing.typeMatchVerdict types p.1 p.2))

mutual

def regionSymbolVerdict (ctx : DeclarationContext)
    (types : List (ValueId × Term)) (table : SymbolTable)
    (infos : List SymbolInfo) : Nat → Region → Verdict
  | 0, _ => .unknown
  | fuel + 1, ⟨_, blocks⟩ =>
      allVerdict (blocks.map
        (blockSymbolVerdict ctx types table infos fuel))

def blockSymbolVerdict (ctx : DeclarationContext)
    (types : List (ValueId × Term)) (table : SymbolTable)
    (infos : List SymbolInfo) (fuel : Nat) : Block → Verdict
  | ⟨_, _, ops⟩ =>
      allVerdict (ops.map (opSymbolVerdict ctx types table infos fuel))

def opSymbolVerdict (ctx : DeclarationContext)
    (types : List (ValueId × Term)) (table : SymbolTable)
    (infos : List SymbolInfo) (fuel : Nat) (op : Operation) :
    Verdict :=
  let refs := (op.properties ++ op.inherentAttrs ++
    op.discardableAttrs).flatMap
    (fun a => termSymbolRefs 64 a.2)
  let refVerdict := allVerdict (refs.map
    (fun name => (resolvePath table [name]).verdict))
  let callVerdict :=
    if op.decl ≠ ⟨"func", "call"⟩ then .accept
    else match attrOf op "callee" with
      | some (.ctor .symbolRef _ [.str name]) =>
          match infos.find? (fun info => info.name = name) with
          | some info =>
              match info.signature with
              | some (inputs, outputs) =>
                  Verdict.and
                    (operandTypesMatchVerdict types op.operands inputs)
                    (typesMatchVerdict (op.results.map Prod.snd)
                      outputs)
              | none => .unknown
          | none => .accept
      | _ => .unknown
  let funcVerdict :=
    if op.decl ≠ ⟨"func", "func"⟩ then .accept
    else match functionSignature op with
      | none => .unknown
      | some (inputs, outputs) =>
          let entryVerdict := match op.regions with
            | region :: _ => match region.blocks with
              | block :: _ =>
                  typesMatchVerdict (block.args.map Prod.snd) inputs
              | [] => .accept
            | [] => .accept
          let returnVerdicts :=
            (op.regions.flatMap (fun region => region.blocks)).flatMap
              (fun block => block.ops.filter
                (fun inner => inner.decl = ⟨"func", "return"⟩))
              |>.map (fun inner =>
                operandTypesMatchVerdict types inner.operands outputs)
          allVerdict (entryVerdict :: returnVerdicts)
  let nestedVerdict := allVerdict (op.regions.map (fun region =>
    if op.decl = ⟨"builtin", "module"⟩ then
      let (innerTable, innerInfos) :=
        tableOf ctx (region.blocks.flatMap Block.ops)
      Verdict.and (innerTable.verdict 2)
        (regionSymbolVerdict ctx types innerTable innerInfos fuel region)
    else if op.decl ≠ ⟨"func", "func"⟩ &&
        (symbolInfoOf ctx op).isSome &&
        region.blocks.any (fun block => !block.ops.isEmpty) then
      .unknown
    else regionSymbolVerdict ctx types table infos fuel region))
  allVerdict [visibilityVerdict op, refVerdict, callVerdict,
    funcVerdict, nestedVerdict]

end

/-- Symbol and signature judgment over an elaborated module graph:
table well-formedness (unique names, no public declaration),
reference resolution, and callable signature agreement. -/
def symbolVerdict (ctx : DeclarationContext) (g : Graph) : Verdict :=
  let (table, infos) := tableOf ctx (g.body.blocks.flatMap Block.ops)
  Verdict.and (table.verdict 2)
    (regionSymbolVerdict ctx (Typing.regionTypedDefs g.body)
      table infos 64 g.body)

/-- Exchange verdict: identity-level definite violations reject beside
unknowns; a definite graph violation rejects beside unknowns that do
not block it (declaration boundaries, unknown region kinds); any
other unknown is `unknown`; acceptance requires no unknown at all.
The container's `NoTerminator` verdict is stated by the caller, not
assumed. -/
def verdict (ctx : DeclarationContext) (oracle : Oracle) (fuel : Nat)
    (noTerminator : Verdict) (raw : RawRegion) : Verdict :=
  let (g, unknowns) := elaborateGraph ctx raw
  let blockingUnknowns :=
    unknowns.filter Unknown.blocksDefiniteReject
  if castResidueVerdict (regionOps g.body) = .reject then .reject
  else if Graph.structuralVerdict ctx.environment fuel g = .reject
  then .reject
  else if blockingUnknowns = [] &&
      (WellFormed.graphVerdict ctx oracle fuel noTerminator g =
        .reject || symbolVerdict ctx g = .reject)
  then .reject
  else if unknowns ≠ [] then .unknown
  else Verdict.and
    (WellFormed.graphVerdict ctx oracle fuel noTerminator g)
    (symbolVerdict ctx g)

/-- Any unknown — elaboration or declaration-boundary — blocks
acceptance, whatever the graph judgment would say. -/
theorem verdict_ne_accept_of_unknowns {ctx : DeclarationContext}
    {oracle : Oracle} {fuel : Nat} {noTerminator : Verdict}
    {raw : RawRegion}
    (h : (elaborateGraph ctx raw).2 ≠ []) :
    verdict ctx oracle fuel noTerminator raw ≠ .accept := by
  unfold verdict
  rcases hpair : elaborateGraph ctx raw with ⟨g, unknowns⟩
  simp only [hpair] at h ⊢
  split_ifs <;> simp_all

/-- Acceptance requires complete elaboration, exact declarations, and
an accepting graph judgment: exchange acceptance borrows nothing. -/
theorem verdict_accept {ctx : DeclarationContext} {oracle : Oracle}
    {fuel : Nat} {noTerminator : Verdict} {raw : RawRegion}
    (h : verdict ctx oracle fuel noTerminator raw = .accept) :
    (elaborateGraph ctx raw).2 = [] ∧
    WellFormed.graphVerdict ctx oracle fuel noTerminator
      (elaborateGraph ctx raw).1 = .accept ∧
    symbolVerdict ctx (elaborateGraph ctx raw).1 = .accept := by
  unfold verdict at h
  rcases hpair : elaborateGraph ctx raw with ⟨g, unknowns⟩
  simp only [hpair] at h ⊢
  split_ifs at h <;> simp_all [Verdict.and_accept_iff]

/-- A definite graph violation rejects beside unknowns that do not
block it — declaration boundaries and unknown region kinds — while
an unknown that could change what the graph is still blocks it. -/
theorem verdict_reject_of_graph {ctx : DeclarationContext}
    {oracle : Oracle} {fuel : Nat} {noTerminator : Verdict}
    {raw : RawRegion}
    (helab : ((elaborateGraph ctx raw).2.filter
      Unknown.blocksDefiniteReject) = [])
    (hgraph : WellFormed.graphVerdict ctx oracle fuel noTerminator
      (elaborateGraph ctx raw).1 = .reject) :
    verdict ctx oracle fuel noTerminator raw = .reject := by
  unfold verdict
  rcases hpair : elaborateGraph ctx raw with ⟨g, unknowns⟩
  simp only [hpair] at helab hgraph ⊢
  split_ifs <;> simp_all

/-- A residual unrealized conversion cast rejects the exchange verdict
even when elaboration is incomplete: cast identity needs no
interpretation. -/
theorem verdict_reject_of_symbol {ctx : DeclarationContext}
    {oracle : Oracle} {fuel : Nat} {noTerminator : Verdict}
    {raw : RawRegion}
    (helab : ((elaborateGraph ctx raw).2.filter
      Unknown.blocksDefiniteReject) = [])
    (hsymbol : symbolVerdict ctx (elaborateGraph ctx raw).1 =
      .reject) :
    verdict ctx oracle fuel noTerminator raw = .reject := by
  unfold verdict
  rcases hpair : elaborateGraph ctx raw with ⟨g, unknowns⟩
  simp only [hpair] at helab hsymbol ⊢
  split_ifs <;> simp_all

theorem verdict_reject_of_cast {ctx : DeclarationContext}
    {oracle : Oracle} {fuel : Nat} {noTerminator : Verdict}
    {raw : RawRegion}
    (h : castResidueVerdict
      (regionOps (elaborateGraph ctx raw).1.body) = .reject) :
    verdict ctx oracle fuel noTerminator raw = .reject := by
  unfold verdict
  rcases hpair : elaborateGraph ctx raw with ⟨g, unknowns⟩
  simp only [hpair] at h ⊢
  simp [h]

/- Parsed type structure: dimensions, element type, and dynamic
markers are distinct term structure, not text identity. -/
#guard (parseType "tensor<4x?xf32>").map (Term.beq
    (.ctor .type ⟨"builtin", "tensor"⟩
      [.ctor .type ⟨"builtin", "shape"⟩ [.int 4, dynamicDim],
       .ctor .type ⟨"builtin", "f32"⟩ []])) =
    some true

#guard (parseType "(i32, f32) -> i1").map (Term.beq
    (.ctor .type ⟨"builtin", "function"⟩
      [.ctor .type ⟨"builtin", "i32"⟩ [],
       .ctor .type ⟨"builtin", "f32"⟩ [],
       .ctor .type ⟨"builtin", "results"⟩
         [.ctor .type ⟨"builtin", "i1"⟩ []]])) = some true

#guard (parseType "!async.token").map (Term.beq
    (.ctor .type ⟨"async", "token"⟩ [])) = some true

/- Text outside the grammar stays unparsed, hence unknown at
elaboration, rather than approximated. -/
#guard (parseType
    "memref<4xf32, affine_map<(d0) -> (d0)>>").isNone = true

#guard (parseAttrValue "3 : i32").map (Term.beq
    (.ctor .attr ⟨"builtin", "typedLiteral"⟩
      [.int 3, .ctor .type ⟨"builtin", "i32"⟩ []])) = some true

#guard (parseAttrValue "dense<1.0> : tensor<4xf32>").isNone = true

/-- Type text equality is preserved by the opaque encoding, and
distinct texts stay distinct. -/
example : typeTerm "i32" = typeTerm "i32" := rfl
example : typeTerm "i32" ≠ typeTerm "f32" := by
  intro h
  have hname := congrArg
    (fun t : Term => match t with | .ctor _ id _ => id.name | _ => "") h
  simp [typeTerm] at hname


/- Declaration context supplied from interpreted declarations: an exact
container supplying graph region kind and an exact terminator op.
Elaboration completes with no unknowns, so the verdict can accept; a
definite conformance violation rejects; the same graph under an empty
context is unknown at named declaration boundaries. -/
private def exampleContext : DeclarationContext :=
  declarationContextOf coreTraitRegistry coreInterfaceRegistry
    [⟨"builtin", "module", [], [], [],
      [⟨"body", .single, ⟨"AnyRegion", .cPred "(true)"⟩⟩], [],
      [.traitList "GraphRegionNoTerminator"
        [.native "NoTerminator", .native "SingleBlock",
         .native "HasOnlyGraphRegion"]], [], "example", []⟩,
     ⟨"example", "op",
      [⟨"input", .single, ⟨"AnyType", .cPred "(true)"⟩⟩], [], [],
      [], [], [.native "Terminator"], [], "example", []⟩]

private def exampleRaw (operands : List ValueId) : RawRegion :=
  ⟨none, [⟨0, [(0, "i32")],
    [⟨"example.op", operands, [], [], [], [], false, []⟩]⟩]⟩

#guard decide (verdict exampleContext (fun _ => .unknown) 64 .accept
  (exampleRaw [0]) = .accept) = true

#guard decide (verdict exampleContext (fun _ => .unknown) 64 .accept
  (exampleRaw []) = .reject) = true

#guard decide (verdict ⟨⟨[]⟩, ⟨[]⟩⟩ (fun _ => .unknown) 64 .unknown
  (exampleRaw [0]) = .unknown) = true


/- Declaration-driven segmentation: segment sizes split the operand
runs, the contract states which runs forward, and an operation
without a contract determines no pairing. -/
private def segmentAttr (sizes : List Int) : Term :=
  .ctor .attr denseI32ArrayId (sizes.map Term.int)

private def condBrContext : DeclarationContext :=
  declarationContextOf coreTraitRegistry coreInterfaceRegistry
    [⟨"cf", "cond_br",
      [⟨"condition", .single, ⟨"AnyType", .cPred "(true)"⟩⟩,
       ⟨"trueDestOperands", .variadic, ⟨"AnyType", .cPred "(true)"⟩⟩,
       ⟨"falseDestOperands", .variadic, ⟨"AnyType", .cPred "(true)"⟩⟩],
      [], [], [],
      [⟨"trueDest", .single, ⟨"AnySuccessor", .cPred "(true)"⟩⟩,
       ⟨"falseDest", .single, ⟨"AnySuccessor", .cPred "(true)"⟩⟩],
      [.native "AttrSizedOperandSegments"], [], "example", []⟩]

#guard decide
  ((condBrContext.environment.lookup ⟨"cf", "cond_br"⟩).bind
    (fun d => segmentSuccessors condBrContext d
      [("operandSegmentSizes", segmentAttr [1, 1, 0])]
      [0, 1] [(2, []), (3, [])]) =
    some [(2, [1]), (3, [])]) = true

private def switchContext : DeclarationContext :=
  declarationContextOf coreTraitRegistry coreInterfaceRegistry
    [⟨"cf", "switch",
      [⟨"flag", .single, ⟨"AnyType", .cPred "(true)"⟩⟩,
       ⟨"defaultOperands", .variadic, ⟨"AnyType", .cPred "(true)"⟩⟩,
       ⟨"caseOperands", .variadicOfVariadic "",
        ⟨"AnyType", .cPred "(true)"⟩⟩],
      [], [], [],
      [⟨"defaultDestination", .single,
        ⟨"AnySuccessor", .cPred "(true)"⟩⟩,
       ⟨"caseDestinations", .variadic,
        ⟨"AnySuccessor", .cPred "(true)"⟩⟩],
      [.native "AttrSizedOperandSegments"], [], "example", []⟩]

#guard decide
  ((switchContext.environment.lookup ⟨"cf", "switch"⟩).bind
    (fun d => segmentSuccessors switchContext d
      [("operandSegmentSizes", segmentAttr [1, 1, 2]),
       ("case_operand_segments", segmentAttr [1, 1])]
      [0, 1, 2, 3] [(10, []), (11, []), (12, [])]) =
    some [(10, [1]), (11, [2]), (12, [3])]) = true

#guard decide
  ((exampleContext.environment.lookup ⟨"example", "op"⟩).bind
    (fun d => segmentSuccessors exampleContext d [] [0] [(1, [])]) =
    none) = true

#guard (parseAttrValue "array<i32: 1, 0, 2>").map (Term.beq
    (segmentAttr [1, 0, 2])) = some true

/- Symbol resolution and signature agreement composed into the
verdict: a missing callee rejects beside declaration-boundary and
region-kind unknowns, and a return operand disagreeing with the
declared signature rejects. -/
private def symbolContext : DeclarationContext :=
  declarationContextOf coreTraitRegistry coreInterfaceRegistry
    [⟨"builtin", "module", [], [], [],
      [⟨"body", .single, ⟨"AnyRegion", .cPred "(true)"⟩⟩], [],
      [.traitList "GraphRegionNoTerminator"
        [.native "NoTerminator", .native "SingleBlock",
         .native "HasOnlyGraphRegion"]], [], "example", []⟩,
     ⟨"func", "func", [], [],
      [⟨"sym_name", .inherentProperty, some ⟨false, none⟩,
        ⟨"AnyAttr", .cPred "(true)"⟩⟩,
       ⟨"function_type", .inherentProperty, some ⟨false, none⟩,
        ⟨"AnyAttr", .cPred "(true)"⟩⟩,
       ⟨"sym_visibility", .inherentProperty, some ⟨true, none⟩,
        ⟨"AnyAttr", .cPred "(true)"⟩⟩],
      [⟨"body", .single, ⟨"AnyRegion", .cPred "(true)"⟩⟩], [],
      [], [], "example", []⟩,
     ⟨"func", "call",
      [⟨"operands", .variadic, ⟨"AnyType", .cPred "(true)"⟩⟩],
      [⟨"results", .variadic, ⟨"AnyType", .cPred "(true)"⟩⟩],
      [⟨"callee", .inherentProperty, some ⟨false, none⟩,
        ⟨"AnyAttr", .cPred "(true)"⟩⟩],
      [], [], [], [], "example", []⟩,
     ⟨"func", "return",
      [⟨"operands", .variadic, ⟨"AnyType", .cPred "(true)"⟩⟩],
      [], [], [], [], [], [], "example", []⟩]

private def missingCalleeRaw : RawRegion :=
  ⟨none, [⟨0, [],
    [⟨"func.func", [], [],
      [("function_type", "(i32) -> i32"), ("sym_name", "\"g\""),
       ("sym_visibility", "\"private\"")],
      [], [], false, [⟨none, []⟩]⟩,
     ⟨"func.func", [], [],
      [("function_type", "(i32) -> i32"), ("sym_name", "\"f\"")],
      [], [], false,
      [⟨none, [⟨1, [(0, "i32")],
        [⟨"func.call", [0], [(1, "i32")],
          [("callee", "@missing")], [], [], false, []⟩,
         ⟨"func.return", [1], [], [], [], [], false, []⟩]⟩]⟩]⟩]⟩]⟩

#guard decide (verdict symbolContext (fun _ => .unknown) 64 .accept
  missingCalleeRaw = .reject) = true

private def signatureMismatchRaw : RawRegion :=
  ⟨none, [⟨0, [],
    [⟨"func.func", [], [],
      [("function_type", "(i32) -> f32"), ("sym_name", "\"f\"")],
      [], [], false,
      [⟨none, [⟨1, [(0, "i32")],
        [⟨"func.return", [0], [], [], [], [], false, []⟩]⟩]⟩]⟩]⟩]⟩

#guard decide (verdict symbolContext (fun _ => .unknown) 64 .accept
  signatureMismatchRaw = .reject) = true

#print axioms verdict_ne_accept_of_unknowns
#print axioms verdict_accept
#print axioms verdict_reject_of_cast
#print axioms verdict_reject_of_graph
#print axioms verdict_reject_of_symbol
#print axioms segmentSuccessors_none_of_no_contract

end Exchange

end Essence
