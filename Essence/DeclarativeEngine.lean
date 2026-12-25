import Essence.Canonicalize
import Essence.DeclarativeRule
import Essence.Exchange

/-!
# Declarative rules as engine candidates

Ingested declarative rules (`Essence.DeclarativeRule`) enter the
engine in batch: every rule record that the data determines is
compiled to an engine rule proposing candidate targets, and every
candidate faces the morphism judgment exactly as a hand-written
rule's proposal does. Compilation is candidate generation, not
judgment; a compiled rule accepts nothing by itself.

What the declaration data determines, and what it does not, is the
compilation boundary. A rule compiles only when every operation
name resolves through the supplied resolution environment to a
declaration whose schema the record determines at the DAG's
operand and result counts: optional and variadic slots compile
exactly when the count-binding verdict accepts, so the binding is
determined by counts alone, while a segment-sized slot, an
ambiguous binding, or a region or successor slot is not
determined by the record. DAG arguments are position-based over
the ODS `arguments` list, where operands and attributes
interleave (`DeclarativeRewrites.md`, pinned snapshot); the
schema stores the channels separately, so the interleaving is an
environment fact ingestion supplies as an argument layout, never
guessed from positions or names. With a layout the record
determines, an attribute position matches by consistent symbol
binding or by a literal whose parsed term equals the host term,
and a result attribute position constructs from a bound symbol
or a parsed literal; a required attribute is then determined.
Without a layout, an operation with attribute slots is not
determined. The source DAG matches by declaration identity and
operand structure with consistent symbol bindings, and every
result and supplemental DAG is built from bound symbols and
determined operation nodes. A native leaf, a constraint DAG, an
unresolved name, a literal at an operand position or outside the
attribute grammar, a schema the counts do not determine, a
multi-result node used as a value, or an unbound result symbol
leaves the rule uncompiled: its compilation
verdict is `unknown`, the family verdict records it, and the rule
is never silently dropped or approximated. Constructed result
types are part of the proposal — the matched root's result types
for final results, an operand type for intermediates — and a wrong
assignment is rejected or left unknown by well-formedness, never
accepted by construction.

Benefit orders enumeration, as upstream: family rules are sorted
by declared benefit descending before the greedy engine runs.
Benefit is selection strategy, never legality, and sorting changes
no candidate's verdict. Occurrences are enumerated at every path
in the body, nested regions and later blocks included; the
replacement is spliced at the occurrence path and uses of the
matched results are rewired in the operations and blocks that
follow it on the path and in the boundary outputs. Fuel bounds
occurrence depth; generating no candidate beyond it is not a
verdict about the graph.
-/

namespace Essence

namespace DeclarativeEngine

/-- Resolution of declared operation names to kernel identities:
an environment fact supplied by ingestion, never guessed from the
name. -/
abbrev Resolution := List (String × CtorId)

def resolve? (res : Resolution) (name : String) : Option CtorId :=
  res.lookup name

/-- Symbol bindings from matching a source DAG: pattern variable
to host value. -/
abbrev Binding := List (String × ValueId)

/-- Bind a name consistently: rebinding to a different value is a
match failure, not a silent override. -/
def bindName (b : Binding) (name : String) (v : ValueId) :
    Option Binding :=
  match b.lookup name with
  | some w => if w = v then some b else none
  | none => some ((name, v) :: b)

theorem bindName_lookup {b : Binding} {name : String}
    {v : ValueId} {b' : Binding}
    (h : bindName b name v = some b') :
    b'.lookup name = some v := by
  unfold bindName at h
  split at h
  · rename_i w hw
    split at h
    · rename_i heq
      injection h with h
      subst h
      rw [hw, heq]
    · cases h
  · rename_i hnone
    injection h with h
    subst h
    simp

/-- Attribute bindings from matching a source DAG: pattern
variable to host attribute term. Value and attribute bindings
are separate channels; a symbol bound in one does not supply
the other. -/
abbrev AttrBinding := List (String × Term)

/-- Bind an attribute name consistently, as for values. -/
def bindAttrName (b : AttrBinding) (name : String) (t : Term) :
    Option AttrBinding :=
  match b.lookup name with
  | some w => if Term.beq w t then some b else none
  | none => some ((name, t) :: b)

/-- One position of an ODS `arguments` list: an operand slot or
an attribute slot in one of the two storage channels. -/
inductive ArgSlot where
  | operand (name : String)
  | property (name : String)
  | inherent (name : String)
deriving DecidableEq, Repr

/-- Argument layouts by declared operation name: the ODS
`arguments` interleaving ingestion captured. An absent layout
determines nothing about attribute positions. -/
abbrev Layouts := List (String × List ArgSlot)

def layout? (layouts : Layouts) (name : String) :
    Option (List ArgSlot) :=
  layouts.lookup name

/-- Names a DAG binds: pattern symbols and argument names. -/
def boundNames : RuleDag → List String
  | .op _ names args =>
      names.filterMap id ++ (args.map boundNames).flatten
  | .symbol name => [name]
  | .native _ args => (args.map boundNames).flatten
  | .literal _ => []

/-- Symbols a DAG references. -/
def referencedSymbols : RuleDag → List String
  | .op _ _ args => (args.map referencedSymbols).flatten
  | .symbol name => [name]
  | .native _ args => (args.map referencedSymbols).flatten
  | .literal _ => []

/-- A schema the record determines at given operand and result
counts: the count-binding verdict accepts on both sides, so
optional and variadic slots bind uniquely by counts alone, and
there are no region or successor slots and no required
attribute, whose values the record does not carry. A
segment-sized slot or an ambiguous count binding is not
determined and keeps compilation `unknown`. -/
def determinedSchema (d : Declaration)
    (operandCount resultCount : Nat) : Bool :=
  countVerdict
      (d.schema.operands.map PortSlot.arity) operandCount =
    .accept &&
  countVerdict
      (d.schema.results.map PortSlot.arity) resultCount =
    .accept &&
  d.schema.regions.isEmpty &&
  d.schema.successors.isEmpty &&
  (d.schema.properties ++ d.schema.inherentAttrs).all
    (fun s => s.presence.mayBeAbsent)

/-- A segment-sized operand slot is never determined by counts:
its segment attribute, which the record does not carry, decides
the binding. -/
theorem determinedSchema_false_of_segment {d : Declaration}
    {operandCount resultCount : Nat}
    (hseg : hasSegmentSlot
      (d.schema.operands.map PortSlot.arity) = true) :
    determinedSchema d operandCount resultCount = false := by
  unfold determinedSchema countVerdict
  by_cases h0 : countAssignments
      (d.schema.operands.map PortSlot.arity) operandCount = 0
  · simp [h0]
  · simp [h0, hseg]

/-- The declaration a DAG operation node resolves to, when the
resolution environment and the declaration context both supply
it. -/
def nodeDecl (env : Environment) (res : Resolution)
    (name : String) : Option Declaration :=
  (resolve? res name).bind env.lookup

/-- Whether the schema declares attribute slots in either
storage channel. -/
def hasAttrs (d : Declaration) : Bool :=
  !(d.schema.properties.isEmpty && d.schema.inherentAttrs.isEmpty)

/-- A layout the schema determines: each channel's slot names
appear in schema order, operand slots are single (a variadic
operand's DAG argument count does not align positionally), and
there are no region or successor slots. A layout disagreeing
with the schema determines nothing. -/
def layoutValid (d : Declaration) (layout : List ArgSlot) : Bool :=
  (layout.filterMap (fun slot => match slot with
      | .operand n => some n | _ => none)) ==
    d.schema.operands.map PortSlot.name &&
  (layout.filterMap (fun slot => match slot with
      | .property n => some n | _ => none)) ==
    d.schema.properties.map AttrSlot.name &&
  (layout.filterMap (fun slot => match slot with
      | .inherent n => some n | _ => none)) ==
    d.schema.inherentAttrs.map AttrSlot.name &&
  d.schema.operands.all (fun s => s.arity == .single) &&
  d.schema.regions.isEmpty &&
  d.schema.successors.isEmpty

/-- A DAG node usable at an attribute position: a bound symbol,
or a literal inside the attribute grammar. A literal outside
the grammar, a native leaf, and an operation node are not
determined attribute values. -/
def attrNode : RuleDag → Bool
  | .symbol _ => true
  | .literal text => (Exchange.parseAttrValue text).isSome
  | _ => false

/-- A DAG node usable as a value: a bound symbol, or a flat
operation node with exactly one result value whose arguments
are determined at their positions — value nodes at operand
positions, attribute nodes at attribute positions under a
supplied layout. Native leaves and literals are not value
nodes. -/
def valueNodeFuel (env : Environment) (res : Resolution)
    (layouts : Layouts) : Nat → RuleDag → Bool
  | 0, _ => false
  | _ + 1, .symbol _ => true
  | fuel + 1, .op name _ args =>
      match nodeDecl env res name with
      | some d =>
          if hasAttrs d then
            match layout? layouts name with
            | some layout =>
                layoutValid d layout &&
                args.length == layout.length &&
                countVerdict
                    (d.schema.results.map PortSlot.arity) 1 =
                  .accept &&
                (layout.zip args).all (fun p => match p with
                  | (.operand _, arg) =>
                      valueNodeFuel env res layouts fuel arg
                  | (_, arg) => attrNode arg)
            | none => false
          else
            determinedSchema d args.length 1 &&
            args.all (valueNodeFuel env res layouts fuel)
      | none => false
  | _ + 1, .native _ _ => false
  | _ + 1, .literal _ => false

def valueNode (env : Environment) (res : Resolution)
    (layouts : Layouts) (dag : RuleDag) : Bool :=
  valueNodeFuel env res layouts (dag.size + 1) dag

/-- The source DAG shape compilation requires: a determined
operation root whose arguments are determined at their
positions. The root may carry several results; each is replaced
by one result DAG. -/
def sourceShape (env : Environment) (res : Resolution)
    (layouts : Layouts) (rule : DeclarativeRule) : Bool :=
  match rule.source with
  | .op name _ args =>
      match nodeDecl env res name with
      | some d =>
          if hasAttrs d then
            match layout? layouts name with
            | some layout =>
                layoutValid d layout &&
                args.length == layout.length &&
                countVerdict
                    (d.schema.results.map PortSlot.arity)
                    rule.results.length = .accept &&
                (layout.zip args).all (fun p => match p with
                  | (.operand _, arg) => valueNode env res layouts arg
                  | (_, arg) => attrNode arg)
            | none => false
          else
            determinedSchema d args.length rule.results.length &&
            args.all (valueNode env res layouts)
      | none => false
  | _ => false

/-- Symbols used at attribute positions, and symbols the source
binds at attribute positions. The channels are separate: a
value-bound symbol does not supply an attribute position, and
conversely. -/
def attrSymbolsFuel (layouts : Layouts) :
    Nat → RuleDag → List String
  | 0, _ => []
  | _ + 1, .symbol _ => []
  | fuel + 1, .op name _ args =>
      match layout? layouts name with
      | some layout =>
          ((layout.zip args).map (fun p => match p with
            | (.operand _, arg) => attrSymbolsFuel layouts fuel arg
            | (_, .symbol n) => [n]
            | (_, arg) => attrSymbolsFuel layouts fuel arg)).flatten
      | none => (args.map (attrSymbolsFuel layouts fuel)).flatten
  | fuel + 1, .native _ args =>
      (args.map (attrSymbolsFuel layouts fuel)).flatten
  | _ + 1, .literal _ => []

def attrSymbols (layouts : Layouts) (dag : RuleDag) :
    List String :=
  attrSymbolsFuel layouts (dag.size + 1) dag

/-- Symbols the source binds at attribute positions: argument
names and symbol arguments there. -/
def boundAttrNames (layouts : Layouts) (rule : DeclarativeRule) :
    List String :=
  match rule.source with
  | .op name argNames args =>
      match layout? layouts name with
      | some layout =>
          ((layout.zip (argNames.zip args)).map (fun p =>
            match p with
            | (.operand _, _) => []
            | (_, (some n, .symbol m)) => [n, m]
            | (_, (some n, _)) => [n]
            | (_, (none, .symbol m)) => [m]
            | _ => [])).flatten
      | none => []
  | _ => []

/-- Compilation verdict for one ingested rule. Acceptance means
the record determines a candidate generator; it does not accept
any rewrite. Every gap — native body, constraint body, unresolved
name, non-flat schema, missing layout, unbound symbol — is
`unknown`, never a rejection of the rule and never a guessed
construction. -/
def compileVerdict (env : Environment) (res : Resolution)
    (layouts : Layouts) (rule : DeclarativeRule) : Verdict :=
  if rule.verdict (res.map Prod.fst) = .accept &&
      sourceShape env res layouts rule &&
      rule.results.all (valueNode env res layouts) &&
      rule.supplemental.all (valueNode env res layouts) &&
      (rule.results ++ rule.supplemental).all (fun dag =>
        (referencedSymbols dag).all
          (fun s => s ∈ boundNames rule.source) &&
        (attrSymbols layouts dag).all
          (fun s => s ∈ boundAttrNames layouts rule))
  then .accept else .unknown

theorem compileVerdict_ne_reject (env : Environment)
    (res : Resolution) (layouts : Layouts)
    (rule : DeclarativeRule) :
    compileVerdict env res layouts rule ≠ .reject := by
  unfold compileVerdict
  split <;> simp

/-- A native leaf keeps compilation unknown: the body behind the
declared name is not modeled, so no candidate is generated from
it and none is approximated. -/
theorem compileVerdict_unknown_of_native {env : Environment}
    {res : Resolution} {layouts : Layouts}
    {rule : DeclarativeRule}
    (h : rule.dags.any RuleDag.hasNative = true) :
    compileVerdict env res layouts rule = .unknown := by
  unfold compileVerdict
  rw [ite_eq_right]
  simp [DeclarativeRule.verdict_unknown_of_native h]

/-- A constraint DAG keeps compilation unknown: multi-entity
constraints are bodies, and an undecided constraint does not
collapse to a satisfied one. -/
theorem compileVerdict_unknown_of_constraint
    {env : Environment} {res : Resolution} {layouts : Layouts}
    {rule : DeclarativeRule}
    (h : rule.constraints ≠ []) :
    compileVerdict env res layouts rule = .unknown := by
  unfold compileVerdict
  rw [ite_eq_right]
  have hbody : rule.bodyReasons ≠ [] := by
    unfold DeclarativeRule.bodyReasons
    simp [h]
  have hverd : rule.verdict (res.map Prod.fst) ≠ .accept := by
    unfold DeclarativeRule.verdict
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hcond
      exact absurd hcond.2 hbody
    · simp
  simp [hverd]

/-- The operation defining a value in the graph, if present.
Duplicate definitions are a well-formedness question; matching
takes the first and the morphism judgment decides the rest. -/
def definingOp (g : Graph) (v : ValueId) : Option Operation :=
  (Definition.regionOps g.body).find?
    (fun op => v ∈ op.results.map Prod.fst)

/-- Host attribute term at a layout position, by slot name in
its storage channel. Absence is no term, never a default. -/
def hostAttr (op : Operation) : ArgSlot → Option Term
  | .operand _ => none
  | .property n => op.properties.lookup n
  | .inherent n => op.inherentAttrs.lookup n

/-- Match a value node against a host value, extending both
binding channels. Declaration identity and operand structure
must agree; a symbol binds or checks equality; an attribute
position binds its symbol or checks its literal against the
host term, and an absent host attribute matches neither. Fuel
exhaustion is no match. -/
def matchNode (env : Environment) (res : Resolution)
    (layouts : Layouts) (g : Graph) :
    Nat → RuleDag → ValueId → Binding → AttrBinding →
      Option (Binding × AttrBinding)
  | 0, _, _, _, _ => none
  | _ + 1, .symbol name, v, b, ab =>
      (bindName b name v).map (fun b' => (b', ab))
  | fuel + 1, .op name argNames args, v, b, ab =>
      match definingOp g v, resolve? res name with
      | some op, some decl =>
          if op.decl = decl && argNames.length = args.length then
            matchPositions env res layouts g fuel op
              (layout? layouts name) args argNames op.operands b ab
          else none
      | _, _ => none
  | _ + 1, .native _ _, _, _, _ => none
  | _ + 1, .literal _, _, _, _ => none
where
  matchPositions (env : Environment) (res : Resolution)
      (layouts : Layouts) (g : Graph) (fuel : Nat)
      (op : Operation) :
      Option (List ArgSlot) → List RuleDag →
        List (Option String) → List ValueId → Binding →
        AttrBinding → Option (Binding × AttrBinding)
    | none, [], _, [], b, ab => some (b, ab)
    | none, dag :: dags, name :: names, v :: vs, b, ab =>
        match matchNode env res layouts g fuel dag v b ab with
        | some (b', ab') =>
            match name with
            | some n =>
                match bindName b' n v with
                | some b'' =>
                    matchPositions env res layouts g fuel op none
                      dags names vs b'' ab'
                | none => none
            | none =>
                matchPositions env res layouts g fuel op none
                  dags names vs b' ab'
        | none => none
    | some [], [], _, [], b, ab => some (b, ab)
    | some (.operand _ :: slots), dag :: dags, name :: names,
        v :: vs, b, ab =>
        match matchNode env res layouts g fuel dag v b ab with
        | some (b', ab') =>
            match name with
            | some n =>
                match bindName b' n v with
                | some b'' =>
                    matchPositions env res layouts g fuel op
                      (some slots) dags names vs b'' ab'
                | none => none
            | none =>
                matchPositions env res layouts g fuel op
                  (some slots) dags names vs b' ab'
        | none => none
    | some (slot :: slots), dag :: dags, name :: names, vs,
        b, ab =>
        match hostAttr op slot, dag with
        | some term, .symbol sym =>
            match bindAttrName ab sym term with
            | some ab' =>
                match name with
                | some n =>
                    match bindAttrName ab' n term with
                    | some ab'' =>
                        matchPositions env res layouts g fuel op
                          (some slots) dags names vs b ab''
                    | none => none
                | none =>
                    matchPositions env res layouts g fuel op
                      (some slots) dags names vs b ab'
            | none => none
        | some term, .literal text =>
            match Exchange.parseAttrValue text with
            | some lit =>
                if Term.beq lit term then
                  match name with
                  | some n =>
                      match bindAttrName ab n term with
                      | some ab' =>
                          matchPositions env res layouts g fuel op
                            (some slots) dags names vs b ab'
                      | none => none
                  | none =>
                      matchPositions env res layouts g fuel op
                        (some slots) dags names vs b ab
                else none
            | none => none
        | _, _ => none
    | _, _, _, _, _, _ => none

/-- Match a source root against a host occurrence. -/
def matchRoot (env : Environment) (res : Resolution)
    (layouts : Layouts) (g : Graph)
    (fuel : Nat) (rule : DeclarativeRule) (op : Operation) :
    Option (Binding × AttrBinding) :=
  match rule.source with
  | .op name argNames args =>
      match resolve? res name with
      | some decl =>
          if op.decl = decl && argNames.length = args.length then
            matchNode.matchPositions env res layouts g fuel op
              (layout? layouts name) args argNames op.operands
              [] []
          else none
      | none => none
  | _ => none

/-- Fresh value identities start above every host value, so
constructed definitions cannot capture a host definition. -/
def freshBase (g : Graph) : Nat :=
  (Splice.hostValues g).foldr max 0 + 1

theorem le_foldr_max {vs : List Nat} {v : Nat} (h : v ∈ vs) :
    v ≤ vs.foldr max 0 := by
  induction vs with
  | nil => simp at h
  | cons w vs ih =>
      rw [List.mem_cons] at h
      simp only [List.foldr_cons]
      cases h with
      | inl h => subst h; exact Nat.le_max_left _ _
      | inr h => exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem lt_freshBase_of_mem {g : Graph} {v : ValueId}
    (h : v ∈ Splice.hostValues g) : v < freshBase g :=
  Nat.lt_succ_of_le (le_foldr_max h)

/-- Attribute term a result position constructs: a bound
symbol's term or a parsed literal. Anything else constructs
nothing. -/
def buildAttr (attrBinding : AttrBinding) : RuleDag → Option Term
  | .symbol name => attrBinding.lookup name
  | .literal text => Exchange.parseAttrValue text
  | _ => none

/-- Build the operations for a value node, returning the inserted
operations, the value it produces, the extended type list, and
the next fresh identity. Attribute positions construct their
terms into the declared storage channel. The expected type, when
supplied, is the matched root result type this node replaces;
otherwise an operand type is proposed. Both are proposal data
for the morphism judgment to check, not claims. -/
def buildNode (env : Environment) (res : Resolution)
    (layouts : Layouts)
    (types : List (ValueId × Term)) (binding : Binding)
    (attrBinding : AttrBinding) :
    Nat → Nat → RuleDag → Option Term →
      Option (List Operation × ValueId ×
        List (ValueId × Term) × Nat)
  | 0, _, _, _ => none
  | _ + 1, _, .symbol name, _ =>
      (binding.lookup name).map (fun v => ([], v, types, 0))
  | fuel + 1, fresh, .op name _ args, expected =>
      match resolve? res name with
      | some decl =>
          match buildPositions env res layouts types binding
              attrBinding fuel fresh (layout? layouts name) args with
          | some (ops, values, props, inherents, types', fresh') =>
              let operandType := values.head?.bind
                (Typing.typeOf? types')
              let resultType :=
                expected.getD (operandType.getD (Term.var 0))
              let op : Operation :=
                ⟨decl, values, [(fresh', resultType)], props,
                  inherents, [], [], []⟩
              some (ops ++ [op], fresh',
                (fresh', resultType) :: types', fresh' + 1)
          | none => none
      | none => none
  | _ + 1, _, .native _ _, _ => none
  | _ + 1, _, .literal _, _ => none
where
  buildPositions (env : Environment) (res : Resolution)
      (layouts : Layouts)
      (types : List (ValueId × Term)) (binding : Binding)
      (attrBinding : AttrBinding) :
      Nat → Nat → Option (List ArgSlot) → List RuleDag →
        Option (List Operation × List ValueId ×
          List (String × Term) × List (String × Term) ×
          List (ValueId × Term) × Nat)
    | _, fresh, none, [] => some ([], [], [], [], types, fresh)
    | fuel, fresh, none, dag :: dags =>
        match buildNode env res layouts types binding attrBinding
            fuel fresh dag none with
        | some (ops, v, types', fresh') =>
            match buildPositions env res layouts types' binding
                attrBinding fuel fresh' none dags with
            | some (ops', values, props, inherents, types'',
                fresh'') =>
                some (ops ++ ops', v :: values, props, inherents,
                  types'', fresh'')
            | none => none
        | none => none
    | _, fresh, some [], [] =>
        some ([], [], [], [], types, fresh)
    | fuel, fresh, some (.operand _ :: slots), dag :: dags =>
        match buildNode env res layouts types binding attrBinding
            fuel fresh dag none with
        | some (ops, v, types', fresh') =>
            match buildPositions env res layouts types' binding
                attrBinding fuel fresh' (some slots) dags with
            | some (ops', values, props, inherents, types'',
                fresh'') =>
                some (ops ++ ops', v :: values, props, inherents,
                  types'', fresh'')
            | none => none
        | none => none
    | fuel, fresh, some (.property n :: slots), dag :: dags =>
        match buildAttr attrBinding dag with
        | some term =>
            match buildPositions env res layouts types binding
                attrBinding fuel fresh (some slots) dags with
            | some (ops, values, props, inherents, types', fresh') =>
                some (ops, values, (n, term) :: props, inherents,
                  types', fresh')
            | none => none
        | none => none
    | fuel, fresh, some (.inherent n :: slots), dag :: dags =>
        match buildAttr attrBinding dag with
        | some term =>
            match buildPositions env res layouts types binding
                attrBinding fuel fresh (some slots) dags with
            | some (ops, values, props, inherents, types', fresh') =>
                some (ops, values, props, (n, term) :: inherents,
                  types', fresh')
            | none => none
        | none => none
    | _, _, _, _ => none

/-- Build supplemental then result DAGs in order, threading fresh
identities and types. Supplemental values are discarded, as
upstream; result values rewire the matched root's results. -/
def buildResults (env : Environment) (res : Resolution)
    (layouts : Layouts)
    (types : List (ValueId × Term)) (binding : Binding)
    (attrBinding : AttrBinding)
    (fuel fresh : Nat) (supplemental : List RuleDag)
    (results : List (RuleDag × Option Term)) :
    Option (List Operation × List ValueId) :=
  let rec goSupp : Nat → List (ValueId × Term) → List RuleDag →
      Option (List Operation × List (ValueId × Term) × Nat)
    | fresh, types, [] => some ([], types, fresh)
    | fresh, types, dag :: dags =>
        match buildNode env res layouts types binding attrBinding
            fuel fresh dag none with
        | some (ops, _, types', fresh') =>
            match goSupp fresh' types' dags with
            | some (ops', types'', fresh'') =>
                some (ops ++ ops', types'', fresh'')
            | none => none
        | none => none
  let rec goRes : Nat → List (ValueId × Term) →
      List (RuleDag × Option Term) →
        Option (List Operation × List ValueId)
    | _, _, [] => some ([], [])
    | fresh, types, (dag, expected) :: rest =>
        match buildNode env res layouts types binding attrBinding
            fuel fresh dag expected with
        | some (ops, v, types', fresh') =>
            match goRes fresh' types' rest with
            | some (ops', values) =>
                some (ops ++ ops', v :: values)
            | none => none
        | none => none
  match goSupp fresh types supplemental with
  | some (ops, types', fresh') =>
      (goRes fresh' types' results).map
        (fun (ops', values) => (ops ++ ops', values))
  | none => none

/-- Replace the operation at a path by the inserted operations,
rewiring uses of the matched results in what follows the
occurrence: later operations in its block, later operations
around each enclosing operation on the path, every other block,
and (by the caller) the boundary outputs. Uses the occurrence
cannot dominate are left naming the matched results, for the
morphism judgment to reject or leave unknown; the construction
does not repair them. -/
def replaceInRegion (fuel : Nat) (inserted : List Operation)
    (rewire : Splice.Renaming) :
    Canonicalize.Path → Region → Region
  | .here bi oi, ⟨kind, blocks⟩ =>
      ⟨kind, blocks.zipIdx.map (fun (block, i) =>
        if i = bi then
          ⟨block.id, block.args,
            block.ops.take oi ++ inserted ++
              (block.ops.drop (oi + 1)).map
                (Splice.renameOp fuel rewire)⟩
        else
          ⟨block.id, block.args,
            block.ops.map (Splice.renameOp fuel rewire)⟩)⟩
  | .descend bi oi ri rest, ⟨kind, blocks⟩ =>
      ⟨kind, blocks.zipIdx.map (fun (block, i) =>
        if i = bi then
          ⟨block.id, block.args,
            block.ops.zipIdx.map (fun (op, j) =>
              if j = oi then
                { op with
                  regions := op.regions.zipIdx.map
                    (fun (r, k) =>
                      if k = ri then
                        replaceInRegion fuel inserted rewire
                          rest r
                      else r) }
              else if oi < j then
                Splice.renameOp fuel rewire op
              else op)⟩
        else
          ⟨block.id, block.args,
            block.ops.map (Splice.renameOp fuel rewire)⟩)⟩

/-- One candidate target: splice the built operations at the
matched occurrence path, at any region depth, and rewire its
results in following uses and boundary outputs. -/
def candidateAtPath (env : Environment) (res : Resolution)
    (layouts : Layouts) (fuel : Nat) (rule : DeclarativeRule) (g : Graph)
    (path : Canonicalize.Path) : Option Graph :=
  match Canonicalize.opAtPath g.body path with
  | some op =>
      match matchRoot env res layouts g fuel rule op with
      | some (binding, attrBinding) =>
          let types := g.boundary.inputs ++
            Typing.regionTypedDefs g.body
          let expected := op.results.map
            (fun r => some r.2)
          match buildResults env res layouts types binding attrBinding fuel
              (freshBase g) rule.supplemental
              (rule.results.zip expected) with
          | some (inserted, values) =>
              if values.length = op.results.length then
                let rewire : Splice.Renaming :=
                  (op.results.map Prod.fst).zip values
                some { g with
                  boundary := ⟨g.boundary.inputs,
                    g.boundary.outputs.map (fun output =>
                      (Splice.renameValue rewire output.1,
                        output.2))⟩
                  body := replaceInRegion fuel inserted rewire
                    path g.body }
              else none
          | none => none
      | none => none
  | none => none

/-- A compiled rule as an engine rule. An uncompiled rule proposes
nothing; the family verdict, not silence, records why. -/
def toRule (env : Environment) (res : Resolution)
    (layouts : Layouts) (fuel : Nat)
    (rule : DeclarativeRule) : Engine.Rule where
  name := rule.id
  propose := fun g =>
    if compileVerdict env res layouts rule = .accept then
      (Canonicalize.allPaths fuel g.body).filterMap
        (candidateAtPath env res layouts fuel rule g)
    else []

/-- An uncompiled rule proposes no candidate. In particular a
native or constraint rule never generates an approximated
rewrite. -/
theorem toRule_propose_nil_of_unknown {env : Environment}
    {res : Resolution} {layouts : Layouts} {fuel : Nat}
    {rule : DeclarativeRule} {g : Graph}
    (h : compileVerdict env res layouts rule = .unknown) :
    (toRule env res layouts fuel rule).propose g = [] := by
  unfold toRule
  dsimp only
  rw [ite_eq_right (by simp [h])]

/-- Benefit-descending insertion: enumeration order is declared
benefit order, as upstream. -/
def insertByBenefit (rule : DeclarativeRule) :
    List DeclarativeRule → List DeclarativeRule
  | [] => [rule]
  | other :: rest =>
      if other.benefit ≤ rule.benefit then rule :: other :: rest
      else other :: insertByBenefit rule rest

def sortByBenefit : List DeclarativeRule → List DeclarativeRule
  | [] => []
  | rule :: rest => insertByBenefit rule (sortByBenefit rest)

theorem mem_insertByBenefit {rule other : DeclarativeRule}
    {rules : List DeclarativeRule} :
    other ∈ insertByBenefit rule rules ↔
      other = rule ∨ other ∈ rules := by
  induction rules with
  | nil => simp [insertByBenefit]
  | cons head rest ih =>
      unfold insertByBenefit
      split
      · simp [eq_comm]
      · simp only [List.mem_cons, ih]
        tauto

theorem mem_sortByBenefit {rule : DeclarativeRule}
    {rules : List DeclarativeRule} :
    rule ∈ sortByBenefit rules ↔ rule ∈ rules := by
  induction rules with
  | nil => simp [sortByBenefit]
  | cons head rest ih =>
      simp only [sortByBenefit, mem_insertByBenefit, ih,
        List.mem_cons]

/-- Family verdict: registry identity uniqueness and every rule's
compilation verdict. An uncompiled rule makes the family
`unknown`, never silently absent; duplicate identities reject. -/
def familyVerdict (env : Environment) (res : Resolution)
    (layouts : Layouts) (reg : DeclarativeRuleRegistry) :
    Verdict :=
  Verdict.and reg.verdict
    (allVerdict (reg.map (compileVerdict env res layouts)))

theorem familyVerdict_ne_accept_of_unknown
    {env : Environment} {res : Resolution} {layouts : Layouts}
    {reg : DeclarativeRuleRegistry} {rule : DeclarativeRule}
    (hmem : rule ∈ reg)
    (hunk : compileVerdict env res layouts rule = .unknown) :
    familyVerdict env res layouts reg ≠ .accept := by
  intro h
  unfold familyVerdict at h
  rw [Verdict.and_accept_iff] at h
  rw [allVerdict_accept_iff] at h
  have := h.2 _ (List.mem_map.mpr ⟨rule, hmem, rfl⟩)
  rw [hunk] at this
  exact absurd this (by decide)

/-- The family as engine rules, in benefit order. Only compiled
rules propose; uncompiled rules remain in the family verdict. -/
def familyRules (env : Environment) (res : Resolution)
    (layouts : Layouts) (fuel : Nat)
    (reg : DeclarativeRuleRegistry) : List Engine.Rule :=
  ((sortByBenefit reg).filter
    (fun rule =>
      compileVerdict env res layouts rule = .accept)).map
    (toRule env res layouts fuel)

/-- Every compiled rule in the registry reaches the engine: batch
compilation drops no determined rule. -/
theorem mem_familyRules_of_compiled {env : Environment}
    {res : Resolution} {layouts : Layouts} {fuel : Nat}
    {reg : DeclarativeRuleRegistry} {rule : DeclarativeRule}
    (hmem : rule ∈ reg)
    (hcomp : compileVerdict env res layouts rule = .accept) :
    toRule env res layouts fuel rule ∈
      familyRules env res layouts fuel reg := by
  unfold familyRules
  rw [List.mem_map]
  exact ⟨rule, List.mem_filter.mpr
    ⟨mem_sortByBenefit.mpr hmem, by simp [hcomp]⟩, rfl⟩

/-- Declarative rules through the greedy engine unchanged: same
morphism judgment, same report taxonomy, blocked never
converged, empty family skipped. -/
def runDeclarative (ec : Engine.Context) (res : Resolution)
    (layouts : Layouts) (fuel : Nat)
    (reg : DeclarativeRuleRegistry) (g : Graph) :
    Engine.Outcome :=
  Engine.run ec
    (familyRules ec.declarations.environment res layouts fuel reg)
    fuel g

/-- An applied declarative step's target is well-formed and
cast-free, by morphism acceptance. Compilation adds no acceptance
of its own. -/
theorem applied_wellFormed {ec : Engine.Context}
    {res : Resolution} {layouts : Layouts} {fuel : Nat}
    {rule : DeclarativeRule} {src tgt : Graph}
    (h : Engine.candidateVerdict ec
        (toRule ec.declarations.environment res layouts fuel rule)
        src tgt = .accept) :
    WellFormed.graphVerdict ec.declarations ec.oracle ec.wfFuel
        ec.noTerminator tgt = .accept ∧
      castResidueVerdict (Definition.regionOps tgt.body) =
        .accept :=
  Engine.applied_target_wellFormed h

example (ec : Engine.Context) (res : Resolution)
    (layouts : Layouts) (g : Graph) :
    (runDeclarative ec res layouts 3 [] g).report = .skipped := rfl

/-! Specification examples: a flat body-free rule compiles and
proposes at a matching occurrence; the same rule with a native
result or a constraint does not compile and proposes nothing. -/

private def exampleDecl (name : String) (operands results : Nat) :
    Declaration where
  id := ⟨"test", name⟩
  schema := ⟨(List.range operands).map
      (fun _ => ⟨"operand", .single, .top⟩),
    (List.range results).map (fun _ => ⟨"result", .single, .top⟩),
    [], [], [], [], .top⟩
  provenance := "example"
  exactness := ⟨.exact, .modeled⟩

private def exampleEnv : Environment :=
  ⟨[exampleDecl "add" 2 1, exampleDecl "mul" 2 1]⟩

private def exampleRes : Resolution :=
  [("AddOp", ⟨"test", "add"⟩), ("MulOp", ⟨"test", "mul"⟩)]

private def exampleRule : DeclarativeRule where
  id := "add-to-mul"
  source := .op "AddOp" [some "x", some "y"]
    [.symbol "x", .symbol "y"]
  results := [.op "MulOp" [none, none] [.symbol "x", .symbol "y"]]
  constraints := []
  supplemental := []
  benefitDelta := 0
  provenance := "example"

private def exampleGraph : Graph where
  boundary := ⟨[(0, .ctor .type ⟨"builtin", "i32"⟩ []),
    (1, .ctor .type ⟨"builtin", "i32"⟩ [])],
    [(2, .ctor .type ⟨"builtin", "i32"⟩ [])]⟩
  body := ⟨.ssacfg, [⟨0, [],
    [⟨⟨"test", "add"⟩, [0, 1],
      [(2, .ctor .type ⟨"builtin", "i32"⟩ [])],
      [], [], [], [], []⟩]⟩]⟩

#guard compileVerdict exampleEnv exampleRes [] exampleRule = .accept
#guard ((toRule exampleEnv exampleRes [] 4 exampleRule).propose
  exampleGraph).length = 1
#guard compileVerdict exampleEnv exampleRes []
    ({ exampleRule with
      results := [.native "expr" [.symbol "x"]] } :
      DeclarativeRule) = .unknown
#guard ((toRule exampleEnv exampleRes [] 4
    ({ exampleRule with
      results := [.native "expr" [.symbol "x"]] } :
      DeclarativeRule)).propose
    exampleGraph).length = 0
#guard compileVerdict exampleEnv exampleRes []
    ({ exampleRule with
      constraints := [.op "MulOp" [none, none]
        [.symbol "x", .symbol "y"]] } :
      DeclarativeRule) = .unknown
#guard compileVerdict exampleEnv [] [] exampleRule = .unknown
/-! Non-flat schemas compile exactly when counts determine the
binding: a variadic operand slot at a fixed DAG count does, two
optional slots sharing one argument and a segment-sized slot do
not. Nested occurrences propose like top-level ones. -/

private def exampleArityDecl (name : String)
    (operands : List SlotArity) : Declaration where
  id := ⟨"test", name⟩
  schema := ⟨operands.map (fun a => ⟨"operand", a, .top⟩),
    [⟨"result", .single, .top⟩], [], [], [], [], .top⟩
  provenance := "example"
  exactness := ⟨.exact, .modeled⟩

private def exampleArityEnv : Environment :=
  ⟨[exampleArityDecl "var" [.variadic],
    exampleArityDecl "amb" [.optional, .optional],
    exampleArityDecl "seg" [.variadicOfVariadic "segments"],
    exampleDecl "wrap" 0 1, exampleDecl "mul" 2 1]⟩

private def exampleArityRes : Resolution :=
  [("VarOp", ⟨"test", "var"⟩), ("AmbOp", ⟨"test", "amb"⟩),
   ("SegOp", ⟨"test", "seg"⟩), ("MulOp", ⟨"test", "mul"⟩)]

private def exampleArityRule (opName : String)
    (args : List RuleDag) : DeclarativeRule where
  id := opName
  source := .op opName (args.map (fun _ => none)) args
  results := [.symbol "x"]
  constraints := []
  supplemental := []
  benefitDelta := 0
  provenance := "example"

#guard compileVerdict exampleArityEnv exampleArityRes []
    (exampleArityRule "VarOp" [.symbol "x", .symbol "y"]) =
  .accept
#guard compileVerdict exampleArityEnv exampleArityRes []
    (exampleArityRule "AmbOp" [.symbol "x"]) = .unknown
#guard compileVerdict exampleArityEnv exampleArityRes []
    (exampleArityRule "SegOp" [.symbol "x", .symbol "y"]) =
  .unknown

private def exampleNestedGraph : Graph where
  boundary := ⟨[(0, .ctor .type ⟨"builtin", "i32"⟩ []),
    (1, .ctor .type ⟨"builtin", "i32"⟩ [])],
    [(3, .ctor .type ⟨"builtin", "i32"⟩ [])]⟩
  body := ⟨.ssacfg, [⟨0, [],
    [⟨⟨"test", "wrap"⟩, [],
      [(3, .ctor .type ⟨"builtin", "i32"⟩ [])],
      [], [], [], [],
      [⟨.ssacfg, [⟨1, [],
        [⟨⟨"test", "add"⟩, [0, 1],
          [(2, .ctor .type ⟨"builtin", "i32"⟩ [])],
          [], [], [], [], []⟩]⟩]⟩]⟩]⟩]⟩

private def exampleNestedEnv : Environment :=
  ⟨[exampleDecl "add" 2 1, exampleDecl "mul" 2 1,
    exampleDecl "wrap" 0 1]⟩

#guard ((toRule exampleNestedEnv exampleRes [] 4 exampleRule).propose
  exampleNestedGraph).length = 1
#guard ((toRule exampleNestedEnv exampleRes [] 4 exampleRule).propose
    exampleNestedGraph).all (fun g =>
      (Definition.regionOps g.body).any
        (fun op => op.decl = ⟨"test", "mul"⟩) &&
      !(Definition.regionOps g.body).any
        (fun op => op.decl = ⟨"test", "add"⟩))

#guard familyVerdict exampleEnv exampleRes [] [exampleRule,
    ({ { exampleRule with id := "native" } with
      results := [.native "expr" [.symbol "x"]] } :
      DeclarativeRule)] = .unknown

/-! Attribute positions under a supplied layout: a required
inherent attribute binds by symbol and is constructed into the
result, a literal matches only its host term and constructs its
parsed term, and without the layout compilation stays unknown. -/

private def exampleAttrDecl (name : String) : Declaration where
  id := ⟨"test", name⟩
  schema := ⟨[⟨"input", .single, .top⟩],
    [⟨"result", .single, .top⟩], [],
    [⟨"scale", ⟨false, none⟩, .top⟩], [], [], .top⟩
  provenance := "example"
  exactness := ⟨.exact, .modeled⟩

private def exampleAttrEnv : Environment :=
  ⟨[exampleAttrDecl "scaled", exampleAttrDecl "rescaled"]⟩

private def exampleAttrRes : Resolution :=
  [("ScaledOp", ⟨"test", "scaled"⟩),
   ("RescaledOp", ⟨"test", "rescaled"⟩)]

private def exampleLayouts : Layouts :=
  [("ScaledOp", [.inherent "scale", .operand "input"]),
   ("RescaledOp", [.operand "input", .inherent "scale"])]

private def exampleAttrRule : DeclarativeRule where
  id := "rescale"
  source := .op "ScaledOp" [some "a", some "x"]
    [.symbol "a", .symbol "x"]
  results := [.op "RescaledOp" [none, none]
    [.symbol "x", .symbol "a"]]
  constraints := []
  supplemental := []
  benefitDelta := 0
  provenance := "example"

private def exampleAttrGraph : Graph where
  boundary := ⟨[(0, .ctor .type ⟨"builtin", "i32"⟩ [])],
    [(1, .ctor .type ⟨"builtin", "i32"⟩ [])]⟩
  body := ⟨.ssacfg, [⟨0, [],
    [⟨⟨"test", "scaled"⟩, [0],
      [(1, .ctor .type ⟨"builtin", "i32"⟩ [])],
      [], [("scale", .int 2)], [], [], []⟩]⟩]⟩

#guard compileVerdict exampleAttrEnv exampleAttrRes
    exampleLayouts exampleAttrRule = .accept
#guard compileVerdict exampleAttrEnv exampleAttrRes []
    exampleAttrRule = .unknown
#guard ((toRule exampleAttrEnv exampleAttrRes exampleLayouts 4
    exampleAttrRule).propose exampleAttrGraph).length = 1
#guard ((toRule exampleAttrEnv exampleAttrRes exampleLayouts 4
    exampleAttrRule).propose exampleAttrGraph).all (fun g =>
      (Definition.regionOps g.body).any (fun op =>
        op.decl = ⟨"test", "rescaled"⟩ &&
        op.inherentAttrs.length == 1 && (op.inherentAttrs.lookup "scale").map (Term.beq · (.int 2)) == some true))

private def exampleLiteralRule (lit : String) : DeclarativeRule where
  id := "rescale-literal"
  source := .op "ScaledOp" [none, some "x"]
    [.literal lit, .symbol "x"]
  results := [.op "RescaledOp" [none, none]
    [.symbol "x", .literal "3"]]
  constraints := []
  supplemental := []
  benefitDelta := 0
  provenance := "example"

#guard compileVerdict exampleAttrEnv exampleAttrRes
    exampleLayouts (exampleLiteralRule "2") = .accept
#guard ((toRule exampleAttrEnv exampleAttrRes exampleLayouts 4
    (exampleLiteralRule "2")).propose exampleAttrGraph).all
    (fun g => (Definition.regionOps g.body).any (fun op =>
      op.decl = ⟨"test", "rescaled"⟩ &&
      op.inherentAttrs.length == 1 && (op.inherentAttrs.lookup "scale").map (Term.beq · (.int 3)) == some true))
#guard ((toRule exampleAttrEnv exampleAttrRes exampleLayouts 4
    (exampleLiteralRule "5")).propose exampleAttrGraph).length = 0
#guard compileVerdict exampleAttrEnv exampleAttrRes
    exampleLayouts (exampleLiteralRule "not a literal") = .unknown


#print axioms determinedSchema_false_of_segment
#print axioms bindName_lookup
#print axioms compileVerdict_ne_reject
#print axioms compileVerdict_unknown_of_native
#print axioms compileVerdict_unknown_of_constraint
#print axioms lt_freshBase_of_mem
#print axioms toRule_propose_nil_of_unknown
#print axioms mem_sortByBenefit
#print axioms familyVerdict_ne_accept_of_unknown
#print axioms mem_familyRules_of_compiled
#print axioms applied_wellFormed

end DeclarativeEngine

end Essence
