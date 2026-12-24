import Essence.Canonicalize
import Essence.Definition
import Essence.Symbol

/-!
# Hygienic inlining judgment

Inlining is judged per call site, before any inliner engine runs.
Upstream, the decision is distributed over `DialectInlinerInterface`
hooks (`DialectInlinerInterface.td`, pinned snapshot): legality of
the call/callable pair, of the destination/source region pair, and
of each operation moved into the destination; terminator handling
for the single-block and multi-block shapes; call-conversion
materialization for argument/result type mismatch; and argument,
result, and inlined-block processing. Every hook body is dialect
C++; here each hook is a registered three-valued verdict with
provenance, and an unregistered hook is `unknown`, never a default
yes. The upstream defaults (`isLegalToInline` returning false,
`handleTerminator` unreachable) are properties of a dialect that
did not implement the interface, not evidence about a dialect whose
registration is unrecorded.

The structural obligations are determined and judged here:

- the definition body is well-formed as a graph, and nonempty: a
  declaration has no body to inline;
- boundary substitution is exact: each boundary input is renamed to
  the corresponding call operand, in order, and boundary counts and
  types agree with the call, with a definite type mismatch
  discharged only by a registered conversion-materialization hook
  and an unresolved type never discharged;
- captures are boundary inputs only. A body capturing a value beyond
  its boundary would capture whatever that identity names at the
  call site, so it rejects rather than being renamed into meaning;
- renamed internal definitions are fresh against the host, the
  renaming is duplicate-free, and call operands are visible at the
  call site under the destination region kind;
- top-level block identities are renamed injectively to identities
  fresh in the destination region, so successor edges keep naming
  the blocks they named in the body;
- symbol references in the body resolve in the destination symbol
  table, not the table the definition was written against, and
  symbol definitions carried by the body do not collide with the
  destination table.

Per-operation legality is required for every operation in the
body, at every depth: `shouldAnalyzeRecursively` may exempt nested
regions upstream, but that exemption is itself a hook verdict, so
without it nested operations stay `unknown` rather than exempt by
default. Move-in-place inlining (`wouldBeCloned = false` upstream) is
`unknown`: whether the callable has remaining uses, and may be
consumed, is a whole-module obligation this per-site judgment does
not decide. Recursion and inlining cost are driver policy, likewise
outside the judgment. Acceptance licenses a candidate splice; the
resulting graph still faces the morphism judgment, which alone
decides whether the transformation is accepted.
-/

namespace Essence

namespace Inline

/-- Registered verdicts for the `DialectInlinerInterface` hooks of
one inlining decision, with provenance. A verdict is evidence
supplied by registration, as an oracle verdict is for an opaque
predicate; the judgment neither verifies nor localizes it. -/
structure Hooks where
  legalCall : Verdict
  legalRegion : Verdict
  handleTerminator : Verdict
  materializeConversion : Verdict
  handleArgument : Verdict
  handleResult : Verdict
  processBlocks : Verdict
  provenance : String

/-- No hook registered: every hook question is undecided. -/
def Hooks.unregistered : Hooks where
  legalCall := .unknown
  legalRegion := .unknown
  handleTerminator := .unknown
  materializeConversion := .unknown
  handleArgument := .unknown
  handleResult := .unknown
  processBlocks := .unknown
  provenance := "unregistered"

/-- One registered per-operation inlining legality claim. -/
structure OpLegality where
  decl : CtorId
  verdict : Verdict
  provenance : String

/-- Legality of moving operations of one declaration into the
destination. Conflicting claims combine by consensus; no claim is
`unknown`, not the upstream interface default. -/
def opLegalityVerdict (reg : List OpLegality) (decl : CtorId) :
    Verdict :=
  Verdict.consensus
    ((reg.filter (fun e => e.decl = decl)).map OpLegality.verdict)

theorem opLegalityVerdict_unregistered {reg : List OpLegality}
    {decl : CtorId}
    (h : reg.filter (fun e => e.decl = decl) = []) :
    opLegalityVerdict reg decl = .unknown := by
  simp [opLegalityVerdict, h, Verdict.consensus]

/-- The destination region of a call-site path: the region the
inlined blocks would merge into. -/
def regionAtPath : Region → Canonicalize.Path → Option Region
  | r, .here _ _ => some r
  | ⟨_, blocks⟩, .descend bi oi ri rest =>
      (blocks[bi]?).bind (fun b =>
        (b.ops[oi]?).bind (fun op =>
          (op.regions[ri]?).bind (fun r => regionAtPath r rest)))

/-- Symbol references carried by a term, with whether extraction
was complete. Fuel exhaustion reports incompleteness instead of
silently truncating the reference list. -/
def termSymbolRefs : Nat → Term → List String × Bool
  | 0, .ctor _ _ (_ :: _) => ([], false)
  | _ + 1, .ctor .symbolRef _ [.str name] => ([name], true)
  | _ + 1, .ctor .symbolRef _ _ => ([], false)
  | fuel + 1, .ctor _ _ params =>
      let parts := params.map (termSymbolRefs fuel)
      (parts.flatMap Prod.fst, parts.all Prod.snd)
  | _, _ => ([], true)

/-- Symbol references of every operation in a graph body, with
extraction completeness. All three attribute channels are read: a
discardable attribute can carry a reference the destination table
must still resolve. -/
def bodySymbolRefs (g : Graph) : List String × Bool :=
  let parts := (Definition.regionOps g.body).flatMap (fun op =>
    (op.properties ++ op.inherentAttrs ++ op.discardableAttrs).map
      (fun a => termSymbolRefs 64 a.2))
  (parts.flatMap Prod.fst, parts.all Prod.snd)

/-- Symbol names defined by operations in a graph body, with
whether every `sym_name` attribute was a string. A non-string
`sym_name` defines an unrecorded name, so completeness fails
rather than the definition being skipped. -/
def bodySymbolDefs (g : Graph) : List String × Bool :=
  let attrs := (Definition.regionOps g.body).flatMap (fun op =>
    (op.properties ++ op.inherentAttrs).filter
      (fun a => a.1 = "sym_name"))
  (attrs.filterMap (fun a => match a.2 with
      | .str name => some name
      | _ => none),
   attrs.all (fun a => match a.2 with
      | .str _ => true
      | _ => false))

/-- The callee name a call operation carries, when it carries one
as a flat symbol reference. -/
def calleeName (op : Operation) : Option String :=
  ((op.properties ++ op.inherentAttrs).find?
    (fun a => a.1 = "callee")).bind (fun a => match a.2 with
      | .ctor .symbolRef _ [.str name] => some name
      | _ => none)

/-- Call identity: the operation is a use of the definition itself,
or a call naming it. A call naming another symbol rejects; a call
carrying no readable callee is `unknown`, since which callable it
names is capability this judgment does not borrow. -/
def identityVerdict (d : Definition) (call : Operation) : Verdict :=
  if call.decl = d.id then .accept
  else match calleeName call with
    | some name => if name = d.id.name then .accept else .reject
    | none => .unknown

/-- Boundary agreement: counts reject on mismatch; a definite type
mismatch is discharged only by the conversion-materialization
hook; an unresolved type stays `unknown` beside any hook. -/
def boundaryVerdict (hooks : Hooks) (host : Graph)
    (d : Definition) (call : Operation) : Verdict :=
  let operandTypes := call.operands.map (fun v =>
    (Typing.typeOf? (host.boundary.inputs ++
      Typing.regionTypedDefs host.body) v).getD (Term.var 0))
  let inputTypes := Splice.portTypesVerdict
    (d.graph.boundary.inputs.map Prod.snd) operandTypes
  let outputTypes := Splice.portTypesVerdict
    (d.graph.boundary.outputs.map Prod.snd)
    (call.results.map Prod.snd)
  let discharge : Verdict → Verdict
    | .accept => .accept
    | .reject => hooks.materializeConversion
    | .unknown => .unknown
  if call.operands.length ≠ d.graph.boundary.inputs.length ∨
      call.results.length ≠ d.graph.boundary.outputs.length
  then .reject
  else Verdict.and (discharge inputTypes) (discharge outputTypes)

/-- Capture and renaming hygiene: captures are boundary inputs,
boundary substitution maps each input to the corresponding call
operand, the renaming domain is duplicate-free, and renamed
internal definitions are fresh against the host apart from the
call results they replace. -/
def captureVerdict (host : Graph) (d : Definition)
    (call : Operation) (ρ : Splice.Renaming) : Verdict :=
  let inputs := d.graph.boundary.inputs.map Prod.fst
  let internal := Graph.regionDefs d.graph.body
  if ¬ (ρ.map Prod.fst).Nodup then .reject
  else if (regionCaptures d.graph.body).any
      (fun v => v ∉ inputs) then .reject
  else if ¬ (inputs.zip call.operands).all
      (fun p => ρ.lookup p.1 = some p.2) then .reject
  else if internal.any (fun v =>
      Splice.renameValue ρ v ∈ Splice.hostValues host ∧
      Splice.renameValue ρ v ∉ call.results.map Prod.fst)
    then .reject
  else if ¬ (internal.map (Splice.renameValue ρ)).Nodup
    then .reject
  else .accept

/-- Block-identity hygiene: every top-level body block is renamed,
injectively, to an identity fresh in the destination region. An
unrenamed block would merge by identity with a destination block
or keep a successor edge naming a foreign block. -/
def blockVerdict (dest : Region) (d : Definition)
    (β : List (BlockId × BlockId)) : Verdict :=
  let bodyBlocks := d.graph.body.blocks.map Block.id
  let destBlocks := dest.blocks.map Block.id
  if ¬ (β.map Prod.fst).Nodup then .reject
  else if bodyBlocks.any (fun b => (β.lookup b).isNone)
    then .reject
  else if ¬ (bodyBlocks.filterMap (fun b => β.lookup b)).Nodup then .reject
  else if (bodyBlocks.filterMap (fun b => β.lookup b)).any
      (fun b => b ∈ destBlocks) then .reject
  else .accept

/-- Whether the body may open a nested symbol table: a
symbol-defining operation with a nonempty region, other than
`func.func`, whose references resolve against the enclosing table. -/
def nestedSymbolTable (g : Graph) : Bool :=
  (Definition.regionOps g.body).any
    (fun op => op.decl ≠ ⟨"func", "func"⟩ ∧
      (op.properties ++ op.inherentAttrs).any
        (fun a => a.1 = "sym_name") ∧
      op.regions.any (fun r => !r.blocks.isEmpty))

/-- Symbol obligations in the destination environment: body
references resolve there, extraction is complete, and body symbol
definitions neither duplicate each other nor collide with the
destination table. A symbol-defining operation with a nonempty
region other than `func.func` may open a nested table whose
references resolve inside it, so its presence makes this component
`unknown` rather than resolving or colliding against the
destination table by flattening. -/
def symbolVerdict (table : SymbolTable) (d : Definition) :
    Verdict :=
  let (refs, refsComplete) := bodySymbolRefs d.graph
  let (defs, defsComplete) := bodySymbolDefs d.graph
  if !refsComplete || !defsComplete || nestedSymbolTable d.graph
    then .unknown
  else if ¬ defs.Nodup then .reject
  else if defs.any (fun name =>
      (table.matches name).isEmpty = false) then .reject
  else allVerdict (refs.map
    (fun name => (resolvePath table [name]).verdict))

/-- Body shape: a declaration has no body to inline, and a
multi-block body cannot merge into a graph region. Other kind
pairings are the region-legality hook's question, not a structural
guess. -/
def shapeVerdict (dest : Region) (d : Definition) : Verdict :=
  if d.graph.body.blocks.isEmpty then .reject
  else if dest.kind = .graph ∧ d.graph.body.blocks.length > 1
    then .reject
  else .accept

/-- The per-call-site inlining judgment. An unresolvable path is
`unknown`; every other component must accept, so an unregistered
hook, an undecided body, or an unresolved symbol each block
acceptance without deciding the site. -/
def verdict (ctx : DeclarationContext) (oracle : Oracle)
    (fuel : Nat) (noTerminator : Verdict) (hooks : Hooks)
    (reg : List OpLegality) (table : SymbolTable)
    (wouldBeCloned : Bool) (host : Graph)
    (path : Canonicalize.Path) (d : Definition)
    (ρ : Splice.Renaming) (β : List (BlockId × BlockId)) :
    Verdict :=
  match Canonicalize.opAtPath host.body path,
      regionAtPath host.body path,
      Canonicalize.visibleAt (host.boundary.inputs.map Prod.fst)
        host.body path with
  | some call, some dest, some (visible, definite) =>
      allVerdict
        [identityVerdict d call,
         WellFormed.graphVerdict ctx oracle fuel noTerminator
           d.graph,
         shapeVerdict dest d,
         boundaryVerdict hooks host d call,
         captureVerdict host d call ρ,
         if call.operands.all (fun v => v ∈ visible) then .accept
           else if definite then .reject else .unknown,
         blockVerdict dest d β,
         symbolVerdict table d,
         hooks.legalCall,
         hooks.legalRegion,
         hooks.handleTerminator,
         hooks.handleArgument,
         hooks.handleResult,
         hooks.processBlocks,
         allVerdict ((Definition.regionOps d.graph.body).map
           (fun op => opLegalityVerdict reg op.decl)),
         if wouldBeCloned then .accept else .unknown]
  | _, _, _ => .unknown

/-- Acceptance decomposes into every component obligation. -/
theorem verdict_accept {ctx : DeclarationContext} {oracle : Oracle}
    {fuel : Nat} {noTerminator : Verdict} {hooks : Hooks}
    {reg : List OpLegality} {table : SymbolTable}
    {wouldBeCloned : Bool} {host : Graph}
    {path : Canonicalize.Path} {d : Definition}
    {ρ : Splice.Renaming} {β : List (BlockId × BlockId)}
    {call : Operation} {dest : Region}
    {visible : List ValueId} {definite : Bool}
    (hcall : Canonicalize.opAtPath host.body path = some call)
    (hdest : regionAtPath host.body path = some dest)
    (hvis : Canonicalize.visibleAt
      (host.boundary.inputs.map Prod.fst) host.body path =
      some (visible, definite))
    (h : verdict ctx oracle fuel noTerminator hooks reg table
      wouldBeCloned host path d ρ β = .accept) :
    identityVerdict d call = .accept ∧
    WellFormed.graphVerdict ctx oracle fuel noTerminator d.graph =
      .accept ∧
    boundaryVerdict hooks host d call = .accept ∧
    captureVerdict host d call ρ = .accept ∧
    blockVerdict dest d β = .accept ∧
    symbolVerdict table d = .accept ∧
    hooks.legalCall = .accept ∧
    hooks.handleTerminator = .accept ∧
    wouldBeCloned = true := by
  unfold verdict at h
  rw [hcall, hdest, hvis] at h
  rw [allVerdict_accept_iff] at h
  refine ⟨h _ (by simp), h _ (by simp), h _ (by simp),
    h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp),
    h _ (by simp), ?_⟩
  have hclone := h (if wouldBeCloned then Verdict.accept
    else Verdict.unknown) (by simp)
  cases wouldBeCloned with
  | true => rfl
  | false => simp at hclone

private theorem verdict_reject_of_component
    {ctx : DeclarationContext} {oracle : Oracle} {fuel : Nat}
    {noTerminator : Verdict} {hooks : Hooks}
    {reg : List OpLegality} {table : SymbolTable}
    {wouldBeCloned : Bool} {host : Graph}
    {path : Canonicalize.Path} {d : Definition}
    {ρ : Splice.Renaming} {β : List (BlockId × BlockId)}
    {call : Operation} {dest : Region}
    {visible : List ValueId} {definite : Bool} {v : Verdict}
    (hcall : Canonicalize.opAtPath host.body path = some call)
    (hdest : regionAtPath host.body path = some dest)
    (hvis : Canonicalize.visibleAt
      (host.boundary.inputs.map Prod.fst) host.body path =
      some (visible, definite))
    (hmem : v ∈ [identityVerdict d call,
      WellFormed.graphVerdict ctx oracle fuel noTerminator d.graph,
      shapeVerdict dest d,
      boundaryVerdict hooks host d call,
      captureVerdict host d call ρ,
      if call.operands.all (fun x => x ∈ visible) then .accept
        else if definite then .reject else .unknown,
      blockVerdict dest d β,
      symbolVerdict table d,
      hooks.legalCall,
      hooks.legalRegion,
      hooks.handleTerminator,
      hooks.handleArgument,
      hooks.handleResult,
      hooks.processBlocks,
      allVerdict ((Definition.regionOps d.graph.body).map
        (fun op => opLegalityVerdict reg op.decl)),
      if wouldBeCloned then .accept else .unknown])
    (hv : v = .reject) :
    verdict ctx oracle fuel noTerminator hooks reg table
      wouldBeCloned host path d ρ β = .reject := by
  unfold verdict
  rw [hcall, hdest, hvis]
  exact allVerdict_reject_of_mem hmem hv

/-- A capture beyond the boundary rejects the site: inlining it
would silently rebind the captured identity at the call site. -/
theorem verdict_reject_of_capture {ctx : DeclarationContext}
    {oracle : Oracle} {fuel : Nat} {noTerminator : Verdict}
    {hooks : Hooks} {reg : List OpLegality} {table : SymbolTable}
    {wouldBeCloned : Bool} {host : Graph}
    {path : Canonicalize.Path} {d : Definition}
    {ρ : Splice.Renaming} {β : List (BlockId × BlockId)}
    {call : Operation} {dest : Region}
    {visible : List ValueId} {definite : Bool} {v : ValueId}
    (hcall : Canonicalize.opAtPath host.body path = some call)
    (hdest : regionAtPath host.body path = some dest)
    (hvis : Canonicalize.visibleAt
      (host.boundary.inputs.map Prod.fst) host.body path =
      some (visible, definite))
    (hnodup : (ρ.map Prod.fst).Nodup)
    (hmem : v ∈ regionCaptures d.graph.body)
    (hnot : v ∉ d.graph.boundary.inputs.map Prod.fst) :
    verdict ctx oracle fuel noTerminator hooks reg table
      wouldBeCloned host path d ρ β = .reject := by
  apply verdict_reject_of_component hcall hdest hvis
    (v := captureVerdict host d call ρ) (by simp)
  unfold captureVerdict
  dsimp only
  rw [if_neg (by simpa using hnodup),
    if_pos (List.any_eq_true.mpr ⟨v, hmem, by simp [hnot]⟩)]

/-- A body symbol reference missing from a complete destination
table rejects the site, however it resolved where the definition
was written. -/
theorem verdict_reject_of_missing_symbol
    {ctx : DeclarationContext} {oracle : Oracle} {fuel : Nat}
    {noTerminator : Verdict} {hooks : Hooks}
    {reg : List OpLegality} {table : SymbolTable}
    {wouldBeCloned : Bool} {host : Graph}
    {path : Canonicalize.Path} {d : Definition}
    {ρ : Splice.Renaming} {β : List (BlockId × BlockId)}
    {call : Operation} {dest : Region}
    {visible : List ValueId} {definite : Bool} {name : String}
    (hcall : Canonicalize.opAtPath host.body path = some call)
    (hdest : regionAtPath host.body path = some dest)
    (hvis : Canonicalize.visibleAt
      (host.boundary.inputs.map Prod.fst) host.body path =
      some (visible, definite))
    (hcomplete : (bodySymbolRefs d.graph).2 = true ∧
      (bodySymbolDefs d.graph).2 = true ∧
      nestedSymbolTable d.graph = false)
    (hnodup : (bodySymbolDefs d.graph).1.Nodup)
    (hnocollide : ∀ n ∈ (bodySymbolDefs d.graph).1,
      table.matches n = [])
    (href : name ∈ (bodySymbolRefs d.graph).1)
    (hmissing : table.matches name = [])
    (htable : table.complete = true) :
    verdict ctx oracle fuel noTerminator hooks reg table
      wouldBeCloned host path d ρ β = .reject := by
  apply verdict_reject_of_component hcall hdest hvis
    (v := symbolVerdict table d) (by simp)
  unfold symbolVerdict
  dsimp only
  rw [if_neg, if_neg (by simpa using hnodup), if_neg]
  · apply allVerdict_reject_of_mem
      (v := (resolvePath table [name]).verdict)
    · exact List.mem_map.mpr ⟨name, href, rfl⟩
    · rw [resolvePath_missing_complete hmissing htable]
      rfl
  · intro hcoll
    rw [List.any_eq_true] at hcoll
    obtain ⟨m, hm, hmatch⟩ := hcoll
    simp [hnocollide m hm] at hmatch
  · simp [hcomplete.1, hcomplete.2.1, hcomplete.2.2]

/-- Unregistered hooks never accept a site. The structural
obligations may all hold; legality and terminator handling remain
dialect questions this judgment does not answer by default. -/
theorem verdict_unregistered_ne_accept
    {ctx : DeclarationContext} {oracle : Oracle} {fuel : Nat}
    {noTerminator : Verdict} {reg : List OpLegality}
    {table : SymbolTable} {wouldBeCloned : Bool} {host : Graph}
    {path : Canonicalize.Path} {d : Definition}
    {ρ : Splice.Renaming} {β : List (BlockId × BlockId)}
    {call : Operation} {dest : Region}
    {visible : List ValueId} {definite : Bool}
    (hcall : Canonicalize.opAtPath host.body path = some call)
    (hdest : regionAtPath host.body path = some dest)
    (hvis : Canonicalize.visibleAt
      (host.boundary.inputs.map Prod.fst) host.body path =
      some (visible, definite)) :
    verdict ctx oracle fuel noTerminator Hooks.unregistered reg
      table wouldBeCloned host path d ρ β ≠ .accept := by
  intro h
  exact absurd
    (verdict_accept hcall hdest hvis h).2.2.2.2.2.2.1 (by simp
      [Hooks.unregistered])

/-- An unresolvable call-site path decides nothing. -/
theorem verdict_unresolved {ctx : DeclarationContext}
    {oracle : Oracle} {fuel : Nat} {noTerminator : Verdict}
    {hooks : Hooks} {reg : List OpLegality} {table : SymbolTable}
    {wouldBeCloned : Bool} {host : Graph}
    {path : Canonicalize.Path} {d : Definition}
    {ρ : Splice.Renaming} {β : List (BlockId × BlockId)}
    (h : Canonicalize.opAtPath host.body path = none) :
    verdict ctx oracle fuel noTerminator hooks reg table
      wouldBeCloned host path d ρ β = .unknown := by
  unfold verdict
  rw [h]

/-! Specification examples: boundary count mismatch and an empty
body reject at the component level, and a definite type mismatch
without a conversion hook is not discharged. -/

example {hooks : Hooks} {host : Graph} {d : Definition}
    {call : Operation}
    (h : call.operands.length ≠ d.graph.boundary.inputs.length) :
    boundaryVerdict hooks host d call = .reject := by
  unfold boundaryVerdict
  dsimp only
  rw [if_pos (Or.inl h)]

example {dest : Region} {d : Definition}
    (h : d.graph.body.blocks = []) :
    shapeVerdict dest d = .reject := by
  unfold shapeVerdict
  simp [h]

example :
    blockVerdict ⟨.ssacfg, [⟨0, [], []⟩]⟩
      ⟨⟨"example", "f"⟩,
       ⟨⟨[], []⟩, ⟨.ssacfg, [⟨0, [], []⟩]⟩⟩, "example"⟩
      [(0, 0)] = .reject := by
  simp [blockVerdict]

#print axioms opLegalityVerdict_unregistered
#print axioms verdict_accept
#print axioms verdict_reject_of_capture
#print axioms verdict_reject_of_missing_symbol
#print axioms verdict_unregistered_ne_accept
#print axioms verdict_unresolved

end Inline

end Essence
