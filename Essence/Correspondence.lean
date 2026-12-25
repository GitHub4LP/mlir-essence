import Essence.Tau
import Essence.Symbol

/-!
# Region, successor, and symbol correspondence

Boundary τ accounts for ports. A conversion also rewrites the
structure around those ports: regions move, split, or disappear,
successor edges are retargeted, and symbols — callables above
all — are renamed and co-converted with their signatures.
Upstream, these obligations live inside conversion patterns and
the driver's region and signature conversion utilities
(`DialectConversion.md`, pinned snapshot in
`research/PROVENANCE.md`); nothing accounts for a region or a
symbol that a pattern simply does not mention. This module
makes that accounting a judgment layered on τ, before any
driver: every source region, block, successor edge, and symbol
is linked, explicitly dropped, or `unknown` — never silently
unaccounted — and symmetrically for created target structure.

Region and block sites are enumerated in preorder and accounted
for by τ itself over a site boundary, so the accounting laws of
τ (identity, composition, no silent drop) apply unchanged.
What τ does not decide is layered separately: linked regions
must agree in kind (an unknown kind stays `unknown`), a
successor edge whose endpoints are linked must have a
corresponding target edge of equal arity, and a linked symbol
must preserve visibility and definition-hood. Block argument
counts that differ are `unknown`, not reject: changing them is
exactly what a block-argument τ would license, and that
correspondence is a separate obligation this judgment does not
borrow; `Essence.RegionConversion` states it, synchronized
with the parent operation. A callable co-conversion carries
its signature τ explicitly; the symbol link alone never licenses a signature
change.
-/

namespace Essence

mutual

/-- Every region of a region, itself first, then nested regions
in preorder. Site identity is enumeration position. -/
def regionsOfRegion : Region → List Region
  | r@⟨_, blocks⟩ => r :: blocks.flatMap regionsOfBlock

def regionsOfBlock : Block → List Region
  | ⟨_, _, ops⟩ => ops.flatMap regionsOfOp

def regionsOfOp : Operation → List Region
  | ⟨_, _, _, _, _, _, _, regions⟩ =>
      regions.flatMap regionsOfRegion

/-- Every block in preorder. -/
def blocksOfRegion : Region → List Block
  | ⟨_, blocks⟩ => blocks ++ blocks.flatMap blocksOfBlock

def blocksOfBlock : Block → List Block
  | ⟨_, _, ops⟩ => ops.flatMap blocksOfOp

def blocksOfOp : Operation → List Block
  | ⟨_, _, _, _, _, _, _, regions⟩ =>
      regions.flatMap blocksOfRegion

end

/-- Successor edges of a graph body as block-site index pairs
with operand arity. An edge naming a block outside the body
resolves to no site; that is a well-formedness question, so the
edge is recorded with an unresolved target and judged
`unknown` here rather than rejected. -/
def successorEdges (g : Graph) :
    List (Nat × Option Nat × Nat) :=
  let blocks := blocksOfRegion g.body
  let indexOf : BlockId → Option Nat := fun id =>
    (blocks.map Block.id).idxOf? id
  blocks.zipIdx.flatMap (fun ⟨b, i⟩ =>
    b.ops.flatMap (fun op =>
      op.successors.map (fun s => (i, indexOf s.1, s.2.length))))

/-- The site boundary of an enumeration: one input port per
site. Correspondence over sites is τ over this boundary. -/
def siteBoundary (n : Nat) : Boundary :=
  ⟨(List.range n).map
    (fun i => (i, Term.ctor .type ⟨"essence", "site"⟩ [])), []⟩

theorem siteBoundary_ports_length (n : Nat) :
    (siteBoundary n).ports.length = n := by
  simp [siteBoundary, Boundary.ports]

/-- A callable co-conversion: a symbol rename together with the
τ relating its source and target signatures. The signature τ
is carried, not inferred from the rename. -/
structure CallableCorr where
  srcName : String
  tgtName : String
  srcSig : Boundary
  tgtSig : Boundary
  sigTau : Tau srcSig tgtSig

/-- Structural correspondence between two graphs: region and
block site τ, symbol accounting, and callable co-conversions,
with provenance. -/
structure StructureCorr (src tgt : Graph) where
  regionTau : Tau (siteBoundary (regionsOfRegion src.body).length)
    (siteBoundary (regionsOfRegion tgt.body).length)
  blockTau : Tau (siteBoundary (blocksOfRegion src.body).length)
    (siteBoundary (blocksOfRegion tgt.body).length)
  symbolLinks : List (String × String)
  droppedSymbols : List String
  createdSymbols : List String
  callables : List CallableCorr
  provenance : String

namespace StructureCorr

/-- Kind agreement of one linked region pair. Known kinds that
differ reject — region kind is a semantic switch, not a label —
and an unknown kind on either side is `unknown`. -/
def regionKindVerdict (a b : RegionKind) : Verdict :=
  match a, b with
  | .ssacfg, .ssacfg => .accept
  | .graph, .graph => .accept
  | .unknown, _ => .unknown
  | _, .unknown => .unknown
  | _, _ => .reject

theorem regionKindVerdict_reject_of_ne {a b : RegionKind}
    (ha : a ≠ .unknown) (hb : b ≠ .unknown) (h : a ≠ b) :
    regionKindVerdict a b = .reject := by
  cases a <;> cases b <;> simp_all [regionKindVerdict]

/-- Whether site `i` is linked by a site τ to site `j`. -/
def siteLinked {n m : Nat}
    (τ : Tau (siteBoundary n) (siteBoundary m))
    (i j : Nat) : Bool :=
  decide ((⟨.input, i⟩, ⟨.input, j⟩) ∈ τ.links)

/-- Verdict for one source successor edge. If both endpoints
are linked, a target edge between linked sites of equal arity
must exist; its absence is a definite defect. If an endpoint
is dropped or unaccounted, the edge's fate is `unknown`: drop
legality is a separate judgment, and unaccounted structure
decides nothing. -/
def successorVerdict {src tgt : Graph}
    (c : StructureCorr src tgt)
    (e : Nat × Option Nat × Nat) : Verdict :=
  match e with
  | (_, none, _) => .unknown
  | (i, some j, arity) =>
      if (successorEdges tgt).any (fun e' =>
          match e' with
          | (i', some j', arity') =>
              siteLinked c.blockTau i i' &&
                siteLinked c.blockTau j j' &&
                arity == arity'
          | _ => false) then .accept
      else if (⟨.input, i⟩ : PortRef) ∈ c.blockTau.dropped ∨
          (⟨.input, j⟩ : PortRef) ∈ c.blockTau.dropped ∨
          ¬ c.blockTau.sourceLinked ⟨.input, i⟩ ∨
          ¬ c.blockTau.sourceLinked ⟨.input, j⟩ then .unknown
      else .reject

/-- Symbol accounting against the source and target tables:
every source symbol linked xor dropped, every target symbol
linked xor created, no duplicated accounting. Unaccounted is
`unknown`, never a silent drop or creation. -/
def symbolAccountingVerdict {src tgt : Graph}
    (c : StructureCorr src tgt)
    (srcTable tgtTable : SymbolTable) : Verdict :=
  allVerdict
    (srcTable.entries.map (fun e =>
      let linked := c.symbolLinks.any (fun l => l.1 == e.name)
      if e.name ∈ c.droppedSymbols && linked then .reject
      else if e.name ∈ c.droppedSymbols || linked then .accept
      else .unknown) ++
     tgtTable.entries.map (fun e =>
      let linked := c.symbolLinks.any (fun l => l.2 == e.name)
      if e.name ∈ c.createdSymbols && linked then .reject
      else if e.name ∈ c.createdSymbols || linked then .accept
      else .unknown) ++
     [if c.symbolLinks.Nodup ∧ c.droppedSymbols.Nodup ∧
          c.createdSymbols.Nodup then .accept else .reject])

/-- Preservation verdict for one symbol link: both ends must
resolve to exactly one table entry, visibility must be
preserved, and a definition must not become a declaration.
Anything the tables cannot decide — absence from an incomplete
table, duplicate names — is `unknown`. -/
def symbolLinkVerdict {src tgt : Graph}
    (_c : StructureCorr src tgt)
    (srcTable tgtTable : SymbolTable)
    (l : String × String) : Verdict :=
  match srcTable.matches l.1, tgtTable.matches l.2 with
  | [a], [b] =>
      if a.visibility ≠ b.visibility then .reject
      else if a.kind = .definition ∧ b.kind = .declaration then
        .reject
      else if a.kind ≠ b.kind then .unknown
      else .accept
  | [], _ => if srcTable.complete then .reject else .unknown
  | _, [] => if tgtTable.complete then .reject else .unknown
  | _, _ => .unknown

/-- The structural correspondence judgment: region and block
accounting by τ, kind agreement of linked regions, successor
edge correspondence, symbol accounting and preservation, and
signature τ of every callable co-conversion. Accepting it
licenses none of legality, materialization, or drop legality;
those remain separate obligations. -/
def verdict {src tgt : Graph} (c : StructureCorr src tgt)
    (srcTable tgtTable : SymbolTable) : Verdict :=
  Verdict.and c.regionTau.correspondenceVerdict
    (Verdict.and c.blockTau.correspondenceVerdict
      (Verdict.and
        (allVerdict (c.regionTau.links.map (fun l =>
          match (regionsOfRegion src.body)[l.1.index]?,
              (regionsOfRegion tgt.body)[l.2.index]? with
          | some a, some b => regionKindVerdict a.kind b.kind
          | _, _ => .reject)))
        (Verdict.and
          (allVerdict ((successorEdges src).map
            c.successorVerdict))
          (Verdict.and
            (c.symbolAccountingVerdict srcTable tgtTable)
            (Verdict.and
              (allVerdict (c.symbolLinks.map
                (c.symbolLinkVerdict srcTable tgtTable)))
              (allVerdict (c.callables.map (fun k =>
                Verdict.and
                  (if (k.srcName, k.tgtName) ∈ c.symbolLinks then
                    .accept else .unknown)
                  k.sigTau.correspondenceVerdict))))))))

theorem verdict_accept_iff {src tgt : Graph}
    {c : StructureCorr src tgt}
    {srcTable tgtTable : SymbolTable} :
    c.verdict srcTable tgtTable = .accept ↔
      c.regionTau.correspondenceVerdict = .accept ∧
      c.blockTau.correspondenceVerdict = .accept ∧
      (∀ l ∈ c.regionTau.links,
        (match (regionsOfRegion src.body)[l.1.index]?,
            (regionsOfRegion tgt.body)[l.2.index]? with
        | some a, some b => regionKindVerdict a.kind b.kind
        | _, _ => Verdict.reject) = .accept) ∧
      (∀ e ∈ successorEdges src, c.successorVerdict e = .accept) ∧
      c.symbolAccountingVerdict srcTable tgtTable = .accept ∧
      (∀ l ∈ c.symbolLinks,
        c.symbolLinkVerdict srcTable tgtTable l = .accept) ∧
      (∀ k ∈ c.callables,
        (k.srcName, k.tgtName) ∈ c.symbolLinks ∧
          k.sigTau.correspondenceVerdict = .accept) := by
  unfold verdict
  simp only [Verdict.and_accept_iff, allVerdict_accept_iff,
    List.mem_map]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨h1, h2, fun l hl => h3 _ ⟨l, hl, rfl⟩,
      fun e he => h4 _ ⟨e, he, rfl⟩, h5,
      fun l hl => h6 _ ⟨l, hl, rfl⟩, fun k hk => ?_⟩
    have hk' := h7 _ ⟨k, hk, rfl⟩
    rw [Verdict.and_accept_iff] at hk'
    constructor
    · by_cases hmem : (k.srcName, k.tgtName) ∈ c.symbolLinks
      · exact hmem
      · simp [hmem] at hk'
    · exact hk'.2
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨h1, h2, ?_, ?_, h5, ?_, ?_⟩
    · rintro _ ⟨l, hl, rfl⟩
      exact h3 l hl
    · rintro _ ⟨e, he, rfl⟩
      exact h4 e he
    · rintro _ ⟨l, hl, rfl⟩
      exact h6 l hl
    · rintro _ ⟨k, hk, rfl⟩
      rw [Verdict.and_accept_iff]
      exact ⟨by simp [(h7 k hk).1], (h7 k hk).2⟩

/-- An empty structural correspondence over a graph with
regions does not accept: unaccounted structure is `unknown`
at best, never a silent drop. -/
theorem empty_not_accept {g : Graph}
    {srcTable tgtTable : SymbolTable}
    (c : StructureCorr g g)
    (hlinks : c.regionTau.links = [])
    (hdrop : c.regionTau.dropped = []) :
    c.verdict srcTable tgtTable ≠ .accept := by
  intro h
  have hreg := (verdict_accept_iff.mp h).1
  rw [Tau.correspondenceVerdict_accept_iff] at hreg
  have hmem : (⟨.input, 0⟩ : PortRef) ∈
      (siteBoundary (regionsOfRegion g.body).length).ports := by
    rw [Boundary.mem_ports_iff]
    refine Or.inl ⟨rfl, ?_⟩
    simp only [siteBoundary, List.length_map, List.length_range]
    cases hb : g.body with
    | mk kind blocks => simp [regionsOfRegion]
  rcases hreg.2.1 _ hmem with ⟨hd, -⟩ | ⟨-, ⟨q, hq⟩⟩
  · rw [hdrop] at hd
    exact absurd hd (by simp)
  · rw [hlinks] at hq
    exact absurd hq (by simp)

/-! Specification examples. -/

private def exampleOp (decl : String)
    (successors : List (BlockId × List ValueId)) : Operation :=
  ⟨⟨"example", decl⟩, [], [], [], [], [], successors, []⟩

private def cfgGraph (kind : RegionKind) : Graph :=
  ⟨⟨[], []⟩, ⟨kind, [⟨0, [], [exampleOp "br" [(1, [])]]⟩,
    ⟨1, [], [exampleOp "ret" []]⟩]⟩⟩


private def emptyTable : SymbolTable := ⟨[], true⟩

private def corrBetween (a b : Graph) : StructureCorr a b where
  regionTau := ⟨[(⟨.input, 0⟩, ⟨.input, 0⟩)], [], [], "example"⟩
  blockTau := ⟨[(⟨.input, 0⟩, ⟨.input, 0⟩),
    (⟨.input, 1⟩, ⟨.input, 1⟩)], [], [], "example"⟩
  symbolLinks := []
  droppedSymbols := []
  createdSymbols := []
  callables := []
  provenance := "example"

private def identityCorr (g : Graph) : StructureCorr g g :=
  corrBetween g g

/-- Identity structure correspondence accepts, successor edge
included. -/
example :
    (identityCorr (cfgGraph .ssacfg)).verdict
      emptyTable emptyTable = .accept := by
  simp [verdict, identityCorr, corrBetween, cfgGraph, exampleOp,
    successorEdges, regionsOfRegion, regionsOfBlock, regionsOfOp,
    blocksOfRegion, blocksOfBlock, blocksOfOp,
    symbolAccountingVerdict, symbolLinkVerdict, successorVerdict,
    siteLinked, regionKindVerdict, Tau.correspondenceVerdict,
    Tau.sourceVerdict, Tau.targetVerdict, Tau.linkVerdict,
    Tau.sourceLinked, Tau.targetLinked, Tau.id, Boundary.ports,
    siteBoundary, allVerdict, Verdict.and, emptyTable,
    SymbolTable.matches, List.dedup, List.flatMap, List.map,
    List.zipIdx, List.idxOf?, List.any, List.filter]
  decide

/-- Linked regions of differing known kinds reject. -/
example :
    (corrBetween (cfgGraph .ssacfg) (cfgGraph .graph)).verdict
      emptyTable emptyTable = .reject := by
  simp [verdict, identityCorr, corrBetween, cfgGraph, exampleOp,
    successorEdges, regionsOfRegion, regionsOfBlock, regionsOfOp,
    blocksOfRegion, blocksOfBlock, blocksOfOp,
    symbolAccountingVerdict, symbolLinkVerdict, successorVerdict,
    siteLinked, regionKindVerdict, Tau.correspondenceVerdict,
    Tau.sourceVerdict, Tau.targetVerdict, Tau.linkVerdict,
    Tau.sourceLinked, Tau.targetLinked, Tau.id, Boundary.ports,
    siteBoundary, allVerdict, Verdict.and, emptyTable,
    SymbolTable.matches, List.dedup, List.flatMap, List.map,
    List.zipIdx, List.idxOf?, List.any, List.filter]
  decide

/-- An unknown region kind linked to a known kind is
`unknown`, not accept and not reject. -/
example :
    (corrBetween (cfgGraph .unknown)
        (cfgGraph .ssacfg)).verdict
      emptyTable emptyTable = .unknown := by
  simp [verdict, identityCorr, corrBetween, cfgGraph, exampleOp,
    successorEdges, regionsOfRegion, regionsOfBlock, regionsOfOp,
    blocksOfRegion, blocksOfBlock, blocksOfOp,
    symbolAccountingVerdict, symbolLinkVerdict, successorVerdict,
    siteLinked, regionKindVerdict, Tau.correspondenceVerdict,
    Tau.sourceVerdict, Tau.targetVerdict, Tau.linkVerdict,
    Tau.sourceLinked, Tau.targetLinked, Tau.id, Boundary.ports,
    siteBoundary, allVerdict, Verdict.and, emptyTable,
    SymbolTable.matches, List.dedup, List.flatMap, List.map,
    List.zipIdx, List.idxOf?, List.any, List.filter]
  decide

/-- A symbol both linked and dropped rejects. -/
example :
    ({ identityCorr (cfgGraph .ssacfg) with
       symbolLinks := [("f", "f")],
       droppedSymbols := ["f"] } :
      StructureCorr (cfgGraph .ssacfg)
        (cfgGraph .ssacfg)).verdict
      ⟨[⟨"f", .visPublic, .definition, none⟩], true⟩
      ⟨[⟨"f", .visPublic, .definition, none⟩], true⟩ =
        .reject := by
  simp [verdict, identityCorr, corrBetween, cfgGraph, exampleOp,
    successorEdges, regionsOfRegion, regionsOfBlock, regionsOfOp,
    blocksOfRegion, blocksOfBlock, blocksOfOp,
    symbolAccountingVerdict, symbolLinkVerdict, successorVerdict,
    siteLinked, regionKindVerdict, Tau.correspondenceVerdict,
    Tau.sourceVerdict, Tau.targetVerdict, Tau.linkVerdict,
    Tau.sourceLinked, Tau.targetLinked, Tau.id, Boundary.ports,
    siteBoundary, allVerdict, Verdict.and, emptyTable,
    SymbolTable.matches, List.dedup, List.flatMap, List.map,
    List.zipIdx, List.idxOf?, List.any, List.filter]
  decide

/-- An unaccounted symbol is `unknown`, not silently dropped. -/
example :
    (identityCorr (cfgGraph .ssacfg)).verdict
      ⟨[⟨"f", .visPublic, .definition, none⟩], true⟩
      emptyTable = .unknown := by
  simp [verdict, identityCorr, corrBetween, cfgGraph, exampleOp,
    successorEdges, regionsOfRegion, regionsOfBlock, regionsOfOp,
    blocksOfRegion, blocksOfBlock, blocksOfOp,
    symbolAccountingVerdict, symbolLinkVerdict, successorVerdict,
    siteLinked, regionKindVerdict, Tau.correspondenceVerdict,
    Tau.sourceVerdict, Tau.targetVerdict, Tau.linkVerdict,
    Tau.sourceLinked, Tau.targetLinked, Tau.id, Boundary.ports,
    siteBoundary, allVerdict, Verdict.and, emptyTable,
    SymbolTable.matches, List.dedup, List.flatMap, List.map,
    List.zipIdx, List.idxOf?, List.any, List.filter]
  decide

#print axioms siteBoundary_ports_length
#print axioms regionKindVerdict_reject_of_ne
#print axioms verdict_accept_iff
#print axioms empty_not_accept

end StructureCorr

end Essence
