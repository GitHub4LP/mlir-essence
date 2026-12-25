import Essence.RegionConversion

/-!
# Successor operand and non-entry block argument conversion

Entry block arguments convert with their parent operation
(`Essence.RegionConversion`). A non-entry block has no parent
signature to move with: its arguments are supplied by the
successor operands of every branch edge that targets it, so
converting the block's signature and converting each edge's
operand list are one obligation stated at two sites. Upstream,
`convertRegionTypes` applies the type converter to all blocks
of a region and `applySignatureConversion` to one block
(`DialectConversion.md`, pinned snapshot); the branch
terminators forwarding values to a converted block must then
forward the converted values, in the converted grouping, or
the successor operands no longer match the block arguments
they supply. Nothing upstream accounts for an edge a pattern
does not mention.

This module states that synchronization per edge. A
`SuccessorCorr` record names the branch identity, which
successor of the branch it is, the target block on each side,
the carried type lists, and the block-argument τ between
them. The verdict extracts the edge from each graph — the
successor operand types read from typed definitions, the
target block's argument types, the containing region's kind,
and whether the block is its region's entry — and requires:
the block is not an entry block on either side (entry
conversion is the parent-synchronized judgment, not this
one), internal agreement on each side (successor operand
types and block argument types are the record's carried
list), region kinds in agreement, every carried source type
converting under the type converter to exactly its τ group
of target types, and the grouped materialization obligation
of that τ. An edge that cannot be extracted — absent or
ambiguous branch, successor, or block, unresolvable operand
type — is `unknown`, not identity conversion; a definite
disagreement, entry block included, rejects.

-/

namespace Essence

namespace SuccessorConversion

open RegionConversion

/-- A successor co-conversion record: branch identities, the
successor position, target blocks, carried type lists, and
the block-argument τ. -/
structure SuccessorCorr where
  srcBranch : CtorId
  tgtBranch : CtorId
  successorIndex : Nat
  srcBlock : BlockId
  tgtBlock : BlockId
  srcCarried : List Term
  tgtCarried : List Term
  tau : Tau (typesBoundary srcCarried) (typesBoundary tgtCarried)
  provenance : String

/-- Every typed definition of a graph: boundary inputs, block
arguments, and operation results, at all depths. -/
private def typedDefs (g : Graph) : List (ValueId × Term) :=
  g.boundary.inputs ++
    (blocksOfRegion g.body).flatMap (fun b =>
      b.args ++ b.ops.flatMap Operation.results)

/-- The type of a value, when exactly one definition carries
it. Absence and ambiguity are both no answer. -/
private def typeOfValue (g : Graph) (v : ValueId) :
    Option Term :=
  match (typedDefs g).filter (fun d => d.1 = v) with
  | [d] => some d.2
  | _ => none

/-- An edge site extracted from a graph: the type lists the
synchronization judgment compares, with the containing
region's kind and whether the target block is its entry. -/
structure EdgeSite where
  regionKind : RegionKind
  isEntry : Bool
  operandTypes : List Term
  argTypes : List Term

/-- Extract the unique edge of the given branch identity and
successor position targeting the given block, optionally
restricted to branches in one containing block, and that
block in its unique containing region. Any ambiguity or
unresolvable type is no answer, hence `unknown` in the
verdict. -/
def extractSiteFrom (g : Graph)
    (branchBlock : Option BlockId) (branchDecl : CtorId)
    (successorIndex : Nat) (blockId : BlockId) :
    Option EdgeSite := do
  let edges := (blocksOfRegion g.body)
    |>.filter (fun b => branchBlock.all (fun bb => b.id = bb))
    |>.flatMap Block.ops
    |>.filter (fun op => op.decl = branchDecl)
    |>.filterMap (fun op => op.successors[successorIndex]?)
    |>.filter (fun s => s.1 = blockId)
  let edge ← match edges with
    | [s] => some s
    | _ => none
  let regions := (regionsOfRegion g.body).filter (fun r =>
    r.blocks.any (fun b => b.id = blockId))
  let region ← match regions with
    | [r] => some r
    | _ => none
  let located := region.blocks.zipIdx.filter
    (fun p => p.1.id = blockId)
  let (block, position) ← match located with
    | [p] => some p
    | _ => none
  let operandTypes ← edge.2.mapM (typeOfValue g)
  return ⟨region.kind, position == 0, operandTypes,
    block.args.map Prod.snd⟩

/-- Extraction without a containing-block restriction: the
branch identity and successor position must already name
one edge. -/
def extractSite (g : Graph) (branchDecl : CtorId)
    (successorIndex : Nat) (blockId : BlockId) :
    Option EdgeSite :=
  extractSiteFrom g none branchDecl successorIndex blockId

private def eqTypesVerdict (a b : List Term) : Verdict :=
  if Term.beqList a b then .accept else .reject

/-- Internal agreement of one side: the successor operand
types and the target block argument types are the record's
carried type list. -/
def siteVerdict (site : EdgeSite) (carried : List Term) :
    Verdict :=
  Verdict.and (eqTypesVerdict site.operandTypes carried)
    (eqTypesVerdict site.argTypes carried)

/-- Converter agreement: every carried source type converts
to exactly the target types of its τ group, in group order.
A dropped carried value must convert to the empty list; a
created target argument is the materialization obligation's
business, not the converter's. -/
def converterVerdict (k : SuccessorCorr)
    (converter : TypeConverter) : Verdict :=
  allVerdict (k.srcCarried.zipIdx.map (fun p =>
    converter.typesVerdict p.1
      ((k.tau.groupTargets ⟨.input, p.2⟩).filterMap
        (typesBoundary k.tgtCarried).portType)))

private def nonEntryVerdict (site : EdgeSite) : Verdict :=
  if site.isEntry then .reject else .accept

/-- The successor co-conversion verdict over two graphs,
with each side's edge optionally restricted to one
containing block. -/
def verdictFrom (srcBranchBlock tgtBranchBlock :
      Option BlockId) (k : SuccessorCorr) (src tgt : Graph)
    (converter : TypeConverter)
    (reg : MaterializationRegistry) : Verdict :=
  match extractSiteFrom src srcBranchBlock k.srcBranch
        k.successorIndex k.srcBlock,
      extractSiteFrom tgt tgtBranchBlock k.tgtBranch
        k.successorIndex k.tgtBlock with
  | some s, some t =>
      Verdict.and (nonEntryVerdict s)
        (Verdict.and (nonEntryVerdict t)
          (Verdict.and (siteVerdict s k.srcCarried)
            (Verdict.and (siteVerdict t k.tgtCarried)
              (Verdict.and
                (StructureCorr.regionKindVerdict s.regionKind
                  t.regionKind)
                (Verdict.and (converterVerdict k converter)
                  (k.tau.groupedBoundaryVerdict reg))))))
  | _, _ => .unknown

/-- The successor co-conversion verdict when branch identity
and successor position already name one edge per side. -/
def verdict (k : SuccessorCorr) (src tgt : Graph)
    (converter : TypeConverter)
    (reg : MaterializationRegistry) : Verdict :=
  verdictFrom none none k src tgt converter reg

/-- Without a co-conversion record, an edge's fate is
`unknown`: absence of a record is not identity conversion of
its successor operands or of the block arguments they
supply. -/
def verdictOfOption : Option SuccessorCorr → Graph → Graph →
    TypeConverter → MaterializationRegistry → Verdict
  | none, _, _, _, _ => .unknown
  | some k, src, tgt, converter, reg =>
      verdict k src tgt converter reg

theorem verdictOfOption_none (src tgt : Graph)
    (converter : TypeConverter)
    (reg : MaterializationRegistry) :
    verdictOfOption none src tgt converter reg = .unknown :=
  rfl

theorem verdict_unknown_of_no_site {k : SuccessorCorr}
    {src tgt : Graph} {converter : TypeConverter}
    {reg : MaterializationRegistry}
    (h : extractSite src k.srcBranch k.successorIndex
        k.srcBlock = none) :
    verdict k src tgt converter reg = .unknown := by
  unfold verdict verdictFrom
  rw [show extractSiteFrom src none k.srcBranch
      k.successorIndex k.srcBlock =
      extractSite src k.srcBranch k.successorIndex
        k.srcBlock from rfl, h]

/-- Acceptance decomposes into the synchronization
obligations, given both sites extract. No obligation is
discharged by another: block agreement does not convert the
edge, and converter agreement does not materialize. -/
theorem verdict_accept_iff {k : SuccessorCorr}
    {src tgt : Graph} {converter : TypeConverter}
    {reg : MaterializationRegistry} {s t : EdgeSite}
    (hs : extractSite src k.srcBranch k.successorIndex
        k.srcBlock = some s)
    (ht : extractSite tgt k.tgtBranch k.successorIndex
        k.tgtBlock = some t) :
    verdict k src tgt converter reg = .accept ↔
      nonEntryVerdict s = .accept ∧
      nonEntryVerdict t = .accept ∧
      siteVerdict s k.srcCarried = .accept ∧
      siteVerdict t k.tgtCarried = .accept ∧
      StructureCorr.regionKindVerdict s.regionKind t.regionKind =
        .accept ∧
      converterVerdict k converter = .accept ∧
      k.tau.groupedBoundaryVerdict reg = .accept := by
  unfold verdict verdictFrom
  rw [show extractSiteFrom src none k.srcBranch
      k.successorIndex k.srcBlock =
      extractSite src k.srcBranch k.successorIndex
        k.srcBlock from rfl,
    show extractSiteFrom tgt none k.tgtBranch
      k.successorIndex k.tgtBlock =
      extractSite tgt k.tgtBranch k.successorIndex
        k.tgtBlock from rfl, hs, ht]
  simp only [Verdict.and_accept_iff]

/-- A target site that disagrees with itself — edge
converted, block not, or the reverse — rejects the
co-conversion however the source site, converter, and
materialization stand. -/
theorem verdict_reject_of_target_site {k : SuccessorCorr}
    {src tgt : Graph} {converter : TypeConverter}
    {reg : MaterializationRegistry} {s t : EdgeSite}
    (hs : extractSite src k.srcBranch k.successorIndex
        k.srcBlock = some s)
    (ht : extractSite tgt k.tgtBranch k.successorIndex
        k.tgtBlock = some t)
    (h : siteVerdict t k.tgtCarried = .reject) :
    verdict k src tgt converter reg = .reject := by
  unfold verdict verdictFrom
  rw [show extractSiteFrom src none k.srcBranch
      k.successorIndex k.srcBlock =
      extractSite src k.srcBranch k.successorIndex
        k.srcBlock from rfl,
    show extractSiteFrom tgt none k.tgtBranch
      k.successorIndex k.tgtBlock =
      extractSite tgt k.tgtBranch k.successorIndex
        k.tgtBlock from rfl, hs, ht]
  simp only [Verdict.and_reject_iff]
  right; right; right
  exact Or.inl h

/-- An entry target block rejects: entry conversion is
synchronized with the parent operation, and this judgment
does not license it edge by edge. -/
theorem verdict_reject_of_entry_target {k : SuccessorCorr}
    {src tgt : Graph} {converter : TypeConverter}
    {reg : MaterializationRegistry} {s t : EdgeSite}
    (hs : extractSite src k.srcBranch k.successorIndex
        k.srcBlock = some s)
    (ht : extractSite tgt k.tgtBranch k.successorIndex
        k.tgtBlock = some t)
    (h : t.isEntry = true) :
    verdict k src tgt converter reg = .reject := by
  unfold verdict verdictFrom
  rw [show extractSiteFrom src none k.srcBranch
      k.successorIndex k.srcBlock =
      extractSite src k.srcBranch k.successorIndex
        k.srcBlock from rfl,
    show extractSiteFrom tgt none k.tgtBranch
      k.successorIndex k.tgtBlock =
      extractSite tgt k.tgtBranch k.successorIndex
        k.tgtBlock from rfl, hs, ht]
  simp only [Verdict.and_reject_iff]
  right
  exact Or.inl (by simp [nonEntryVerdict, h])

/-! Multi-edge supply into a join block. -/

/-- One supplying edge of a join block: a co-conversion
record plus the containing block of the branch on each
side, so the edge is named even when several branches of
the same operation target the join. -/
structure SupplyEdge where
  corr : SuccessorCorr
  srcBranchBlock : BlockId
  tgtBranchBlock : BlockId

/-- A join co-conversion record: the join block on each
side and every supplying edge's record. -/
structure JoinCorr where
  srcBlock : BlockId
  tgtBlock : BlockId
  edges : List SupplyEdge
  provenance : String

/-- Edge identity within one graph: containing block,
branch identity, successor position. -/
abbrev EdgeKey := BlockId × CtorId × Nat

/-- Every actual edge into a block, by identity. -/
def actualEdges (g : Graph) (blockId : BlockId) :
    List EdgeKey :=
  (blocksOfRegion g.body).flatMap (fun b =>
    b.ops.flatMap (fun op =>
      op.successors.zipIdx.filterMap (fun p =>
        if p.1.1 = blockId then
          some (b.id, op.decl, p.2)
        else none)))

/-- Accounting of recorded edges against actual edges.
A duplicated record is a definite defect and rejects. An
actual edge with no record, or a record naming no actual
edge, is unaccounted supply: `unknown`, never identity
conversion of the unmentioned edge. -/
def accountingVerdict (actual recorded : List EdgeKey) :
    Verdict :=
  if recorded.length != recorded.eraseDup.length then
    .reject
  else if actual.any (fun k => k ∉ recorded) then
    .unknown
  else if recorded.any (fun k => k ∉ actual) then
    .unknown
  else .accept

theorem accountingVerdict_reject_of_duplicate
    {actual recorded : List EdgeKey}
    (h : recorded.length != recorded.eraseDup.length) :
    accountingVerdict actual recorded = .reject := by
  unfold accountingVerdict
  rw [if_pos h]

theorem accountingVerdict_ne_accept_of_unrecorded
    {actual recorded : List EdgeKey} {k : EdgeKey}
    (hk : k ∈ actual) (h : k ∉ recorded) :
    accountingVerdict actual recorded ≠ .accept := by
  unfold accountingVerdict
  split
  · simp
  · rw [if_pos]
    · simp
    · exact List.any_eq_true.mpr ⟨k, hk, by simp [h]⟩

/-- Membership equivalence of two lists: same content up
to order and duplication, the `Tau.Equiv` discipline. -/
private def listEquiv {α : Type} [DecidableEq α]
    (a b : List α) : Bool :=
  a.all (fun x => x ∈ b) && b.all (fun x => x ∈ a)

/-- Agreement of two supplying edges: same carried type
lists on both sides and same τ content. Two edges that
group the converted values differently disagree however
each converts on its own. -/
def agreementVerdict (a b : SuccessorCorr) : Verdict :=
  if Term.beqList a.srcCarried b.srcCarried &&
      Term.beqList a.tgtCarried b.tgtCarried &&
      (List.range a.srcCarried.length).all (fun i =>
        (a.tau.groupTargets ⟨.input, i⟩).map
            PortRef.index ==
          (b.tau.groupTargets ⟨.input, i⟩).map
            PortRef.index) &&
      listEquiv a.tau.dropped b.tau.dropped &&
      listEquiv a.tau.created b.tau.created then
    .accept
  else .reject

/-- Every recorded edge targets the join blocks and agrees
with the first recorded edge. No recorded edge is no
supply account: `unknown`. -/
def supplyAgreementVerdict (j : JoinCorr) : Verdict :=
  match j.edges with
  | [] => .unknown
  | e :: es =>
      Verdict.and
        (allVerdict ((e :: es).map (fun x =>
          if x.corr.srcBlock = j.srcBlock &&
              x.corr.tgtBlock = j.tgtBlock then
            .accept
          else .reject)))
        (allVerdict (es.map (fun x =>
          agreementVerdict e.corr x.corr)))

theorem supplyAgreementVerdict_empty (j : JoinCorr)
    (h : j.edges = []) :
    supplyAgreementVerdict j = .unknown := by
  unfold supplyAgreementVerdict
  rw [h]

/-- The join co-conversion verdict: accounting on both
sides, supply agreement, and every edge's own
co-conversion verdict with its containing blocks naming
the edge. No component discharges another: agreement does
not convert an edge, and converted edges do not account
for an unrecorded one. -/
def joinVerdict (j : JoinCorr) (src tgt : Graph)
    (converter : TypeConverter)
    (reg : MaterializationRegistry) : Verdict :=
  Verdict.and
    (accountingVerdict (actualEdges src j.srcBlock)
      (j.edges.map (fun e => (e.srcBranchBlock,
        e.corr.srcBranch, e.corr.successorIndex))))
    (Verdict.and
      (accountingVerdict (actualEdges tgt j.tgtBlock)
        (j.edges.map (fun e => (e.tgtBranchBlock,
          e.corr.tgtBranch, e.corr.successorIndex))))
      (Verdict.and (supplyAgreementVerdict j)
        (allVerdict (j.edges.map (fun e =>
          verdictFrom (some e.srcBranchBlock)
            (some e.tgtBranchBlock) e.corr src tgt
            converter reg)))))

/-- An unrecorded supplying edge blocks join acceptance
however the recorded edges stand. -/
theorem joinVerdict_ne_accept_of_unrecorded
    {j : JoinCorr} {src tgt : Graph}
    {converter : TypeConverter}
    {reg : MaterializationRegistry} {k : EdgeKey}
    (hk : k ∈ actualEdges src j.srcBlock)
    (h : k ∉ j.edges.map (fun e => (e.srcBranchBlock,
      e.corr.srcBranch, e.corr.successorIndex))) :
    joinVerdict j src tgt converter reg ≠ .accept := by
  intro hacc
  unfold joinVerdict at hacc
  rw [Verdict.and_accept_iff] at hacc
  exact accountingVerdict_ne_accept_of_unrecorded hk h
    hacc.1

/-! Branch-own operand conversion. -/

/-- A branch-own co-conversion record: the branch on each
side named by containing block and operation position, its
own operand type lists, and the τ between them. Own
operands are the operation's operand list; successor
operands live on the edges and are not this record's
business. -/
structure BranchOwnCorr where
  srcBranch : CtorId
  tgtBranch : CtorId
  srcBlock : BlockId
  tgtBlock : BlockId
  srcOpIndex : Nat
  tgtOpIndex : Nat
  srcOwn : List Term
  tgtOwn : List Term
  tau : Tau (typesBoundary srcOwn) (typesBoundary tgtOwn)
  provenance : String

/-- Extract the branch at the named position: its identity
and own operand types read from typed definitions. Absent
block or position, or an unresolvable operand type, is no
answer. -/
def extractOwn (g : Graph) (blockId : BlockId)
    (opIndex : Nat) : Option (CtorId × List Term) := do
  let blocks := (blocksOfRegion g.body).filter
    (fun b => b.id = blockId)
  let block ← match blocks with
    | [b] => some b
    | _ => none
  let op ← block.ops[opIndex]?
  let types ← op.operands.mapM (typeOfValue g)
  return (op.decl, types)

/-- Converter agreement for a branch-own record, as for an
edge: every own source type converts to exactly its τ
group of target types. -/
def ownConverterVerdict (k : BranchOwnCorr)
    (converter : TypeConverter) : Verdict :=
  allVerdict (k.srcOwn.zipIdx.map (fun p =>
    converter.typesVerdict p.1
      ((k.tau.groupTargets ⟨.input, p.2⟩).filterMap
        (typesBoundary k.tgtOwn).portType)))

/-- The branch-own co-conversion verdict. A branch at the
named position with a different identity than the record
states is a definite disagreement and rejects; a branch
that cannot be extracted is `unknown`, not identity
conversion of its condition. -/
def ownVerdict (k : BranchOwnCorr) (src tgt : Graph)
    (converter : TypeConverter)
    (reg : MaterializationRegistry) : Verdict :=
  match extractOwn src k.srcBlock k.srcOpIndex,
      extractOwn tgt k.tgtBlock k.tgtOpIndex with
  | some (sDecl, sTypes), some (tDecl, tTypes) =>
      if sDecl = k.srcBranch && tDecl = k.tgtBranch then
        Verdict.and (eqTypesVerdict sTypes k.srcOwn)
          (Verdict.and (eqTypesVerdict tTypes k.tgtOwn)
            (Verdict.and (ownConverterVerdict k converter)
              (k.tau.groupedBoundaryVerdict reg)))
      else .reject
  | _, _ => .unknown

theorem ownVerdict_unknown_of_no_site {k : BranchOwnCorr}
    {src tgt : Graph} {converter : TypeConverter}
    {reg : MaterializationRegistry}
    (h : extractOwn src k.srcBlock k.srcOpIndex = none) :
    ownVerdict k src tgt converter reg = .unknown := by
  unfold ownVerdict
  rw [h]

/-- Every successor-bearing operation of a graph, by
containing block, identity, and operation position. -/
def actualBranches (g : Graph) : List EdgeKey :=
  (blocksOfRegion g.body).flatMap (fun b =>
    b.ops.zipIdx.filterMap (fun p =>
      if p.1.successors.isEmpty then none
      else some (b.id, p.1.decl, p.2)))

/-- The branch-own verdict over a whole graph pair:
accounting of recorded branches against every
successor-bearing operation on each side, and every
record's own verdict. Converting every edge does not
account for an unrecorded branch's condition, and a
recorded condition does not convert an edge. -/
def allBranchesVerdict (ks : List BranchOwnCorr)
    (src tgt : Graph) (converter : TypeConverter)
    (reg : MaterializationRegistry) : Verdict :=
  Verdict.and
    (accountingVerdict (actualBranches src)
      (ks.map (fun k => (k.srcBlock, k.srcBranch,
        k.srcOpIndex))))
    (Verdict.and
      (accountingVerdict (actualBranches tgt)
        (ks.map (fun k => (k.tgtBlock, k.tgtBranch,
          k.tgtOpIndex))))
      (allVerdict (ks.map (fun k =>
        ownVerdict k src tgt converter reg))))

/-- An unrecorded successor-bearing operation blocks
branch-own acceptance however the recorded branches
stand. -/
theorem allBranchesVerdict_ne_accept_of_unrecorded
    {ks : List BranchOwnCorr} {src tgt : Graph}
    {converter : TypeConverter}
    {reg : MaterializationRegistry} {key : EdgeKey}
    (hk : key ∈ actualBranches src)
    (h : key ∉ ks.map (fun k => (k.srcBlock, k.srcBranch,
      k.srcOpIndex))) :
    allBranchesVerdict ks src tgt converter reg ≠
      .accept := by
  intro hacc
  unfold allBranchesVerdict at hacc
  rw [Verdict.and_accept_iff] at hacc
  exact accountingVerdict_ne_accept_of_unrecorded hk h
    hacc.1


#print axioms ownVerdict_unknown_of_no_site
#print axioms allBranchesVerdict_ne_accept_of_unrecorded
#print axioms accountingVerdict_reject_of_duplicate
#print axioms accountingVerdict_ne_accept_of_unrecorded
#print axioms supplyAgreementVerdict_empty
#print axioms joinVerdict_ne_accept_of_unrecorded
#print axioms verdictOfOption_none
#print axioms verdict_unknown_of_no_site
#print axioms verdict_accept_iff
#print axioms verdict_reject_of_target_site
#print axioms verdict_reject_of_entry_target

end SuccessorConversion

end Essence
