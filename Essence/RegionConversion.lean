import Essence.Conversion
import Essence.CallSiteConversion

/-!
# Region co-conversion

Block argument types are a signature, and converting them is
not a local edit to one block. Upstream, `convertRegionTypes`
and `applySignatureConversion` rewrite block arguments through
the type converter (`DialectConversion.md`, pinned snapshot),
while the parent operation's operands, results, and region
terminator must move with them: for `scf.for`, the number and
types of the results must match the `iter_args` initial values
and the `scf.yield` operands, and the region arguments are the
induction variable followed by one argument per loop-carried
variable (`SCFOps.td`, pinned snapshot). A region converted
without its parent is a region whose entry arguments no longer
agree with the values the parent supplies or the values the
terminator returns.

This module states that synchronization as a judgment. A
`RegionCorr` record names the parent and terminator
identities, which leading operands are control operands and
which leading entry arguments are induction variables (neither
is loop-carried, and neither converts here), the carried type
lists on both sides, and the block-argument τ between them —
the correspondence `Essence.Correspondence` explicitly does
not borrow. The verdict extracts the parent site from each
graph — parent operand and result types, entry block argument
types, terminator operand types, all read from typed
definitions in the graph, never supplied by the record — and
requires: internal agreement on each side (initial values,
iteration arguments, yielded values, parent results, and the
record's carried list are one type list), control and
induction types unchanged across the conversion, region kinds
in agreement, every carried source type converting under the
type converter to exactly its τ group of target types, and
the grouped materialization obligation of that τ. A parent
site that cannot be extracted — absent or ambiguous parent or
terminator, unresolvable operand type — is `unknown`, not
identity conversion; a definite disagreement rejects.

-/

namespace Essence

namespace RegionConversion


/-- A boundary whose inputs are a type list, in order. The
block-argument τ ranges over these boundaries. -/
def typesBoundary (ts : List Term) : Boundary :=
  ⟨ts.zipIdx.map (fun p => (p.2, p.1)), []⟩

/-- A region co-conversion record: parent and terminator
identities, the control/induction prefixes that do not
convert, the carried type lists, and the block-argument τ. -/
structure RegionCorr where
  srcParent : CtorId
  tgtParent : CtorId
  yieldDecl : CtorId
  regionIndex : Nat
  controlOperands : Nat
  inductionArgs : Nat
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

private def typesOfValues (g : Graph) (vs : List ValueId) :
    Option (List Term) :=
  vs.mapM (typeOfValue g)

/-- A parent site extracted from a graph: the type lists the
synchronization judgment compares. -/
structure ParentSite where
  regionKind : RegionKind
  controlTypes : List Term
  initTypes : List Term
  inductionTypes : List Term
  iterTypes : List Term
  yieldTypes : List Term
  resultTypes : List Term

/-- Extract the unique parent operation of the given identity,
its region's entry block, and the unique terminator of the
given identity in that block. Any ambiguity or unresolvable
type is no answer, hence `unknown` in the verdict. -/
def extractSite (g : Graph) (parentDecl yieldDecl : CtorId)
    (regionIndex controlOperands inductionArgs : Nat) :
    Option ParentSite := do
  let parents := (blocksOfRegion g.body).flatMap Block.ops
    |>.filter (fun op => op.decl = parentDecl)
  let parent ← match parents with
    | [op] => some op
    | _ => none
  let region ← parent.regions[regionIndex]?
  let entry ← region.blocks[0]?
  let yields := entry.ops.filter (fun op => op.decl = yieldDecl)
  let yieldOp ← match yields with
    | [op] => some op
    | _ => none
  let operandTypes ← typesOfValues g parent.operands
  let yieldTypes ← typesOfValues g yieldOp.operands
  return ⟨region.kind,
    operandTypes.take controlOperands,
    operandTypes.drop controlOperands,
    (entry.args.map Prod.snd).take inductionArgs,
    (entry.args.map Prod.snd).drop inductionArgs,
    yieldTypes,
    parent.results.map Prod.snd⟩

private def eqTypesVerdict (a b : List Term) : Verdict :=
  if Term.beqList a b then .accept else .reject

/-- Internal agreement of one side: initial values, iteration
arguments, yielded values, and parent results are the
record's carried type list, and the control and induction
prefixes have the declared lengths. -/
def siteVerdict (site : ParentSite) (carried : List Term)
    (controlOperands inductionArgs : Nat) : Verdict :=
  Verdict.and
    (if site.controlTypes.length = controlOperands ∧
        site.inductionTypes.length = inductionArgs
     then .accept else .reject)
    (Verdict.and (eqTypesVerdict site.initTypes carried)
      (Verdict.and (eqTypesVerdict site.iterTypes carried)
        (Verdict.and (eqTypesVerdict site.yieldTypes carried)
          (eqTypesVerdict site.resultTypes carried))))

/-- Converter agreement: every carried source type converts
to exactly the target types of its τ group, in group order.
A dropped carried value must convert to the empty list; a
created target argument is the materialization obligation's
business, not the converter's. -/
def converterVerdict (k : RegionCorr)
    (converter : TypeConverter) : Verdict :=
  allVerdict (k.srcCarried.zipIdx.map (fun p =>
    converter.typesVerdict p.1
      ((k.tau.groupTargets ⟨.input, p.2⟩).filterMap
        (typesBoundary k.tgtCarried).portType)))

/-- The region co-conversion verdict over two graphs. -/
def verdict (k : RegionCorr) (src tgt : Graph)
    (converter : TypeConverter)
    (reg : MaterializationRegistry) : Verdict :=
  match extractSite src k.srcParent k.yieldDecl k.regionIndex
        k.controlOperands k.inductionArgs,
      extractSite tgt k.tgtParent k.yieldDecl k.regionIndex
        k.controlOperands k.inductionArgs with
  | some s, some t =>
      Verdict.and
        (siteVerdict s k.srcCarried k.controlOperands
          k.inductionArgs)
        (Verdict.and
          (siteVerdict t k.tgtCarried k.controlOperands
            k.inductionArgs)
          (Verdict.and
            (eqTypesVerdict s.controlTypes t.controlTypes)
            (Verdict.and
              (eqTypesVerdict s.inductionTypes t.inductionTypes)
              (Verdict.and
                (StructureCorr.regionKindVerdict s.regionKind
                  t.regionKind)
                (Verdict.and (converterVerdict k converter)
                  (k.tau.groupedBoundaryVerdict reg))))))
  | _, _ => .unknown

/-- Without a co-conversion record, a region's fate is
`unknown`: absence of a record is not identity conversion of
its block arguments. -/
def verdictOfOption : Option RegionCorr → Graph → Graph →
    TypeConverter → MaterializationRegistry → Verdict
  | none, _, _, _, _ => .unknown
  | some k, src, tgt, converter, reg =>
      verdict k src tgt converter reg

theorem verdictOfOption_none (src tgt : Graph)
    (converter : TypeConverter)
    (reg : MaterializationRegistry) :
    verdictOfOption none src tgt converter reg = .unknown :=
  rfl

theorem verdict_unknown_of_no_site {k : RegionCorr}
    {src tgt : Graph} {converter : TypeConverter}
    {reg : MaterializationRegistry}
    (h : extractSite src k.srcParent k.yieldDecl k.regionIndex
        k.controlOperands k.inductionArgs = none) :
    verdict k src tgt converter reg = .unknown := by
  unfold verdict
  rw [h]

/-- Acceptance decomposes into the synchronization
obligations, given both sites extract. No obligation is
discharged by another: parent agreement does not convert the
region, and converter agreement does not materialize. -/
theorem verdict_accept_iff {k : RegionCorr}
    {src tgt : Graph} {converter : TypeConverter}
    {reg : MaterializationRegistry} {s t : ParentSite}
    (hs : extractSite src k.srcParent k.yieldDecl k.regionIndex
        k.controlOperands k.inductionArgs = some s)
    (ht : extractSite tgt k.tgtParent k.yieldDecl k.regionIndex
        k.controlOperands k.inductionArgs = some t) :
    verdict k src tgt converter reg = .accept ↔
      siteVerdict s k.srcCarried k.controlOperands
          k.inductionArgs = .accept ∧
      siteVerdict t k.tgtCarried k.controlOperands
          k.inductionArgs = .accept ∧
      eqTypesVerdict s.controlTypes t.controlTypes = .accept ∧
      eqTypesVerdict s.inductionTypes t.inductionTypes =
        .accept ∧
      StructureCorr.regionKindVerdict s.regionKind t.regionKind =
        .accept ∧
      converterVerdict k converter = .accept ∧
      k.tau.groupedBoundaryVerdict reg = .accept := by
  unfold verdict
  rw [hs, ht]
  simp only [Verdict.and_accept_iff]

/-- A target site that disagrees with itself — parent
converted, region not, or the reverse — rejects the
co-conversion however the source site, converter, and
materialization stand. -/
theorem verdict_reject_of_target_site {k : RegionCorr}
    {src tgt : Graph} {converter : TypeConverter}
    {reg : MaterializationRegistry} {s t : ParentSite}
    (hs : extractSite src k.srcParent k.yieldDecl k.regionIndex
        k.controlOperands k.inductionArgs = some s)
    (ht : extractSite tgt k.tgtParent k.yieldDecl k.regionIndex
        k.controlOperands k.inductionArgs = some t)
    (h : siteVerdict t k.tgtCarried k.controlOperands
        k.inductionArgs = .reject) :
    verdict k src tgt converter reg = .reject := by
  unfold verdict
  rw [hs, ht, Verdict.and_reject_iff]
  right
  rw [Verdict.and_reject_iff]
  exact Or.inl h


#print axioms verdictOfOption_none
#print axioms verdict_unknown_of_no_site
#print axioms verdict_accept_iff
#print axioms verdict_reject_of_target_site

end RegionConversion

end Essence
