import Essence.Mechanism

/-!
# Trait classification registry

ODS trait classes follow the official taxonomy in `Traits.td` / `OpBase.td`
(pinned snapshot, see `research/PROVENANCE.md`): native traits wrap a C++
contract invisible to ODS, parameterized native traits carry string
parameters, generator-internal traits steer code generation and may encode
structural constraints, predicate traits carry a predicate tree, and trait
lists are groupings without identity of their own.

A native, parameterized, or generator-internal trait contributes to an
exact declaration only through a registered contract. Registration states
what the kernel takes the trait to mean; absence of a contract is an
explicit downgrade, never a silent pass. Promise contracts (algebraic
laws) are trusted axioms with provenance, recorded as trait claims in the
mechanism summary rather than in the principal formula.
-/

namespace Essence

/-- What a registered trait contract asserts. `opaque` registration is
still a downgrade: it records that the trait was classified and its
contract deliberately not modeled. -/
inductive ContractKind where
  | structural
  | promise
  | generatorOnly
  | opaque
deriving DecidableEq, Repr

/-- A registered contract for one ODS trait definition, by definition
name. `regionKind` is supplied only when the contract itself determines
the kind of the op's regions; structural traits that do not determine it
leave it `none`, and region kind stays unknown. `effects`,
`speculatable`, and `interfaces` are the contract's mechanism-summary
contributions: a contract that determines none of them contributes
nothing, and absence of a contribution is unknown, never a default.
`generatedAttrs` are inherent attribute slots the trait itself
generates rather than the declaration listing them (segment sizes);
interpretation adds them to the schema, since an instance carrying
one is conforming, not undeclared.
An `opaque` contract may still contribute an explicit unknown summary;
it downgrades classification regardless. -/
structure TraitContract where
  name : String
  kind : ContractKind
  regionKind : Option RegionKind
  effects : Option EffectSummary
  speculatable : Option Verdict
  interfaces : List InterfaceClaim
  generatedAttrs : List AttrSlot := []
  provenance : String
deriving Repr

/-- Contract with no mechanism contribution beyond its claim. -/
def TraitContract.plain (name : String) (kind : ContractKind)
    (provenance : String) : TraitContract :=
  ⟨name, kind, none, none, none, [], [], provenance⟩

/-- Registry of trait contracts. Registration state is trusted-base data:
each entry cites its official source, and the kernel proves only how
registration affects classification. -/
structure TraitRegistry where
  contracts : List TraitContract
deriving Repr

namespace TraitRegistry

def lookup (reg : TraitRegistry) (name : String) : Option TraitContract :=
  reg.contracts.find? (fun c => c.name = name)

theorem lookup_sound {reg : TraitRegistry} {name : String}
    {c : TraitContract} (h : reg.lookup name = some c) :
    c.name = name ∧ c ∈ reg.contracts := by
  unfold lookup at h
  exact ⟨by simpa using List.find?_some h, List.mem_of_find?_eq_some h⟩

/-- Duplicate names would make classification depend on list order, so
uniqueness is a stated judgment. -/
def uniqueVerdict (reg : TraitRegistry) : Verdict :=
  if (reg.contracts.map TraitContract.name).Nodup then .accept else .reject

theorem uniqueVerdict_accept_iff {reg : TraitRegistry} :
    reg.uniqueVerdict = .accept ↔
      (reg.contracts.map TraitContract.name).Nodup := by
  unfold uniqueVerdict
  split <;> simp_all

end TraitRegistry

/-- Core structural and promise contracts whose meaning the kernel already
models as judgments (isolation, terminator and region shape, segment
arities) or records as trusted algebraic promises. Traits not listed here
downgrade until their contract is modeled; listing is the claim, and each
entry's provenance is the official declaration it rests on. -/
def coreTraitRegistry : TraitRegistry where
  contracts :=
    [ .plain "IsolatedFromAbove" .structural "OpBase.td"
    , .plain "Terminator" .structural "OpBase.td"
    , .plain "SingleBlock" .structural "OpBase.td"
    , .plain "NoTerminator" .structural "OpBase.td"
    , .plain "NoRegionArguments" .structural "OpBase.td"
    -- Region kind (RegionKindInterface.td/.h): this trait determines
    -- every region of the operation to be a graph region. Absence of
    -- the trait alone determines nothing; SSACFG evidence requires a
    -- complete closed trait list claiming no RegionKindInterface
    -- (`Essence.regionKindEvidence`).
    , { name := "HasOnlyGraphRegion"
        kind := .structural
        regionKind := some .graph
        effects := none
        speculatable := none
        interfaces := []
        provenance := "RegionKindInterface.td" }
    , { name := "AttrSizedOperandSegments"
        kind := .structural
        regionKind := none
        effects := none
        speculatable := none
        interfaces := []
        generatedAttrs :=
          [⟨"operandSegmentSizes", ⟨false, none⟩, .top⟩]
        provenance := "OpBase.td" }
    , { name := "AttrSizedResultSegments"
        kind := .structural
        regionKind := none
        effects := none
        speculatable := none
        interfaces := []
        generatedAttrs :=
          [⟨"resultSegmentSizes", ⟨false, none⟩, .top⟩]
        provenance := "OpBase.td" }
    -- Same-type obligations are enforced by the well-formedness
    -- judgment over carried operand/result types; registration without
    -- that enforcement would let a violating instance accept.
    , .plain "SameTypeOperands" .structural "OpBase.td"
    , .plain "SameOperandsAndResultType" .structural
        "InferTypeOpInterface.td"
    -- Shape/element obligations are enforced by the shaped-type
    -- judgment over carried types (compatibility, not equality;
    -- dialect shapedness unknown). `Elementwise` is structural: its
    -- verifier body is the obligation judged in
    -- `Essence.Elementwise` and enforced by well-formedness. Its
    -- mappable family (`Scalarizable`, `Vectorizable`,
    -- `Tensorizable`) are semantic promises over that dependent
    -- trait: trusted declaration claims recorded in the summary,
    -- imposing no per-instance obligation beyond the dependence and
    -- never discharging the `Elementwise` obligation.
    , .plain "Elementwise" .structural "OpBase.td"
    , .plain "Scalarizable" .promise "OpBase.td"
    , .plain "Vectorizable" .promise "OpBase.td"
    , .plain "Tensorizable" .promise "OpBase.td"
    , .plain "SameOperandsShape" .structural "OpBase.td"
    , .plain "SameOperandsAndResultShape" .structural "OpBase.td"
    , .plain "SameOperandsElementType" .structural "OpBase.td"
    , .plain "SameOperandsAndResultElementType" .structural
        "OpBase.td"
    , .plain "SameVariadicOperandSize" .structural "OpBase.td"
    , .plain "SameVariadicResultSize" .structural "OpBase.td"
    -- Placement traits name parent/ancestor operations by C++ class
    -- name; the obligation is enforced by well-formedness over the
    -- ancestor chain and captured class names. `ReturnLike` is a
    -- trait list whose native member's verifier static-asserts
    -- terminator, zero results, and zero successors; the instance
    -- obligation is enforced by well-formedness.
    , .plain "HasParent" .structural "OpBase.td"
    , .plain "HasAncestor" .structural "OpBase.td"
    , .plain "ReturnLike" .structural "ControlFlowInterfaces.td"
    , .plain "TokenProducerTrait" .structural "OpBase.td"
    , .plain "TokenConsumerTrait" .structural "OpBase.td"
    -- Symbol storage/table markings (SymbolInterfaces.td): the name
    -- and visibility live in inherent attributes and the table
    -- judgment is `Essence.SymbolTable.verdict` with exchange-level
    -- name/visibility checking; the markings themselves impose no
    -- further per-instance obligation.
    , .plain "SymbolName" .structural "SymbolInterfaces.td"
    , .plain "SymbolVisibility" .structural "SymbolInterfaces.td"
    , .plain "SymbolTable" .structural "SymbolInterfaces.td"
    -- Scope traits (`OpDefinition.h`, pinned snapshot): both carry a
    -- `verifyTrait` whose only content is a compile-time assertion
    -- that the operation has one or more regions, returning success
    -- per instance. The declaration obligation — a schema declaring
    -- no region slot cannot carry either trait — is enforced by
    -- well-formedness; there is no further per-instance obligation.
    -- `MemRefsNormalizable` is an empty trait class with no
    -- `verifyTrait`: a semantic promise that the operation can be
    -- safely normalized in the presence of non-identity memref maps,
    -- recorded in the summary, deciding no instance.
    , .plain "AffineScope" .structural "OpBase.td"
    , .plain "AutomaticAllocationScope" .structural "OpBase.td"
    , .plain "MemRefsNormalizable" .promise "OpBase.td"
    , .plain "Commutative" .promise "OpBase.td"
    , .plain "Idempotent" .promise "OpBase.td"
    , .plain "Involution" .promise "OpBase.td"
    , .plain "ConstantLike" .promise "OpBase.td"
    -- Effect and speculatability contracts (SideEffectInterfaces.td).
    -- `Pure` and `AlwaysSpeculatable` are trait lists over these and
    -- the static-effects declaration; they need no contract of their
    -- own. Recursive variants depend on region contents, so their
    -- summary contribution is an explicit unknown and classification
    -- downgrades: registering the boundary is not modeling it.
    , { name := "AlwaysSpeculatableImplTrait"
        kind := .structural
        regionKind := none
        effects := none
        speculatable := some .accept
        interfaces :=
          [⟨⟨.op, ⟨"mlir", "ConditionallySpeculatable"⟩⟩, .declared,
            .accept, .accept, .unknown, "SideEffectInterfaces.td"⟩]
        provenance := "SideEffectInterfaces.td" }
    , { name := "RecursivelySpeculatableImplTrait"
        kind := .opaque
        regionKind := none
        effects := none
        speculatable := some .unknown
        interfaces :=
          [⟨⟨.op, ⟨"mlir", "ConditionallySpeculatable"⟩⟩, .declared,
            .accept, .unknown, .unknown, "SideEffectInterfaces.td"⟩]
        provenance := "SideEffectInterfaces.td" }
    , { name := "RecursiveMemoryEffects"
        kind := .opaque
        regionKind := none
        effects := some (.unknown "recursive-memory-effects")
        speculatable := none
        interfaces :=
          [⟨⟨.op, ⟨"mlir", "MemoryEffectOpInterface"⟩⟩, .declared,
            .accept, .unknown, .unknown, "SideEffectInterfaces.td"⟩]
        provenance := "SideEffectInterfaces.td" } ]

theorem coreTraitRegistry_unique :
    coreTraitRegistry.uniqueVerdict = .accept := by decide

/-- A registered contract for one interface declaration. Membership is
declared by the trait itself; the contract states what capability the
kernel can support and any mechanism-summary contribution. An interface
with no registered contract still ingests as a claim — membership
declared, capability and checking unknown — but downgrades
classification: declared interface is not modeled interface. -/
structure InterfaceContract where
  id : InterfaceId
  capability : Verdict
  effects : Option EffectSummary
  speculatable : Option Verdict
  provenance : String
  /-- The interface verifier body is modeled by a kernel judgment.
  Registration alone never sets this: a contract whose verifier is
  still opaque keeps the `interface-verify-opaque` downgrade. -/
  verifyModeled : Bool := false
deriving Repr

structure InterfaceRegistry where
  contracts : List InterfaceContract
deriving Repr

namespace InterfaceRegistry

def lookup (reg : InterfaceRegistry) (id : InterfaceId) :
    Option InterfaceContract :=
  reg.contracts.find? (fun c => c.id = id)

theorem lookup_sound {reg : InterfaceRegistry} {id : InterfaceId}
    {c : InterfaceContract} (h : reg.lookup id = some c) :
    c.id = id ∧ c ∈ reg.contracts := by
  unfold lookup at h
  exact ⟨by simpa using List.find?_some h, List.mem_of_find?_eq_some h⟩

def uniqueVerdict (reg : InterfaceRegistry) : Verdict :=
  if (reg.contracts.map InterfaceContract.id).Nodup then .accept
  else .reject

end InterfaceRegistry

/-- Core interface contracts. `ConditionallySpeculatable` capability is
per-instance by definition; its contract contributes no speculatability
determination, so summary speculatability stays unknown unless an
impl-trait contract determines it. `MemoryEffectOpInterface` declared
without a static effect list likewise contributes no effect
determination; the static-effects declaration is the exact channel.
`AlignmentAttrOpInterface` capability is likewise per-instance: the
summary claim stays unknown, and the determined answer is the
`Essence.Alignment` judgment over schema and instance, whose checking
verdict is separate from capability. `BranchOpInterface` and
`CastOpInterface` are likewise per-instance: forwarding split and
cast compatibility are opaque bodies named in `Essence.BranchCast`,
whose checking verdicts are separate from capability.
`RegionBranchOpInterface` and `RegionBranchTerminatorOpInterface`
are likewise per-instance: region edge structure is per-operation
behavior judged in `Essence.RegionBranch`, reusing the declared
yield edges of `Essence.Yield`. `InParallelOpInterface` is likewise
per-instance: its structural checking verdict is
`Essence.InParallel`, while yielding-operation capability remains
per-operation behavior. `CallOpInterface` and
`CallableOpInterface` are likewise per-instance: callee identity,
resolution, and forwarded-range selection are capability judged
only over declared structure in `Essence.Call`, which also derives
the call-declaration supply from declared membership. `LinalgStructuredInterface` is likewise per-instance: indexing
maps, iterator types, and scalar assignments are judged in
`Essence.Linalg`, while shapes-to-loops inversion remains opaque
capability. Registration
without those judgments would be an empty contract. Absence of a contribution becomes
an explicit unknown summary, while a substantive unknown contribution
(recursive effects) still absorbs. -/
def coreInterfaceRegistry : InterfaceRegistry where
  contracts :=
    [ ⟨⟨.op, ⟨"mlir", "ConditionallySpeculatable"⟩⟩, .unknown, none,
        none, "SideEffectInterfaces.td", false⟩
    , ⟨⟨.op, ⟨"mlir", "MemoryEffectOpInterface"⟩⟩, .unknown,
        none, none, "SideEffectInterfaces.td", false⟩
    , ⟨⟨.op, ⟨"mlir", "AlignmentAttrOpInterface"⟩⟩, .unknown,
        none, none, "AlignmentAttrInterface.td", false⟩
    , ⟨⟨.op, ⟨"mlir", "BranchOpInterface"⟩⟩, .unknown,
        none, none, "ControlFlowInterfaces.td", false⟩
    , ⟨⟨.op, ⟨"mlir", "CastOpInterface"⟩⟩, .unknown,
        none, none, "CastInterfaces.td", false⟩
    , ⟨⟨.op, ⟨"mlir", "RegionBranchOpInterface"⟩⟩, .unknown,
        none, none, "ControlFlowInterfaces.td", false⟩
    , ⟨⟨.op, ⟨"mlir", "RegionBranchTerminatorOpInterface"⟩⟩,
        .unknown, none, none, "ControlFlowInterfaces.td", false⟩
    , ⟨⟨.op, ⟨"mlir", "InParallelOpInterface"⟩⟩, .unknown,
        none, none, "ParallelCombiningOpInterface.td", false⟩
    , ⟨⟨.op, ⟨"mlir", "CallOpInterface"⟩⟩, .unknown,
        none, none, "CallInterfaces.td", false⟩
    , ⟨⟨.op, ⟨"mlir", "CallableOpInterface"⟩⟩, .unknown,
        none, none, "CallInterfaces.td", false⟩
    , ⟨⟨.op, ⟨"linalg", "LinalgStructuredInterface"⟩⟩, .unknown,
        none, none, "LinalgInterfaces.td", false⟩
    , ⟨⟨.op, ⟨"mlir", "DestinationStyleOpInterface"⟩⟩, .unknown,
        none, none, "DestinationStyleOpInterface.td", false⟩
    -- The symbol verifier body is declaration data modeled by
    -- `Essence.symbolCheckingVerdict`; capability hooks may be
    -- overridden per operation, so summary capability stays unknown.
    -- The function verifier body is modeled by
    -- `Essence.functionCheckingVerdict`; the symbol-user verifier
    -- (`verifySymbolUses`) is a C++ body and keeps its downgrade.
    , { id := ⟨.op, ⟨"mlir", "SymbolOpInterface"⟩⟩
        capability := .unknown
        effects := none
        speculatable := none
        provenance := "SymbolInterfaces.td"
        verifyModeled := true }
    , ⟨⟨.op, ⟨"mlir", "SymbolUserOpInterface"⟩⟩, .unknown,
        none, none, "SymbolInterfaces.td", false⟩
    , { id := ⟨.op, ⟨"mlir", "FunctionOpInterface"⟩⟩
        capability := .unknown
        effects := none
        speculatable := none
        provenance := "FunctionInterfaces.td"
        verifyModeled := true }
    -- `RegionKindInterface` and `OpAsmOpInterface` have no verifier;
    -- their capability bodies are per-operation behavior judged at
    -- the determined corners in `Essence.OpAsm` (registered absence
    -- and the graph trait for region kind, alias and result-pack
    -- shape for OpAsm naming), so summary capability stays unknown.
    , ⟨⟨.op, ⟨"mlir", "RegionKindInterface"⟩⟩, .unknown,
        none, none, "RegionKindInterface.td", false⟩
    , ⟨⟨.op, ⟨"mlir", "OpAsmOpInterface"⟩⟩, .unknown,
        none, none, "OpAsmInterface.td", false⟩
    -- `DLTIQueryOpInterface` declares no verifier; its default
    -- query/update implementations read the inherent `dlti`
    -- attribute, which is scoped environment data. Capability
    -- (which keys answer) is per-instance and stays unknown.
    , ⟨⟨.op, ⟨"mlir", "DLTIQueryOpInterface"⟩⟩, .unknown,
        none, none, "DLTIOpInterfaces.td", false⟩
    -- The arith flag interfaces are likewise per-instance: their
    -- default accessors read a named inherent attribute, judged
    -- in `Essence.ArithFlags`, so summary capability stays
    -- unknown and checking is separate from capability.
    , ⟨⟨.op, ⟨"mlir.arith", "ArithFastMathInterface"⟩⟩, .unknown,
        none, none, "ArithOpsInterfaces.td", false⟩
    , ⟨⟨.op, ⟨"mlir.arith",
        "ArithIntegerOverflowFlagsInterface"⟩⟩, .unknown,
        none, none, "ArithOpsInterfaces.td", false⟩
    , ⟨⟨.op, ⟨"mlir.arith", "ArithRoundingModeInterface"⟩⟩,
        .unknown, none, none, "ArithOpsInterfaces.td", false⟩
    , ⟨⟨.op, ⟨"mlir.arith", "ArithNonNegFlagInterface"⟩⟩,
        .unknown, none, none, "ArithOpsInterfaces.td", false⟩ ]

theorem coreInterfaceRegistry_unique :
    coreInterfaceRegistry.uniqueVerdict = .accept := by decide

/-- Storage classification of a declared attribute slot. Declared
attributes are inherent; native property storage and attribute storage
are distinct semantics. Discardable attributes are by definition
undeclared, so they are an instance-level open channel, not a declared
slot kind. `unclassified` is the explicit unknown. -/
inductive AttrStorage where
  | inherentProperty
  | inherentAttribute
  | unclassified
deriving DecidableEq, Repr

#print axioms TraitRegistry.lookup_sound
#print axioms coreTraitRegistry_unique
#print axioms InterfaceRegistry.lookup_sound
#print axioms coreInterfaceRegistry_unique

end Essence
