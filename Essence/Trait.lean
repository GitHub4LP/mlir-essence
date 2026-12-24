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
    -- the trait determines nothing: an operation may implement
    -- RegionKindInterface in C++ without declaring it in ODS, so
    -- region kind stays unknown rather than defaulting to SSACFG.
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
    -- dialect shapedness unknown). `Elementwise` and its mappable
    -- family are not registered: they are semantic promises over an
    -- interface, not obligations this judgment decides.
    , .plain "SameOperandsShape" .structural "OpBase.td"
    , .plain "SameOperandsAndResultShape" .structural "OpBase.td"
    , .plain "SameOperandsElementType" .structural "OpBase.td"
    , .plain "SameOperandsAndResultElementType" .structural
        "OpBase.td"
    , .plain "SameVariadicOperandSize" .structural "OpBase.td"
    , .plain "SameVariadicResultSize" .structural "OpBase.td"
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
the call-declaration supply from declared membership. Registration
without those judgments would be an empty contract. Absence of a contribution becomes
an explicit unknown summary, while a substantive unknown contribution
(recursive effects) still absorbs. -/
def coreInterfaceRegistry : InterfaceRegistry where
  contracts :=
    [ ⟨⟨.op, ⟨"mlir", "ConditionallySpeculatable"⟩⟩, .unknown, none,
        none, "SideEffectInterfaces.td"⟩
    , ⟨⟨.op, ⟨"mlir", "MemoryEffectOpInterface"⟩⟩, .unknown,
        none, none, "SideEffectInterfaces.td"⟩
    , ⟨⟨.op, ⟨"mlir", "AlignmentAttrOpInterface"⟩⟩, .unknown,
        none, none, "AlignmentAttrInterface.td"⟩
    , ⟨⟨.op, ⟨"mlir", "BranchOpInterface"⟩⟩, .unknown,
        none, none, "ControlFlowInterfaces.td"⟩
    , ⟨⟨.op, ⟨"mlir", "CastOpInterface"⟩⟩, .unknown,
        none, none, "CastInterfaces.td"⟩
    , ⟨⟨.op, ⟨"mlir", "RegionBranchOpInterface"⟩⟩, .unknown,
        none, none, "ControlFlowInterfaces.td"⟩
    , ⟨⟨.op, ⟨"mlir", "RegionBranchTerminatorOpInterface"⟩⟩,
        .unknown, none, none, "ControlFlowInterfaces.td"⟩
    , ⟨⟨.op, ⟨"mlir", "InParallelOpInterface"⟩⟩, .unknown,
        none, none, "ParallelCombiningOpInterface.td"⟩
    , ⟨⟨.op, ⟨"mlir", "CallOpInterface"⟩⟩, .unknown,
        none, none, "CallInterfaces.td"⟩
    , ⟨⟨.op, ⟨"mlir", "CallableOpInterface"⟩⟩, .unknown,
        none, none, "CallInterfaces.td"⟩ ]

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
