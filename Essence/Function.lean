import Essence.Typing

/-!
# Function and module verifier judgments

Three verifier bodies at the pinned snapshot, as judgments:

- `FunctionOpInterface::Trait::verifyTrait`
  (`function_interface_impl::verifyTrait`, `FunctionInterfaces.h`):
  the per-operation `verifyType` hook, argument and result attribute
  arrays (size against the signature, dictionary elements,
  dialect-prefixed names, per-dialect region argument/result
  attribute verification), exactly one region, and `verifyBody`,
  whose default checks entry-block argument count and types against
  the signature and accepts an external function outright
  (`FunctionInterfaces.td`).
- `func.func` region verification (`FuncOp::verifyRegions`,
  `FuncOps.cpp`): an external declaration has nothing to check;
  otherwise every block whose terminator is return-like forwards
  operands matching the signature results in count and type. Blocks
  that are empty or end in a non-return-like terminator are skipped
  upstream and contribute no obligation here.
- `builtin.module` verification (`ModuleOp::verify`,
  `BuiltinDialect.cpp`): discardable attributes carry
  dialect-prefixed names except the symbol name and visibility, and
  at most one attribute implements the data-layout specification
  interface. Upstream emits the at-most-one diagnostic without
  returning failure, so verification still succeeds; requiring the
  stated bound is a recorded remedy, and the divergence is named
  rather than inherited.

Hooks an operation may override (`verifyType`, `verifyBody`, the
dialect attribute verifiers, data-layout-spec membership of an
attribute value) enter as verdicts: an unmodeled override is
`unknown`, never the default. The default `verifyType` accepts and
the default `verifyBody` is the entry-argument check modeled here;
which default an operation actually uses is declaration evidence the
caller supplies, not a judgment default.
-/

namespace Essence

/-- Agreement of two carried type terms: equal terms accept,
different ground terms reject, an unresolved term is `unknown`. -/
def typeAgreementVerdict (a b : Term) : Verdict :=
  if a.beq b then .accept
  else if a.isGround && b.isGround then .reject
  else .unknown

/-- Agreement of two type lists, count included. -/
def typesAgreementVerdict (actual expected : List Term) : Verdict :=
  if actual.length ≠ expected.length then .reject
  else allVerdict ((actual.zip expected).map
    (fun p => typeAgreementVerdict p.1 p.2))

theorem typesAgreementVerdict_count_reject {actual expected : List Term}
    (h : actual.length ≠ expected.length) :
    typesAgreementVerdict actual expected = .reject := by
  simp [typesAgreementVerdict, h]

/-- One argument or result attribute dictionary as the verifier sees
it: `none` entries is a non-dictionary element, which rejects;
otherwise each entry carries its name and the owning dialect's
region attribute verification verdict, consulted only for
dialect-prefixed names. -/
structure FunctionAttrDict where
  entries : Option (List (String × Verdict))
deriving Repr

def functionAttrDictVerdict (d : FunctionAttrDict) : Verdict :=
  match d.entries with
  | none => .reject
  | some entries => allVerdict (entries.map (fun e =>
      if e.1.contains '.' then e.2 else .reject))

/-- An argument or result attribute array against the signature
count. An absent array accepts. The result array additionally
treats an empty array as absent (`getAllResultAttrs` in
`FunctionInterfaces.td`); the argument array does not, so an empty
argument array against a nonempty signature rejects on size. -/
def functionAttrDictsVerdict (emptyIsAbsent : Bool) (expected : Nat)
    (dicts : Option (List FunctionAttrDict)) : Verdict :=
  match dicts with
  | none => .accept
  | some ds =>
      if emptyIsAbsent && ds.isEmpty then .accept
      else if ds.length ≠ expected then .reject
      else allVerdict (ds.map functionAttrDictVerdict)

theorem functionAttrDictsVerdict_size_reject {expected : Nat}
    {ds : List FunctionAttrDict} (h : ds.length ≠ expected)
    (hne : ds ≠ []) :
    functionAttrDictsVerdict false expected (some ds) = .reject := by
  simp [functionAttrDictsVerdict, h]

theorem functionAttrDictsVerdict_empty_result_absent {expected : Nat} :
    functionAttrDictsVerdict true expected (some []) = .accept := rfl

/-- Inputs to the `FunctionOpInterface` verifier judgment.
`verifyType` and `verifyBodyOverride` are hook verdicts; the body
check itself is the default entry-argument agreement unless the
caller supplies an override verdict in place of it. -/
structure FunctionInstance where
  verifyType : Verdict
  numArguments : Nat
  numResults : Nat
  argAttrs : Option (List FunctionAttrDict)
  resAttrs : Option (List FunctionAttrDict)
  numRegions : Nat
  external : Bool
  entryArgTypes : List Term
  inputTypes : List Term
deriving Repr

/-- The default `verifyBody`: an external function accepts; otherwise
entry-block arguments match the signature inputs in count and type. -/
def functionVerifyBodyVerdict (f : FunctionInstance) : Verdict :=
  if f.external then .accept
  else typesAgreementVerdict f.entryArgTypes f.inputTypes

theorem functionVerifyBodyVerdict_external {f : FunctionInstance}
    (h : f.external = true) :
    functionVerifyBodyVerdict f = .accept := by
  simp [functionVerifyBodyVerdict, h]

/-- The `FunctionOpInterface` trait verifier as a three-valued
judgment, in upstream order: `verifyType`, argument attributes,
result attributes, one region, `verifyBody`. Definite violations
reject beside unknown hooks; unknown hooks block accept. -/
def functionCheckingVerdict (f : FunctionInstance) : Verdict :=
  allVerdict
    [f.verifyType,
     functionAttrDictsVerdict false f.numArguments f.argAttrs,
     functionAttrDictsVerdict true f.numResults f.resAttrs,
     if f.numRegions = 1 then .accept else .reject,
     functionVerifyBodyVerdict f]

theorem functionCheckingVerdict_region_count_reject
    {f : FunctionInstance} (h : f.numRegions ≠ 1) :
    functionCheckingVerdict f = .reject := by
  unfold functionCheckingVerdict
  rw [allVerdict_reject_iff]
  simp [h]

theorem functionCheckingVerdict_accept {f : FunctionInstance}
    (h : functionCheckingVerdict f = .accept) :
    f.verifyType = .accept ∧ f.numRegions = 1 ∧
      functionVerifyBodyVerdict f = .accept := by
  unfold functionCheckingVerdict at h
  rw [allVerdict_accept_iff] at h
  refine ⟨h _ (by simp), ?_, h _ (by simp)⟩
  have hr := h _ (by simp : (if f.numRegions = 1 then Verdict.accept
    else Verdict.reject) ∈
    [f.verifyType,
     functionAttrDictsVerdict false f.numArguments f.argAttrs,
     functionAttrDictsVerdict true f.numResults f.resAttrs,
     if f.numRegions = 1 then Verdict.accept else Verdict.reject,
     functionVerifyBodyVerdict f])
  by_contra hne
  simp [hne] at hr

/-- `func.func` region verification over return sites: one entry per
block, `none` for a block upstream skips (empty or non-return-like
terminator), `some` operand types for a return-like terminator.
An external declaration accepts outright. -/
def funcRegionVerdict (external : Bool)
    (returnSites : List (Option (List Term)))
    (outputs : List Term) : Verdict :=
  if external then .accept
  else allVerdict (returnSites.map (fun site =>
    match site with
    | none => .accept
    | some operandTypes => typesAgreementVerdict operandTypes outputs))

theorem funcRegionVerdict_external {sites : List (Option (List Term))}
    {outputs : List Term} :
    funcRegionVerdict true sites outputs = .accept := rfl

theorem funcRegionVerdict_count_reject {sites : List (Option (List Term))}
    {operandTypes outputs : List Term}
    (hmem : some operandTypes ∈ sites)
    (h : operandTypes.length ≠ outputs.length) :
    funcRegionVerdict false sites outputs = .reject := by
  unfold funcRegionVerdict
  simp only [Bool.false_eq_true, if_false]
  rw [allVerdict_reject_iff]
  exact List.mem_map.mpr ⟨some operandTypes, hmem,
    typesAgreementVerdict_count_reject h⟩

/-- `builtin.module` verification over its discardable attributes:
each entry carries its name and whether its value implements the
data-layout specification interface. Names must be dialect-prefixed
except the symbol name and visibility. At most one definite
specification attribute is allowed; one definite beside an
undetermined value, or two undetermined values, is `unknown`, since
the bound could still be violated. Upstream emits the bound
diagnostic without failing verification; enforcing it here is the
recorded remedy. -/
def moduleCheckingVerdict
    (attrs : List (String × Verdict)) : Verdict :=
  let nameVerdict := allVerdict (attrs.map (fun a =>
    if a.1.contains '.' || a.1 = "sym_name" ||
        a.1 = "sym_visibility"
    then .accept else .reject))
  let definite := (attrs.filter (fun a => a.2 = .accept)).length
  let undetermined := (attrs.filter (fun a => a.2 = .unknown)).length
  let specVerdict :=
    if definite > 1 then .reject
    else if definite + undetermined > 1 && undetermined > 0
    then .unknown
    else .accept
  Verdict.and nameVerdict specVerdict

theorem moduleCheckingVerdict_name_reject
    {attrs : List (String × Verdict)} {name : String} {v : Verdict}
    (hmem : (name, v) ∈ attrs)
    (hname : name.contains '.' = false)
    (hsym : name ≠ "sym_name") (hvis : name ≠ "sym_visibility") :
    moduleCheckingVerdict attrs = .reject := by
  unfold moduleCheckingVerdict
  have hnameVerdict :
      allVerdict (attrs.map (fun a =>
        if a.1.contains '.' || a.1 = "sym_name" ||
            a.1 = "sym_visibility"
        then Verdict.accept else Verdict.reject)) = .reject :=
    allVerdict_reject_iff.mpr (List.mem_map.mpr ⟨(name, v), hmem, by
      simp [hname, hsym, hvis]⟩)
  rw [hnameVerdict]
  cases (if (attrs.filter (fun a => a.2 = Verdict.accept)).length > 1
      then Verdict.reject
      else if (attrs.filter (fun a => a.2 = Verdict.accept)).length +
          (attrs.filter (fun a => a.2 = Verdict.unknown)).length > 1 &&
          (attrs.filter (fun a => a.2 = Verdict.unknown)).length > 0
      then Verdict.unknown else Verdict.accept) <;> rfl

example :
    moduleCheckingVerdict
      [("dlti.spec", .accept), ("other.spec", .accept)] =
      .reject := by
  native_decide

example :
    moduleCheckingVerdict [("dlti.spec", .accept)] = .accept := by
  native_decide

example :
    moduleCheckingVerdict
      [("dlti.spec", .accept), ("other.spec", .unknown)] =
      .unknown := by
  native_decide

/-- Verifier hooks whose bodies are modeled by kernel judgments,
keyed by operation identity and hook name. Registration is the
evidence: an unlisted operation's verifier hook keeps its downgrade
reason, and a listed hook name on another operation models nothing. -/
def modeledVerifierHooks : List (String × String × String) :=
  [("func", "func", "hasRegionVerifier"),
   ("builtin", "module", "hasVerifier")]

def verifierHookModeled (dialect mnemonic hook : String) : Bool :=
  modeledVerifierHooks.contains (dialect, mnemonic, hook)

theorem verifierHookModeled_func_module :
    verifierHookModeled "func" "func" "hasRegionVerifier" = true ∧
    verifierHookModeled "builtin" "module" "hasVerifier" = true ∧
    verifierHookModeled "func" "call" "hasRegionVerifier" = false ∧
    verifierHookModeled "builtin" "module" "hasRegionVerifier" =
      false := by
  decide

#print axioms functionCheckingVerdict_region_count_reject
#print axioms functionCheckingVerdict_accept
#print axioms funcRegionVerdict_count_reject
#print axioms moduleCheckingVerdict_name_reject
#print axioms verifierHookModeled_func_module

end Essence
