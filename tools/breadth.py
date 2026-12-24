#!/usr/bin/env python3
"""Breadth evidence: full in-scope ingestion plus differential oracle.

Three computed checks, none self-reported:

1. `tools/ingest.py` over the whole pinned `.td` tree: every inventoried
   def/hook receives a classified ledger entry; silent drops and phantom
   entries are the inventory difference.
2. `tools/interpret.py --batch` over every in-scope dialect/IR `.td`
   file: op declarations compile to schema data with named downgrade
   reasons, and `tools/interpret.py --terms` compiles type/attribute/
   enum declarations to term-constructor data under the same discipline.
   Interpreted identities reconcile against the ingestion ledger's
   resolved identities; mismatches are reported, not hidden.
3. Hook registry reconciliation: fold/canonicalize bits resolved on
   operation records compile to registry entries (either canonicalize
   bit registers the hook; a resolved absent bit is a definite
   rejection for that bit), reconciled against the syntactic hook
   assignments. An assignment whose owner does not resolve to an
   operation identity, and a registry entry inherited from a base
   class with no assignment on the operation itself, are reported as
   their own categories, never silently merged. Interpreted hook
   evidence must agree with ingestion hook evidence per identity.
4. Successor-operand contract reconciliation: every interpreted
   in-scope operation declaring successors is either registered in
   the kernel contract registry or named unregistered, so its
   successor operand pairing stays a named unknown; a registered
   identity that declares no successors fails the run.
5. Call-declaration supply: interpreted declarations claiming
   `CallOpInterface` membership derive the call declarations an
   enumerator recognizes, mirroring `Essence.Call.supplyOf`;
   conditional membership is named unknown, and completeness
   stays unknown because C++-only registration is invisible to
   declaration ingestion.
6. A systematic differential corpus (`tools/differential.py`):
   generated per in-scope dialect, upstream `mlir.ir` parse/verify
   against the kernel-computed Essence judgment under a declaration
   context assembled from the interpreted declarations of step 2,
   divergences classified
   `none`/`remedy`/`opaque`/`defect` under
   `Essence.accountedVerdict` and recorded against mechanism-ledger
   entries. The oracle binary is the `mlir-python-bindings` wheel,
   whose snapshot is not the pinned tree (see
   `research/PROVENANCE.md`); the report states both snapshots.

Scope follows `spec/SCOPE.md` through `tools/ingest.py`'s scope table:
out-of-scope dialects are excluded by recorded rule, decision-needed
dialects stay `fallback` in the ledger and are not interpreted.

Usage:
  breadth.py <td-root> [--out report.json]

`<td-root>` is the pinned tree's `mlir/include` directory. Counts appear
only in the output, computed at run time.
"""

import json
import re
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import differential  # noqa: E402
import ingest  # noqa: E402
import linalg_yaml  # noqa: E402
import inventory as inv  # noqa: E402
import tdparse  # noqa: E402


# ODS bits providing fold/canonicalize hooks, mirroring
# Essence.Canonicalize.hookKindOfBit. Other hook bits belong to other
# mechanisms and do not enter this registry.
HOOK_KIND = {
    "hasFolder": "fold",
    "hasCanonicalizer": "canonicalize",
    "hasCanonicalizeMethod": "canonicalize",
}


def hook_reconciliation(td_root, ledger, schemas):
    """Registry entries from resolved bits vs syntactic assignments."""
    registry_accept = set()
    definite_rejects = 0
    unresolved_ops = []
    owner_identity = {}
    owner_hooks = {}
    for led in ledger:
        if ingest.scope_of(led["source"]) != "in-scope":
            continue
        if led["category"] != "diagnostic":
            owner_identity[(led["source"], led["id"])] = led.get("identity")
            owner_hooks[(led["source"], led["id"])] = led.get("hooks")
        if not (led.get("isOp") and led.get("identity")):
            continue
        if led.get("hooks") is None:
            unresolved_ops.append(led["identity"])
            continue
        for bit, kind in HOOK_KIND.items():
            if bit in led["hooks"]:
                registry_accept.add((led["identity"], kind, bit))
            else:
                definite_rejects += 1
    assignments = {
        (e["source"], e["id"].rsplit(".", 1)[0], e["base"])
        for e in inv.scan(td_root)
        if e["category"] == "diagnostic" and e["base"] in HOOK_KIND
        and ingest.scope_of(e["source"]) == "in-scope"
    }
    backed, unresolved, not_in_evidence = [], [], []
    for source, owner, bit in sorted(assignments):
        identity = owner_identity.get((source, owner))
        hooks = owner_hooks.get((source, owner))
        if identity and hooks is not None and bit in hooks:
            backed.append(f"{identity}|{bit}")
        elif identity and hooks is not None:
            not_in_evidence.append(f"{source}|{owner}|{bit}")
        else:
            unresolved.append(f"{source}|{owner}|{bit}")
    own_assignment = {
        (owner_identity.get((source, owner)), bit)
        for source, owner, bit in assignments}
    inherited = sorted(
        f"{identity}|{bit}" for identity, _kind, bit in registry_accept
        if (identity, bit) not in own_assignment)
    ingest_hooks = {}
    for led in ledger:
        if led.get("isOp") and led.get("identity") \
                and led.get("hooks") is not None:
            ingest_hooks.setdefault(led["identity"], set()).update(
                b for b in led["hooks"] if b in HOOK_KIND)
    interpret_hooks = {}
    for schema in schemas:
        if schema["dialect"]:
            interpret_hooks.setdefault(
                f"{schema['dialect']}.{schema['mnemonic']}",
                set()).update(
                    b for b in schema["hooks"] if b in HOOK_KIND)
    disagreements = sorted(
        identity for identity in ingest_hooks.keys()
        & interpret_hooks.keys()
        if ingest_hooks[identity] != interpret_hooks[identity])
    return {
        "registryAcceptEntries": len(registry_accept),
        "registryDefiniteRejectBits": definite_rejects,
        "unresolvedOpIdentities": sorted(set(unresolved_ops)),
        "assignments": len(assignments),
        "assignmentBacked": sorted(set(backed)),
        "assignmentOwnerUnresolved": unresolved,
        "assignmentNotInEvidence": not_in_evidence,
        "registryWithoutOwnAssignment": inherited,
        "hookEvidenceDisagreements": disagreements,
    }


def successor_contract_reconciliation(schemas):
    """Kernel contract registry vs successor-bearing declarations.

    Registration rests on pinned declaration evidence (a declared
    `BranchOpInterface` forwarding shape); a successor-bearing
    operation without one is named, never silently paired. The
    registry is read from the kernel source, its semantic authority.
    """
    kernel = (Path(__file__).parent.parent / "Essence/Exchange.lean"
              ).read_text()
    block = kernel.split("def successorOperandContracts", 1)[1]
    block = block.split("\n\n", 1)[0]
    registered = {
        f"{dialect}.{mnemonic}"
        for dialect, mnemonic in re.findall(
            r'⟨"([^"]+)", "([^"]+)"⟩', block)}
    bearing = {
        f"{s['dialect']}.{s['mnemonic']}"
        for s in schemas if s["dialect"] and s["successors"]}
    return {
        "registered": sorted(registered & bearing),
        "unregisteredSuccessorBearing": sorted(bearing - registered),
        "registeredWithoutSuccessors": sorted(registered - bearing),
    }


def call_supply(schemas):
    """Call declarations derived from interpreted declarations.

    Mirrors `Essence.Call.supplyOf`: an unconditional declared
    `CallOpInterface` claim supplies the declaration, conditional
    membership (`extraClassOf`) is named unknown, and no claim
    supplies nothing. Duplicate identities whose outcomes differ
    are unknown, never resolved by order. Completeness is
    unknown: C++-only registration does not appear in
    declarations, so this is a lower bound, not a census.
    `CallableOpInterface` supplies nothing; a callable is a
    callee, not a call.
    """
    def trait_entries(traits):
        for trait in traits:
            yield trait
            yield from trait_entries(trait.get("members", []))

    outcomes = {}
    for schema in schemas:
        if not schema["dialect"]:
            continue
        identity = f"{schema['dialect']}.{schema['mnemonic']}"
        claims = [
            trait for trait in trait_entries(schema["traits"])
            if trait.get("kind") == "interfaceTrait"
            and trait.get("name") == "CallOpInterface"
            and trait.get("namespace") == "mlir"]
        if not claims:
            outcome = None
        elif any(not claim.get("extraClassOf") for claim in claims):
            outcome = "decl"
        else:
            outcome = "unknown"
        outcomes.setdefault(identity, set()).add(outcome)
    decls, unknowns = [], []
    for identity, seen in sorted(outcomes.items()):
        if seen == {"decl"}:
            decls.append(identity)
        elif "unknown" in seen or len(seen) > 1:
            unknowns.append(
                {"identity": identity,
                 "reason": "call-membership-unknown"})
    return {"decls": decls, "unknowns": unknowns,
            "completeness": "unknown"}


def main(argv: list[str]) -> int:
    if len(argv) < 2:
        print(__doc__, file=sys.stderr)
        return 2
    td_root = Path(argv[1])
    out_path = None
    if "--out" in argv:
        out_path = argv[argv.index("--out") + 1]
    here = Path(__file__).parent
    with tempfile.TemporaryDirectory() as tmp:
        ledger_path = str(Path(tmp) / "ledger.json")
        ingest_proc = subprocess.run(
            [sys.executable, str(here / "ingest.py"), str(td_root),
             "--out", ledger_path],
            capture_output=True, text=True, timeout=1800)
        ingest_report = json.loads(ingest_proc.stdout)
        ledger = json.loads(Path(ledger_path).read_text())["ledger"]

        files, excluded_files = differential.in_scope_td_files(td_root)
        schemas_path = str(Path(tmp) / "schemas.json")
        interpret_proc = subprocess.run(
            [sys.executable, str(here / "interpret.py"), str(td_root),
             *files, "--batch", "--out", schemas_path],
            capture_output=True, text=True, timeout=1800)
        interpret_report = json.loads(interpret_proc.stdout)
        schemas = json.loads(Path(schemas_path).read_text())["schemas"]
        # Generated declarations whose source is YAML enter the same
        # schema set; a handwritten identity of the same name wins and
        # the overlap is reported, never merged silently.
        schemas, generated_overlap = \
            linalg_yaml.merge_generated(schemas, td_root)

        terms_path = str(Path(tmp) / "terms.json")
        terms_proc = subprocess.run(
            [sys.executable, str(here / "interpret.py"), str(td_root),
             *files, "--terms", "--out", terms_path],
            capture_output=True, text=True, timeout=1800)
        terms_report = json.loads(terms_proc.stdout)
        terms_data = json.loads(Path(terms_path).read_text())

    ledger_ops = {
        led["identity"] for led in ledger
        if led.get("identity") and led.get("isOp")
        and "." in led["identity"]
        and ingest.scope_of(led["source"]) == "in-scope"
    }
    interpreted = {
        f"{s['dialect']}.{s['mnemonic']}" for s in schemas if s["dialect"]
    }
    def ledger_identities(flag):
        return {
            led["identity"] for led in ledger
            if led.get("identity") and led.get(flag)
            and ingest.scope_of(led["source"]) == "in-scope"
        }

    def identity_reconciliation(ledger_ids, interpreted_ids):
        return {
            "ledgerIdentities": len(ledger_ids),
            "interpretedIdentities": len(interpreted_ids),
            "inLedgerNotInterpreted": sorted(ledger_ids - interpreted_ids),
            "interpretedNotInLedger": sorted(interpreted_ids - ledger_ids),
        }

    # Constructor identity is sort-qualified: a type and an attribute
    # may share a dialect mnemonic (builtin.integer is both).
    ledger_terms = {f"type:{i}" for i in ledger_identities("isType")} | \
        {f"attr:{i}" for i in ledger_identities("isAttr")}
    interpreted_terms = {
        f"{e['sort']}:{e['identity']}"
        for e in terms_data["termDecls"] if e["identity"]}
    ledger_enums = ledger_identities("isEnum")
    interpreted_enums = {
        e["identity"] for e in terms_data["enums"] if e["identity"]}
    ledger_data = json.loads(
        (Path(__file__).parent.parent / "research/mechanisms.json")
        .read_text())
    oracle = differential.run_differential(
        ledger_data["entries"], ledger_data.get("snapshot"), schemas)
    report = {
        "ingestion": ingest_report,
        "interpretation": {
            "files": len(files),
            "excludedFiles": excluded_files,
            "missingGeneratedIncludes":
                tdparse.missing_generated_includes(td_root, files),
            "duplicateIdentities": sorted(
                identity for identity, count in Counter(
                    f"{s['dialect']}.{s['mnemonic']}"
                    for s in schemas if s["dialect"]).items()
                if count > 1),
            **interpret_report,
        },
        "identityReconciliation": {
            "ledgerOpIdentities": len(ledger_ops),
            "interpretedOpIdentities": len(interpreted),
            "inLedgerNotInterpreted": sorted(ledger_ops - interpreted),
            "interpretedNotInLedger": sorted(interpreted - ledger_ops),
            # An interpreted identity absent from the ledger is explained
            # only if the ledger holds fallback entries for that dialect
            # directory (its files abort when parsed standalone but
            # resolve through an umbrella include). Anything else is an
            # unexplained phantom.
            "phantomDialectsWithLedgerFallback": sorted({
                identity.split(".")[0]
                for identity in interpreted - ledger_ops
                if any(led["classification"] == "fallback"
                       and f"/{identity.split('.')[0].upper()}/"
                       in f"/{led['source'].upper()}/"
                       for led in ledger)}),
        },
        "termInterpretation": {
            **terms_report,
            "duplicateIdentities": sorted(
                identity for identity, count in Counter(
                    f"{e['sort']}:{e['identity']}"
                    for e in terms_data["termDecls"]
                    if e["identity"]).items() if count > 1),
        },
        "termIdentityReconciliation": identity_reconciliation(
            ledger_terms, interpreted_terms),
        "enumIdentityReconciliation": identity_reconciliation(
            ledger_enums, interpreted_enums),
        "generatedDeclarations": {
            "source": linalg_yaml.YAML_REL,
            "identities": sorted(
                f"{s['dialect']}.{s['mnemonic']}" for s in schemas
                if s.get("generatedFrom") == "yaml"),
            "dpsInitSlotIdentities": sorted(
                f"{s['dialect']}.{s['mnemonic']}" for s in schemas
                if s.get("generatedFrom") == "yaml"
                and s.get("dpsInitSlot")),
            "overlapWithHandwritten": generated_overlap,
        },
        "hookRegistry": hook_reconciliation(td_root, ledger, schemas),
        "successorContracts": successor_contract_reconciliation(schemas),
        "callSupply": call_supply(schemas),
        "differential": oracle,
        "oracleDisagreements": oracle["unaccounted"],
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    if out_path:
        Path(out_path).write_text(
            json.dumps(report, indent=1, sort_keys=True) + "\n")
    ok = (ingest_report["silentDrops"] == 0
          and ingest_report["phantomEntries"] == 0
          and not report["hookRegistry"]["assignmentNotInEvidence"]
          and not report["hookRegistry"]["hookEvidenceDisagreements"]
          and not report["successorContracts"]
              ["registeredWithoutSuccessors"]
          and not report["oracleDisagreements"])
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
