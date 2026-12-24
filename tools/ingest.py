#!/usr/bin/env python3
"""eudsl-tblgen ingestion prototype over a pinned MLIR `.td` tree.

The syntactic inventory (`tools/inventory.py`) enumerates every `def` and
hook assignment. This tool resolves each inventoried def through the real
TableGen class hierarchy with eudsl-tblgen: category from superclasses,
dialect-qualified identity from the declaration's own dialect/opName/
mnemonic fields, and hook/trait/escape evidence from record fields. Every
inventory entry receives exactly one ledger entry classified `exact`,
`opaque-boundary`, `fallback`, or `out-of-scope` with reasons; nothing is
guessed. Reconciliation against the inventory is computed, so silent drops
are a difference, not a claim.

Each file is parsed in a subprocess: eudsl-tblgen can abort on diagnostics
for individual files, and one bad file must degrade to `fallback` entries
for its own defs, not lose the whole run. That isolation, and the
classification rules below, are trusted-base ingestion logic.

`exact` is deliberately strict: identity resolved, no verifier/fold/
canonicalizer/custom-assembly hook, no extra class code, no anonymous
trait, no native-trait contract left unregistered, no anonymous constraint
leaf. Anything else is `opaque-boundary` with the downgrade reasons named.
Scope follows `spec/SCOPE.md`: recorded low-level dialects are
`out-of-scope`; `decision-needed` dialects are `fallback`, because scope
unknown must not be resolved by ingestion.

Usage:
  ingest.py <td-root> [--out ledger.json]
"""

import json
import os
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import inventory as inv  # noqa: E402
import tdparse  # noqa: E402

OUT_OF_SCOPE_DIRS = {
    "LLVMIR", "NVVM", "SPIRV", "X86", "ArmNeon", "ArmSME", "ArmSVE",
    "AMDGPU", "NVGPU", "XeGPU", "WasmSSA", "EmitC",
}
DECISION_NEEDED_DIRS = {
    "Transform", "PDL", "PDLInterp", "IRDL", "GPU", "OpenMP", "OpenACC",
    "MPI", "Quant", "SparseTensor", "Tosa", "Shard",
}

# Category by TableGen superclass, most specific first. A def matching none
# stays unclassified and falls back; it is never dropped.
CATEGORY_SUPERS = [
    ("Op", "structure"),
    ("TypeDef", "structure"),
    ("AttrDef", "structure"),
    ("Dialect", "registry"),
    ("OpInterface", "interface"),
    ("TypeInterface", "interface"),
    ("AttrInterface", "interface"),
    ("DialectInterface", "interface"),
    ("NativeOpTrait", "trait"),
    ("OpTrait", "trait"),
    ("Pred", "constraint"),
    ("TypeConstraint", "constraint"),
    ("AttrConstraint", "constraint"),
    ("EnumInfo", "structure"),
    ("EnumCase", "structure"),
    ("DialectType", "structure"),
    ("DialectAttribute", "structure"),
    ("Prop", "structure"),
]

HOOK_FIELDS = (
    "hasVerifier", "hasRegionVerifier", "hasFolder", "hasCanonicalizer",
    "hasCanonicalizeMethod", "hasFoldMethod", "hasCustomAssemblyFormat",
)


def worker(td_root: str, rel: str, names: list[str]) -> int:
    """Parse one file and emit resolution evidence for the named defs."""
    import eudsl_tblgen as tblgen

    keeper = tblgen.RecordKeeper()
    keeper.parse_td(str(Path(td_root) / rel),
                    tdparse.include_dirs(td_root, rel))
    defs = keeper.get_defs()
    classes = keeper.get_classes()
    out = {}
    for name in names:
        if name not in defs:
            out[name] = {"resolved": False, "reason": "def-not-in-record-keeper"}
            continue
        rec = defs[name]
        supers = [s.get_name() for s in rec.get_super_classes()]
        category = next(
            (cat for base, cat in CATEGORY_SUPERS
             if base in classes and rec.is_sub_class_of(base)),
            "unclassified",
        )
        evidence = {"resolved": True, "supers": supers, "category": category,
                    "isOp": "Op" in classes and rec.is_sub_class_of("Op"),
                    "isType": "TypeDef" in classes
                    and rec.is_sub_class_of("TypeDef"),
                    "isAttr": "AttrDef" in classes
                    and rec.is_sub_class_of("AttrDef"),
                    "isEnum": "EnumInfo" in classes
                    and rec.is_sub_class_of("EnumInfo")}

        present = set(rec.get_values())

        def field(fname):
            # Accessing an absent field can abort in eudsl-tblgen rather
            # than raise; only declared fields are read.
            if fname not in present:
                return None
            try:
                return rec.get_value(fname)
            except Exception:
                return None

        def string_field(fname):
            if fname not in present:
                return None
            try:
                value = rec.get_value_as_optional_string(fname)
            except Exception:
                return None
            return value if value and value.strip() else None

        dialect = None
        for fname in ("opDialect", "dialect"):
            ref = field(fname)
            if ref is not None and str(ref) in defs:
                dialect = defs[str(ref)].get_value_as_optional_string("name")
                break
        evidence["dialect"] = dialect
        evidence["opName"] = string_field("opName")
        evidence["mnemonic"] = string_field("mnemonic")
        evidence["name"] = string_field("name")
        # Type/attribute identity is the typeName/attrName field: the
        # mnemonic field alone is unset for definitions that override
        # the computed name (builtin types), and identity must not
        # depend on which spelling a dialect chose.
        evidence["typeName"] = string_field("typeName")
        evidence["attrName"] = string_field("attrName")
        evidence["className"] = string_field("className")
        evidence["cppNamespace"] = string_field("cppNamespace")
        evidence["hooks"] = [
            h for h in HOOK_FIELDS
            if h in present and rec.get_value_as_bit(h)]
        evidence["extraClassCode"] = bool(
            string_field("extraClassDeclaration")
            or string_field("extraClassDefinition"))
        evidence["assemblyFormat"] = "custom<" in (string_field("assemblyFormat") or "")
        trait_info = []
        if "traits" in present:
            for trait in rec.get_value_as_list_of_defs("traits"):
                try:
                    trait_info.append({
                        "name": trait.get_name(),
                        "supers": [s.get_name()
                                   for s in trait.get_super_classes()],
                    })
                except Exception:
                    trait_info.append({"name": str(trait), "supers": []})
        evidence["traits"] = trait_info
        arguments = field("arguments")
        evidence["anonymousArgument"] = bool(
            arguments is not None and "anonymous_" in str(arguments))
        out[name] = evidence
    print(json.dumps(out), flush=True)
    # eudsl-tblgen teardown can abort after list-of-defs access; the
    # evidence is already emitted, so exit without interpreter cleanup.
    os._exit(0)


def resolve_file(td_root: Path, rel: str, names: list[str]) -> dict:
    proc = subprocess.run(
        [sys.executable, __file__, "--worker", str(td_root), rel,
         json.dumps(names)],
        capture_output=True, text=True, timeout=300,
    )
    if proc.returncode == 0:
        return json.loads(proc.stdout)
    if len(names) == 1:
        return {names[0]: {"resolved": False,
                           "reason": "tblgen-parse-failed"}}
    # One def can abort the whole file parse; retry per def so only the
    # offending entries degrade to fallback.
    resolved = {}
    for name in names:
        resolved.update(resolve_file(td_root, rel, [name]))
    return resolved


def scope_of(source: str) -> str:
    parts = set(Path(source).parts)
    if parts & OUT_OF_SCOPE_DIRS:
        return "out-of-scope"
    if parts & DECISION_NEEDED_DIRS:
        return "decision-needed"
    return "in-scope"


def classify(entry: dict, evidence: dict | None) -> dict:
    ledger = {"category": entry["category"], "source": entry["source"],
              "id": entry["id"], "base": entry["base"]}
    scope = scope_of(entry["source"])
    if scope == "out-of-scope":
        return {**ledger, "classification": "out-of-scope",
                "reasons": ["recorded-low-level-dialect"],
                "identity": None}
    if scope == "decision-needed":
        return {**ledger, "classification": "fallback",
                "reasons": ["scope-decision-needed"], "identity": None}
    if entry["category"] == "diagnostic":
        # Hook assignment entry: owner def and bit are recorded so the
        # hook registry can reconcile against assignments; identity
        # stays unresolved here because the owner may be a base class
        # rather than the operation that inherits the bit.
        return {**ledger, "classification": "opaque-boundary",
                "reasons": [f"hook:{entry['base']}"], "identity": None,
                "owner": entry["id"].rsplit(".", 1)[0],
                "hookBit": entry["base"]}
    if not evidence or not evidence.get("resolved"):
        return {**ledger, "classification": "fallback",
                "reasons": [(evidence or {}).get("reason", "unresolved")],
                "identity": None}
    ledger["category"] = evidence["category"]
    reasons = []
    if evidence["category"] == "unclassified":
        reasons.append("no-known-ods-superclass")
    identity = None
    local = evidence.get("opName") or evidence.get("mnemonic")
    if evidence.get("typeName") and "." in evidence["typeName"]:
        identity = evidence["typeName"]
    elif evidence.get("attrName") and "." in evidence["attrName"]:
        identity = evidence["attrName"]
    elif evidence.get("isEnum") and evidence.get("cppNamespace") \
            and evidence.get("className"):
        identity = f"{evidence['cppNamespace']}.{evidence['className']}"
    elif evidence.get("dialect") and local:
        identity = f"{evidence['dialect']}.{local}"
    elif evidence["category"] == "registry" and evidence.get("name"):
        identity = evidence["name"]
    else:
        reasons.append("identity-not-dialect-qualified")
    reasons += [f"hook:{h}" for h in evidence["hooks"]]
    if evidence["extraClassCode"]:
        reasons.append("extra-class-code")
    if evidence["assemblyFormat"]:
        reasons.append("custom-assembly-format")
    for trait in evidence["traits"]:
        if trait["name"].startswith("anonymous_"):
            reasons.append("anonymous-trait")
        elif "NativeOpTrait" in trait["supers"]:
            reasons.append(f"native-trait-contract:{trait['name']}")
    if evidence["anonymousArgument"]:
        reasons.append("anonymous-constraint-leaf")
    reasons = sorted(set(reasons))
    return {**ledger, "identity": identity,
            "hooks": evidence["hooks"],
            "isOp": bool(evidence.get("isOp")),
            "isType": bool(evidence.get("isType")),
            "isAttr": bool(evidence.get("isAttr")),
            "isEnum": bool(evidence.get("isEnum")),
            "classification": "exact" if not reasons else "opaque-boundary",
            "reasons": reasons}


def main(argv: list[str]) -> int:
    if len(argv) >= 2 and argv[1] == "--worker":
        return worker(argv[2], argv[3], json.loads(argv[4]))
    if len(argv) < 2:
        print(__doc__, file=sys.stderr)
        return 2
    td_root = Path(argv[1])
    entries = inv.scan(td_root)
    by_source: dict[str, list[str]] = {}
    for entry in entries:
        if entry["category"] != "diagnostic":
            by_source.setdefault(entry["source"], []).append(entry["id"])
    evidence_by_key = {}
    for source, names in sorted(by_source.items()):
        if scope_of(source) != "in-scope":
            continue
        resolved = resolve_file(td_root, source, sorted(set(names)))
        for name, evidence in resolved.items():
            evidence_by_key[(source, name)] = evidence
    ledger = [
        classify(entry, evidence_by_key.get((entry["source"], entry["id"])))
        for entry in entries
    ]
    # Ledger keys must match inventory keys for reconciliation; category
    # refinement from hierarchy resolution is recorded separately so the
    # difference computation compares like with like.
    for entry, led in zip(entries, ledger):
        led["resolvedCategory"] = led["category"]
        led["category"] = entry["category"]
    report = inv.reconcile(entries, ledger)
    by_class: dict[str, int] = {}
    for led in ledger:
        by_class[led["classification"]] = \
            by_class.get(led["classification"], 0) + 1
    unclassified = [led for led in ledger
                    if led["resolvedCategory"] == "unclassified"
                    and led["classification"] != "out-of-scope"]
    print(json.dumps({
        "inventoryEntries": report["inventoryEntries"],
        "ledgerEntries": report["ledgerEntries"],
        "silentDrops": len(report["silentDrops"]),
        "phantomEntries": len(report["phantomEntries"]),
        "duplicateInventory": report["duplicateInventory"],
        "duplicateLedger": report["duplicateLedger"],
        "byClassification": by_class,
        "unclassifiedAfterResolution": len(unclassified),
    }, indent=1, sort_keys=True))
    if "--out" in argv:
        Path(argv[argv.index("--out") + 1]).write_text(
            json.dumps({"ledger": ledger, "reconciliation": {
                k: report[k] for k in
                ("silentDrops", "phantomEntries", "duplicateInventory",
                 "duplicateLedger")}}, indent=1, sort_keys=True) + "\n")
    return 0 if not report["silentDrops"] and not report["phantomEntries"] else 1


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
