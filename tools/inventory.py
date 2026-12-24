#!/usr/bin/env python3
"""Mechanical source inventory and reconciliation for MLIR `.td` trees.

This tool enumerates TableGen `def` records and verifier/fold hook
assignments from a `.td` tree, and computes the bidirectional difference
against a model ledger. It mirrors `Essence.Inventory.reconcile`: silent
drops and phantom entries are computed differences, never self-reported.

Enumeration is syntactic. A `def` whose base class is not a known ODS
category is still inventoried, as `unclassified`, with its base class
recorded verbatim; resolving dialect-specific base classes through the
TableGen class hierarchy is ingestion work, not something this scan
guesses. Counts appear only in this tool's output, computed at run time.

Usage:
  inventory.py scan <td-root> [--out inventory.json]
  inventory.py reconcile <inventory.json> <ledger.json>
  inventory.py compare <td-root-a> <td-root-b>

Ledger JSON is a list of objects with at least `category`, `source`, and
`id` fields. Until ingestion resolves dialect-qualified identity, the
candidate identity is category plus source file plus declared name:
declared names alone collide across dialects, and collapsing them would
hide inventory entries.
"""

import hashlib
import json
import re
import sys
from pathlib import Path

# Known ODS base classes mapped to ledger categories. Anything else stays
# inventoried as unclassified rather than being dropped or guessed.
BASE_CATEGORY = {
    "Op": "structure",
    "Type": "structure",
    "DialectType": "structure",
    "TypeDef": "structure",
    "Attr": "structure",
    "DialectAttribute": "structure",
    "AttrDef": "structure",
    "Dialect": "registry",
    "OpInterface": "interface",
    "TypeInterface": "interface",
    "AttrInterface": "interface",
    "DialectInterface": "interface",
    "NativeOpTrait": "trait",
    "OpTrait": "trait",
    "Trait": "trait",
    "Pred": "constraint",
    "CPred": "constraint",
    "TypeConstraint": "constraint",
    "AttrConstraint": "constraint",
}

HOOKS = (
    "hasVerifier",
    "hasRegionVerifier",
    "hasFolder",
    "hasCanonicalizer",
    "hasCanonicalizeMethod",
    "hasFoldMethod",
    "hasCustomAssemblyFormat",
)

DEF_RE = re.compile(r"^def\s+([A-Za-z0-9_]+)\s*:\s*([A-Za-z0-9_]+)", re.M)
CLASS_RE = re.compile(r"^class\s+([A-Za-z0-9_]+)", re.M)
HOOK_RE = re.compile(r"let\s+(" + "|".join(HOOKS) + r")\s*=\s*([01])\s*;")


def scan(root: Path) -> list[dict]:
    entries = []
    for path in sorted(root.rglob("*.td")):
        text = path.read_text(encoding="utf-8", errors="replace")
        rel = str(path.relative_to(root))
        for name, base in DEF_RE.findall(text):
            entries.append(
                {
                    "category": BASE_CATEGORY.get(base, "unclassified"),
                    "id": name,
                    "base": base,
                    "source": rel,
                }
            )
        # Hook assignments belong to the enclosing def or class;
        # attribute each hook to the nearest preceding def or class in
        # the same file. A class-body assignment is inherited by the
        # operations derived from it, so naming the class as owner is
        # what lets reconciliation distinguish inheritance from a
        # missing bit. A hook with no preceding def or class is
        # inventoried unattributed, not dropped.
        defs = sorted(
            [(m.start(), m.group(1)) for m in DEF_RE.finditer(text)]
            + [(m.start(), m.group(1)) for m in CLASS_RE.finditer(text)])
        for m in HOOK_RE.finditer(text):
            owner = None
            for pos, name in defs:
                if pos < m.start():
                    owner = name
                else:
                    break
            if m.group(2) == "1":
                # The same hook may be set in a base class and again in a
                # def; one owner/hook/source triple is one inventory entry.
                entry = {
                    "category": "diagnostic",
                    "id": f"{owner or '<unattributed>'}.{m.group(1)}",
                    "base": m.group(1),
                    "source": rel,
                }
                if entry not in entries:
                    entries.append(entry)
    return entries


def key(entry: dict) -> tuple[str, str, str]:
    return (entry["category"], entry["source"], entry["id"])


def reconcile(inventory: list[dict], ledger: list[dict]) -> dict:
    inv_keys = [key(e) for e in inventory]
    led_keys = [key(e) for e in ledger]
    return {
        "silentDrops": sorted(set(inv_keys) - set(led_keys)),
        "phantomEntries": sorted(set(led_keys) - set(inv_keys)),
        "duplicateInventory": len(inv_keys) != len(set(inv_keys)),
        "duplicateLedger": len(led_keys) != len(set(led_keys)),
        "inventoryEntries": len(inv_keys),
        "ledgerEntries": len(led_keys),
    }


def tree_hashes(root: Path) -> dict[str, str]:
    return {
        str(p.relative_to(root)): hashlib.sha256(p.read_bytes()).hexdigest()
        for p in sorted(root.rglob("*.td"))
    }


def compare(a: Path, b: Path) -> dict:
    ha, hb = tree_hashes(a), tree_hashes(b)
    common = ha.keys() & hb.keys()
    return {
        "onlyInA": sorted(ha.keys() - hb.keys()),
        "onlyInB": sorted(hb.keys() - ha.keys()),
        "differing": sorted(k for k in common if ha[k] != hb[k]),
        "identical": sorted(k for k in common if ha[k] == hb[k]),
    }


def main(argv: list[str]) -> int:
    if len(argv) < 2:
        print(__doc__, file=sys.stderr)
        return 2
    cmd = argv[1]
    if cmd == "scan":
        entries = scan(Path(argv[2]))
        out = json.dumps(entries, indent=1, sort_keys=True)
        if "--out" in argv:
            Path(argv[argv.index("--out") + 1]).write_text(out + "\n")
            by_cat: dict[str, int] = {}
            for e in entries:
                by_cat[e["category"]] = by_cat.get(e["category"], 0) + 1
            print(json.dumps({"entries": len(entries), "byCategory": by_cat},
                             indent=1, sort_keys=True))
        else:
            print(out)
    elif cmd == "reconcile":
        inventory = json.loads(Path(argv[2]).read_text())
        ledger = json.loads(Path(argv[3]).read_text())
        report = reconcile(inventory, ledger)
        # Full difference lists can be large; print them in full only to a
        # file, and summarize on stdout.
        if "--out" in argv:
            Path(argv[argv.index("--out") + 1]).write_text(
                json.dumps(report, indent=1, sort_keys=True) + "\n")
        print(json.dumps({
            "silentDrops": len(report["silentDrops"]),
            "phantomEntries": len(report["phantomEntries"]),
            "duplicateInventory": report["duplicateInventory"],
            "duplicateLedger": report["duplicateLedger"],
            "inventoryEntries": report["inventoryEntries"],
            "ledgerEntries": report["ledgerEntries"],
        }, indent=1, sort_keys=True))
    elif cmd == "compare":
        report = compare(Path(argv[2]), Path(argv[3]))
        print(json.dumps({k: len(v) for k, v in report.items()},
                         indent=1, sort_keys=True))
        if "--out" in argv:
            Path(argv[argv.index("--out") + 1]).write_text(
                json.dumps(report, indent=1, sort_keys=True) + "\n")
    else:
        print(__doc__, file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
