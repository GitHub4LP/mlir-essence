#!/usr/bin/env python3
"""Mechanism-ledger reconciliation against the pinned upstream tree.

The source inventory is enumerated mechanically from the pinned tree:
top-level mechanism documents, dialect directories, interface `.td`
families, transform headers, conversion directories, and ODS TableGen
headers. The ledger (`research/mechanisms.json`) must account for every
enumerated surface exactly once. Silent drops and phantom entries are
computed differences between the enumeration and the ledger, never
self-reported by the ledger.

Classification discipline mirrors `Essence.Inventory`: `modeled`
requires a counterpart, `opaque-boundary`/`fallback`/`out-of-scope`/
`decision-needed` require a recorded reason. `decision-needed` is an
accounted but unresolved state: it makes the verdict `unknown`, never
accept, and this tool does not resolve it.

Coverage boundary: enumeration reaches directory/file surfaces of the
pinned sparse checkout. It does not enumerate `lib/Dialect`,
`lib/Conversion`, tests, or C++ method bodies; those remain unread
scope, recorded in `research/INVENTORY.md`. Counts appear only in this
tool's output, computed at run time.

Usage:
  mechanisms.py <llvm-project-root> [--ledger research/mechanisms.json]
"""

import json
import sys
from collections import Counter
from pathlib import Path

CLASSES = {"modeled", "opaque-boundary", "fallback", "out-of-scope",
           "decision-needed"}


def enumerate_surfaces(root: Path) -> list[str]:
    mlir = root / "mlir"
    surfaces = [f"docs/{p.name}" for p in (mlir / "docs").glob("*.md")]
    surfaces += [f"dialect/{p.name}"
                 for p in (mlir / "include/mlir/Dialect").iterdir()
                 if p.is_dir()]
    surfaces += [f"interface/{p.name}"
                 for p in (mlir / "include/mlir/Interfaces").glob("*.td")]
    surfaces += [f"transforms/{p.name}"
                 for p in (mlir / "include/mlir/Transforms").iterdir()
                 if p.is_file() and p.name != "CMakeLists.txt"]
    surfaces += [f"conversion/{p.name}"
                 for p in (mlir / "include/mlir/Conversion").iterdir()
                 if p.is_dir()]
    surfaces += [f"tablegen/{p.name}"
                 for p in (mlir / "include/mlir/TableGen").glob("*.h")]
    return sorted(surfaces)


def validate(root: Path, entries: list[dict]) -> list[str]:
    errors = []
    ids = [e["id"] for e in entries]
    for dup in sorted({i for i in ids if ids.count(i) > 1}):
        errors.append(f"duplicate entry id: {dup}")
    for e in entries:
        cls = e.get("classification")
        if cls not in CLASSES:
            errors.append(f"{e['id']}: unknown classification {cls!r}")
        elif cls == "modeled" and not e.get("counterpart"):
            errors.append(f"{e['id']}: modeled without counterpart")
        elif cls != "modeled" and not e.get("unknownSource"):
            errors.append(f"{e['id']}: {cls} without recorded reason")
        source = e.get("source")
        if source and not (root / source).exists():
            errors.append(f"{e['id']}: source missing in pinned tree: {source}")
    return errors


def main(argv: list[str]) -> int:
    if len(argv) < 2:
        print(__doc__, file=sys.stderr)
        return 2
    root = Path(argv[1])
    ledger_path = Path(argv[argv.index("--ledger") + 1]) if "--ledger" in argv \
        else Path(__file__).parent.parent / "research/mechanisms.json"
    ledger = json.loads(ledger_path.read_text())
    entries = ledger["entries"]

    surfaces = enumerate_surfaces(root)
    covered = [s for e in entries for s in e.get("covers", [])]
    silent_drops = sorted(set(surfaces) - set(covered))
    phantom = sorted(set(covered) - set(surfaces))
    duplicate_covers = sorted({s for s in covered if covered.count(s) > 1})
    errors = validate(root, entries)
    decision = sorted(e["id"] for e in entries
                      if e["classification"] == "decision-needed")

    verdict = "reject" if (silent_drops or phantom or duplicate_covers
                           or errors) else \
        "unknown" if decision else "accept"
    print(json.dumps({
        "verdict": verdict,
        "snapshot": ledger.get("snapshot"),
        "surfaces": len(surfaces),
        "entries": len(entries),
        "byClassification": dict(Counter(e["classification"]
                                         for e in entries)),
        "byCategory": dict(Counter(e["category"] for e in entries)),
        "silentDrops": silent_drops,
        "phantomEntries": phantom,
        "duplicateCovers": duplicate_covers,
        "errors": errors,
        "decisionNeeded": decision,
    }, indent=1, sort_keys=True))
    return 1 if verdict == "reject" else 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
