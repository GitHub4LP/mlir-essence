#!/usr/bin/env python3
"""Conversion declaration ingestion from the pinned upstream tree.

Conversion rules are C++ pattern bodies; the declaration surface is
the header: pattern-population entry points under
`mlir/include/mlir/Conversion/<Name>/`. This tool enumerates those
directories at the pinned snapshot, extracts declared
`populate*Patterns` entry points, and reconciles the in-scope
conversions against the mechanism ledger. Silent drops and
phantoms are computed differences. Rule bodies, legality callbacks,
and type-converter chains stay unmodeled on the body axis; ingestion
records their existence, never their behavior.

Usage:
  conversion.py <llvm-project-root> [--snapshot <rev>]
"""

import json
import re
import subprocess
import sys
from pathlib import Path

PINNED = "b4b0ff22"
REPO = Path(__file__).parent.parent


def git_show(root: Path, rev: str, path: str) -> str | None:
    proc = subprocess.run(
        ["git", "-C", str(root), "show", f"{rev}:{path}"],
        capture_output=True, text=True)
    return proc.stdout if proc.returncode == 0 else None


def enumerate_conversions(root: Path, rev: str) -> list[dict]:
    proc = subprocess.run(
        ["git", "-C", str(root), "ls-tree", "-r", "--name-only", rev,
         "mlir/include/mlir/Conversion"],
        capture_output=True, text=True, check=True)
    headers: dict[str, list[str]] = {}
    for path in proc.stdout.splitlines():
        parts = path.split("/")
        if len(parts) == 6 and parts[5].endswith(".h"):
            headers.setdefault(parts[4], []).append(path)
    decls = []
    for name in sorted(headers):
        entries = []
        for header in sorted(headers[name]):
            text = git_show(root, rev, header) or ""
            entries += re.findall(
                r"\b(populate\w*Patterns)\s*\(", text)
        decls.append({
            "id": f"conversion.{name}",
            "name": name,
            "patternEntries": sorted(set(entries)),
            "headers": sorted(headers[name]),
            "exactness": {
                "declaration": "exact",
                "body": "unmodeled",
                "bodyReasons": ["conversion-rule-bodies-unmodeled"],
            },
        })
    return decls


def main(argv: list[str]) -> int:
    if len(argv) < 2:
        print(__doc__, file=sys.stderr)
        return 2
    root = Path(argv[1])
    rev = argv[argv.index("--snapshot") + 1] \
        if "--snapshot" in argv else PINNED
    decls = enumerate_conversions(root, rev)
    ledger = json.loads(
        (REPO / "research/mechanisms.json").read_text())
    ledger_conv = {e["id"]: e for e in ledger["entries"]
                   if e["id"].startswith("conversion.")}
    ingested = {d["id"] for d in decls}
    silent_drops = sorted(set(ledger_conv) - ingested)
    phantoms = sorted(ingested - set(ledger_conv))
    in_scope = [d for d in decls
                if ledger_conv.get(d["id"], {})
                .get("classification") == "fallback"]
    report = {
        "snapshot": rev,
        "declarations": decls,
        "inScopeFallback": [d["id"] for d in in_scope],
        "silentDrops": silent_drops,
        "phantomEntries": phantoms,
        "verdict": "reject" if silent_drops or phantoms else "unknown",
        "note": "declaration ingestion only; rule bodies unmodeled, "
                "applicability unknown",
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    return 1 if report["verdict"] == "reject" else 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
