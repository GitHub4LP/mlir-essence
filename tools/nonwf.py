#!/usr/bin/env python3
"""Audit non-WF evidence citations against the pinned upstream tree.

Every entry in `Essence.nonWfEvidence` (and the attribute-default
family) must cite a path that exists at the pinned snapshot, and
interface/trait entries must name a symbol that occurs in the
cited file. Re-pinning upstream without re-auditing fails here.
Usage: nonwf.py <llvm-project-clone>
"""
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SCHEMA = ROOT / "Essence" / "Schema.lean"
ENTRY = re.compile(r'⟨"([^"]+)",\s*"([^"]+)",\s*"([^"]+)"⟩', re.S)


def main() -> int:
    clone = sys.argv[1]
    text = SCHEMA.read_text()
    snap = re.search(r'nonWfEvidenceSnapshot : String :=\s*"([0-9a-f]+)"', text)
    if not snap:
        print("error: snapshot pin not found")
        return 1
    pin = snap.group(1)
    entries = ENTRY.findall(text)
    if not entries:
        print("error: no evidence entries parsed")
        return 1
    errors = []
    seen = set()
    for reason, source, claim in entries:
        if reason in seen:
            errors.append(f"duplicate reason: {reason}")
        seen.add(reason)
        if not source or not claim:
            errors.append(f"incomplete evidence: {reason}")
            continue
        show = subprocess.run(
            ["git", "-C", clone, "show", f"{pin}:{source}"],
            capture_output=True, text=True)
        if show.returncode != 0:
            errors.append(f"cited path absent at pin: {reason} -> {source}")
            continue
        name = reason.rsplit(":", 1)[-1]
        if reason.startswith(("interface-", "trait-")) and \
                name not in show.stdout:
            errors.append(f"symbol absent in cited file: {reason} -> {source}")
    for e in errors:
        print("error:", e)
    print(f"nonwf audit: {len(entries)} entries at {pin[:8]}, "
          f"{len(errors)} errors")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
