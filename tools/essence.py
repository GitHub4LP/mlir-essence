#!/usr/bin/env python3
"""End-to-end CLI: generic-form module in, kernel verdict out.

The module enters through the exchange importers (verified binding
or unverified generic-form parser); the verdict is computed by
`Essence.Exchange` in the kernel, never recorded here. With
`--td-root` (the pinned tree's `mlir/include`), interpreted
declarations supply the declaration context; without it the context
is empty and operations are `unknown` at their declaration
boundary. The unqualified verdict and the declaration-scoped
verdict are reported separately: declaration-scoped acceptance is
conformance to captured declarations, never upstream
well-formedness, and the two axes do not borrow from each other.

With `--llvm-root`, ingested conversion declarations whose source
dialect appears in the module are listed with applicability
`unknown`: rule bodies are unmodeled, so listing is accounting,
not a conversion license.

Usage:
  essence.py <module.mlir> [--td-root <pinned mlir/include>]
             [--llvm-root <llvm-project-root>]
"""

import json
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import conversion as conversion_tool  # noqa: E402
import exchange  # noqa: E402
import linalg_yaml  # noqa: E402
from differential import in_scope_td_files  # noqa: E402


def load_declarations(td_root: Path) -> tuple[list[dict], list[str]]:
    files, _pass_files = in_scope_td_files(td_root)
    with tempfile.TemporaryDirectory() as tmp:
        schemas_path = str(Path(tmp) / "schemas.json")
        subprocess.run(
            [sys.executable,
             str(Path(__file__).parent / "interpret.py"),
             str(td_root), *files, "--batch",
             "--out", schemas_path],
            capture_output=True, text=True, timeout=1800)
        if not Path(schemas_path).exists():
            raise RuntimeError("declaration interpretation failed")
        schemas = json.loads(Path(schemas_path).read_text())["schemas"]
    # Generated declarations (linalg named structured operations)
    # enter the same context as handwritten ones; without this a
    # named instance is declarationMissing at the CLI while the
    # breadth reconciliation supplies it.
    return linalg_yaml.merge_generated(schemas, td_root)


def main(argv: list[str]) -> int:
    if len(argv) < 2:
        print(__doc__, file=sys.stderr)
        return 2
    text = Path(argv[1]).read_text()
    raw, failure = exchange.import_module_detailed(text)
    declarations = None
    generated_overlap: list[str] = []
    if "--td-root" in argv:
        declarations, generated_overlap = load_declarations(
            Path(argv[argv.index("--td-root") + 1]))
    verdict = exchange.kernel_verdicts(
        [raw], declarations, [failure])[0]
    selection = exchange.select_declarations(declarations, [raw])
    report = {
        "verdict": verdict["essence"],
        "declarationVerdict": verdict["declarationEssence"],
        "exchangeUnknowns": verdict["exchangeUnknowns"],
        "declarations": {
            "supplied": selection["suppliedIdentities"],
            "missing": selection["missingIdentities"],
            "conflicting": selection["conflictingIdentities"],
            "declarationInexact":
                selection["declarationInexactIdentities"],
            "bodyNotModeled": selection["bodyNotModeledIdentities"],
            "wfBodyNotModeled":
                selection["wfBodyNotModeledIdentities"],
            "nonWfBodyNotModeled":
                selection["nonWfBodyNotModeledIdentities"],
            "generatedOverlap": generated_overlap,
        },
    }
    if "--llvm-root" in argv and raw is not None:
        decls = conversion_tool.enumerate_conversions(
            Path(argv[argv.index("--llvm-root") + 1]),
            conversion_tool.PINNED)
        dialects = {name.split(".")[0]
                    for name in exchange._op_identities(raw)}
        ledger = json.loads(
            (Path(__file__).parent.parent
             / "research/mechanisms.json").read_text())
        in_scope = {e["id"] for e in ledger["entries"]
                    if e.get("classification") == "fallback"
                    and e["id"].startswith("conversion.")}
        report["conversions"] = [
            {"id": d["id"], "applicability": "unknown",
             "patternEntries": d["patternEntries"]}
            for d in decls
            if d["id"] in in_scope
            and d["name"].lower().startswith(
                tuple(x.lower() for x in dialects))]
    print(json.dumps(report, indent=1, sort_keys=True))
    return 0 if verdict["essence"] != "reject" else 1


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
