#!/usr/bin/env python3
"""TableGen parsing with generated-include accounting.

Some declaration files include build-generated `.td` files that are
absent from a source tree (for example the linalg named-structured-op
file generated from YAML). Parsing such a file standalone fails in
the binding, which would lose every handwritten declaration in it.
An empty overlay stub for a missing generated include lets the
handwritten declarations parse; the generated declarations
themselves are absent, and that absence is a named unknown computed
by `missing_generated_includes`, never a silent omission. A missing
include that is not recognizably generated is not stubbed: it is a
tree defect and parsing must fail visibly.
"""

import re
import tempfile
from pathlib import Path

INCLUDE_RE = re.compile(r'^\s*include\s+"([^"]+)"', re.MULTILINE)


def _is_generated(rel: str) -> bool:
    return ".yamlgen." in rel or rel.endswith(".gen.td")


def missing_generated_includes(td_root, rels) -> list[str]:
    """Generated includes named by the given files but absent."""
    root = Path(td_root)
    missing = set()
    for rel in rels:
        path = root / rel
        if not path.is_file():
            continue
        for inc in INCLUDE_RE.findall(path.read_text(errors="replace")):
            if _is_generated(inc) and not (root / inc).is_file():
                missing.add(inc)
    return sorted(missing)


def include_dirs(td_root, rel) -> list[str]:
    """Include search path, with stubs for missing generated files.

    The real tree comes first, so a present generated file always
    wins over the stub. Stubs live in a temporary directory whose
    lifetime is the calling worker process.
    """
    missing = missing_generated_includes(td_root, [rel])
    if not missing:
        return [str(td_root)]
    overlay = Path(tempfile.mkdtemp(prefix="essence-td-overlay-"))
    for inc in missing:
        stub = overlay / inc
        stub.parent.mkdir(parents=True, exist_ok=True)
        stub.write_text(
            "// Generated declaration source absent from this tree;\n"
            "// its declarations are a named unknown, not modeled here.\n")
    return [str(td_root), str(overlay)]
