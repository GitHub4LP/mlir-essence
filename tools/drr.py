#!/usr/bin/env python3
"""Declarative-rule ingestion: `Pattern`/`Pat` declarations as data.

For each declarative rewrite rule in the given `.td` files this emits
the rule record consumed by `Essence.DeclarativeRule`: identity,
source/result/constraint/supplemental DAGs, benefit delta, and
provenance, plus the argument layout of every operation a rule
names: the ODS `arguments` interleaving of operand and attribute
positions, which DAG arguments follow positionally. Rules enter
in batch from their declarations; no rule is
transcribed by hand. The native escape (`NativeCodeCall`) is recorded
verbatim as a native leaf whose body is unmodeled, and multi-entity
constraints are recorded as constraint DAGs; both keep applicability
unknown in the kernel judgment.

Each file is parsed in a subprocess because eudsl-tblgen can abort on
individual files or field accesses; a failing file degrades to a
recorded error entry, never a silent omission.

Usage:
  drr.py <td-root> <relative .td path>... [--out rules.json]
  drr.py --lib-root <mlir-root> [--out rules.json]

The `--lib-root` form enumerates every `.td` declaration file under
`<mlir-root>/lib` (declaration files only; no C++ body is read),
extracts each file's rules against `<mlir-root>/include`, and
reconciles the extracted identities against a syntactic inventory of
named `Pat`/`Pattern` definitions in the same files: a named pattern
definition with no extracted record is a computed silent drop, and an
extracted identity with no syntactic definition is reported as
expanded (TableGen class instantiation), never silently merged.
Files for low-level/hardware dialects (`spec/SCOPE.md`) are
enumerated and classified out of scope, not omitted.
"""

import json
import os
import re
import subprocess
import sys
from pathlib import Path

# Path segments naming low-level/hardware targets excluded by
# spec/SCOPE.md; their declaration files are enumerated and
# classified, never silently dropped from the inventory.
OUT_OF_SCOPE_SEGMENTS = {"SPIRV", "ROCDL", "GPUToROCDL", "LLVMIR",
                         "NVVM", "AMDGPU", "NVGPU", "EmitC"}

SYNTACTIC_PATTERN_DEF = re.compile(
    r"^\s*def\s+([A-Za-z_][A-Za-z0-9_]*)\s*:\s*(?:Pat|Pattern)\s*<",
    re.MULTILINE)

sys.path.insert(0, str(Path(__file__).parent))
import tdparse  # noqa: E402


def dag_of(init, defs) -> dict:
    """Compile one TableGen DAG initializer to the kernel DAG data."""
    kind = str(init.get_kind())
    if kind.endswith("DagInit"):
        operator = init.get_operator()
        op_name = (operator.get_def().get_name()
                   if str(operator.get_kind()).endswith("DefInit")
                   else operator.get_as_string())
        args = []
        for i in range(init.get_num_args()):
            name = init.get_arg_name_str(i)
            arg = init.get_arg(i)
            if str(arg.get_kind()).endswith("UnsetInit"):
                # A pattern variable: the binding name is the identity.
                node = {"kind": "symbol", "name": name}
            else:
                node = dag_of(arg, defs)
            args.append({"name": name or None, "node": node})
        if op_name is not None and op_name in defs and \
                defs[op_name].is_sub_class_of("NativeCodeCall"):
            return {"kind": "native",
                    "expression": defs[op_name].get_value_as_string(
                        "expression"),
                    "args": [a["node"] for a in args]}
        return {"kind": "op", "defName": op_name,
                "argNames": [a["name"] for a in args],
                "args": [a["node"] for a in args]}
    # Printed form, not get_as_string: the latter aborts in
    # eudsl-tblgen on integer initializers.
    text = str(init).strip()
    if text.startswith("?:$") or text.startswith("$"):
        return {"kind": "symbol", "name": text.split("$", 1)[1]}
    return {"kind": "literal", "text": text}


def benefit_delta(rec) -> int:
    dag = rec.get_value_as_dag("benefitDelta")
    if dag.get_num_args() == 1:
        return int(dag.get_arg(0).get_as_string())
    return 0


def rule_of(rec, defs, rel: str) -> dict:
    def dag_list(field):
        init = rec.get_value_as_list_init(field)
        return [dag_of(init.get_element(i), defs)
                for i in range(init.size())]

    return {
        "id": rec.get_name(),
        "source": dag_of(rec.get_value_as_dag("sourcePattern"), defs),
        "results": dag_list("resultPatterns"),
        "constraints": dag_list("constraints"),
        "supplemental": dag_list("supplementalPatterns"),
        "benefitDelta": benefit_delta(rec),
        "provenance": rel,
    }


def layout_of(rec, defs):
    """ODS `arguments` interleaving for one operation definition,
    from the operator's own argument-to-slot mapping: each
    declared argument classified operand / property / inherent
    with its slot name. An unreadable mapping supplies no layout;
    positions are never guessed."""
    import eudsl_tblgen as tblgen

    try:
        op = tblgen.Operator(rec)
        dag = rec.get_value_as_dag("arguments")
        layout = []
        for i in range(dag.get_num_args()):
            mapped = op.get_arg_to_operand_attr_or_prop(i)
            kind = str(mapped.kind()).rsplit(".", 1)[-1].lower()
            index = mapped.operand_or_attribute_index()
            if kind == "operand":
                name = op.get_operand(index).name
            elif kind in ("attribute", "property"):
                name = op.get_attribute(index).name
                kind = "inherent" if kind == "attribute" else kind
            else:
                return None
            layout.append({"kind": kind, "name": name})
        return layout
    except Exception:
        return None


def layouts_of(rules, defs):
    """Layouts for every operation name the rules' DAGs mention,
    when the definition is present and its layout readable."""
    names = set()

    def collect(node):
        if node["kind"] == "op":
            names.add(node["defName"])
        for arg in node.get("args", []):
            collect(arg)

    for rule in rules:
        for dag in [rule["source"]] + rule["results"] + \
                rule["constraints"] + rule["supplemental"]:
            collect(dag)
    layouts = {}
    for name in sorted(names):
        # Directives such as replaceWithValue are not operations;
        # the operator accessor aborts on them rather than raising.
        if name in defs and defs[name].is_sub_class_of("Op"):
            layout = layout_of(defs[name], defs)
            if layout is not None:
                layouts[name] = layout
    return layouts


def worker(td_root: str, rel: str, path: str | None = None) -> int:
    import eudsl_tblgen as tblgen

    keeper = tblgen.RecordKeeper()
    if path is None:
        path = rel if Path(rel).is_file() else str(Path(td_root) / rel)
    keeper.parse_td(path, tdparse.include_dirs(td_root, rel))
    defs = keeper.get_defs()
    rules = [rule_of(defs[name], defs, rel) for name in sorted(defs)
             if defs[name].is_sub_class_of("Pattern")]
    print(json.dumps({"file": rel, "rules": rules,
                      "layouts": layouts_of(rules, defs)}),
          flush=True)
    os._exit(0)


def scope_of(rel: str) -> str:
    if OUT_OF_SCOPE_SEGMENTS & set(Path(rel).parts):
        return "out-of-scope"
    return "in-scope"


def run_files(td_root: str, jobs: list[tuple[str, str | None]]):
    entries, errors = [], []
    for rel, path in jobs:
        cmd = [sys.executable, __file__, "--worker", td_root, rel]
        if path is not None:
            cmd.append(path)
        proc = subprocess.run(cmd, capture_output=True, text=True)
        if proc.returncode != 0 or not proc.stdout.strip():
            errors.append({"file": rel, "error": "tblgen-access-aborted"})
            continue
        entries.append(json.loads(proc.stdout))
    return entries, errors


def lib_report(mlir_root: str) -> tuple[dict, bool]:
    root = Path(mlir_root)
    td_root = str(root / "include")
    rels = sorted(str(p.relative_to(root))
                  for p in (root / "lib").rglob("*.td"))
    entries, errors = run_files(
        td_root, [(rel, str(root / rel)) for rel in rels])
    by_file = {e["file"]: e for e in entries}
    files, silent_drops, expanded, seen = [], [], [], {}
    for rel in rels:
        syntactic = SYNTACTIC_PATTERN_DEF.findall(
            (root / rel).read_text(errors="replace"))
        rules = by_file.get(rel, {}).get("rules", [])
        ids = [r["id"] for r in rules]
        silent_drops += [f"{rel}:{n}" for n in syntactic if n not in ids]
        expanded += [f"{rel}:{i}" for i in ids if i not in syntactic]
        for i in ids:
            seen.setdefault(i, []).append(rel)
        files.append({"file": rel, "scope": scope_of(rel),
                      "rules": rules,
                      "layouts": by_file.get(rel, {}).get(
                          "layouts", {})})
    duplicates = {i: fs for i, fs in sorted(seen.items()) if len(fs) > 1}
    report = {
        "files": files, "errors": errors,
        "reconciliation": {
            "silentDrops": silent_drops,
            "expandedIdentities": expanded,
            "duplicateIdentities": duplicates,
        },
        "missingGeneratedIncludes":
            tdparse.missing_generated_includes(td_root, rels),
    }
    ok = not errors and not silent_drops and not duplicates
    return report, ok


def main(argv: list[str]) -> int:
    if len(argv) >= 3 and argv[1] == "--worker":
        return worker(argv[2], argv[3],
                      argv[4] if len(argv) > 4 else None)
    out = None
    args = argv[1:]
    if "--out" in args:
        i = args.index("--out")
        out = args[i + 1]
        args = args[:i] + args[i + 2:]
    if len(args) == 2 and args[0] == "--lib-root":
        report, ok = lib_report(args[1])
        text = json.dumps(report, indent=1, sort_keys=True)
        if out:
            Path(out).write_text(text + "\n")
        else:
            print(text)
        return 0 if ok else 1
    if len(args) < 2:
        print(__doc__, file=sys.stderr)
        return 2
    td_root, rels = args[0], args[1:]
    entries, errors = run_files(td_root, [(rel, None) for rel in rels])
    report = {"files": entries, "errors": errors,
              "missingGeneratedIncludes":
                  tdparse.missing_generated_includes(td_root, rels)}
    text = json.dumps(report, indent=1, sort_keys=True)
    if out:
        Path(out).write_text(text + "\n")
    else:
        print(text)
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
