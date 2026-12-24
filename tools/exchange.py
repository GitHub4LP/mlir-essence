#!/usr/bin/env python3
"""Generic-form exchange: import `mlir.ir` modules as kernel raw data.

The importer walks a parsed module in generic form — operation
identity, operands, typed results, attributes, successors, regions —
and emits the raw exchange data consumed by `Essence.Exchange`. It
interprets nothing: type and attribute values travel as text for the
kernel parser. The binding exposes one merged attribute dictionary,
so the property channel is separated from the generic form's
`<{...}>` segment; the remaining attributes merge inherent and
discardable storage and stay channel-unknown in the kernel. Region
kinds are supplied only from recorded declaration evidence
(`REGION_KINDS`); successor operand pairing is not segmented here
at all — the kernel segments it from the declaration, and a
pairing derived from target argument counts would borrow upstream
verification. Everything not determined here becomes a named
`Essence.Exchange.Unknown` in the kernel, never a guess in the
importer.

Upstream parse and verify are conflated in the binding: a module that
fails verification cannot be imported through it, and the binding
exposes no parse-without-verify configuration. Unverified modules
therefore enter through `import_generic_asm`, a syntactic parser for
the generic form (LangRef, Operations) that elaborates nothing: it
records identity, operands, typed results, attribute text,
successors, and regions exactly as written, including violations
upstream verification would reject, so the kernel judgment — not the
upstream verifier — decides them. The parser covers a stated subset
of the generic form; text outside it (custom operation syntax,
result-count spellings it cannot expand, successor operand lists it
cannot segment) is a named import failure, never a guessed graph.
Successor operand pairing is recorded unknown whenever successors
are present, in both importers: the generic form lists all
operands together, and which of them are successor operands is
determined by the declaration's operand segments and the
kernel's registered successor-operand contract, not by the text
or by target argument counts — segmenting by argument counts
would manufacture a pairing (a branch condition read as a
successor operand) and mask the very count violations unverified
import exists to expose.

`kernel_verdicts` elaborates raw regions in the kernel itself: it
generates a Lean program over `Essence.Exchange.verdict` with a
declaration context assembled by `Essence.declarationContextOf` from
interpreted declarations (`tools/interpret.py` raw data over the
pinned tree) and an undecided oracle, so the verdict is computed by
the judgment, not recorded by the corpus. Declarations supply schema
structure, attribute-channel separation, region kinds, and
successor operand segmentation; symbol resolution and callable
signature agreement are composed into the kernel verdict over the
elaborated graph. A missing declaration, a declaration-axis inexact
declaration, and an unmodeled body are separate named unknowns in
the kernel; each blocks unqualified acceptance, while definite
violations still reject. The declaration-scoped verdict is reported
beside the unqualified one: it drops only body-axis unknowns, so its
acceptance is conformance to captured declarations, never upstream
well-formedness. Without
supplied declarations the context is empty and every operation is
`unknown` at its declaration boundary. The container's
`NoTerminator` verdict is read from the context's mechanism summary
for `builtin.module`, not assumed.

Usage:
  exchange.py <module.mlir>   print raw exchange JSON and unknowns
"""

import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

REPO = Path(__file__).parent.parent

# Declaration evidence for region kinds, by operation identity. An
# entry exists only where a registered trait contract determines the
# kind: `builtin.module` carries `GraphRegionNoTerminator`, whose
# `HasOnlyGraphRegion` member determines a graph region
# (RegionKindInterface.td, pinned snapshot). Absence of an entry
# determines nothing — an operation may implement
# RegionKindInterface in C++ without declaring it — so the kind
# stays unknown in the kernel rather than defaulting to SSACFG.
REGION_KINDS = {"builtin.module": "graph"}


def import_module(text: str) -> dict | None:
    """Raw exchange data for a module: through the binding when
    upstream parse/verify accepts it, else through the unverified
    generic-form parser. None when neither imports it."""
    raw, _failure = import_module_detailed(text)
    return raw


def import_module_detailed(text: str) -> tuple[dict | None, str | None]:
    """Raw exchange data and, when import fails, the named reason.
    The failure name is an exchange unknown identity, so an
    unimportable module is accounted by name rather than dropped."""
    import mlir.ir as ir

    with ir.Context() as ctx:
        ctx.allow_unregistered_dialects = True
        try:
            module = ir.Module.parse(text)
            if module.operation.verify():
                return (_Importer().region(
                    module.operation.regions[0],
                    module.operation.name), None)
        except Exception:
            pass
    return import_generic_asm(text)


class _Importer:
    def __init__(self):
        self.values: dict = {}
        self.blocks: dict = {}

    def value_id(self, value) -> int:
        return self.values.setdefault(value, len(self.values))

    def block_id(self, block) -> int:
        return self.blocks.setdefault(block, len(self.blocks))

    def region(self, region, owner: str) -> dict:
        return {"kindText": REGION_KINDS.get(owner),
                "blocks": [self.block(b) for b in region.blocks]}

    def block(self, block) -> dict:
        return {
            "id": self.block_id(block),
            "args": [[self.value_id(a), str(a.type)]
                     for a in block.arguments],
            "ops": [self.operation(o.operation)
                    for o in block.operations],
        }

    def operation(self, op) -> dict:
        operands = [self.value_id(o) for o in op.operands]
        successors, pairing_unknown = self.successors(op, operands)
        properties, attributes = self.channels(op)
        return {
            "name": op.name,
            "operands": operands,
            "results": [[self.value_id(r), str(r.type)]
                        for r in op.results],
            "properties": properties,
            "attributes": attributes,
            "successors": successors,
            "successorPairingUnknown": pairing_unknown,
            "regions": [self.region(r, op.name) for r in op.regions],
        }

    def channels(self, op):
        """Separate properties from the merged attribute dictionary
        using the generic form's `<{...}>` segment. Property names
        come from that segment; values come from the binding. When
        the segment cannot be read or names a property the merged
        dictionary does not hold, nothing is separated: every
        attribute stays channel-unknown rather than guessed."""
        merged = [[name, str(op.attributes[name])]
                  for name in op.attributes]
        names = _property_names(op)
        if names is None:
            return [], merged
        merged_names = {name for name, _ in merged}
        if not set(names) <= merged_names:
            return [], merged
        properties = [[n, v] for n, v in merged if n in set(names)]
        attributes = [[n, v] for n, v in merged if n not in set(names)]
        return properties, attributes

    def successors(self, op, operands: list[int]):
        """Successor identities with pairing unknown: the kernel
        segments successor operands from the declaration, so the
        importer records no pairing of its own."""
        targets = list(op.successors)
        if not targets:
            return [], False
        return [[self.block_id(t), []] for t in targets], True


class _GenericParseError(Exception):
    """Named generic-form parse failure: the reason is the exchange
    unknown identity for text outside the parser's subset."""


class _GenericParser:
    """Syntactic parser for the generic operation form.

    Grammar subset (LangRef, Operations): a top-level generic
    operation, which must be `builtin.module` with one region;
    operations with an optional result list, string-literal identity,
    operand list, successor list, `<{...}>` properties, region list,
    dictionary attributes, and a function type; regions of labeled
    or unlabeled blocks with typed block arguments. Attribute values
    and types travel as text for the kernel parser. Anything else —
    custom syntax, trailing locations beyond a balanced `loc(...)`,
    result lists whose count disagrees with the function type — is a
    named failure. The parser verifies nothing: duplicate
    definitions, undefined uses, foreign successors, and count
    violations are recorded as written for the kernel to judge."""

    def __init__(self, text: str):
        self.text = text
        self.pos = 0
        # Value names are module-unique in printer-emitted generic
        # form; block labels are scoped per region and assigned in
        # `region`, since the printer reuses `^bb0` across regions.
        self.values: dict[str, int] = {}
        self.block_counter = 0
        self.aliases: dict[str, str] = {}

    def fail(self, reason: str):
        raise _GenericParseError(reason)

    def value_id(self, name: str) -> int:
        return self.values.setdefault(name, len(self.values))

    def fresh_block_id(self) -> int:
        block_id = self.block_counter
        self.block_counter += 1
        return block_id

    def skip(self):
        while self.pos < len(self.text):
            if self.text[self.pos].isspace():
                self.pos += 1
            elif self.text.startswith("//", self.pos):
                end = self.text.find("\n", self.pos)
                self.pos = len(self.text) if end < 0 else end + 1
            else:
                return

    def peek(self) -> str:
        self.skip()
        return self.text[self.pos] if self.pos < len(self.text) else ""

    def expect(self, token: str):
        self.skip()
        if not self.text.startswith(token, self.pos):
            self.fail(f"expected-{token}")
        self.pos += len(token)

    def match(self, token: str) -> bool:
        self.skip()
        if self.text.startswith(token, self.pos):
            self.pos += len(token)
            return True
        return False

    def ident(self, sigil: str) -> str:
        self.expect(sigil)
        start = self.pos
        while self.pos < len(self.text) and (
                self.text[self.pos].isalnum()
                or self.text[self.pos] in "_.$-"):
            self.pos += 1
        name = self.text[start:self.pos]
        if not name:
            self.fail(f"expected-{sigil}name")
        # `%name#2` result-group use.
        if sigil == "%" and self.peek() == "#":
            self.pos += 1
            digits = self.pos
            while self.pos < len(self.text) and \
                    self.text[self.pos].isdigit():
                self.pos += 1
            if digits == self.pos:
                self.fail("expected-result-index")
            name += "#" + self.text[digits:self.pos]
        return name

    def string_literal(self) -> str:
        self.expect('"')
        out = []
        while self.pos < len(self.text):
            c = self.text[self.pos]
            if c == "\\" and self.pos + 1 < len(self.text):
                out.append(self.text[self.pos + 1])
                self.pos += 2
            elif c == '"':
                self.pos += 1
                return "".join(out)
            else:
                out.append(c)
                self.pos += 1
        self.fail("unterminated-string")

    def balanced_text(self, opener: str, closer: str) -> str:
        """Text inside a balanced pair, brackets and strings aware.
        The opener must be next; the closer is consumed."""
        self.expect(opener)
        start = self.pos
        depth, in_str = 1, False
        while self.pos < len(self.text):
            c = self.text[self.pos]
            if in_str:
                if c == "\\":
                    self.pos += 1
                elif c == '"':
                    in_str = False
            elif c == '"':
                in_str = True
            elif c in "<({[" and not (
                    c == "<" and self.text.startswith("->", self.pos - 1)):
                depth += 1
            elif c in ">)}]" and not (
                    c == ">" and self.pos > 0
                    and self.text[self.pos - 1] == "-"):
                depth -= 1
                if depth == 0:
                    if c != closer:
                        self.fail("mismatched-bracket")
                    inner = self.text[start:self.pos]
                    self.pos += 1
                    return inner
            self.pos += 1
        self.fail("unterminated-bracket")

    def dictionary(self) -> list[list[str]]:
        """`{name = value, ...}` entries as name/value text pairs."""
        inner = self.balanced_text("{", "}")
        entries = []
        for entry in _split_top(inner):
            entry = entry.strip()
            if not entry:
                continue
            name, eq, value = entry.partition("=")
            if not eq or not re.fullmatch(
                    r"[A-Za-z0-9_.$-]+", name.strip()):
                self.fail("dictionary-entry")
            value = value.strip()
            for alias, definition in self.aliases.items():
                value = re.sub(rf"#{re.escape(alias)}\b",
                               definition, value)
            entries.append([name.strip(), value])
        return entries

    def alias_definitions(self):
        """Top-level `#name = value` attribute aliases, as the
        printer emits them. The definition text is substituted at
        use sites so the kernel sees the attribute itself, not an
        alias identity it cannot resolve."""
        while self.peek() == "#":
            name = self.ident("#")
            self.expect("=")
            self.skip()
            start, depth, in_str = self.pos, 0, False
            while self.pos < len(self.text):
                c = self.text[self.pos]
                if in_str:
                    if c == "\\":
                        self.pos += 1
                    elif c == '"':
                        in_str = False
                elif c == '"':
                    in_str = True
                elif c in "<({[":
                    depth += 1
                elif c in ">)}]" and not (
                        c == ">" and self.pos > 0
                        and self.text[self.pos - 1] == "-"):
                    depth -= 1
                elif c == "\n" and depth == 0:
                    break
                self.pos += 1
            self.aliases[name] = self.text[start:self.pos].strip()

    def operation(self) -> dict:
        results: list[str] = []
        save = self.pos
        if self.peek() == "%":
            names = [self.ident("%")]
            while self.match(","):
                names.append(self.ident("%"))
            if self.match("="):
                for name in names:
                    if self.peek() == ":":
                        # `%name : count` result-group spelling is
                        # outside the subset unless count is one
                        # name already expanded by the printer.
                        self.fail("result-group-count")
                    results.append(name)
            else:
                self.pos = save
        if self.peek() != '"':
            self.fail("custom-syntax")
        name = self.string_literal()
        operands = []
        inner = self.balanced_text("(", ")").strip()
        if inner:
            for use in _split_top(inner):
                use = use.strip()
                if not use.startswith("%"):
                    self.fail("operand-use")
                operands.append(self.value_id(
                    _value_name(use, self)))
        successors = []
        if self.peek() == "[":
            inner = self.balanced_text("[", "]").strip()
            if inner:
                for succ in _split_top(inner):
                    succ = succ.strip()
                    if not succ.startswith("^"):
                        self.fail("successor")
                    label = succ[1:].split(":", 1)[0].strip()
                    if not re.fullmatch(r"[A-Za-z0-9_.$-]+", label):
                        self.fail("successor-label")
                    successors.append(label)
        properties = []
        if self.text.startswith("<{", self.pos) or \
                (self.skip(), self.text.startswith("<{", self.pos))[1]:
            self.pos += 1
            properties = self.dictionary()
            self.expect(">")
        regions = []
        if self.peek() == "(":
            self.pos += 1
            while True:
                regions.append(self.region(name))
                if self.match(","):
                    continue
                self.expect(")")
                break
        attributes = []
        if self.peek() == "{":
            attributes = self.dictionary()
        self.expect(":")
        result_types = self.function_type()
        if len(result_types) != len(results):
            self.fail("result-count-type-mismatch")
        if self.peek() == "l" and self.text.startswith(
                "loc", self.pos):
            self.pos += 3
            self.balanced_text("(", ")")
        return {
            "name": name,
            "operands": operands,
            "results": [[self.value_id(r), t]
                        for r, t in zip(results, result_types)],
            "properties": properties,
            "attributes": attributes,
            "successorLabels": successors,
            "regions": regions,
        }

    def function_type(self) -> list[str]:
        """Result type texts of `(inputs) -> outputs`."""
        self.balanced_text("(", ")")
        self.expect("->")
        self.skip()
        if self.peek() == "(":
            inner = self.balanced_text("(", ")").strip()
            return [t.strip() for t in _split_top(inner)] if inner \
                else []
        return [self.type_text()]

    def type_text(self) -> str:
        """One type text up to a top-level delimiter."""
        self.skip()
        start = self.pos
        depth, in_str = 0, False
        while self.pos < len(self.text):
            c = self.text[self.pos]
            if in_str:
                if c == "\\":
                    self.pos += 1
                elif c == '"':
                    in_str = False
            elif c == '"':
                in_str = True
            elif c in "<({[":
                depth += 1
            elif c in ">)}]":
                if depth == 0:
                    break
                depth -= 1
            elif depth == 0 and c in ",\n":
                break
            elif depth == 0 and c.isspace() and \
                    self.text[start:self.pos].strip():
                # A single result type contains no top-level space;
                # what follows is the next operation or block.
                break
            self.pos += 1
        text = self.text[start:self.pos].strip()
        if not text:
            self.fail("expected-type")
        return text

    def region(self, owner: str) -> dict:
        self.expect("{")
        blocks = []
        while True:
            self.skip()
            if self.match("}"):
                break
            if self.peek() == "^":
                label = self.ident("^")
                args = []
                if self.peek() == "(":
                    inner = self.balanced_text("(", ")").strip()
                    if inner:
                        for arg in _split_top(inner):
                            arg_name, colon, arg_type = \
                                arg.partition(":")
                            arg_name = arg_name.strip()
                            if not colon or \
                                    not arg_name.startswith("%"):
                                self.fail("block-argument")
                            args.append([
                                self.value_id(_value_name(
                                    arg_name, self)),
                                arg_type.strip()])
                self.expect(":")
                blocks.append({"label": label, "args": args,
                               "ops": self.block_ops()})
            else:
                blocks.append({"label": None, "args": [],
                               "ops": self.block_ops()})
        for block in blocks:
            block["id"] = self.fresh_block_id()
        return {"kindText": REGION_KINDS.get(owner),
                "blocks": [self.finish_block(b, blocks)
                           for b in blocks]}

    def block_ops(self) -> list[dict]:
        ops = []
        while True:
            self.skip()
            if self.pos >= len(self.text) or \
                    self.text[self.pos] in "}^":
                return ops
            ops.append(self.operation())

    def finish_block(self, block: dict, siblings: list[dict]) -> dict:
        sibling_ids = {b["label"]: b["id"] for b in siblings
                       if b["label"] is not None}
        ops = []
        for op in block["ops"]:
            labels = op.pop("successorLabels")
            successors, pairing_unknown = [], False
            if labels:
                # Pairing is declaration-determined, not textual:
                # record it unknown rather than segmenting by
                # target argument counts.
                pairing_unknown = True
                successors = [[sibling_ids.get(
                    label, self.fresh_block_id()), []]
                    for label in labels]
            op["successors"] = successors
            op["successorPairingUnknown"] = pairing_unknown
            ops.append(op)
        return {"id": block["id"], "args": block["args"], "ops": ops}


def _value_name(use: str, parser: _GenericParser) -> str:
    name = use[1:].strip()
    if not re.fullmatch(r"[A-Za-z0-9_.$-]+(#[0-9]+)?", name):
        parser.fail("value-name")
    return name


def _split_top(inner: str) -> list[str]:
    """Split on top-level commas, bracket- and string-aware."""
    parts, depth, in_str, start = [], 0, False, 0
    for i, c in enumerate(inner):
        if in_str:
            if c == "\\":
                continue
            if c == '"':
                in_str = False
        elif c == '"':
            in_str = True
        elif c in "<({[":
            depth += 1
        elif c in ">)}]" and not (c == ">" and i > 0
                                  and inner[i - 1] == "-"):
            depth -= 1
        elif c == "," and depth == 0:
            parts.append(inner[start:i])
            start = i + 1
    parts.append(inner[start:])
    return parts


def import_generic_asm(text: str) -> tuple[dict | None, str | None]:
    """Raw exchange data from unverified generic-form text, or a
    named failure when the text is outside the parser subset. The
    top-level operation must be `builtin.module` with one region,
    matching the binding importer's container shape."""
    parser = _GenericParser(text)
    try:
        parser.alias_definitions()
        op = parser.operation()
        parser.skip()
        if parser.pos != len(parser.text):
            parser.fail("trailing-text")
    except _GenericParseError as error:
        return None, f"unimportable:generic-parse:{error}"
    if op["name"] != "builtin.module" or len(op["regions"]) != 1:
        return None, "unimportable:generic-parse:not-module"
    return op["regions"][0], None


def _property_names(op) -> list[str] | None:
    """Property names from the operation's generic form, or None
    when the `<{...}>` segment cannot be isolated. The segment is
    the first `<{` at the operation's own level: it precedes any
    region body in the generic form, and the scan is string-aware
    and bracket-balanced, so nested attribute values do not end it
    early."""
    try:
        asm = op.get_asm(print_generic_op_form=True)
    except Exception:
        return None
    start = asm.find("<{")
    if start < 0:
        return []
    region = asm.find("({")
    if 0 <= region < start:
        # The first `<{` belongs to a nested operation; this
        # operation declares no property segment.
        return []
    depth, in_str, i = 0, False, start
    while i < len(asm):
        c = asm[i]
        if in_str:
            if c == "\\":
                i += 1
            elif c == '"':
                in_str = False
        elif c == '"':
            in_str = True
        elif c in "<({[":
            depth += 1
        elif c in ">)}]" and not (c == ">" and i > 0
                                  and asm[i - 1] == "-"):
            depth -= 1
            if depth == 0:
                inner = asm[start + 2:i - 1]
                return _dict_names(inner)
        i += 1
    return None


def _dict_names(inner: str) -> list[str] | None:
    """Top-level `name = value` names of a generic-form dictionary
    segment; None when an entry has no top-level `=`."""
    names, depth, in_str, start = [], 0, False, 0
    entries = []
    for i, c in enumerate(inner):
        if in_str:
            if c == '"':
                in_str = False
        elif c == '"':
            in_str = True
        elif c in "<({[":
            depth += 1
        elif c in ">)}]" and not (c == ">" and i > 0
                                  and inner[i - 1] == "-"):
            depth -= 1
        elif c == "," and depth == 0:
            entries.append(inner[start:i])
            start = i + 1
    entries.append(inner[start:])
    for entry in entries:
        entry = entry.strip()
        if not entry:
            continue
        name, eq, _ = entry.partition("=")
        if not eq or not re.fullmatch(r"[A-Za-z0-9_.$-]+", name.strip()):
            return None
        names.append(name.strip())
    return names


def _lean_str(text: str) -> str:
    return json.dumps(text, ensure_ascii=False)


def _lean_list(items: list[str]) -> str:
    return "[" + ", ".join(items) + "]"


def lean_raw(region: dict) -> str:
    blocks = []
    for block in region["blocks"]:
        args = _lean_list([f"({i}, {_lean_str(t)})"
                           for i, t in block["args"]])
        ops = _lean_list([_lean_op(o) for o in block["ops"]])
        blocks.append(f"⟨{block['id']}, {args}, {ops}⟩")
    kind = "none" if region["kindText"] is None \
        else f"(some {_lean_str(region['kindText'])})"
    return f"⟨{kind}, {_lean_list(blocks)}⟩"


def _lean_op(op: dict) -> str:
    operands = _lean_list([str(i) for i in op["operands"]])
    results = _lean_list([f"({i}, {_lean_str(t)})"
                          for i, t in op["results"]])
    props = _lean_list([f"({_lean_str(n)}, {_lean_str(v)})"
                        for n, v in op["properties"]])
    attrs = _lean_list([f"({_lean_str(n)}, {_lean_str(v)})"
                        for n, v in op["attributes"]])
    succs = _lean_list([
        f"({b}, {_lean_list([str(i) for i in vs])})"
        for b, vs in op["successors"]])
    pairing = "true" if op["successorPairingUnknown"] else "false"
    regions = _lean_list([lean_raw(r) for r in op["regions"]])
    return (f"⟨{_lean_str(op['name'])}, {operands}, {results}, "
            f"{props}, {attrs}, {succs}, {pairing}, {regions}⟩")



def _lean_pred(tree: dict) -> str:
    kind = tree["kind"]
    if kind == "cPred":
        return f"(.cPred {_lean_str(tree['code'])})"
    if kind in ("and", "or"):
        return (f"(RawPred.{kind} {_lean_pred(tree['lhs'])} "
                f"{_lean_pred(tree['rhs'])})")
    if kind == "neg":
        return f"(.neg {_lean_pred(tree['child'])})"
    if kind == "concat":
        return (f"(.concat {_lean_str(tree.get('prefix', ''))} "
                f"{_lean_str(tree.get('suffix', ''))} "
                f"{_lean_pred(tree['child'])})")
    return (f"(.substLeaves {_lean_str(tree.get('pattern', ''))} "
            f"{_lean_str(tree.get('replacement', ''))} "
            f"{_lean_pred(tree['child'])})")


def _lean_constraint(constraint: dict) -> str:
    return (f"⟨{_lean_str(constraint['name'])}, "
            f"{_lean_pred(constraint['pred'])}⟩")


def _lean_arity(arity: str) -> str:
    if arity == "variadicOfVariadic":
        # Segment attribute identity is not in the raw data; the empty
        # name downgrades by name in the kernel.
        return '(.variadicOfVariadic "")'
    return f".{arity}"


def _lean_slot(slot: dict) -> str:
    return (f"⟨{_lean_str(slot['name'])}, {_lean_arity(slot['arity'])}, "
            f"{_lean_constraint(slot['constraint'])}⟩")


_EFFECT_KINDS = {
    "Allocate": "allocate", "Free": "free",
    "Read": "read", "Write": "write",
}


def _lean_decorator(dec: dict) -> str:
    if "unresolved" in dec:
        return f"(RawDecorator.unresolved {_lean_str(dec['unresolved'])})"
    suffix = dec["effect"].rsplit("::", 1)[-1]
    if suffix not in _EFFECT_KINDS:
        return f"(RawDecorator.unresolved {_lean_str(dec['effect'])})"
    try:
        stage = int(dec.get("stage", "0"))
    except ValueError:
        return f"(RawDecorator.unresolved {_lean_str(dec['effect'])})"
    effect_range = ("fullEffect" if dec.get("fullEffect") == "1"
                    else "partialEffect")
    channel = dec.get("channel") or (
        "result" if dec.get("isResult") else "operand")
    return (f"(RawDecorator.effect ⟨.{channel}, {int(dec['slot'])}, "
            f"⟨.{_EFFECT_KINDS[suffix]}, "
            f"⟨\"ods\", {_lean_str(dec.get('resource', ''))}⟩, "
            f"{stage}, .{effect_range}⟩⟩)")


def _lean_trait(trait: dict) -> str:
    kind = trait["kind"]
    name = _lean_str(trait["name"])
    if kind in ("native", "genInternal", "other"):
        return f"(RawTrait.{kind} {name})"
    if kind == "paramNative":
        return (f"(RawTrait.paramNative {name} "
                f"{_lean_str(trait.get('params', ''))})")
    if kind == "pred":
        tree = trait.get("pred") or {"kind": "cPred",
                                      "code": trait["name"]}
        return f"(RawTrait.pred {name} {_lean_pred(tree)})"
    if kind == "withDependents":
        dependents = _lean_list([_lean_trait(d)
                                 for d in trait.get("dependents", [])])
        return (f"(RawTrait.withDependents {_lean_trait(trait['trait'])} "
                f"{dependents})")
    if kind == "traitList":
        members = _lean_list([_lean_trait(m)
                              for m in trait.get("members", [])])
        return f"(RawTrait.traitList {name} {members})"
    if kind == "staticEffects":
        effects = []
        for effect in trait.get("effects", []):
            suffix = effect["effect"].rsplit("::", 1)[-1]
            if suffix not in _EFFECT_KINDS:
                # An effect kind outside the kernel vocabulary is not
                # dropped or approximated: the trait downgrades as
                # unclassified, so effects stay unknown.
                return f"(RawTrait.other {name})"
            try:
                stage = int(effect.get("stage", "0"))
            except ValueError:
                return f"(RawTrait.other {name})"
            effect_range = ("fullEffect"
                            if effect.get("fullEffect") == "1"
                            else "partialEffect")
            effects.append(
                f"⟨.{_EFFECT_KINDS[suffix]}, "
                f"⟨\"ods\", {_lean_str(effect.get('resource', ''))}⟩, "
                f"{stage}, .{effect_range}⟩")
        return (f"(RawTrait.staticEffects {name} "
                f"{_lean_list(effects)})")
    if kind == "interfaceTrait":
        namespace = trait.get("namespace", "")
        verify = "true" if trait.get("hasVerify") else "false"
        conditional = "true" if trait.get("extraClassOf") else "false"
        return (f"(RawTrait.interfaceTrait "
                f"⟨.op, ⟨{_lean_str(namespace)}, {name}⟩⟩ "
                f"{verify} {conditional})")
    return f"(RawTrait.other {name})"


def _lean_affine_term(term: dict) -> str:
    kind = term["kind"]
    if kind in ("dim", "sym"):
        return (f"(.ctor .affine ⟨\"builtin\", \"{kind}\"⟩ "
                f"[(.int {term['index']})])")
    if kind == "int":
        return f"(.int {term['value']})"
    return (f"(.ctor .affine ⟨\"builtin\", \"{kind}\"⟩ "
            f"[{_lean_affine_term(term['lhs'])}, "
            f"{_lean_affine_term(term['rhs'])}])")


def _lean_map_view(view) -> str:
    if view is None:
        return "none"
    results = _lean_list(
        [_lean_affine_term(r) for r in view["results"]])
    return (f"(some ⟨{view['dims']}, {view['syms']}, "
            f"{results}⟩)")


def _lean_scalar_expr(expr: dict) -> str:
    kind = expr["kind"]
    if kind == "arg":
        return f"(.arg {_lean_str(expr['name'])})"
    if kind == "const":
        return f"(.const {_lean_str(expr['text'])})"
    if kind == "index":
        return f"(.index {expr['dim']})"
    if kind == "fn":
        type_var = expr.get("typeVar")
        lean_type_var = "none" if type_var is None else \
            f"(some {_lean_str(type_var)})"
        operands = _lean_list(
            [_lean_scalar_expr(o) for o in expr.get("operands") or []])
        return (f"(.fn {_lean_str(expr.get('fnKind') or '')} "
                f"{_lean_str(expr.get('name') or '')} "
                f"{lean_type_var} {operands})")
    raise ValueError(f"unrecognized scalar expression: {expr!r}")


def _lean_structured(structured) -> str:
    """Kernel `Linalg.DeclSemantics` data, or `none` when the
    declaration carries no captured structured semantics."""
    if not structured:
        return "none"
    args = []
    for arg in structured["args"]:
        type_var = arg.get("typeVar")
        lean_type_var = "none" if type_var is None else \
            f"(some {_lean_str(type_var)})"
        default_fn = arg.get("defaultFn")
        lean_default_fn = "none" if default_fn is None else \
            f"(some {_lean_str(default_fn)})"
        indices = _lean_list(
            [str(i) for i in arg.get("defaultIndices") or []])
        args.append(
            f"{{ name := {_lean_str(arg['name'])}, "
            f"kind := .{arg['kind']}, "
            f"typeVar := {lean_type_var}, "
            f"shapeMap := {_lean_map_view(arg.get('shapeMap'))}, "
            f"indexAttrMap := "
            f"{_lean_map_view(arg.get('indexAttrMap'))}, "
            f"defaultIndices := {indices}, "
            f"defaultFn := {lean_default_fn} }}")
    maps = _lean_list([
        f"⟨{m['dims']}, {m['syms']}, "
        f"{_lean_list([_lean_affine_term(r) for r in m['results']])}⟩"
        for m in structured["indexingMaps"]])
    iterators = _lean_list(
        [f".{i}" for i in structured["iteratorTypes"]])
    assignments = _lean_list([
        f"⟨{_lean_str(a['target'])}, "
        f"{_lean_scalar_expr(a['value'])}⟩"
        for a in structured["assignments"]])
    return (f"(some {{ args := {_lean_list(args)}, "
            f"maps := {maps}, iterators := {iterators}, "
            f"assignments := {assignments} }})")


def lean_raw_decl(schema: dict) -> str:
    """One interpreted declaration (`tools/interpret.py` schema entry)
    as kernel `RawOpDecl` data. The kernel interpretation is the
    authority; this only serializes the raw declaration."""
    attributes = []
    for attr in schema["attributes"]:
        presence = attr.get("presence")
        if presence is None:
            lean_presence = "none"
        else:
            default = presence.get("defaultValue")
            lean_default = "none" if default is None else \
                f"(some {_lean_str(default)})"
            absent = "true" if presence.get("mayBeAbsent") else "false"
            lean_presence = f"(some ⟨{absent}, {lean_default}⟩)"
        attributes.append(
            f"⟨{_lean_str(attr['name'])}, .{attr['storage']}, "
            f"{lean_presence}, {_lean_constraint(attr['constraint'])}⟩")
    return (
        f"⟨{_lean_str(schema['dialect'])}, "
        f"{_lean_str(schema['mnemonic'])}, "
        f"{_lean_list([_lean_slot(s) for s in schema['operands']])}, "
        f"{_lean_list([_lean_slot(s) for s in schema['results']])}, "
        f"{_lean_list(attributes)}, "
        f"{_lean_list([_lean_slot(s) for s in schema['regions']])}, "
        f"{_lean_list([_lean_slot(s) for s in schema['successors']])}, "
        f"{_lean_list([_lean_trait(t) for t in schema['traits']])}, "
        f"{_lean_list([_lean_str(h) for h in schema['hooks']])}, "
        f"{_lean_str(schema['provenance'])}, "
        f"{_lean_list([_lean_decorator(d) for d in schema.get('decorators', [])])}, "
        f"{'true' if schema.get('traitsComplete') else 'false'}, "
        f"{'true' if schema.get('structuredDeclared') else 'false'}, "
        f"{_lean_structured(schema.get('structured'))}, "
        f"{'(some ' + _lean_str(schema['dpsInitSlot']) + ')' if schema.get('dpsInitSlot') else 'none'}, "
        f"{'(some ' + _lean_str(schema['assemblyFormat']) + ')' if schema.get('assemblyFormat') else 'none'}, "
        f"{'(some ' + _lean_str(schema['extraClassDeclaration']) + ')' if schema.get('extraClassDeclaration') else 'none'}, "
        f"{'(some ' + _lean_str(schema['extraClassDefinition']) + ')' if schema.get('extraClassDefinition') else 'none'}, "
        f"{'(some ' + _lean_str(schema['cppClassName']) + ')' if schema.get('cppClassName') else 'none'}⟩")


def _op_identities(raw: dict) -> set[str]:
    names = {"builtin.module"}

    def walk(region):
        for block in region["blocks"]:
            for op in block["ops"]:
                names.add(op["name"])
                for nested in op["regions"]:
                    walk(nested)

    walk(raw)
    return names


# Mirror of Essence.reasonIsBody, for declarations supplied without
# an exactness record.
_BODY_REASON_PREFIXES = (
    "hook:", "cpred-leaf:", "native-trait-contract:",
    "param-native-trait-contract:", "gen-internal-trait-contract:",
    "trait-contract-opaque:", "interface-contract-unregistered:",
    "interface-verify-opaque:", "interface-membership-conditional:",
    "attribute-default-opaque:", "static-effect-parameters-opaque:",
    "parameter-default-opaque:", "parameter-hook:",
)


def _exactness(schema: dict) -> dict:
    if schema.get("exactness"):
        return schema["exactness"]
    reasons = schema.get("reasons", [])
    return {
        "declaration": "exact" if all(
            r.startswith(_BODY_REASON_PREFIXES) for r in reasons)
        else "inexact",
        "body": "modeled" if not any(
            r.startswith(_BODY_REASON_PREFIXES) for r in reasons)
        else "unmodeled",
    }


# Mirror of Essence.bodyReasonBlocksWf: the enumerated non-WF
# scope (Essence.nonWfBodyReasons plus the attribute-default
# prefix) does not block WF acceptance; every other body reason
# blocks, fail-closed.
_NON_WF_BODY_REASONS = frozenset({
    "hook:hasFolder", "hook:hasFoldMethod", "hook:hasCanonicalizer",
    "hook:hasCanonicalizeMethod", "hook:hasCustomAssemblyFormat",
    "hook:assemblyFormat-custom",
    "hook:extraClassDeclaration:audited-nonwf",
    "hook:extraClassDefinition:audited-nonwf",
    "trait-contract-opaque:RecursiveMemoryEffects",
    "trait-contract-opaque:RecursivelySpeculatableImplTrait",
    "interface-contract-unregistered:PromotableRegionOpInterface",
    "interface-contract-unregistered:PromotableMemOpInterface",
    "interface-contract-unregistered:DestructurableAccessorOpInterface",
    "interface-contract-unregistered:AffineMapAccessInterface",
    "interface-contract-unregistered:AffineReadOpInterface",
    "interface-contract-unregistered:VectorUnrollOpInterface",
    "interface-contract-unregistered:InferIntDivisibilityOpInterface",
    "interface-contract-unregistered:InferIntRangeInterface",
    "interface-contract-unregistered:ReifyRankedShapedTypeOpInterface",
    "interface-membership-conditional:SymbolOpInterface",
})


def _body_blocks_wf(schema: dict) -> bool:
    exactness = schema.get("exactness") or {}
    if "bodyBlocksWf" in exactness:
        return bool(exactness["bodyBlocksWf"])
    body = exactness.get("bodyReasons")
    if body is None:
        body = [r for r in schema.get("reasons", [])
                if r.startswith(_BODY_REASON_PREFIXES)]
    return any(r not in _NON_WF_BODY_REASONS
               and not r.startswith("attribute-default-opaque:")
               for r in body)


def select_declarations(declarations: list[dict] | None,
                        raws: list[dict | None]) -> dict:
    """Declarations for the operations the raw graphs actually use,
    plus the container. Identical duplicate identities deduplicate;
    conflicting duplicates are excluded and named, so the kernel sees
    a missing declaration rather than an arbitrary choice."""
    needed: set[str] = set()
    for raw in raws:
        if raw is not None:
            needed |= _op_identities(raw)
    by_identity: dict[str, dict] = {}
    conflicts: set[str] = set()
    for schema in declarations or []:
        if not schema.get("dialect"):
            continue
        identity = f"{schema['dialect']}.{schema['mnemonic']}"
        if identity not in needed:
            continue
        if identity in by_identity:
            # The same declaration reached through several include
            # paths differs only in provenance; that is one
            # declaration, not a conflict. Any other difference is.
            def canonical(entry):
                return {k: v for k, v in entry.items()
                        if k != "provenance"}
            if canonical(by_identity[identity]) != canonical(schema):
                conflicts.add(identity)
            continue
        by_identity[identity] = schema
    supplied = [by_identity[i] for i in sorted(by_identity)
                if i not in conflicts]
    return {
        "supplied": supplied,
        "suppliedIdentities": [f"{s['dialect']}.{s['mnemonic']}"
                               for s in supplied],
        "conflictingIdentities": sorted(conflicts),
        "missingIdentities": sorted(needed - set(by_identity)),
        "notExactIdentities": sorted(
            f"{s['dialect']}.{s['mnemonic']}" for s in supplied
            if s.get("classification") != "exact"),
        "declarationInexactIdentities": sorted(
            f"{s['dialect']}.{s['mnemonic']}" for s in supplied
            if _exactness(s)["declaration"] != "exact"),
        "bodyNotModeledIdentities": sorted(
            f"{s['dialect']}.{s['mnemonic']}" for s in supplied
            if _exactness(s)["body"] != "modeled"),
        "wfBodyNotModeledIdentities": sorted(
            f"{s['dialect']}.{s['mnemonic']}" for s in supplied
            if _body_blocks_wf(s)),
        "nonWfBodyNotModeledIdentities": sorted(
            f"{s['dialect']}.{s['mnemonic']}" for s in supplied
            if _exactness(s)["body"] != "modeled"
            and not _body_blocks_wf(s)),
    }


def kernel_verdicts(raws: list[dict | None],
                    declarations: list[dict] | None = None,
                    failures: list[str | None] | None = None
                    ) -> list[dict]:
    """Essence verdict and named exchange unknowns per raw region,
    computed by the kernel under a declaration context assembled from
    the supplied interpreted declarations. `None` (unimportable
    module) is `unknown` with the exchange failure named; no graph was
    elaborated."""
    present = [(i, r) for i, r in enumerate(raws) if r is not None]
    results: list[dict] = [
        {"essence": "unknown", "declarationEssence": "unknown",
         "exchangeUnknowns": [(failures[i] if failures and failures[i]
                               else "unimportable")]}
        for i, _ in enumerate(raws)]
    if not present:
        return results
    selection = select_declarations(declarations, raws)
    raw_decls = _lean_list([lean_raw_decl(d)
                            for d in selection["supplied"]])
    lines = ["import Essence.Exchange", "open Essence",
             f"def exchangeContext : DeclarationContext := "
             f"declarationContextOf coreTraitRegistry "
             f"coreInterfaceRegistry ({raw_decls} : List RawOpDecl)"]
    for i, raw in present:
        lines.append(
            f"#eval (Exchange.verdict exchangeContext "
            f"(fun _ => .unknown) 64 "
            f"(exchangeContext.traitVerdict ⟨\"builtin\", \"module\"⟩ "
            f"WellFormed.noTerminatorTraitId) "
            f"({lean_raw(raw)} : Exchange.RawRegion), "
            f"Exchange.declarationVerdict exchangeContext "
            f"(fun _ => .unknown) 64 "
            f"(exchangeContext.traitVerdict ⟨\"builtin\", \"module\"⟩ "
            f"WellFormed.noTerminatorTraitId) "
            f"({lean_raw(raw)} : Exchange.RawRegion), "
            f"(Exchange.elaborateGraph exchangeContext "
            f"({lean_raw(raw)} : Exchange.RawRegion)).2)")
    env = dict(os.environ)
    env["PATH"] = f"{Path.home()}/.elan/bin:" + env.get("PATH", "")
    with tempfile.NamedTemporaryFile(
            "w", suffix=".lean", delete=False) as handle:
        handle.write("\n".join(lines) + "\n")
        path = handle.name
    try:
        proc = subprocess.run(
            ["lake", "env", "lean", path], cwd=REPO, env=env,
            capture_output=True, text=True, timeout=600)
    finally:
        os.unlink(path)
    if proc.returncode != 0:
        raise RuntimeError(
            "kernel verdict computation failed: "
            f"exit {proc.returncode} "
            f"stderr {proc.stderr[-2000:]} "
            f"stdout {proc.stdout[-2000:]}")
    verdicts = re.findall(
        r"\(Essence\.Verdict\.(\w+),\s*Essence\.Verdict\.(\w+),"
        r"\s*\[(.*?)\]\)", proc.stdout, re.DOTALL)
    if len(verdicts) != len(present):
        raise RuntimeError(
            f"kernel verdict output unparseable: {proc.stdout[-2000:]}")
    for (i, _), (verdict, declaration_verdict, unknowns) in zip(
            present, verdicts):
        names = re.findall(
            r"Essence\.Exchange\.Unknown\.(\w+)(?:\s+\"([^\"]*)\")?",
            unknowns)
        results[i] = {
            "essence": verdict,
            "declarationEssence": declaration_verdict,
            "exchangeUnknowns": [
                f"{kind}:{site}" if site else kind
                for kind, site in names],
        }
    return results


def main(argv: list[str]) -> int:
    if len(argv) < 2:
        print(__doc__, file=sys.stderr)
        return 2
    raw = import_module(Path(argv[1]).read_text())
    print(json.dumps({"raw": raw,
                      "kernel": kernel_verdicts([raw])[0]},
                     indent=1, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
