#!/usr/bin/env python3
"""Derive a CEGIS Sketch from a library impl: its operators and small literals become holes.

Comparison, equality, +/- and max/min operators, and the literals -1, 0, 1 and
None, become holes over their family. Skeleton positions stay fixed: subscript
indices (`stack[-1]`), range arguments, strings and f-strings, `is None`
operands. The original filling must rebuild the impl exactly (the control),
then CEGIS runs the sketch over the specs and reports what it solves, and
which of those SKETCHES already covers.

The output is a proposal: a person reads it, renames the holes, and only then
registers it in SKETCHES (src/quadfix/cegis.py).

Usage:
    python3 tools/sketcher.py IMPL [--specs a,b] [--holes cmp0,lit0] [--cap N] [--emit]
"""

from __future__ import annotations

import argparse
import json
import sys
from enum import Enum
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "src"))

from quadfix.air import ts_function, ts_parse, ts_text, ts_walk  # noqa: E402
from quadfix.cegis import SKETCHES, Sketch, cegis  # noqa: E402
from quadfix.library import LIBRARY_SOURCES  # noqa: E402
from quadfix.specs import SPECS  # noqa: E402

ORDER = ("<", "<=", ">", ">=")
EQUALITY = ("==", "!=")
ARITH = ("+", "-")
AUGMENTED = ("+=", "-=")
MINMAX = ("max", "min")
LITERAL_POOL = ("-1", "0", "1", "None")
SYNTH_NAME = "synth"  # the name every SKETCHES template defines
DEFAULT_CAP = 4096  # candidates per spec; past it, pick holes with --holes
MARK = "\x00"  # splits a marked line into literal text and hole names


class Kind(Enum):
    """Hole family: the name prefix and the choices a hole of it ranges over."""

    CMP = ("cmp", ORDER)
    EQ = ("eq", EQUALITY)
    ARITH = ("arith", ARITH)
    AUG = ("arith", AUGMENTED)
    MINMAX = ("minmax", MINMAX)
    LIT = ("lit", LITERAL_POOL)


def _in_range_call(child, parent) -> bool:
    """`range(len(a) - 1, -1, -1)`: the arguments are the loop's skeleton."""
    if parent.type != "argument_list" or parent.parent is None:
        return False
    fn = parent.parent.child_by_field_name("function")
    return fn is not None and ts_text(fn) == "range"


def _is_operand(node, parent) -> bool:
    """`x is None`: a literal compared by identity is part of the test, not a value."""
    is_test = any(c.type in ("is", "is not") for c in parent.children)
    return is_test and node.type in ("none", "integer")


def _fixed(node) -> bool:
    """True when node sits in a skeleton position: a string, a subscript
    index, a range argument, or the operand of `is` / `is not`."""
    child, parent = node, node.parent
    while parent is not None and parent.type != "function_definition":
        if parent.type == "string" or _in_range_call(child, parent):
            return True
        if parent.type == "subscript" and child.start_byte > parent.start_byte:
            return True
        if parent.type == "comparison_operator" and _is_operand(node, parent):
            return True
        child, parent = parent, parent.parent
    return False


def _literal(node) -> Kind | None:
    """-1 (a unary minus over 1), 0, 1 and None; a bare 1 under that minus is
    part of the -1 hole, and True/False never are (1 == True, but not here)."""
    if node.type == "unary_operator":
        arg = node.child_by_field_name("argument")
        return Kind.LIT if arg is not None and arg.type == "integer" else None
    if node.type == "integer" and node.parent.type == "unary_operator":
        return None
    return Kind.LIT if node.type in ("integer", "none") else None


def _hole_kind(node) -> tuple[object, Kind] | None:
    """(the node whose text the hole replaces, its family), or None."""
    if node.type in ORDER:
        return node, Kind.CMP
    if node.type in EQUALITY:
        return node, Kind.EQ
    op = node.child_by_field_name("operator") if node.is_named else None
    if node.type == "binary_operator" and op is not None and op.type in ARITH:
        return op, Kind.ARITH
    if node.type == "augmented_assignment" and op is not None and op.type in AUGMENTED:
        return op, Kind.AUG
    if node.type == "call":
        fn = node.child_by_field_name("function")
        if fn is not None and ts_text(fn) in MINMAX:
            return fn, Kind.MINMAX
    kind = _literal(node)
    return (node, kind) if kind is not None else None


class Sketcher:
    """One impl's tree, its holes in source order, and the sketch they span."""

    def __init__(self, src: str, keep: list[str] | None = None):
        self.src = src.encode()
        self.fn = ts_function(ts_parse(src))
        self.name_node = self.fn.child_by_field_name("name")
        self.holes = self._find_holes()
        if keep is not None:
            kept = set(keep)
            self.holes = {k: v for k, v in self.holes.items() if k in kept}
        # splice spans in source order, sorted once: (start, end, hole name or None for the name)
        spans = [(self.name_node.start_byte, self.name_node.end_byte, None)]
        spans += [(t.start_byte, t.end_byte, k) for k, (t, _kind) in self.holes.items()]
        self.spans = sorted(spans)

    def _find_holes(self) -> dict[str, tuple[object, Kind]]:
        """e.g. nge_stack -> {"lit0": (`-1` node, LIT), "cmp0": (`<=` node, CMP)}."""
        found, seen, counts = [], set(), {}
        for node in ts_walk(self.fn):
            hit = _hole_kind(node)
            if hit is None or _fixed(hit[0]) or (hit[0].start_byte, hit[0].end_byte) in seen:
                continue
            seen.add((hit[0].start_byte, hit[0].end_byte))
            if ts_text(hit[0]) in hit[1].value[1]:
                found.append(hit)
        holes = {}
        for target, kind in sorted(found, key=lambda h: h[0].start_byte):
            prefix = kind.value[0]
            holes[f"{prefix}{counts.get(prefix, 0)}"] = (target, kind)
            counts[prefix] = counts.get(prefix, 0) + 1
        return holes

    def originals(self) -> dict[str, str]:
        return {k: ts_text(target) for k, (target, _kind) in self.holes.items()}

    def candidates(self) -> int:
        total = 1
        for _target, kind in self.holes.values():
            total *= len(kind.value[1])
        return total

    def fill(self, choice: dict[str, str]) -> str:
        """The impl, renamed to synth, with each hole replaced by its choice."""
        # quadfix false positive: reports O(n^2) for the slices in the loop, but they are disjoint
        # and in order: one forward pass, the bytes between spans, then each span's new text.
        pieces, pos = [], 0
        for start, end, key in self.spans:
            pieces += [self.src[pos:start], (SYNTH_NAME if key is None else choice[key]).encode()]
            pos = end
        pieces.append(self.src[pos:])
        return b"".join(pieces).decode()

    def renamed(self) -> str:
        """The impl with only its name changed: the control fill(originals()) must
        match, derived without the hole splice."""
        start, end = self.name_node.start_byte, self.name_node.end_byte
        return (self.src[:start] + SYNTH_NAME.encode() + self.src[end:]).decode()

    def sketch(self, name: str) -> Sketch:
        holes = {k: list(kind.value[1]) for k, (_target, kind) in self.holes.items()}
        return Sketch(name, holes, self.fill)

    def emit(self, name: str) -> str:
        """Source of a `<name>_template(h)` in the style of cegis.py's templates."""
        marked = self.fill({k: f"{MARK}{k}{MARK}" for k in self.holes})
        lines = [_line_literal(line) for line in marked.rstrip("\n").split("\n")]
        body = "".join(f"                {line},\n" for line in lines)
        return (
            f"def {name}_template(h: dict) -> str:\n"
            f'    """Generated by tools/sketcher.py; rename the holes before registering."""\n'
            "    return (\n"
            '        "\\n".join(\n'
            "            [\n"
            f"{body}"
            "            ]\n"
            "        )\n"
            '        + "\\n"\n'
            "    )\n"
        )

    def registry_line(self, name: str) -> str:
        holes = {k: list(kind.value[1]) for k, (_target, kind) in self.holes.items()}
        return f'Sketch("{name}", {json.dumps(holes)}, {name}_template),'


def _line_literal(line: str) -> str:
    """`a {cmp0} b` marked line -> f"a {h['cmp0']} b"; a line without holes
    stays a plain string literal."""
    # quadfix false positive: reports O(n^2) for the slice per part, but each part of the
    # line is sliced once: one pass over the line.
    parts = line.split(MARK)
    if len(parts) == 1:
        return json.dumps(line)
    text = [json.dumps(p)[1:-1].replace("{", "{{").replace("}", "}}") for p in parts[::2]]
    out = [text[0]]
    for hole, literal in zip(parts[1::2], text[1:], strict=True):
        out.append(f"{{h['{hole}']}}{literal}")
    return 'f"' + "".join(out) + '"'


def solve(sketch: Sketch, specs: list[str]) -> dict[str, list[dict]]:
    """Spec -> the hole fillings that pass it; specs it cannot solve are left out."""
    # quadfix false positive: reports O(n^2), and it is specs x candidates, but the candidates
    # are this one sketch's space, capped by --cap.
    found = {}
    for name in specs:
        result = cegis(SPECS[name], [sketch])
        if result.solutions:
            found[name] = [s.holes for s in result.solutions]
    return found


def _covered_by(spec: str) -> list[str]:
    """The registered sketches that already solve spec."""
    return sorted({s.sketch for s in cegis(SPECS[spec], SKETCHES).solutions})


def _parse(argv: list[str] | None) -> argparse.Namespace:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("impl", help="a library [[impl]] name, e.g. nge_stack")
    ap.add_argument("--specs", default=None, help="comma-separated specs (default: all)")
    ap.add_argument("--holes", default=None, help="keep only these holes; fix the rest")
    ap.add_argument("--cap", type=int, default=DEFAULT_CAP, help="max candidates per spec")
    ap.add_argument("--name", default=None, help="sketch name (default: the impl name)")
    ap.add_argument("--emit", action="store_true", help="print the template and registry line")
    return ap.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = _parse(argv)
    sources = {n: s for n, _spec, _decoy, s in LIBRARY_SOURCES}
    if args.impl not in sources:
        print(f"sketcher: unknown impl {args.impl}", file=sys.stderr)
        return 2
    keep = args.holes.split(",") if args.holes else None
    s = Sketcher(sources[args.impl], keep)
    name = args.name or args.impl

    # control: the original filling must rebuild the impl, or the splice is wrong
    if s.fill(s.originals()) != s.renamed():
        print("sketcher: original filling does not rebuild the impl", file=sys.stderr)
        return 1
    unknown = sorted(set(keep or []) - set(s.originals()))
    if unknown:
        print(f"sketcher: unknown holes {unknown}", file=sys.stderr)
        return 1
    if s.candidates() > args.cap:
        print(f"sketcher: {s.candidates()} candidates over the cap {args.cap};", file=sys.stderr)
        print(f"  pick holes with --holes from {sorted(s.originals())}", file=sys.stderr)
        return 1

    print(f"holes: {s.originals()}")
    print(f"candidates: {s.candidates()}")
    specs = args.specs.split(",") if args.specs else list(SPECS)
    for spec, fillings in solve(s.sketch(name), specs).items():
        covered = _covered_by(spec)
        print(f"  {spec}: {fillings} {'covered by ' + ', '.join(covered) if covered else 'NEW'}")
    if args.emit:
        print()
        print(s.emit(name))
        print(s.registry_line(name))
    return 0


if __name__ == "__main__":
    sys.exit(main())
