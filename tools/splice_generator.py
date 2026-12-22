#!/usr/bin/env python3
"""Stage: statement-splice candidate generator.

For each spec, splices one statement of its fast library impl into its slow
impl (the fast impl's parameters renamed to the slow one's), keeps the hybrids
that still pass the spec oracle, and measures their growth. An accepted ~n
hybrid is a verified linear replacement the library did not contain; an
accepted ~n^2 one is a correct but still slow variant. A splice respects field
types (a statement lands in a statement list), so every hybrid parses - unlike
inverting or re-rooting a tree.

Usage:
    python3 splice_generator.py [--specs a,b,c] [--cap N] [--quiet]
"""

import argparse
import ast
import sys
import time
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]

CAP = 8  # splice attempts per spec
SIZES = [10, 20, 40]  # growth sizes: enough to separate ~n from ~n^2, cheap
VERIFY_SECONDS = 1.0  # a spliced statement can loop forever

sys.path.insert(0, str(REPO_ROOT / "src"))

from quadfix.common import load  # noqa: E402
from quadfix.growth import measure_growth  # noqa: E402
from quadfix.library import LIBRARY_SOURCES  # noqa: E402
from quadfix.specs import SPECS  # noqa: E402
from quadfix.targets import BudgetExceeded, wall_clock  # noqa: E402


def nondecoy(spec_name):
    return [(n, s) for n, sn, d, s in LIBRARY_SOURCES if sn == spec_name and not d]


def slots(tree):
    """(container, index) for every statement slot inside the function, in walk order."""
    # quadfix false positive: reports O(n^2), but ast.walk visits each node once and each statement
    # list is one node's field: linear in the tree.
    fn = next(n for n in ast.walk(tree) if isinstance(n, ast.FunctionDef))
    out = []
    for node in ast.walk(fn):
        for field in node._fields:
            value = getattr(node, field, None)
            if isinstance(value, list) and value and all(isinstance(s, ast.stmt) for s in value):
                out.extend((value, i) for i in range(len(value)))
    return out


def rename_params(stmt, fast_fn, slow_fn):
    mapping = {
        f.arg: s.arg
        for f, s in zip(fast_fn.args.args, slow_fn.args.args, strict=True)
        if f.arg != s.arg
    }

    class Rename(ast.NodeTransformer):
        def visit_Name(self, node):
            node.id = mapping.get(node.id, node.id)
            return node

    return Rename().visit(stmt)


def splice(slow_src, fast_src, slow_slot, fast_slot):
    """The slow source with one statement replaced, or None if the slot is empty."""
    slow_fn = next(n for n in ast.parse(slow_src).body if isinstance(n, ast.FunctionDef))
    fast_fn = next(n for n in ast.parse(fast_src).body if isinstance(n, ast.FunctionDef))
    tree = ast.parse(slow_src)
    container, index = slots(tree)[slow_slot]
    fast_tree = ast.parse(fast_src)
    fast_container, fast_index = slots(fast_tree)[fast_slot]
    container[index] = rename_params(fast_container[fast_index], fast_fn, slow_fn)
    ast.fix_missing_locations(tree)
    return ast.unparse(tree)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--specs", default=None, help="comma-separated spec names (default: all)")
    ap.add_argument("--cap", type=int, default=CAP, help="splice attempts per spec")
    ap.add_argument("--quiet", action="store_true", help="only print the totals")
    A = ap.parse_args()

    names = A.specs.split(",") if A.specs else list(SPECS)
    unknown = [n for n in names if n not in SPECS]
    if unknown:
        sys.exit(f"splice_generator: unknown specs: {', '.join(unknown)}")

    # quadfix false positive: reports O(n*A.cap): specs times the --cap attempt budget, by design; each
    # attempt runs under a wall-clock budget.
    rows = []
    start = time.perf_counter()
    for name in names:
        spec = SPECS[name]
        impls = nondecoy(name)
        if len(impls) < 2:
            continue
        slow_name, slow_src = impls[0]
        fast_name, fast_src = impls[-1]
        slow_tree = ast.parse(slow_src)
        slow_dump = ast.dump(slow_tree, include_attributes=False)
        slow_n = len(slots(slow_tree))
        fast_n = len(slots(ast.parse(fast_src)))
        seen = set()
        slow_label = measure_growth(load(slow_src, f"splice:{slow_name}"), spec, SIZES).label
        for attempt in range(A.cap):
            try:
                src = splice(slow_src, fast_src, attempt % slow_n, (attempt * 3) % fast_n)
                fn = load(src, f"splice:{name}:{attempt}")
            except (SyntaxError, ValueError, NameError):
                continue
            dump = ast.dump(ast.parse(src), include_attributes=False)
            if dump == slow_dump or dump in seen:
                continue
            seen.add(dump)
            try:
                with wall_clock(VERIFY_SECONDS):
                    cex, _checked = spec.verify(fn)
            except BudgetExceeded:
                continue
            if cex is not None:
                continue
            growth = measure_growth(fn, spec, SIZES)
            rows.append(
                {
                    "spec": name,
                    "slow": slow_name,
                    "fast": fast_name,
                    "slow_growth": slow_label,
                    "growth": growth.label,
                    "slope": round(growth.slope, 2),
                }
            )

    seconds = time.perf_counter() - start
    linear = [r for r in rows if r["growth"] == "~n" and r["slow_growth"] != "~n"]
    if not A.quiet:
        for r in rows:
            print(
                f"{r['spec']:30s} {r['slow']:30s} -> {r['fast']:30s}"
                f" {r['slow_growth']:7s} -> {r['growth']:7s} (slope {r['slope']})"
            )
    print(
        f"splice_generator: {len(rows)} accepted hybrids,"
        f" {len(linear)} of them ~n from a non-~n slow impl, in {seconds:.1f}s"
    )


if __name__ == "__main__":
    main()
