#!/usr/bin/env python3
"""Stage: mutant audit of the spec oracles.

Every fast library implementation is mutated three ways at its first eligible
node (mirror a binary operator, negate an if test, flip a comparison). Each
mutant runs on fresh inputs from the spec's own random generator, under a line
and wall-clock budget. A mutant that differs from the oracle on an input the
oracle never checked is an escape: the case set has a blind spot (in-domain
witness) or the mutant is a decoy candidate. A killed mutant is the oracle
doing its job on its own cases.

Usage:
    python3 mutant_audit.py [--seed N] [--specs a,b,c] [--out FILE] [--quiet]
"""

import argparse
import ast
import json
import random
import sys
import time
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]

LINE_BUDGET = 20_000  # executed lines for one call into an impl or a mutant
CALL_SECONDS = 0.3  # wall-clock backstop for one such call
VERIFY_SECONDS = 1.0  # wall clock for the oracle's whole case set
INPUT_CAP = 40  # fresh random inputs per spec

# one-node mutations: each assumes a symmetry that only sometimes holds
FLIP = {
    ast.Eq: ast.NotEq,
    ast.NotEq: ast.Eq,
    ast.Lt: ast.GtE,
    ast.LtE: ast.Gt,
    ast.Gt: ast.LtE,
    ast.GtE: ast.Lt,
    ast.In: ast.NotIn,
    ast.NotIn: ast.In,
    ast.Is: ast.IsNot,
    ast.IsNot: ast.Is,
}
KINDS = (
    "mirror_binop",
    "negate_if",
    "flip_compare",
    "off_by_one",
    "swap_statements",
    "flip_return",
)

# one step toward the neighbouring comparison: the classic off-by-one
SHIFT = {ast.Lt: ast.LtE, ast.LtE: ast.Lt, ast.Gt: ast.GtE, ast.GtE: ast.Gt}

sys.path.insert(0, str(REPO_ROOT / "src"))

from quadfix.common import load, same_behaviour  # noqa: E402
from quadfix.library import LIBRARY_SOURCES  # noqa: E402
from quadfix.specs import SPECS  # noqa: E402
from quadfix.targets import BudgetExceeded, trace_run, wall_clock  # noqa: E402


def _mirror_binop(tree):
    node = next((n for n in ast.walk(tree) if isinstance(n, ast.BinOp)), None)
    if node is None:
        return False
    node.left, node.right = node.right, node.left
    return True


def _negate_if(tree):
    node = next((n for n in ast.walk(tree) if isinstance(n, ast.If)), None)
    if node is None:
        return False
    node.test = ast.UnaryOp(op=ast.Not(), operand=node.test)
    return True


def _flip_compare(tree):
    node = next((n for n in ast.walk(tree) if isinstance(n, ast.Compare)), None)
    if node is None or type(node.ops[0]) not in FLIP:
        return False
    node.ops[0] = FLIP[type(node.ops[0])]()
    return True


def _off_by_one(tree):
    node = next(
        (n for n in ast.walk(tree) if isinstance(n, ast.Compare) and type(n.ops[0]) in SHIFT),
        None,
    )
    if node is None:
        return False
    node.ops[0] = SHIFT[type(node.ops[0])]()
    return True


def _swap_statements(tree):
    # quadfix false positive: reports O(n*tree), but next() stops at the first statement block and
    # each list field is checked once: one walk of the tree.
    block = next(
        (
            getattr(n, f)
            for n in ast.walk(tree)
            for f in n._fields
            if isinstance(getattr(n, f, None), list)
            and len(getattr(n, f)) >= 2
            and all(isinstance(s, ast.stmt) for s in getattr(n, f))
        ),
        None,
    )
    if block is None:
        return False
    block[0], block[1] = block[1], block[0]
    return True


def _flip_return(tree):
    node = next(
        (
            n
            for n in ast.walk(tree)
            if isinstance(n, ast.Return)
            and isinstance(n.value, ast.Constant)
            and isinstance(n.value.value, bool)
        ),
        None,
    )
    if node is None:
        return False
    node.value.value = not node.value.value
    return True


MUTATORS = {
    "mirror_binop": _mirror_binop,
    "negate_if": _negate_if,
    "flip_compare": _flip_compare,
    "off_by_one": _off_by_one,
    "swap_statements": _swap_statements,
    "flip_return": _flip_return,
}


def make_mutant(src, kind):
    """Apply one mutation at the first eligible node, or None if there is none."""
    tree = ast.parse(src)
    if not MUTATORS[kind](tree):
        return None
    ast.fix_missing_locations(tree)
    return ast.unparse(tree)


def behaviour(fn, args):
    """Return value or exception name, under the line and wall-clock budget."""
    result, _lines = trace_run(fn, args, budget=LINE_BUDGET, seconds=CALL_SECONDS)
    return result


def fresh_inputs(spec, seed):
    """New draws from the spec's random generator: in-domain by construction.

    _random is private because cases() only exposes the cached draw (seed 1234);
    reusing that draw would make the audit circular.
    """
    try:
        return list(spec._random(random.Random(seed)))[:INPUT_CAP]
    except Exception:  # a generator may raise on a pathological draw
        return []


def witness(spec, original, mutant, inputs):
    """First input where the unmutated impl matches the oracle and the mutant does not."""
    for args in inputs:
        want = behaviour(spec.oracle, args)
        if want[0] != "ok" or not same_behaviour(behaviour(original, args), want):
            continue
        if not same_behaviour(behaviour(mutant, args), want):
            return args
    return None


def judge(spec, mutant):
    """killed: the oracle rejects it; escaped: it accepts; unjudged: too slow."""
    try:
        with wall_clock(VERIFY_SECONDS):
            cex, _checked = spec.verify(mutant)
    except BudgetExceeded:
        return "unjudged"
    return "killed" if cex is not None else "escaped"


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--seed", type=int, default=0, help="seed of the fresh random inputs")
    ap.add_argument("--specs", default=None, help="comma-separated spec names (default: all)")
    ap.add_argument("--out", default=None, help="also write the escapes as JSON")
    ap.add_argument("--quiet", action="store_true", help="only print the totals")
    A = ap.parse_args()

    names = A.specs.split(",") if A.specs else list(SPECS)
    unknown = [n for n in names if n not in SPECS]
    if unknown:
        sys.exit(f"mutant_audit: unknown specs: {', '.join(unknown)}")

    # quadfix false positive: reports O(n^3) for specs x library sources x mutant kinds; the sources
    # scan per spec is a few hundred thousand string compares, and the cost is the budgeted mutant runs,
    # one per impl x kind.
    totals = {"impls": 0, "mutants": 0, "witnessed": 0, "killed": 0, "escaped": 0, "unjudged": 0}
    escapes = []
    start = time.perf_counter()
    for name in names:
        spec = SPECS[name]
        inputs = fresh_inputs(spec, A.seed)
        for impl, spec_name, decoy, src in LIBRARY_SOURCES:
            if spec_name != name or decoy:
                continue
            totals["impls"] += 1
            original = load(src, f"audit:{impl}")
            for kind in KINDS:
                mutant_src = make_mutant(src, kind)
                if mutant_src is None:
                    continue
                totals["mutants"] += 1
                mutant = load(mutant_src, f"audit:{impl}:{kind}")
                found = witness(spec, original, mutant, inputs)
                if found is None:
                    continue
                totals["witnessed"] += 1
                verdict = judge(spec, mutant)
                totals[verdict] += 1
                if verdict == "escaped":
                    escapes.append(
                        {"spec": name, "impl": impl, "kind": kind, "witness": repr(found)}
                    )

    seconds = time.perf_counter() - start
    if not A.quiet:
        for entry in escapes:
            print(
                f"escaped  {entry['spec']:30s} {entry['impl']:30s}"
                f" {entry['kind']:14s} {entry['witness']}"
            )
    print(
        f"mutant_audit: {totals['impls']} impls, {totals['mutants']} mutants,"
        f" {totals['witnessed']} witnessed, {totals['killed']} killed,"
        f" {totals['escaped']} escaped, {totals['unjudged']} unjudged"
        f" in {seconds:.1f}s"
    )
    if A.out:
        Path(A.out).write_text(json.dumps(escapes, indent=2) + "\n")


if __name__ == "__main__":
    main()
