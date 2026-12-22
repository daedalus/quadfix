"""Tests for the milp problem: binary MILP optimum over general integer rows."""

from __future__ import annotations

import argparse
import copy
import random

import pytest

import quadfix.acl as acl

SPEC = "milp"
ORACLE = acl.oracle_milp
SLOW = "milp_enum"
FAST = "milp_bnb"
# decoy -> (counterexample args, what it returns, the true optimum)
DECOYS = {
    # SOME row holds instead of every row
    "milp_anyrow_decoy": (([], [], []), None, 0),
    # a negated phase-1 row keeps its right-hand side
    "milp_sign_decoy": (([], [[]], [-1]), 0, None),
    # the bound leaves out the value already fixed at the node
    "milp_nofixed_decoy": (([-2, 1], [[-2, -2], [-1, 2]], [-1, 1]), -2, -1),
}


def lib(name):
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)
    return acl.load(src, f"test:{name}")


def source(name):
    return next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)


def impls(decoy):
    return [n for n, s, d, _src in acl.LIBRARY_SOURCES if s == SPEC and d == decoy]


def call(name, args):
    return lib(name)(*copy.deepcopy(args))


def same(got, want):
    return repr(got) == repr(want)


def opts(**kw):
    base = dict(
        function=None,
        run=True,
        rewrite=None,
        input_gen=None,
        sizes=[32, 64],
        time_sizes=[32, 64],
        budget=3_000_000,
    )
    base.update(kw)
    return argparse.Namespace(**base)


# -- control first: the oracle against itself must pass (Rule 19) -----------
def test_oracle_passes_its_own_spec():
    cex, checked = acl.SPECS[SPEC].verify(acl.SPECS[SPEC].oracle)
    assert cex is None and checked >= 1


def test_library_passes_and_decoys_fail():
    assert impls(False) and impls(True)
    for name in impls(False):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is None, name
    for name in impls(True):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is not None, name


# -- oracle by hand, from the definition -------------------------------------
HAND = [
    (([2, 2], [[2, 2]], [2]), 2),  # one item fits, the relaxation's 2 is exact
    (([2, 2], [[2, 2]], [3]), 2),  # the relaxation's 3 is not integral
    (([1, 2], [[1, 1]], [1]), 2),  # the best single item
    (([-1, -1], [[1, 1]], [1]), 0),  # negative values: take nothing
    (([3, 2, 1], [[1, 1, 1]], [2]), 5),  # the two best fitting together
    (([5], [[-1]], [-1]), 5),  # a negative row is satisfiable at x = 1
    (([], [], []), 0),  # no variables, no rows: the empty assignment
    (([], [[]], [-1]), None),  # no variables, one impossible row
    (([1], [[2]], [1]), 0),  # the item alone does not fit
    (([1, 2], [[1, 0], [0, 1]], [1, 1]), 3),  # independent rows
]


@pytest.mark.parametrize("args, expected", HAND)
def test_oracle_values_by_hand(args, expected):
    assert ORACLE(*copy.deepcopy(args)) == expected


# -- edge cases (Rule 29) ----------------------------------------------------
EDGE = [
    ([], [], []),
    ([], [[]], [0]),
    ([], [[]], [-1]),
    ([True], [[True]], [True]),  # bool is an int
    ([1], [[1], [1]], [0]),  # extra rows past b are ignored (zip)
    ([1, 1], [[1]], [2]),  # a short row ignores the columns past it
    ([1, 1], [[1, 1, 1]], [1]),  # a long row ignores the columns past x
    ([0], [[0]], [0]),
    ([0], [[0]], [-1]),  # 0 <= -1 is false
    ([-5], [[0]], [0]),  # negative objective, nothing to take
]


@pytest.mark.parametrize("args", EDGE)
def test_edge_cases_match_oracle(args):
    expected = ORACLE(*copy.deepcopy(args))
    for name in impls(False):
        assert same(call(name, args), expected), (name, args)


# -- falsification: each decoy is kept for a minimal counterexample ------------
@pytest.mark.parametrize("name", DECOYS)
def test_decoys_fail_on_their_counterexample(name):
    args, wrong, right = DECOYS[name]
    assert ORACLE(*copy.deepcopy(args)) == right
    assert call(name, args) == wrong


# -- adversarial: wide rows, all zero coefficients, huge sides, many rows ----
def adversarial_cases():
    n = 12
    return [
        ([1] * n, [[1] * n], [n // 2]),  # tight budget
        ([2, 1], [[0, 0]], [0]),  # no constraint at all
        ([-1] * n, [[-1] * n], [-n]),  # all-ones is feasible
        ([1] * n, [[1] * n] * n, [1] * n),  # n identical rows
        ([3, -2], [[1, -1], [-1, 1]], [0, 0]),  # x0 = x1
        ([1, 1, 1], [[0, 0, 0]], [-5]),  # an impossible empty row
    ]


def test_adversarial_shapes():
    for args in adversarial_cases():
        expected = ORACLE(*copy.deepcopy(args))
        for name in impls(False):
            assert same(call(name, args), expected), (name, repr(args)[:60])


# -- fallback: inputs the exact path does not take must behave like the scan ----
FALLBACK = [
    ([1.5], [[1.0]], [2]),
    ([1], [[1.5]], [2]),
    ([1], [[1]], [2.5]),
    ([float("nan")], [[1]], [2]),
    (["a"], [[1]], [2]),
    ([1], [["b"]], [2]),
    ([1], [[1]], ["c"]),
    ([True, 2.5], [[1, 1]], [2]),
]


@pytest.mark.parametrize("args", FALLBACK)
def test_inexact_inputs_behave_like_the_scan(args):
    got = acl.run_safe(lib(FAST), copy.deepcopy(args))
    want = acl.run_safe(lib(SLOW), copy.deepcopy(args))
    assert same(got, want), (args, got, want)


# -- growth: the reference enumerates, branch and bound prunes ---------------
def test_growth_slow_costs_more_and_grows_faster():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib(SLOW), spec, [50, 100, 200])
    fast = acl.measure_growth(lib(FAST), spec, [50, 100, 200])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope


# -- a surface form (recursive instead of the mask loop) is still identified ---
SURFACE = (
    "def solve(c, A, b):\n"
    "    rows = list(zip(A, b))\n"
    "    best = None\n"
    "    x = [0] * len(c)\n"
    "\n"
    "    def walk(j, value):\n"
    "        nonlocal best\n"
    "        if j == len(c):\n"
    "            if all(sum(a * v for a, v in zip(row, x)) <= bi for row, bi in rows):\n"
    "                if best is None or value > best:\n"
    "                    best = value\n"
    "            return\n"
    "        walk(j + 1, value)\n"
    "        x[j] = 1\n"
    "        walk(j + 1, value + c[j])\n"
    "        x[j] = 0\n"
    "\n"
    "    walk(0, 0)\n"
    "    return best\n"
)


def test_surface_form_is_identified():
    report = acl.analyze_program("t.py", SURFACE, opts(run=True))
    assert report["functions"][0]["dynamic"]["identified_as"] == SPEC


# -- wiring: --run identifies the reference and rewrites it to branch and bound --
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    src = source(SLOW).replace(SLOW, "mine")
    report = acl.analyze_program("t.py", src, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == f"library {FAST}"

    namespace = {}
    exec(compile(out.read_text(), "fast", "exec"), namespace)  # noqa: S102
    slow = lib(SLOW)
    for args in acl.SPECS[SPEC].worst(40, random.Random(1)):
        assert namespace["mine"](*args) == slow(*args)
