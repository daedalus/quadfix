"""Tests for the weighted_sums problem: the weighted prefix sums of two lists."""

from __future__ import annotations

import argparse
import sys
import time

import pytest

import quadfix.acl as acl
from quadfix.common import COMPENSATED_SUM_SINCE

SPEC = "weighted_sums"
# the rescan shape identify() rewrites: sum() of the products per prefix
SOURCE = (
    "def prefix_products(weights, values):\n"
    "    return ["
    "sum(weights[j] * values[j] for j in range(i + 1)) for i in range(len(weights))]\n"
)
# the plain running loop: not the sum() semantics, so a genuinely different
# function on float products (Python 3.12's sum() is compensated)
LOOP_SOURCE = (
    "def prefix_products_loop(weights, values):\n"
    "    out = []\n"
    "    for i in range(len(weights)):\n"
    "        total = 0\n"
    "        for j in range(i + 1):\n"
    "            total += weights[j] * values[j]\n"
    "        out.append(total)\n"
    "    return out\n"
)


# sum() is a plain running total before 3.12: there the unguarded decoy is exact
# and is not loaded (min_python), and the plain loop is the same function
COMPENSATED = sys.version_info >= COMPENSATED_SUM_SINCE
COMPENSATED_SUM = pytest.mark.skipif(
    not COMPENSATED, reason="sum() compensates floats only since 3.12"
)


def lib(name):
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)
    return acl.load(src, f"test:{name}")


def impls(decoy):
    return [n for n, s, d, _src in acl.LIBRARY_SOURCES if s == SPEC and d == decoy]


def opts(**kw):
    base = dict(
        function=None,
        run=True,
        rewrite=None,
        input_gen=None,
        sizes=[50, 100, 200],
        time_sizes=[500, 1000, 2000, 4000],
        budget=3_000_000,
    )
    base.update(kw)
    return argparse.Namespace(**base)


def fresh(args):
    return [list(a) if isinstance(a, list) else a for a in args]


def oracle(*args):
    return acl.oracle_weighted_sums(*fresh(args))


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


# -- oracle by hand, from the definition (Rule 27) ---------------------------
def test_oracle_values_by_hand():
    assert oracle([1, 2], [3, 4]) == [3, 11]  # 3; 3 + 8
    assert oracle([2, 3], [5, 7]) == [10, 31]  # 10; 10 + 21
    assert oracle([], []) == []
    assert oracle([5], [7]) == [35]
    assert oracle([-1, 1], [1, -1]) == [-1, -2]


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "args",
    [
        ([], []),
        ([0], [0]),
        ([7], [3]),
        ([True, True], [True, False]),
        ([-2, 3], [4, -5]),
        ([2**70, 1], [2, 2]),
        ([0, 0, 0], [1, 2, 3]),
    ],
)
def test_edge_cases_match_oracle(args):
    expected = oracle(*args)
    assert oracle(*args) == expected  # control
    for name in impls(False):
        got = acl.run_safe(lib(name), fresh(args))
        assert got == ("ok", expected), (name, args)


def test_extra_values_are_never_read():
    # only j < len(weights) is ever read, as in the definition
    expected = oracle([1, 2], [3, 4, 100])
    for name in impls(False):
        assert acl.run_safe(lib(name), fresh(([1, 2], [3, 4, 100]))) == ("ok", expected), name


def test_shorter_values_raise_for_every_impl():
    # the definition reads values[j] for j <= i: IndexError, impl and oracle alike
    for name in impls(False):
        got = acl.run_safe(lib(name), fresh(([1, 2], [3])))
        assert got == acl.run_safe(acl.SPECS[SPEC].oracle, fresh(([1, 2], [3]))), name
        assert got[0] == "raise"


def test_replacements_do_not_mutate_the_input():
    for name in impls(False):
        args = ([1, 2, 3], [4, 5, 6])
        before = fresh(args)
        lib(name)(*fresh(args))
        assert list(args) == before, name


# -- falsification: each decoy is kept for a minimal counterexample ----------
@pytest.mark.parametrize(
    "decoy, args",
    [
        # the prefix ends one item early: [0], not [1]
        ("weighted_sums_exclusive_decoy", ([1], [1])),
        # 1e16 + 0.1 - 1e16: the running total loses the 0.1, sum() keeps it
        pytest.param(
            "weighted_sums_unguarded_decoy",
            ([1, 1, 1], [1e16, 0.1, -1e16]),
            marks=COMPENSATED_SUM,
        ),
    ],
)
def test_decoys_fail_on_their_counterexample(decoy, args):
    assert acl.run_safe(lib(decoy), fresh(args)) != ("ok", oracle(*args))


@COMPENSATED_SUM
def test_float_products_keep_the_sum_fallback():
    # running: 1e16 + 0.1 loses the 0.1, but sum() keeps it (compensated)
    args = ([1, 1, 1], [1e16, 0.1, -1e16])
    assert lib("weighted_sums_unguarded_decoy")(*fresh(args)) != oracle(*args)
    assert lib("weighted_sums_running")(*fresh(args)) == oracle(*args)


# -- adversarial: shapes where the rescan pays its n^2 -----------------------
@pytest.mark.parametrize("n", [2, 3, 10, 65])
def test_adversarial_shapes(n):
    for args in [
        (list(range(n)), list(range(n))),
        (list(range(n, 0, -1)), list(range(n))),
        ([1] * n, [2] * n),
        ([(-1) ** i for i in range(n)], [i for i in range(n)]),
    ]:
        expected = oracle(*args)
        for name in impls(False):
            assert acl.run_safe(lib(name), fresh(args)) == ("ok", expected), (name, n, args)


# -- growth: the rescan measures quadratic in lines, the running pass linear --
def test_rescan_measures_quadratic():
    g = acl.measure_growth(lib("weighted_sums_rescan"), acl.SPECS[SPEC], [50, 100, 200])
    assert g.label == "~n^2"


def test_running_measures_linear():
    g = acl.measure_growth(lib("weighted_sums_running"), acl.SPECS[SPEC], [50, 100, 200])
    assert g.label == "~n"


# -- surface forms: what identify() accepts and what it must refuse ----------
def test_the_genexp_rescan_is_identified():
    ns = {}
    exec(compile(SOURCE, "surface.py", "exec"), ns)
    assert acl.identify(ns["prefix_products"], 5000)[0] is SPEC


def test_the_plain_loop_matches_only_plain_sum():
    # float products drift from the compensated sum(): honestly a different
    # function, so no rewrite is claimed for it. Before 3.12 sum() is the same
    # running total, so the loop is the same function and is identified.
    ns = {}
    exec(compile(LOOP_SOURCE, "loop.py", "exec"), ns)
    assert (acl.identify(ns["prefix_products_loop"], 5000)[0] is SPEC) is not COMPENSATED


# -- wiring: --run identifies it, measures it, rewrites it --------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library weighted_sums_running"
    assert out.exists()
    ns = {}
    exec(compile(out.read_text(), "fast.py", "exec"), ns)
    for args in [
        ([1, 2, 3], [4, 5, 6]),
        ([], []),
        ([-1, 1], [1, -1]),
    ]:
        assert ns["prefix_products"](*fresh(args)) == oracle(*args)


def test_replacement_is_faster_on_a_long_input():
    args = (list(range(2000)), list(range(2000)))
    slow, fast = lib("weighted_sums_rescan"), lib("weighted_sums_running")
    t0 = time.perf_counter()
    expected = slow(*fresh(args))
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*fresh(args))
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
