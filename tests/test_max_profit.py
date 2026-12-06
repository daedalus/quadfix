"""Tests for the max_profit problem: best a[j] - a[i] over i < j, floored at 0."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "max_profit"
NAN = acl.NAN
SOURCE = (
    "def best_trade(prices):\n"
    "    best = 0\n"
    "    for i in range(len(prices)):\n"
    "        for j in range(i + 1, len(prices)):\n"
    "            if prices[j] - prices[i] > best:\n"
    "                best = prices[j] - prices[i]\n"
    "    return best\n"
)


class Off(int):
    """An int whose - is off by one: a running minimum cannot be trusted with it."""

    def __sub__(self, other):
        return Off(int(self) - int(other) + 1)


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
def test_oracle_values_by_hand():
    assert acl.oracle_max_profit([7, 1, 5, 3, 6, 4]) == 5  # buy at 1, sell at 6
    assert acl.oracle_max_profit([7, 6, 4, 3, 1]) == 0  # falling: no trade
    assert acl.oracle_max_profit([]) == 0
    assert acl.oracle_max_profit([9]) == 0
    assert acl.oracle_max_profit([1, 9, 0, 2]) == 8  # the low after the high does not count


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "a",
    [
        [],
        [1],
        [4, 4, 4],
        [3, 2, 1],
        [-5, -1, -3],
        [True, False, True],
        [0.1, 0.2, 0.7],
        [1, NAN, 5],
        [NAN, 1, 2],
        [1, 2**70, -(2**70)],
    ],
)
def test_edge_cases_match_oracle(a):
    expected = acl.oracle_max_profit(list(a))
    for name in impls(False):
        got = acl.run_safe(lib(name), (list(a),))
        assert got[0] == "ok" and (got[1] == expected or got[1] is expected), (name, a)


def test_int_subclass_takes_the_exact_path():
    a = [Off(5), Off(1), Off(4)]
    expected = acl.oracle_max_profit(list(a))
    assert acl.oracle_max_profit(list(a)) == expected  # control
    for name in impls(False):
        assert lib(name)(list(a)) == expected, name


def test_replacements_do_not_mutate_the_input():
    for name in impls(False):
        a = [3, 1, 4, 1, 5]
        lib(name)(a)
        assert a == [3, 1, 4, 1, 5], name


# -- falsification: each decoy is kept for a minimal counterexample ------------
def test_decoys_fail_on_their_counterexample():
    # global max - min: the low comes after the high, so no trade exists
    assert lib("profit_range_decoy")([2, 1]) != acl.oracle_max_profit([2, 1])
    # no floor: a falling list returns a negative number, not 0
    assert lib("profit_nofloor_decoy")([2, 1]) != acl.oracle_max_profit([2, 1])


# -- adversarial: shapes where order or the floor decides ----------------------
@pytest.mark.parametrize("n", [2, 3, 10, 65])
def test_adversarial_shapes(n):
    for a in (list(range(n)), list(range(n, 0, -1)), [1] * n, [i % 2 for i in range(n)]):
        expected = acl.oracle_max_profit(list(a))
        for name in impls(False):
            assert lib(name)(list(a)) == expected, (name, n, a[:4])


# -- wiring: --run identifies it, measures it, rewrites it -----------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"].startswith("library ")
    assert out.exists()


def test_replacement_is_faster_on_a_long_list():
    a = list(range(1500))
    slow, fast = lib("profit_pairs"), lib("profit_running")
    t0 = time.perf_counter()
    expected = slow(list(a))
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(list(a))
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
