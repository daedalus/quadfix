"""Tests for rod_cutting: best revenue of a rod cut into priced pieces."""

from __future__ import annotations

import argparse
import random

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "rod_cutting"
SOURCE_RECURSIVE = (
    "def cut_rod(prices, n):\n"
    "    if n == 0:\n"
    "        return 0\n"
    "    best = 0\n"
    "    for cut in range(1, n + 1):\n"
    "        best = max(best, prices[cut - 1] + cut_rod(prices, n - cut))\n"
    "    return best\n"
)
SOURCE_MEMO = (
    "def cut_rod(prices, n):\n"
    "    cache = {0: 0}\n"
    "\n"
    "    def best(k):\n"
    "        if k in cache:\n"
    "            return cache[k]\n"
    "        cache[k] = max(best(k - cut) + prices[cut - 1] for cut in range(1, k + 1))\n"
    "        return cache[k]\n"
    "\n"
    "    return best(n)\n"
)
SOURCE_TABLE = (
    "def cut_rod(prices, n):\n"
    "    best = [0] * (n + 1)\n"
    "    for total in range(1, n + 1):\n"
    "        best[total] = max(best[total - k] + prices[k - 1] for k in range(1, total + 1))\n"
    "    return best[n]\n"
)
SURFACE = {"recursive": SOURCE_RECURSIVE, "memo": SOURCE_MEMO, "table": SOURCE_TABLE}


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


def namespace_of(source):
    namespace = {}
    exec(compile(source, "t.py", "exec"), namespace)  # noqa: S102
    return namespace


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
@pytest.mark.parametrize(
    "prices, n, expected",
    [
        ([], 0, 0),  # the empty rod sells for nothing
        ([1], 1, 1),
        ([5], 1, 5),
        ([1, 5, 8, 9], 4, 10),  # two pieces of 2: 5 + 5; the uncut rod is 9
        ([1, 5, 8, 9, 10, 17, 17, 20], 8, 22),  # CLRS: 2 + 6 = 5 + 17
        ([3, 5, 8, 9], 4, 12),  # 1 + 3: 3 + 8; beats 2 + 2 (10) and the whole rod (9)
        ([1, 1, 1, 1], 4, 4),  # any cutting gives the same
        ([1, 3], 2, 3),  # one piece of 2 beats two of 1
    ],
)
def test_oracle_values_by_hand(prices, n, expected):
    assert acl.oracle_rod_cutting(prices, n) == expected


def test_oracle_matches_compositions():
    # independent reference: max over every composition of n
    def compositions(n):
        if n == 0:
            yield ()
        for k in range(1, n + 1):
            for rest in compositions(n - k):
                yield (k,) + rest

    rng = random.Random(3)
    for _ in range(150):
        n = rng.randint(0, 9)
        prices = [rng.randint(1, 9) for _ in range(n)]
        best = max(sum(prices[p - 1] for p in comp) for comp in compositions(n))
        assert acl.oracle_rod_cutting(prices, n) == best, (prices, n)


# -- edge cases (Rule 29): empty rod, single piece, bools --------------------
@pytest.mark.parametrize(
    "prices, n, expected",
    [
        ([], 0, 0),
        ([2], 1, 2),
        ([1, 1], 2, 2),
        ([True, True], 2, 2),  # True == 1
    ],
)
def test_edge_cases(prices, n, expected):
    for name in impls(False):
        assert acl.run_safe(lib(name), (prices, n)) == ("ok", expected), (name, prices, n)


# -- falsification: the decoy is kept for a minimal counterexample -----------
def test_decoy_fails_on_its_counterexample():
    # never cut: [1, 5, 8, 9], n = 4 sells the whole rod at 9, not 10
    assert lib("rod_cutting_uncut_decoy")([1, 5, 8, 9], 4) == 9
    assert acl.oracle_rod_cutting([1, 5, 8, 9], 4) == 10


# -- wiring: --run identifies every user form ---------------------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    fn = next(f for f in report["functions"] if f["name"] == "cut_rod")
    assert fn["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_recursion_to_the_dp(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE_RECURSIVE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library rod_cutting_dp"
    namespace = namespace_of(out.read_text())
    assert namespace["cut_rod"]([1, 5, 8, 9], 4) == 10
    assert namespace["cut_rod"]([1, 5, 8, 9, 10, 17, 17, 20], 8) == 22
    assert namespace["cut_rod"]([], 0) == 0


# -- growth: recomputing every prefix is cubic in lines, the DP quadratic ------
def test_growth_slow_cubic_fast_quadratic():
    spec = acl.SPECS[SPEC]
    slow = measure_growth(lib("rod_cutting_recompute"), spec, [50, 100, 200, 400])
    fast = measure_growth(lib("rod_cutting_dp"), spec, [50, 100, 200, 400])
    assert slow.slope > 2.5
    assert fast.label == "~n^2"
    assert slow.slope - fast.slope > 0.5  # the ranking winner is decisive


# -- adversarial: every target length at every price shape --------------------
@pytest.mark.parametrize("n", range(0, 9))
def test_every_length_at_every_price_shape(n):
    rng = random.Random(n)
    for _ in range(25):
        length = rng.randint(0, 10)
        prices = [rng.randint(1, 9) for _ in range(length)]
        target = rng.randint(0, length)
        expected = acl.oracle_rod_cutting(prices, target)
        for name in impls(False):
            assert lib(name)(list(prices), target) == expected, (name, prices, target)
