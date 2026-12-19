"""Tests for prime_partition_count: a coin DP over the primes instead of the recursion."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "prime_partition_count"
SURFACE = (
    "def prime_ways(n):\n"
    "    primes = [p for p in range(2, n + 1) if all(p % d for d in range(2, p))]\n"
    "\n"
    "    def count(rest, i):\n"
    "        if rest == 0:\n"
    "            return 1\n"
    "        if rest < 0 or i == len(primes):\n"
    "            return 0\n"
    "        return count(rest - primes[i], i) + count(rest, i + 1)\n"
    "\n"
    "    return count(n, 0)\n"
)


def reference(n):
    """Every non-increasing list of primes summing to n, built and counted (Rule 27)."""
    primes = [p for p in range(2, n + 1) if all(p % d for d in range(2, p))]
    found = []

    def grow(parts, rest):
        if rest == 0:
            found.append(parts)
        for p in primes:
            if p <= rest and (not parts or p <= parts[-1]):
                grow(parts + [p], rest - p)

    if n >= 0:
        grow([], n)
    return len(found)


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
        sizes=[200, 400, 800],
        time_sizes=[200, 400, 800],
        budget=3_000_000,
    )
    base.update(kw)
    return argparse.Namespace(**base)


# -- control first: the oracle against itself must pass (Rule 19) -----------
def test_control_the_oracle_passes_its_own_spec():
    cex, checked = acl.SPECS[SPEC].verify(acl.SPECS[SPEC].oracle)
    assert cex is None and checked >= 1


def test_library_passes_and_decoys_fail():
    assert impls(False) and impls(True)
    for name in impls(False):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is None, name
    for name in impls(True):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is not None, name


# -- hand values (Rule 27) ---------------------------------------------------
HAND = [
    (-1, 0),
    (0, 1),  # the empty sum
    (1, 0),  # 1 is not prime
    (2, 1),
    (4, 1),  # 2+2
    (5, 2),  # 5, 2+3
    (10, 5),  # Euler 77: 7+3, 5+5, 5+3+2, 3+3+2+2, 2+2+2+2+2
    (11, 6),
]


@pytest.mark.parametrize("n, want", HAND)
def test_values_by_hand(n, want):
    assert acl.SPECS[SPEC].oracle(n) == want
    assert reference(n) == want
    assert lib("pp_coin_dp")(n) == want


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("n", [-5, 0, 1, True, False, 2, 3, 30])
def test_edge_cases_match_oracle(n):
    expected = acl.SPECS[SPEC].oracle(n)
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == ("ok", expected), name


def test_float_takes_the_recursion():
    # outside the spec (ints): range() rejects a float on both sides
    got = acl.run_safe(lib("pp_coin_dp"), (5.0,))
    assert got[0] != "ok" and acl.same_behaviour(got, acl.run_safe(lib("pp_recursive"), (5.0,)))


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoys_fail_on_their_counterexample():
    # 1 counted as a prime
    assert lib("pp_one_decoy")(1) == 1
    assert reference(1) == 0
    # amount outer, primes inner: orderings (2+3 and 3+2)
    assert lib("pp_ordered_decoy")(5) == 3
    assert reference(5) == 2


# -- adversarial: past the recursion's reach --------------------------------
def test_adversarial_large_n():
    assert lib("pp_coin_dp")(71) == 5007  # Euler 77: the first n above 5000 ways
    assert lib("pp_coin_dp")(70) <= 5000
    assert lib("pp_coin_dp")(40) == reference(40)


# -- growth: the recursion walks every partition, the DP n per prime --------
def test_growth_slow_costs_more_and_grows_faster():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("pp_recursive"), spec, [200, 400, 800])
    fast = acl.measure_growth(lib("pp_coin_dp"), spec, [200, 400, 800])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope


# -- wiring: --run identifies the surface form and ranks the DP impl --------
def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library pp_coin_dp"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["prime_ways"](10) == 5
