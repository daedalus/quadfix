"""Tests for count_larger_perms: multiset ranking instead of every digit permutation."""

from __future__ import annotations

import argparse
import math

import pytest

import quadfix.acl as acl

SPEC = "count_larger_perms"
SURFACE = (
    "def larger_perms(n):\n"
    "    seen = set()\n"
    "    count = 0\n"
    "    for p in itertools.permutations(str(n)):\n"
    "        v = int(''.join(p))\n"
    "        if v > n and v not in seen:\n"
    "            seen.add(v)\n"
    "            count += 1\n"
    "    return count\n"
)


def reference(n):
    """Every integer with the same sorted digits and as many digits, counted (Rule 27)."""
    key = sorted(str(n))
    lo, hi = 10 ** (len(key) - 1), 10 ** len(key)
    return sum(1 for v in range(max(n + 1, lo), hi) if sorted(str(v)) == key)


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
    (0, 0),
    (5, 0),  # one digit: nothing larger
    (12, 1),  # 21
    (21, 0),
    (11, 0),  # all equal
    (101, 1),  # 110; 011 has a leading zero and is smaller
    (112, 2),  # 121, 211: distinct integers, not positions
    (123, 5),
    (321, 0),
    (1000, 0),
    (2021, 4),  # 2102, 2120, 2201, 2210
]


@pytest.mark.parametrize("n, want", HAND)
def test_values_by_hand(n, want):
    assert acl.SPECS[SPEC].oracle(n) == want
    assert reference(n) == want
    assert lib("clp_multiset_rank")(n) == want


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("n", [0, 1, 10, 99, 100, 1010, 98765])
def test_edge_cases_match_oracle(n):
    expected = acl.SPECS[SPEC].oracle(n)
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == ("ok", expected), name


def test_bool_takes_the_scan():
    # outside the spec (n >= 0 int): str(True) is not a digit string, both raise
    assert acl.same_behaviour(
        acl.run_safe(lib("clp_multiset_rank"), (True,)), acl.run_safe(lib("clp_scan"), (True,))
    )


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoys_fail_on_their_counterexample():
    # >= counts n itself
    assert lib("clp_equal_decoy")(0) == 1
    assert reference(0) == 0
    # positions instead of distinct integers: 110 counted twice
    assert lib("clp_positional_decoy")(101) == 2
    assert reference(101) == 1


# -- adversarial: every n below 1200, repeated digits, a long number --------
def test_adversarial_every_small_n_agrees():
    for n in range(1200):
        assert lib("clp_multiset_rank")(n) == reference(n), n


def test_adversarial_long_number_is_not_enumerated():
    # 18 digits, two of each 1..9, ascending: every other arrangement is larger
    n = 112233445566778899
    assert lib("clp_multiset_rank")(n) == math.factorial(18) // 2**9 - 1


# -- growth: the scan enumerates k! permutations, the ranking does not ------
def test_growth_slow_costs_more_and_grows_faster():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("clp_scan"), spec, [200, 400, 800])
    fast = acl.measure_growth(lib("clp_multiset_rank"), spec, [200, 400, 800])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope


# -- wiring: --run identifies the surface form and ranks the ranking impl ---
def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", "import itertools\n\n\n" + SURFACE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library clp_multiset_rank"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["larger_perms"](2021) == 4
