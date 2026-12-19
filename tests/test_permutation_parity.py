"""Tests for permutation_parity: cycle counting instead of every inversion."""

from __future__ import annotations

import argparse
import itertools
import random

import pytest

import quadfix.acl as acl

SPEC = "permutation_parity"
SURFACE = (
    "def sign(perm):\n"
    "    inversions = 0\n"
    "    for i in range(len(perm)):\n"
    "        for j in range(i + 1, len(perm)):\n"
    "            if perm[i] > perm[j]:\n"
    "                inversions += 1\n"
    "    return 1 if inversions % 2 == 0 else -1\n"
)


def reference(perm):
    """Bubble-sort a copy, flipping the sign on every swap (Rule 27)."""
    p = list(perm)
    s = 1
    for _ in range(len(p)):
        for i in range(len(p) - 1):
            if p[i] > p[i + 1]:
                p[i], p[i + 1] = p[i + 1], p[i]
                s = -s
    return s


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
        time_sizes=[2000, 4000, 8000],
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
    ([], 1),
    ([0], 1),
    ([1, 0], -1),  # one transposition
    ([1, 2, 0], 1),  # a 3-cycle: two transpositions
    ([2, 1, 0], -1),
    ([1, 0, 3, 2], 1),
    ([3, 2, 1, 0], 1),  # six inversions
]


@pytest.mark.parametrize("perm, want", HAND)
def test_values_by_hand(perm, want):
    assert acl.SPECS[SPEC].oracle(perm) == want
    assert reference(perm) == want
    assert lib("parity_cycles")(perm) == want


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "perm", [[], [0], [True, False], [False, True], list(range(9)), list(range(8, -1, -1))]
)
def test_edge_cases_match_oracle(perm):
    expected = acl.SPECS[SPEC].oracle(*acl.copy_args((perm,)))
    for name in impls(False):
        assert acl.run_safe(lib(name), (perm,)) == ("ok", expected), name


def test_non_permutation_takes_the_scan():
    # outside the spec: the inversion count still answers; so does the replacement
    for bad in ([5, 1], [0, 0, 1], [-1, 0], ["b", "a"]):
        assert acl.run_safe(lib("parity_cycles"), (bad,)) == acl.run_safe(
            lib("parity_inversions"), (bad,)
        ), bad


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoys_fail_on_their_counterexample():
    # the cycle count's parity, n ignored: a fixed point is one odd cycle
    assert lib("parity_cyclecount_decoy")([0]) == -1
    assert reference([0]) == 1
    # adjacent descents only: a 3-cycle has one descent, two inversions
    assert lib("parity_descents_decoy")([1, 2, 0]) == -1
    assert reference([1, 2, 0]) == 1


# -- adversarial: every permutation of 6, a long shuffle -------------------
def test_adversarial_every_small_perm():
    for perm in itertools.permutations(range(6)):
        assert lib("parity_cycles")(list(perm)) == reference(perm)


def test_adversarial_long_shuffle():
    perm = list(range(400))
    random.Random(9).shuffle(perm)
    assert lib("parity_cycles")(perm) == lib("parity_inversions")(perm)


# -- growth: the scan reads every pair, the cycles every position once -----
def test_growth_slow_costs_more_and_grows_faster():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("parity_inversions"), spec, [200, 400, 800])
    fast = acl.measure_growth(lib("parity_cycles"), spec, [200, 400, 800])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope


# -- wiring: --run identifies the surface form and ranks the cycle impl -----
def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library parity_cycles"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["sign"]([1, 2, 0]) == 1
