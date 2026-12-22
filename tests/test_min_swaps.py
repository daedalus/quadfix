"""Tests for the GeeksforGeeks port: min_swaps (fewest swaps to sort a permutation)."""

from __future__ import annotations

import argparse
import random

import pytest
from timing import race

import quadfix.acl as acl

SPEC = "min_swaps"
SLOW = "swaps_selection"
FAST = "swaps_cycles"
# decoy -> (counterexample args, wrong value, right value)
DECOYS = {
    "swaps_inversions_decoy": (([2, 1, 0],), 3, 1),  # adjacent swaps, not fewest
    "swaps_cycles_decoy": (([0, 1, 2],), 3, 0),  # the cycle count itself
}


def source(name):
    return next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)


def lib(name):
    return acl.load(source(name), f"test:{name}")


def opts(**kw):
    base = dict(
        function=None,
        run=True,
        rewrite=None,
        input_gen=None,
        sizes=[50, 100, 200],
        time_sizes=[200, 400, 800],
        budget=3_000_000,
    )
    base.update(kw)
    return argparse.Namespace(**base)


# -- control first: the oracle against itself must pass (Rule 19) -----------
def test_oracle_passes_its_own_spec():
    cex, checked = acl.SPECS[SPEC].verify(acl.SPECS[SPEC].oracle)
    assert cex is None and checked >= 1


@pytest.mark.parametrize("name", [SLOW, FAST])
def test_implementations_pass(name):
    assert acl.SPECS[SPEC].verify(lib(name))[0] is None


# -- falsification: each decoy fails its spec, on its counterexample ----------
@pytest.mark.parametrize("name", DECOYS)
def test_decoys_fail_on_their_counterexample(name):
    args, wrong, right = DECOYS[name]
    assert acl.SPECS[SPEC].oracle(*args) == right
    assert lib(name)(*args) == wrong
    assert acl.SPECS[SPEC].verify(lib(name))[0] is not None


# -- values by hand ------------------------------------------------------------
@pytest.mark.parametrize(
    "p, expected",
    [
        ([], 0),
        ([0], 0),
        ([0, 1, 2], 0),
        ([1, 0], 1),
        ([2, 1, 0], 1),  # swap 0 and 2
        ([1, 2, 0], 2),  # a 3-cycle
        ([3, 2, 1, 0], 2),  # two 2-cycles
        ([2, 0, 1], 2),
    ],
)
def test_values_by_hand(p, expected):
    assert acl.SPECS[SPEC].oracle(p) == expected
    assert lib(SLOW)(p) == expected
    assert lib(FAST)(p) == expected


# -- outside the domain (not a permutation) the guard keeps the selection count ---
@pytest.mark.parametrize("p", [[1, 1], [5, 6], ["a", "b"], [0, 2, 1, 1], [True, 0]])
def test_non_permutations_keep_the_reference(p):
    assert lib(FAST)(list(p)) == lib(SLOW)(list(p))


# -- edge cases (Rule 29) -------------------------------------------------------
@pytest.mark.parametrize("p", [[], [0], [True, 0], [0, True]])
def test_edge_cases_match_oracle(p):
    expected = acl.SPECS[SPEC].oracle(p)
    assert lib(SLOW)(p) == expected
    assert lib(FAST)(p) == expected


# -- adversarial: random permutations agree --------------------------------------
@pytest.mark.parametrize("n", [1, 2, 3, 10, 65, 300])
def test_adversarial_sizes(n):
    rng = random.Random(n)
    for _ in range(3):
        p = rng.sample(range(n), n)
        assert lib(FAST)(p) == lib(SLOW)(p)


# -- wiring: --run identifies the slow form and rewrites it ------------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    src = source(SLOW).replace(SLOW, "mine")
    report = acl.analyze_program("t.py", src, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == f"library {FAST}"

    namespace = {}
    exec(out.read_text(), namespace)  # noqa: S102 - the tool's own rewrite
    slow = lib(SLOW)
    for args in acl.SPECS[SPEC].worst(40, random.Random(1)):
        assert namespace["mine"](*args) == slow(*args)


def test_replacement_is_faster_on_a_reversed_permutation():
    p = list(range(2000))[::-1]
    slow, fast = lib(SLOW), lib(FAST)
    expected, got, t_slow, t_fast = race(lambda: slow(list(p)), lambda: fast(list(p)))
    assert got == expected
    assert t_fast < t_slow
