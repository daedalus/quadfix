"""Tests for pslq: the shortest integer relation, box scan vs lattice reduction."""

from __future__ import annotations

import argparse
import random

import pytest

import quadfix.acl as acl

SPEC = "pslq"
SLOW = "relation_scan"
FAST = "relation_pslq"
# decoy -> (counterexample args, wrong value, right value)
DECOYS = {
    "relation_first_decoy": (([0, 0],), [1, 0], [0, 1]),
    "relation_sign_decoy": (([-1, -1],), [-1, 1], [1, -1]),
    "relation_pair_decoy": (([1, 2, 3],), [2, -1, 0], [1, 1, -1]),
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


# -- values by hand ------------------------------------------------------------
@pytest.mark.parametrize(
    "a, expected",
    [
        ([], None),
        ([0], [1]),  # any multiple of the only value is a relation
        ([5], None),  # a lone nonzero value has no relation
        ([2, 3], [3, -2]),  # 3*2 - 2*3; the kernel is rank one
        ([6, 10, 15], [0, 3, -2]),  # 3*10 - 2*15; norm 13 beats [5, -9, 4]
        ([1, 2, 3], [1, 1, -1]),  # 1 + 2 - 3, norm 3; [2, -1, 0] has norm 5
        ([0, 0], [0, 1]),  # every vector: the lexicographically smallest at norm 1
        ([1, 1], [1, -1]),
        ([1, -1], [1, 1]),
        ([2, 4], [2, -1]),  # primitive: [4, -2] is a multiple
        ([1, 1, 1], [0, 1, -1]),  # 1 - 1, norm 2
    ],
)
def test_values_by_hand(a, expected):
    assert acl.SPECS[SPEC].oracle(a) == expected
    assert lib(SLOW)(a) == expected
    assert lib(FAST)(a) == expected


# -- edge cases (Rule 29) -------------------------------------------------------
@pytest.mark.parametrize(
    "a",
    [
        [],
        [0],
        [True, 0],  # 1 == True
        [0, 0, 0],
        [-1, -1],
        [-5, 3, 8],  # 3 + 5 - 8
        [2, 4, 6, 8],
    ],
)
def test_edge_cases_match_oracle(a):
    expected = acl.SPECS[SPEC].oracle(a)
    assert lib(SLOW)(a) == expected
    assert lib(FAST)(a) == expected


def test_huge_values_only_the_reduction_finishes():
    # the box scan is capped (it also runs on other specs' cases); the
    # lattice reduction reaches the relation at B = 10**9
    a = [10**9, 10**9 + 1]
    with pytest.raises(ValueError):
        acl.SPECS[SPEC].oracle(a)
    assert lib(FAST)(a) == [10**9 + 1, -(10**9)]


# -- falsification: each decoy is kept for a minimal counterexample ----------
@pytest.mark.parametrize("name", DECOYS)
def test_decoys_fail_on_their_counterexample(name):
    args, wrong, right = DECOYS[name]
    assert acl.SPECS[SPEC].oracle(*args) == right
    assert lib(name)(*args) == wrong
    assert acl.SPECS[SPEC].verify(lib(name))[0] is not None


# -- adversarial: random lists agree with the scan --------------------------------
@pytest.mark.parametrize("seed", [0, 1, 7, 1234])
def test_adversarial_random_lists(seed):
    rng = random.Random(seed)
    for _ in range(40):
        a = [rng.randint(-10, 10) for _ in range(rng.randint(0, 6))]
        assert lib(FAST)(a) == lib(SLOW)(a), a


# -- growth: the box scan is exponential in the list length, the reduction is not --
def test_growth_slow_costs_more_and_grows_faster():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib(SLOW), spec, [50, 100, 200])
    fast = acl.measure_growth(lib(FAST), spec, [50, 100, 200])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope


# -- wiring: --run identifies the scan and rewrites it to the reduction ------
def test_identified_and_rewritten(tmp_path):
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
