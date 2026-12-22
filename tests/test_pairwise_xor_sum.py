"""Tests for the GeeksforGeeks port: pairwise_xor_sum (sum of a[i] ^ a[j] over i < j)."""

from __future__ import annotations

import argparse
import random

import pytest
from timing import race

import quadfix.acl as acl

SPEC = "pairwise_xor_sum"
SLOW = "xor_pairs"
FAST = "xor_bits"
# decoy -> (counterexample args, wrong value, right value)
DECOYS = {
    "xor_or_decoy": (([1, 3],), 3, 2),  # 1 | 3 = 3, 1 ^ 3 = 2
    "xor_same_decoy": (([3, 3],), 12, 0),  # equal-bit pairs counted: 4 + 8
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
    "a, expected",
    [
        ([], 0),
        ([5], 0),  # no pair
        ([1, 2], 3),
        ([1, 2, 3], 6),  # 3 + 2 + 1
        ([3, 3], 0),  # equal values never differ
        ([-1, -1], 0),
        ([True, False], 1),  # 1 ^ 0
        ([True, True], 0),
        ([0, 0, 0], 0),
        ([1, 1, 2], 6),  # 0 + 3 + 3
    ],
)
def test_values_by_hand(a, expected):
    assert acl.SPECS[SPEC].oracle(a) == expected
    assert lib(SLOW)(a) == expected
    assert lib(FAST)(a) == expected


# -- edge cases (Rule 29) -------------------------------------------------------
@pytest.mark.parametrize("args", [([],), ([0],), ([1.5, 2],), ([1, None],), ([True, 1],)])
def test_edge_cases_match_oracle(args):
    expected = acl.run_safe(acl.SPECS[SPEC].oracle, args)
    for name in (SLOW, FAST):
        assert acl.run_safe(lib(name), args) == expected, (name, args)


# -- adversarial: the per-bit form agrees with the pair scan ----------------------
@pytest.mark.parametrize("n", [1, 2, 3, 10, 65, 300])
def test_adversarial_shapes(n):
    rng = random.Random(n)
    cases = [
        [rng.randrange(n) for _ in range(n)],
        [0] * n,
        [n] * n,
        [1 << (i % 8) for i in range(n)],
        [-1 if i % 3 == 0 else i for i in range(n)],
        [True if i % 2 else i for i in range(n)],
    ]
    for a in cases:
        assert lib(FAST)(list(a)) == lib(SLOW)(list(a)), (n, a[:5])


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


def test_replacement_is_faster_on_a_long_list():
    a = [i % 64 for i in range(2000)]
    slow, fast = lib(SLOW), lib(FAST)
    expected, got, t_slow, t_fast = race(lambda: slow(list(a)), lambda: fast(list(a)))
    assert got == expected
    assert t_fast < t_slow
