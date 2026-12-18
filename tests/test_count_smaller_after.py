"""Tests for count_smaller_after: a Fenwick tree over ranks instead of a pair scan."""

from __future__ import annotations

import argparse
import random

import pytest

import quadfix.acl as acl

SPEC = "count_smaller_after"
SURFACE = (
    "def smaller(nums):\n"
    "    out = []\n"
    "    for i in range(len(nums)):\n"
    "        c = 0\n"
    "        for j in range(i + 1, len(nums)):\n"
    "            if nums[j] < nums[i]:\n"
    "                c += 1\n"
    "        out.append(c)\n"
    "    return out\n"
)


def reference(a):
    """Sorted insertion from the right: smaller items already seen (Rule 27)."""
    seen = []
    out = []
    for x in reversed(a):
        out.append(len([y for y in seen if y < x]))
        seen.append(x)
    return out[::-1]


def lib(name):
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)
    return acl.load(src, f"test:{name}")


def impls(decoy):
    return [n for n, s, d, _src in acl.LIBRARY_SOURCES if s == SPEC and d == decoy]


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


HAND = [
    ([], []),
    ([7], [0]),
    ([2, 2, 2], [0, 0, 0]),  # ties are not smaller
    ([3, 1, 2, 1], [3, 0, 1, 0]),
    ([5, 2, 6, 1], [2, 1, 1, 0]),
    ([-1, -2, 0], [1, 0, 0]),
    ([True, 0, 1], [1, 0, 0]),  # True == 1: only the 0 is smaller
]


@pytest.mark.parametrize("a, want", HAND)
def test_values_by_hand(a, want):
    assert acl.SPECS[SPEC].oracle(a) == want
    assert reference(a) == want
    assert lib("csa_fenwick")(a) == want


# -- falsification: minimal counterexample -----------------------------------
def test_decoy_fails_on_its_counterexample():
    # <= instead of <: an equal later item is counted
    assert lib("csa_leq_decoy")([0, 0]) == [1, 0]
    assert reference([0, 0]) == [0, 0]


# -- adversarial: floats, NaN, strings and long input keep the scan semantics -
@pytest.mark.parametrize(
    "a",
    [
        [1.5, float("nan"), 0.5, 1.0],
        ["b", "a", "c", "a"],
        [(2,), (1,), (3,)],
        list(range(300, 0, -1)),
        [random.Random(5).randint(-9, 9) for _ in range(400)],
    ],
)
def test_adversarial_inputs(a):
    assert lib("csa_fenwick")(a) == reference(a)


def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    opts = argparse.Namespace(
        function=None,
        run=True,
        rewrite=str(out),
        input_gen=None,
        sizes=[50, 100, 200],
        time_sizes=[125, 250, 500],
        budget=3_000_000,
    )
    report = acl.analyze_program("t.py", SURFACE, opts)
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library csa_fenwick"
    ns = {}
    exec(out.read_text(), ns)
    assert ns["smaller"]([5, 2, 6, 1]) == [2, 1, 1, 0]
