"""Tests for running_median: two heaps instead of sorting every prefix."""

from __future__ import annotations

import argparse
import random
import statistics

import pytest

import quadfix.acl as acl

SPEC = "running_median"
SURFACE = (
    "def medians(xs):\n"
    "    out = []\n"
    "    for i in range(len(xs)):\n"
    "        s = sorted(xs[: i + 1])\n"
    "        m = len(s) // 2\n"
    "        if len(s) % 2:\n"
    "            out.append(s[m])\n"
    "        else:\n"
    "            out.append((s[m - 1] + s[m]) / 2)\n"
    "    return out\n"
)


def reference(a):
    """statistics.median of each prefix (Rule 27)."""
    return [statistics.median(a[: i + 1]) for i in range(len(a))]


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
    ([4], [4]),
    ([3, 1, 2], [3, 2.0, 2]),
    ([1, 2], [1, 1.5]),
    ([5, 5, 5, 5], [5, 5.0, 5, 5.0]),
    ([-3, 7, -1, 0], [-3, 2.0, -1, -0.5]),
    ([True, 0], [True, 0.5]),
]


@pytest.mark.parametrize("a, want", HAND)
def test_values_by_hand(a, want):
    assert acl.SPECS[SPEC].oracle(a) == want
    assert reference(a) == want
    assert lib("median_heaps")(a) == want


# -- falsification: minimal counterexample -----------------------------------
def test_decoy_fails_on_its_counterexample():
    # an even prefix reports its upper middle item instead of the mean
    assert lib("running_median_upper_decoy")([1, 2]) == [1, 2]
    assert reference([1, 2]) == [1, 1.5]


# -- adversarial: floats, NaN, huge ints, long input -------------------------
@pytest.mark.parametrize(
    "a",
    [
        [0.1, 0.2, 0.3, 1e16],
        [10**30, -(10**30), 1, 3],
        list(range(300, 0, -1)),
        [random.Random(9).randint(-9, 9) for _ in range(400)],
    ],
)
def test_adversarial_inputs(a):
    assert lib("median_heaps")(a) == reference(a)


def test_nan_keeps_the_sorted_semantics():
    # NaN breaks the heap order: the float path must keep sorting each prefix
    a = [1.0, float("nan"), 0.0]
    got = lib("median_heaps")(a)
    want = lib("median_sorted")(a)
    assert repr(got) == repr(want)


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
    assert dyn["replacement"]["origin"] == "library median_heaps"
    ns = {}
    exec(out.read_text(), ns)
    assert ns["medians"]([3, 1, 2]) == [3, 2.0, 2]
