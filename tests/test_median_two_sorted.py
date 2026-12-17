"""Tests for median_two_sorted: halving the shorter list instead of merging."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "median_two_sorted"
SURFACE = (
    "def middle(a, b):\n"
    "    out = []\n"
    "    i = j = 0\n"
    "    while i < len(a) and j < len(b):\n"
    "        if a[i] <= b[j]:\n"
    "            out.append(a[i])\n"
    "            i += 1\n"
    "        else:\n"
    "            out.append(b[j])\n"
    "            j += 1\n"
    "    out.extend(a[i:])\n"
    "    out.extend(b[j:])\n"
    "    return out[(len(out) - 1) // 2] if out else None\n"
)


def reference(a, b):
    """Sort the concatenation, then index the lower middle (Rule 27)."""
    merged = sorted(list(a) + list(b))
    return merged[(len(merged) - 1) // 2] if merged else None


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
    ([], [], None),
    ([1], [], 1),
    ([], [2], 2),
    ([1, 2], [3, 4], 2),  # lower middle of 1, 2, 3, 4
    ([1, 3], [2], 2),
    ([1, 2], [3], 2),
    ([1, 1], [1, 1], 1),
    ([1, 2, 3, 4], [5], 3),
]


@pytest.mark.parametrize("a, b, want", HAND)
def test_values_by_hand(a, b, want):
    assert acl.SPECS[SPEC].oracle(a, b) == want
    assert reference(a, b) == want
    assert lib("median_partition")(a, b) == want


# -- falsification: minimal counterexamples ----------------------------------
def test_decoy_fails_on_its_counterexample():
    # the upper middle for even counts
    assert lib("median_upper_decoy")([1, 2], [3, 4]) == 3
    assert reference([1, 2], [3, 4]) == 2
    # one item too few on the left for an odd total
    assert lib("median_offbyone_decoy")([1], [2, 3]) == 1
    assert reference([1], [2, 3]) == 2


# -- adversarial: empty + long, equal, interleaved, long input ----------------
@pytest.mark.parametrize(
    "a, b",
    [
        ([], list(range(100))),
        (list(range(100)), []),
        ([3] * 100, [3] * 100),
        (list(range(0, 100, 2)), list(range(1, 100, 2))),
        ([-5, 0, 9], [-6, 0, 0, 10]),
    ],
)
def test_adversarial_inputs(a, b):
    assert lib("median_partition")(a, b) == reference(a, b)


def test_identified_and_rewritten(tmp_path):
    # the exact-type guard is O(n), so the O(log) partition is not measurably
    # faster in executed lines: the rewrite is honestly withheld (Rule 33)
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
    assert dyn["replacement"]["origin"] == "library median_partition"
    assert dyn.get("rewrite_skipped")
