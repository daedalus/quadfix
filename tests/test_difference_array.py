"""Tests for difference_array: range increments materialised by one prefix pass."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "difference_array"
SURFACE = (
    "def add_ranges(n, updates):\n"
    "    out = [0] * n\n"
    "    for l, r, v in updates:\n"
    "        for i in range(l, r):\n"
    "            out[i] += v\n"
    "    return out\n"
)


def reference(n, updates):
    """Apply each range by slicing, independent of the oracle (Rule 27)."""
    out = [0] * n
    for lo, hi, v in updates:
        out[lo:hi] = [x + v for x in out[lo:hi]]
    return out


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
    (0, [], []),
    (5, [], [0, 0, 0, 0, 0]),
    (3, [[0, 3, 1]], [1, 1, 1]),
    (4, [[1, 3, 2], [0, 2, 1]], [1, 3, 2, 0]),
    (2, [[0, 0, 5]], [0, 0]),  # an empty range changes nothing
    (3, [[0, 1, 1], [1, 2, 2], [2, 3, 3]], [1, 2, 3]),
    (2, [[0, 2, -1], [1, 2, 1]], [-1, 0]),
]


@pytest.mark.parametrize("n, updates, want", HAND)
def test_values_by_hand(n, updates, want):
    assert acl.SPECS[SPEC].oracle(n, [list(u) for u in updates]) == want
    assert reference(n, [list(u) for u in updates]) == want
    assert lib("ranges_prefix")(n, [list(u) for u in updates]) == want


# -- falsification: minimal counterexamples ----------------------------------
def test_decoy_fails_on_its_counterexample():
    # the end marker added instead of subtracted: the increment leaks past r
    assert lib("ranges_end_sign_decoy")(2, [[0, 1, 1]]) == [1, 2]
    assert reference(2, [[0, 1, 1]]) == [1, 0]
    # the prefix starts at diff[1], so the first position loses its increment
    assert lib("ranges_offset_decoy")(1, [[0, 1, 1]]) == [-1]
    assert reference(1, [[0, 1, 1]]) == [1]


# -- adversarial: ranges ending at n, nested ranges, negative values, long input --
@pytest.mark.parametrize(
    "n, updates",
    [
        (4, [[0, 4, 1], [1, 4, -2], [2, 3, 5]]),  # r == n: the tail is kept
        (6, [[i, 6 - i, i - 2] for i in range(4)]),  # nested and crossing
        (100, [[i, 100, 1] for i in range(100)]),  # every suffix once
        (50, [[0, 50, 7]] * 50),  # the same full range 50 times
    ],
)
def test_adversarial_inputs(n, updates):
    assert lib("ranges_prefix")(n, updates) == reference(n, updates)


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
    assert dyn["replacement"]["origin"] == "library ranges_prefix"
    ns = {}
    exec(out.read_text(), ns)
    assert ns["add_ranges"](4, [[1, 3, 2], [0, 2, 1]]) == [1, 3, 2, 0]
