"""Tests for integer_period: smallest period p < n of a sequence, else None."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "integer_period"
# the block-slicing loop as a user writes it (every block checked, not the first half)
SOURCE_BLOCKS = (
    "def find_period_of_integer_seq(L):\n"
    "    for i in range(1, len(L)):\n"
    "        P = [L[j : j + i] for j in range(0, len(L), i)]\n"
    "        for k in range(1, len(P)):\n"
    "            if P[k] != L[: len(P[k])]:\n"
    "                break\n"
    "        else:\n"
    "            return i\n"
    "    return None\n"
)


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
        sizes=[50, 100, 200],
        time_sizes=[250, 500, 1000],
        budget=3_000_000,
    )
    base.update(kw)
    return argparse.Namespace(**base)


# -- control first: the oracle against itself must pass (Rule 19) -----------
def test_oracle_passes_its_own_spec():
    cex, checked = acl.SPECS[SPEC].verify(acl.SPECS[SPEC].oracle)
    assert cex is None and checked >= 1


def test_library_passes_and_decoys_fail():
    assert len(impls(False)) >= 3 and len(impls(True)) >= 3
    for name in impls(False):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is None, name
    for name in impls(True):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is not None, name


# -- oracle by hand, from the definition (Rule 27) ---------------------------
@pytest.mark.parametrize(
    "xs, expected",
    [
        ([], None),
        ([7], None),
        ([1, 1], 1),
        ([1, 2], None),
        ([1, 2, 1], 2),  # partial last cycle
        ([1, 2, 1, 2, 1], 2),
        ([1, 2, 3], None),
        ([1, 2, 1, 2, 1, 2, 3], None),  # mismatch only in the last block
        ([1, 2, 3, 1, 2, 3], 3),
        ([0, 0, 1], None),
        ("abcabca", 3),
    ],
)
def test_oracle_values_by_hand(xs, expected):
    assert acl.oracle_integer_period(xs) == expected


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "xs",
    [
        [],
        [0],
        [0, 0],
        [0, 1],
        [0, 1, 0],
        [1, 2, 1, 2, 1, 2, 3],
        [5] * 9,
        [0] * 8 + [1],
        list("abaab"),
    ],
)
def test_edge_cases_match_oracle(xs):
    expected = acl.oracle_integer_period(xs)
    for name in impls(False):
        assert acl.run_safe(lib(name), (list(xs),)) == ("ok", expected), name


def test_guarded_non_exact_items_take_the_plain_scan():
    nan = float("nan")
    guarded = lib("integer_period_guarded")
    compare = lib("integer_period_compare")
    # NaN is not equal to itself: no item matches its twin, so there is no period
    assert guarded([nan, nan]) is None
    assert guarded([nan, 1, nan, 1]) is None
    assert guarded([1.5, 2.5, 1.5]) == compare([1.5, 2.5, 1.5]) == 2
    # bool is not an exact int: plain scan, same answer
    assert guarded([True, 1, True]) == compare([True, 1, True]) == 1


def test_guarded_does_not_mutate_input():
    xs = [1, 2, 1, 2, 1]
    lib("integer_period_guarded")(xs)
    assert xs == [1, 2, 1, 2, 1]


# -- falsification: each decoy is kept for a minimal counterexample ------------
def test_decoys_fail_on_their_counterexample():
    oracle = acl.oracle_integer_period
    # only the first half of the blocks compared: the last block is never seen
    assert lib("integer_period_half_blocks_decoy")([0, 0, 1]) != oracle([0, 0, 1])
    # whole repetitions only: a partial last cycle is rejected
    assert lib("integer_period_whole_cycles_decoy")([0, 1, 0]) != oracle([0, 1, 0])
    # the length returned instead of None when nothing repeats
    assert lib("integer_period_length_fallback_decoy")([0, 1]) != oracle([0, 1])


# -- wiring: --run identifies it, times it, rewrites it -------------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE_BLOCKS, opts(rewrite=str(out)))
    fn = next(f for f in report["functions"] if f["name"] == "find_period_of_integer_seq")
    dyn = fn["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library integer_period_guarded"
    assert "fail" in out.read_text()
