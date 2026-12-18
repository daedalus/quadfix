"""Tests for drop_columns: membership once, not a list scan per character."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "drop_columns"
SURFACE = (
    "def strip(rows, columns):\n"
    "    out = []\n"
    "    for row in rows:\n"
    "        kept = []\n"
    "        for i in range(len(row)):\n"
    "            if i not in columns:\n"
    "                kept.append(row[i])\n"
    "        out.append(''.join(kept))\n"
    "    return out\n"
)


def reference(rows, columns):
    """Delete the columns highest first with slices, independent (Rule 27)."""
    out = list(rows)
    for c in sorted(set(columns), reverse=True):
        if c < 0:
            continue
        out = [row[:c] + row[c + 1 :] for row in out]
    return out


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
        time_sizes=[500, 1000, 2000],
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
    ([], [0], []),
    (["abc", "de"], [1], ["ac", "d"]),
    (["abc"], [], ["abc"]),
    (["abc"], [0, 2], ["b"]),
    (["abc"], [-1], ["abc"]),  # out of range on the left
    (["abc"], [5], ["abc"]),  # out of range on the right
    (["abc"], [1, 1], ["ac"]),  # repeated index removes once
    (["aaa"], [3, 0], ["aa"]),  # index 3 is out of range, index 0 drops one
    (["aaa"], [2, 0], ["a"]),
    (["", "x"], [0], ["", ""]),  # an empty row stays empty
]


@pytest.mark.parametrize("rows, columns, want", HAND)
def test_values_by_hand(rows, columns, want):
    assert acl.SPECS[SPEC].oracle(rows, columns) == want
    assert reference(rows, columns) == want
    assert lib("drop_columns_mask")(rows, columns) == want


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "args",
    [
        ([], []),
        ([], [0, 1]),
        (["a"], [0]),
        (["a"], [1]),
        (["aaaa"], [0, 1, 2, 3]),
        (["ab", "c"], [0, 1, 2]),
        (["ab"], [-1, -2]),
    ],
)
def test_edge_cases_match_oracle(args):
    expected = acl.SPECS[SPEC].oracle(*acl.copy_args(args))
    for name in impls(False):
        assert acl.run_safe(lib(name), args) == ("ok", expected), name


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoys_fail_on_their_counterexample():
    # 1-based read of column 0: the first character is kept
    assert lib("drop_columns_offbyone_decoy")(["ab"], [0]) == ["ab"]
    assert acl.SPECS[SPEC].oracle(["ab"], [0]) == ["b"]
    # the first dropped column truncates the row
    assert lib("drop_columns_first_decoy")(["abc"], [1]) == ["a"]
    assert acl.SPECS[SPEC].oracle(["abc"], [1]) == ["ac"]


# -- growth: the list scan is quadratic on the clock, the set is not --------
def test_time_growth_fast_beats_slow():
    spec = acl.SPECS[SPEC]
    slow = acl.time_growth(lib("drop_columns_rescan"), spec.worst, [500, 1000, 2000])
    fast = acl.time_growth(lib("drop_columns_mask"), spec.worst, [500, 1000, 2000])
    assert slow["slope"] > fast["slope"]


# -- wiring: --run identifies the surface form and ranks the set impl ------
def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library drop_columns_mask"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["strip"](["abc", "de"], [1]) == ["ac", "d"]
