"""Tests for auc: one sort and a rank sum instead of every pair."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "auc"
NAN = acl.NAN
SURFACE = (
    "def roc(scores, labels):\n"
    "    pos = [s for s, y in zip(scores, labels, strict=False) if y]\n"
    "    neg = [s for s, y in zip(scores, labels, strict=False) if not y]\n"
    "    if not pos or not neg:\n"
    "        return None\n"
    "    wins = 0.0\n"
    "    for p in pos:\n"
    "        for q in neg:\n"
    "            if p > q:\n"
    "                wins += 1.0\n"
    "            elif p == q:\n"
    "                wins += 0.5\n"
    "    return wins / (len(pos) * len(neg))\n"
)


def reference(scores, labels):
    """Two pointers over the sorted classes, independent of the oracle (Rule 27)."""
    pos = sorted(s for s, y in zip(scores, labels, strict=False) if y)
    neg = sorted(s for s, y in zip(scores, labels, strict=False) if not y)
    if not pos or not neg:
        return None
    wins = 0.0
    j = 0
    for p in pos:  # every negative below p, plus half of the equal ones
        while j < len(neg) and neg[j] < p:
            j += 1
        wins += j
        t = j
        while t < len(neg) and neg[t] == p:
            wins += 0.5
            t += 1
    return wins / (len(pos) * len(neg))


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
    ([1, 0], [1, 0], 1.0),  # the positive is above the negative
    ([0, 1], [1, 0], 0.0),  # ... and here below it
    ([0, 0], [1, 0], 0.5),  # a tie counts half
    ([1, True], [1, 0], 0.5),  # 1 == True: a tie
    ([1, 2, 3], [0, 1, 1], 1.0),  # both positives above the one negative
    ([NAN, 0], [1, 0], 0.0),  # NaN wins and ties nothing
    ([], [], None),  # no pair
    ([1, 2], [0, 0], None),  # one class
]


@pytest.mark.parametrize("scores, labels, want", HAND)
def test_values_by_hand(scores, labels, want):
    assert acl.SPECS[SPEC].oracle(scores, labels) == want
    assert reference(scores, labels) == want
    assert lib("auc_rank")(scores, labels) == want


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "args",
    [
        ([], []),
        ([1], [1]),
        ([1], [0]),
        ([0, 0, 0], [0, 1, 0]),
        ([NAN, NAN], [1, 0]),
        ([1, True, 0.5], [1, 0, 1]),
        ([1e16, 1e16 + 1], [1, 0]),  # equal as floats
        ([-1, -2], [1, 0]),
        ([1, 2], [1]),  # labels shorter: zip stops
    ],
)
def test_edge_cases_match_oracle(args):
    expected = acl.SPECS[SPEC].oracle(*acl.copy_args(args))
    for name in impls(False):
        assert acl.run_safe(lib(name), args) == ("ok", expected), name


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoys_fail_on_their_counterexample():
    # no tie averaging: the tied positive gets rank 2 (or 1), not 1.5
    assert lib("auc_no_ties_decoy")([1, 1], [1, 0]) == 0.0
    assert acl.SPECS[SPEC].oracle([1, 1], [1, 0]) == 0.5
    # strict wins: a tie counts 0, not half
    assert lib("auc_strict_decoy")([0, 0], [1, 0]) == 0.0
    assert acl.SPECS[SPEC].oracle([0, 0], [1, 0]) == 0.5


# -- growth: the pairwise loop is quadratic, the rank sum is not ------------
def test_growth_slow_costs_more_and_grows_faster():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("auc_pairs"), spec, [50, 100, 200])
    fast = acl.measure_growth(lib("auc_rank"), spec, [50, 100, 200])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope


# -- wiring: --run identifies the surface form and ranks the rank impl ------
def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library auc_rank"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["roc"]([1, 0], [1, 0]) == 1.0
