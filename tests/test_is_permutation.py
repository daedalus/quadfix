"""Tests for is_permutation: one Counter per side instead of a count() per item."""

from __future__ import annotations

import argparse
import random

import pytest

import quadfix.acl as acl

SPEC = "is_permutation"
SURFACE = (
    "def same_items(a, b):\n"
    "    if len(a) != len(b):\n"
    "        return False\n"
    "    for x in a:\n"
    "        if a.count(x) != b.count(x):\n"
    "            return False\n"
    "    return True\n"
)


def reference(a, b):
    """Strike each item of a from a copy of b; equal lengths and nothing left
    unmatched (Rule 27)."""
    rest = list(b)
    for x in a:
        for i, y in enumerate(rest):
            if y == x:
                del rest[i]
                break
        else:
            return False
    return not rest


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
        sizes=[200, 400, 800],
        time_sizes=[1000, 2000, 4000],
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
    ([], [], True),
    ([0], [], False),
    ([0, 1], [1, 0], True),
    ([0, 0], [0], False),  # lengths differ
    ([0, 0], [0, 1], False),  # multiplicities differ
    ([0, 0, 1], [0, 1, 1], False),
    ([1], [True], True),  # 1 == True
    (["a", 1], [1, "a"], True),
    ([1], ["1"], False),
]


@pytest.mark.parametrize("a, b, want", HAND)
def test_values_by_hand(a, b, want):
    assert acl.SPECS[SPEC].oracle(a, b) is want
    assert reference(a, b) is want
    assert lib("isperm_counter")(a, b) is want


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "a, b",
    [
        ([], []),
        ([float("nan")], [float("nan")]),  # two NaN objects: never equal
        ([[1], [2]], [[2], [1]]),  # unhashable items take the scan
        ([-1, -1, 2], [2, -1, -1]),
        ([0.0], [0]),
        ([True, 1, 1], [1, 1, True]),
    ],
)
def test_edge_cases_match_oracle(a, b):
    expected = acl.SPECS[SPEC].oracle(*acl.copy_args((a, b)))
    for name in impls(False):
        assert acl.run_safe(lib(name), (a, b)) == ("ok", expected), name


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoys_fail_on_their_counterexample():
    # sets drop multiplicities and lengths
    assert lib("isperm_set_decoy")([0, 0], [0]) is True
    assert reference([0, 0], [0]) is False
    # membership checks presence, not counts
    assert lib("isperm_member_decoy")([0, 0], [0, 1]) is True
    assert reference([0, 0], [0, 1]) is False


# -- adversarial: long shuffles, one item changed --------------------------
def test_adversarial_long_lists():
    a = [i % 50 for i in range(2000)]
    b = list(a)
    random.Random(5).shuffle(b)
    assert lib("isperm_counter")(a, b) is True
    b[0] = "x"
    assert lib("isperm_counter")(a, b) is False


# -- growth: count() is one line but O(n): the clock sees it ---------------
def test_growth_slow_timed_quadratic_fast_linear():
    spec = acl.SPECS[SPEC]
    slow, fast = acl.time_growths(
        [lib("isperm_count"), lib("isperm_counter")], spec.worst, [1000, 2000, 4000]
    )
    assert slow["slope"] > fast["slope"]


# -- wiring: --run identifies the surface form and ranks the Counter impl --
def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library isperm_counter"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["same_items"]([0, 1, 1], [1, 0, 1]) is True
