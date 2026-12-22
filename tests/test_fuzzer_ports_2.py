"""Tests for the second batch from daedalus/fuzzer: column_agreement_pairs,
pairwise_gap_sum, shortest_cover_length, interval_coloring."""

from __future__ import annotations

import argparse
import itertools
import random

import pytest
from timing import race

import quadfix.acl as acl

SLOW = {
    "column_agreement_pairs": "agree_pairs",
    "pairwise_gap_sum": "gap_pairs",
    "shortest_cover_length": "cover_scan",
    "interval_coloring": "color_rescan",
}
FAST = {
    "column_agreement_pairs": "agree_counts",
    "pairwise_gap_sum": "gap_sorted",
    "shortest_cover_length": "cover_online",
    "interval_coloring": "color_heap",
}
# decoy -> (spec, minimal counterexample, wrong value, right value)
DECOYS = {
    "agree_repeats_decoy": ("column_agreement_pairs", [[0], [0], [0]], 2, 3),
    "agree_rows_decoy": ("column_agreement_pairs", [[0, 0], [0, 1]], 0, 1),
    "gap_unsorted_decoy": ("pairwise_gap_sum", [1, 0], -1, 1),
    "gap_range_decoy": ("pairwise_gap_sum", [0, 1, 2], 2, 4),
    "cover_period_decoy": ("shortest_cover_length", "aba", 2, 3),
    "cover_unchecked_decoy": ("shortest_cover_length", "aba", 1, 3),
    "color_touching_decoy": ("interval_coloring", [(0, 1), (1, 2)], [0, 1], [0, 0]),
    "color_input_order_decoy": ("interval_coloring", [(1, 2), (0, 2)], [0, 1], [1, 0]),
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
@pytest.mark.parametrize("spec", SLOW)
def test_oracle_passes_its_own_spec(spec):
    cex, checked = acl.SPECS[spec].verify(acl.SPECS[spec].oracle)
    assert cex is None and checked >= 1


@pytest.mark.parametrize("name", [*SLOW.values(), *FAST.values()])
def test_implementations_pass(name):
    spec = next(s for n, s, _d, _src in acl.LIBRARY_SOURCES if n == name)
    assert acl.SPECS[spec].verify(lib(name))[0] is None


# -- falsification: each decoy fails its spec, on its minimal input ------------
@pytest.mark.parametrize("name", DECOYS)
def test_decoys_fail_on_their_counterexample(name):
    spec, arg, wrong, right = DECOYS[name]
    assert acl.SPECS[spec].oracle(arg) == right
    assert lib(name)(arg) == wrong
    assert acl.SPECS[spec].verify(lib(name))[0] is not None


# -- values by hand ------------------------------------------------------------
@pytest.mark.parametrize(
    "spec, arg, expected",
    [
        ("column_agreement_pairs", [], 0),
        ("column_agreement_pairs", [[1, 2]], 0),
        ("column_agreement_pairs", [[], []], 0),
        ("column_agreement_pairs", [[1, 2], [1, 3], [1, 2]], 4),  # 3 pairs + 1 pair
        ("column_agreement_pairs", [[1], [True]], 1),
        ("pairwise_gap_sum", [], 0),
        ("pairwise_gap_sum", [5], 0),
        ("pairwise_gap_sum", [4, 4, 4], 0),
        ("pairwise_gap_sum", [-1, 2, True], 6),  # 3 + 2 + 1
        ("shortest_cover_length", "", 0),
        ("shortest_cover_length", "a", 1),
        ("shortest_cover_length", "aaaa", 1),
        ("shortest_cover_length", "ababa", 3),  # aba at 0 and 2, overlapping
        ("shortest_cover_length", "abab", 2),
        ("shortest_cover_length", "aabaa", 5),  # borders a, aa leave the b bare
        ("interval_coloring", [], []),
        ("interval_coloring", [(0, 4), (2, 6), (8, 12)], [0, 1, 0]),
        ("interval_coloring", [(0, 9), (1, 2), (1, 5), (3, 4)], [0, 1, 2, 1]),
        ("interval_coloring", [(-2, 1), (-1, 0), (0, 2)], [0, 1, 1]),
    ],
)
def test_values_by_hand(spec, arg, expected):
    assert acl.SPECS[spec].oracle(arg) == expected
    assert lib(SLOW[spec])(arg) == expected
    assert lib(FAST[spec])(arg) == expected


# -- outside the spec's inputs the guarded forms keep the pair scan --------------
def test_guards_keep_the_scan():
    nan = float("nan")
    ragged = [[1, 2, 3], [1], [1, 2]]  # zip stops at the shorter row of each pair
    unhashable = [[[1]], [[1]]]
    for rows in (ragged, unhashable, [[nan], [nan]], [[0.5], [0.5]]):
        assert lib("agree_counts")(rows) == lib("agree_pairs")(rows)
    floats = [0.1, 0.7, 1e16, -3.0]
    assert lib("gap_sorted")(floats) == lib("gap_pairs")(floats)


# -- adversarial ---------------------------------------------------------------
def test_cover_on_every_short_binary_string():
    slow, fast = lib("cover_scan"), lib("cover_online")
    for n in range(12):
        for t in itertools.product("ab", repeat=n):
            s = "".join(t)
            assert fast(s) == slow(s), s


def test_cover_on_fibonacci_strings():
    # quasiperiodic with a long border chain, not periodic
    slow, fast = lib("cover_scan"), lib("cover_online")
    x, y = "a", "ab"
    while len(y) < 150:
        x, y = y, y + x
        assert fast(y) == slow(y) and fast(y + "b") == slow(y + "b")


def test_coloring_is_proper_and_optimal():
    rng = random.Random(5)
    for _ in range(50):
        spans = [(s, s + rng.randint(1, 9)) for s in (rng.randrange(40) for _ in range(30))]
        colors = lib("color_heap")(spans)
        for (a, ca), (b, cb) in itertools.combinations(zip(spans, colors, strict=True), 2):
            assert ca != cb or a[1] <= b[0] or b[1] <= a[0]
        depth = max(sum(s <= t < e for s, e in spans) for t in range(50))
        assert max(colors) + 1 == depth


# -- wiring: --run identifies the slow form and rewrites it ------------------------
@pytest.mark.parametrize("spec", SLOW)
def test_run_identifies_and_rewrites(spec, tmp_path):
    out = tmp_path / "fast.py"
    src = source(SLOW[spec]).replace(SLOW[spec], "mine")
    report = acl.analyze_program("t.py", src, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == spec
    assert dyn["replacement"]["origin"] == f"library {FAST[spec]}"

    namespace = {}
    exec(out.read_text(), namespace)  # noqa: S102 - the tool's own rewrite
    slow = lib(SLOW[spec])
    for args in itertools.islice(acl.SPECS[spec].worst(40, random.Random(3)), 8):
        assert namespace["mine"](*args) == slow(*args)


# -- the speedup is real on the worst case ---------------------------------------
@pytest.mark.parametrize("spec", SLOW)
def test_replacement_is_faster(spec):
    args = next(iter(acl.SPECS[spec].worst(400, random.Random(1))))
    slow, fast = lib(SLOW[spec]), lib(FAST[spec])
    expected, got, t_slow, t_fast = race(lambda: slow(*args), lambda: fast(*args))
    assert got == expected
    assert t_fast < t_slow
