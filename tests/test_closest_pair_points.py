"""Tests for closest_pair_points: the brute pairs against the divide and conquer."""

from __future__ import annotations

import argparse
import math
import random

import pytest

import quadfix.acl as acl

SPEC = "closest_pair_points"
SURFACE = (
    "def min_dist_sq(points):\n"
    "    best = float('inf')\n"
    "    for i in range(len(points)):\n"
    "        for j in range(i + 1, len(points)):\n"
    "            dx = points[i][0] - points[j][0]\n"
    "            dy = points[i][1] - points[j][1]\n"
    "            d = dx * dx + dy * dy\n"
    "            if d < best:\n"
    "                best = d\n"
    "    return best\n"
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
    ([], math.inf),
    ([[5, 5]], math.inf),
    ([[0, 0], [3, 4]], 25),
    ([[0, 0], [1, 1], [3, 3]], 2),
    ([[2, 2], [2, 2], [9, 9]], 0),  # a duplicated point is distance zero
    ([[0, 0], [9, 0], [10, 0], [19, 0]], 1),  # the closest pair crosses the middle
]


@pytest.mark.parametrize("points, want", HAND)
def test_values_by_hand(points, want):
    assert acl.SPECS[SPEC].oracle(points) == want
    for name in impls(False):
        assert lib(name)(points) == want, name


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "points",
    [
        [[0.5, 1.0], [2.0, 0.25]],
        [[True, True], [2, 3]],
        [(-1, -1), (-2, -2)],  # tuples are outside the spec: the brute answers
        [[0, 0], [0, 0], [0, 0]],
    ],
)
def test_edge_cases_match_the_brute(points):
    expected = acl.run_safe(lib("cpp_brute"), (points,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (points,)) == expected, name


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoys_fail_on_their_counterexample():
    # the strip step dropped: the duplicate [0, 1] pair straddles the split
    assert lib("cpp_halves_decoy")([[0, 0], [0, 1], [0, 1], [1, 0]]) == 1
    assert acl.SPECS[SPEC].oracle([[0, 0], [0, 1], [0, 1], [1, 0]]) == 0
    # only consecutive strip entries: [0, 3]-[0, 4] is separated by [2, 3] in y
    spread = [[0, 0], [0, 3], [0, 4], [1, 1], [2, 3]]
    assert lib("cpp_adjacent_decoy")(spread) == 2
    assert acl.SPECS[SPEC].oracle(spread) == 1


# -- adversarial: random clouds against the brute force ----------------------
def test_adversarial_random_clouds():
    fast = lib("cpp_dc")
    brute = lib("cpp_brute")
    rng = random.Random(20261221)
    for _ in range(300):
        k = rng.randint(4, 14)
        points = [[rng.randint(-8, 8), rng.randint(-8, 8)] for _ in range(k)]
        assert fast(points) == brute(points), points


def test_adversarial_two_lines():
    # the worst model: the strip holds every point
    fast = lib("cpp_dc")
    for n in (10, 40, 80):
        points = [[0, i] for i in range(n // 2)] + [[1, i] for i in range(n // 2)]
        assert fast(points) == 1


# -- growth: n^2 pairs against the strip scan --------------------------------
def test_growth_slow_costs_more_and_grows_faster():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("cpp_brute"), spec, [50, 100, 200])
    fast = acl.measure_growth(lib("cpp_dc"), spec, [50, 100, 200])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope


# -- wiring: --run identifies the surface form and ranks the D&C ------------
def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library cpp_dc"
    assert [r["applied"] for r in report["rewrites"]] == [True]  # recursive: self-calls renamed
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["min_dist_sq"]([[0, 0], [3, 4]]) == 25
    assert ns["min_dist_sq"]([[0, 0], [9, 0], [10, 0], [19, 0]]) == 1
