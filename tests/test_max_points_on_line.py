"""Tests for max_points_on_line: slope counting per anchor instead of every triple."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "max_points_on_line"
SURFACE = (
    "def most_on_line(points):\n"
    "    best = 0\n"
    "    for i in range(len(points)):\n"
    "        for j in range(i + 1, len(points)):\n"
    "            x1, y1 = points[i]\n"
    "            x2, y2 = points[j]\n"
    "            if points[i] == points[j]:\n"
    "                continue\n"
    "            count = 0\n"
    "            for x, y in points:\n"
    "                if (x2 - x1) * (y - y1) == (y2 - y1) * (x - x1):\n"
    "                    count += 1\n"
    "            best = max(best, count)\n"
    "    same = max((sum(1 for q in points if q == p) for p in points), default=0)\n"
    "    return max(best, same)\n"
)


def reference(points):
    """Every line by its equation, counted by pairs (Rule 27)."""
    best = 0
    for px, py in points:
        same = sum(1 for qx, qy in points if (qx, qy) == (px, py))
        best = max(best, same)
        for qx, qy in points:
            if (qx, qy) == (px, py):
                continue
            # the line through p and q: (qy - py) x - (qx - px) y = c
            c = (qy - py) * px - (qx - px) * py
            on = sum(1 for x, y in points if (qy - py) * x - (qx - px) * y == c)
            best = max(best, on)
    return best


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
    [],
    [(0, 0)],
    [(0, 0), (1, 1), (2, 2)],
    [(0, 0), (1, 1), (2, 2), (0, 1), (1, 2)],
    [(0, 0), (0, 0), (1, 0)],  # duplicates lie on every line through the point
    [(0, 0), (1, 0), (0, 1), (1, 1)],
    [(0, 0), (0, 0)],  # only duplicates: both
    [(0, 0), (0, 1), (0, 2)],  # vertical
]


@pytest.mark.parametrize("points", HAND)
def test_values_by_hand(points):
    want = reference(points)
    assert acl.SPECS[SPEC].oracle(points) == want
    assert lib("maxpts_slopes")(points) == want


# -- falsification: minimal counterexamples ----------------------------------
def test_decoy_fails_on_its_counterexample():
    # the raw difference is the key, so (1, 1) and (2, 2) are different slopes
    assert lib("maxpts_no_reduce_decoy")([(0, 0), (1, 1), (2, 2)]) == 2
    assert reference([(0, 0), (1, 1), (2, 2)]) == 3
    # duplicates of the anchor are not carried to every slope
    assert lib("maxpts_no_overlap_decoy")([(0, 0), (0, 0), (1, 0)]) == 2
    assert reference([(0, 0), (0, 0), (1, 0)]) == 3


# -- adversarial: vertical lines, a grid, negatives, long input ---------------
@pytest.mark.parametrize(
    "points",
    [
        [(0, i) for i in range(50)],  # one vertical line
        [(i, -i) for i in range(50)],
        [(i % 5, i // 5) for i in range(50)],  # a grid: many lines of 5
        [(0, 0)] * 10 + [(i, i) for i in range(40)],
    ],
)
def test_adversarial_inputs(points):
    assert lib("maxpts_slopes")(points) == reference(points)


def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    opts = argparse.Namespace(
        function=None,
        run=True,
        rewrite=str(out),
        input_gen=None,
        sizes=[10, 20, 40],
        time_sizes=[25, 50, 100],
        budget=3_000_000,
    )
    report = acl.analyze_program("t.py", SURFACE, opts)
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library maxpts_slopes"
    ns = {}
    exec(out.read_text(), ns)
    assert ns["most_on_line"]([(0, 0), (1, 1), (2, 2), (0, 1)]) == 3
