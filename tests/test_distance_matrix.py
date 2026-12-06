"""Tests for the distance_matrix problem: squared Euclidean distance between every two points of a list."""

from __future__ import annotations

import argparse
import copy
import time

import pytest

import quadfix.acl as acl

SPEC = "distance_matrix"
ORACLE = acl.oracle_distance_matrix
SLOW = "dist_full"
FAST = "dist_symmetric"
SOURCES = [
    (
        (
            "def distance_matrix(points):\n"
            "    n = len(points)\n"
            "    D = [[0.0] * n for _ in range(n)]\n"
            "    for i in range(n):\n"
            "        for j in range(n):\n"
            "            x1, y1 = points[i]\n"
            "            x2, y2 = points[j]\n"
            "            D[i][j] = (x1 - x2) ** 2 + (y1 - y2) ** 2\n"
            "    return D\n"
        ),
        "distance_matrix",
        ([(0, 0), (3, 4)],),
        [[0, 25], [25, 0]],
    ),
]


def lib(name):
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)
    return acl.load(src, f"test:{name}")


def impls(decoy):
    return [n for n, s, d, _src in acl.LIBRARY_SOURCES if s == SPEC and d == decoy]


def call(name, args):
    return lib(name)(*copy.deepcopy(args))


def same(got, want):
    # repr, so NaN equals NaN and 1 differs from True
    return repr(got) == repr(want)


def opts(**kw):
    base = dict(
        function=None,
        run=True,
        rewrite=None,
        input_gen=None,
        sizes=[50, 100, 200],
        time_sizes=[250, 500, 1000, 2000],
        budget=3_000_000,
    )
    base.update(kw)
    return argparse.Namespace(**base)


# -- control first: the oracle against itself must pass (Rule 19) -----------
def test_oracle_passes_its_own_spec():
    cex, checked = acl.SPECS[SPEC].verify(acl.SPECS[SPEC].oracle)
    assert cex is None and checked >= 1


def test_library_passes_and_decoys_fail():
    assert impls(False) and impls(True)
    for name in impls(False):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is None, name
    for name in impls(True):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is not None, name


# -- oracle by hand, from the definition -------------------------------------
HAND = [
    (([],), []),
    (([(1, 1)],), [[0]]),
    (([(0, 0), (3, 4)],), [[0, 25], [25, 0]]),
    (([(0, 0), (1, 0), (0, 2)],), [[0, 1, 4], [1, 0, 5], [4, 5, 0]]),
]


@pytest.mark.parametrize("args, expected", HAND)
def test_oracle_values_by_hand(args, expected):
    assert ORACLE(*copy.deepcopy(args)) == expected


# -- edge cases (Rule 29) ----------------------------------------------------
EDGE = [
    ([],),
    ([(1, 1)],),
    ([(0, 0), (3, 4)],),
    (
        [
            (0, 0),
            (1, 2),
            (2, 4),
            (3, 6),
            (4, 8),
            (5, 10),
            (6, 12),
            (7, 14),
            (8, 16),
            (9, 18),
            (10, 20),
            (11, 22),
            (12, 24),
            (13, 26),
            (14, 28),
        ],
    ),
    (
        [
            (0, 0),
            (1, 2),
            (2, 4),
            (3, 6),
            (4, 8),
            (5, 10),
            (6, 12),
            (7, 14),
            (8, 16),
            (9, 18),
            (10, 20),
            (11, 22),
            (12, 24),
            (13, 26),
            (14, 28),
            (15, 30),
        ],
    ),
    (
        [
            (0, 3),
            (1, 2),
            (2, 1),
            (3, 0),
            (4, -1),
            (5, -2),
            (6, -3),
            (7, -4),
            (8, -5),
            (9, -6),
            (10, -7),
            (11, -8),
            (12, -9),
            (13, -10),
            (14, -11),
            (15, -12),
            (16, -13),
        ],
    ),
    (
        [
            (0.5, 1.5),
            (0.5, 1.5),
            (0.5, 1.5),
            (0.5, 1.5),
            (0.5, 1.5),
            (0.5, 1.5),
            (0.5, 1.5),
            (0.5, 1.5),
            (0.5, 1.5),
            (0.5, 1.5),
            (0.5, 1.5),
            (0.5, 1.5),
            (0.5, 1.5),
            (0.5, 1.5),
            (0.5, 1.5),
            (0.5, 1.5),
        ],
    ),
    (
        [
            (True, False),
            (True, False),
            (True, False),
            (True, False),
            (True, False),
            (True, False),
            (True, False),
            (True, False),
            (True, False),
            (True, False),
            (True, False),
            (True, False),
            (True, False),
            (True, False),
            (True, False),
            (True, False),
        ],
    ),
]


@pytest.mark.parametrize("args", EDGE)
def test_edge_cases_match_oracle(args):
    expected = ORACLE(*copy.deepcopy(args))
    for name in impls(False):
        assert same(call(name, args), expected), (name, args)


# -- falsification: each decoy is kept for a minimal counterexample ------------
DECOYS = [("dist_root_decoy", ([(0, 0), (3, 4)],)), ("dist_upper_decoy", ([(0, 0), (1, 0)],))]


@pytest.mark.parametrize("name, args", DECOYS)
def test_decoys_fail_on_their_counterexample(name, args):
    assert not same(call(name, args), ORACLE(*copy.deepcopy(args))), name


# -- adversarial: either side of the 16-point cutoff, repeated points, mixed ints and floats -------------------------------------------------
def adversarial_cases():
    n = 40
    return [
        ([(0, 0)] * n,),
        ([(i, 0) for i in range(n)],),
        ([(i * 0.5, -i) for i in range(n)],),
        ([(10**10 * i, -(10**10) * i) for i in range(n)],),
    ]


def test_adversarial_shapes():
    for args in adversarial_cases():
        expected = ORACLE(*copy.deepcopy(args))
        for name in impls(False):
            assert same(call(name, args), expected), (name, repr(args)[:60])


# -- fallback: inputs the fast path does not take must behave like the scan -------
FALLBACK = [
    (
        [
            (0, 0, 0),
            (0, 0, 0),
            (0, 0, 0),
            (0, 0, 0),
            (0, 0, 0),
            (0, 0, 0),
            (0, 0, 0),
            (0, 0, 0),
            (0, 0, 0),
            (0, 0, 0),
            (0, 0, 0),
            (0, 0, 0),
            (0, 0, 0),
            (0, 0, 0),
            (0, 0, 0),
            (0, 0, 0),
        ],
    ),
    (
        [
            (0, 0),
            (1,),
            (0, 0),
            (1,),
            (0, 0),
            (1,),
            (0, 0),
            (1,),
            (0, 0),
            (1,),
            (0, 0),
            (1,),
            (0, 0),
            (1,),
            (0, 0),
            (1,),
        ],
    ),
    (
        [
            (float("nan"), 0.0),
            (float("nan"), 0.0),
            (float("nan"), 0.0),
            (float("nan"), 0.0),
            (float("nan"), 0.0),
            (float("nan"), 0.0),
            (float("nan"), 0.0),
            (float("nan"), 0.0),
            (float("nan"), 0.0),
            (float("nan"), 0.0),
            (float("nan"), 0.0),
            (float("nan"), 0.0),
            (float("nan"), 0.0),
            (float("nan"), 0.0),
            (float("nan"), 0.0),
            (float("nan"), 0.0),
        ],
    ),
    (
        [
            (float("inf"), 0.0),
            (float("inf"), 0.0),
            (float("inf"), 0.0),
            (float("inf"), 0.0),
            (float("inf"), 0.0),
            (float("inf"), 0.0),
            (float("inf"), 0.0),
            (float("inf"), 0.0),
            (float("inf"), 0.0),
            (float("inf"), 0.0),
            (float("inf"), 0.0),
            (float("inf"), 0.0),
            (float("inf"), 0.0),
            (float("inf"), 0.0),
            (float("inf"), 0.0),
            (float("inf"), 0.0),
        ],
    ),
    (
        [
            ("a", 1),
            ("a", 1),
            ("a", 1),
            ("a", 1),
            ("a", 1),
            ("a", 1),
            ("a", 1),
            ("a", 1),
            ("a", 1),
            ("a", 1),
            ("a", 1),
            ("a", 1),
            ("a", 1),
            ("a", 1),
            ("a", 1),
            ("a", 1),
        ],
    ),
    (5,),
    ([1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2],),
]


@pytest.mark.parametrize("args", FALLBACK)
def test_inexact_inputs_behave_like_the_scan(args):
    got = acl.run_safe(lib(FAST), copy.deepcopy(args))
    want = acl.run_safe(lib(SLOW), copy.deepcopy(args))
    assert same(got, want), (args, got, want)


# -- wiring: --run identifies it, measures it, withholds the rewrite -------------------
@pytest.mark.parametrize("source, fn, args, expected", SOURCES)
def test_identified_but_rewrite_withheld(tmp_path, source, fn, args, expected):
    # the matrix has n^2 entries either way: a constant factor, no rewrite
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", source, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"].startswith("library ")
    assert "rewrite_skipped" in dyn
    assert not out.exists()


def test_replacement_is_faster_on_a_large_input():
    args = ([(i, 2 * i) for i in range(500)],)
    expected = call(SLOW, args)
    assert same(call(FAST, args), expected)
    t_slow = t_fast = float("inf")
    for _ in range(3):  # interleaved min-of-N: a loss within noise is not slower
        t0 = time.perf_counter()
        call(SLOW, args)
        t_slow = min(t_slow, time.perf_counter() - t0)
        t0 = time.perf_counter()
        call(FAST, args)
        t_fast = min(t_fast, time.perf_counter() - t0)
    assert t_fast < t_slow
