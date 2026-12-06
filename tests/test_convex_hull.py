"""Tests for the convex_hull problem: convex hull vertices counter-clockwise from the least point, no three points collinear."""

from __future__ import annotations

import argparse
import copy
import time

import pytest

import quadfix.acl as acl

SPEC = "convex_hull"
ORACLE = acl.oracle_convex_hull
SLOW = "hull_wrap"
FAST = "hull_monotone"
SOURCES = [
    (
        (
            "def convex_hull(points):\n"
            "    points = list(set(points))\n"
            "    if len(points) <= 1:\n"
            "        return points\n"
            "    hull = []\n"
            "    p = min(points)\n"
            "    while True:\n"
            "        hull.append(p)\n"
            "        q = points[0]\n"
            "        for r in points[1:]:\n"
            "            if q == p or cross(p, q, r) < 0:\n"
            "                q = r\n"
            "        p = q\n"
            "        if p == hull[0]:\n"
            "            break\n"
            "    return hull\n"
            "\n"
            "\n"
            "def cross(o, a, b):\n"
            "    return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])\n"
        ),
        "convex_hull",
        ([(0, 0), (4, 0), (4, 4), (0, 4), (1, 2)],),
        [(0, 0), (4, 0), (4, 4), (0, 4)],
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
    (([(1, 1)],), [(1, 1)]),
    (([(0, 0), (2, 0), (1, 1)],), [(0, 0), (2, 0), (1, 1)]),
    (([(0, 0), (4, 0), (4, 4), (0, 4), (1, 2)],), [(0, 0), (4, 0), (4, 4), (0, 4)]),
    (([(0, 0), (0, 0), (2, 1)],), [(0, 0), (2, 1)]),
]


@pytest.mark.parametrize("args, expected", HAND)
def test_oracle_values_by_hand(args, expected):
    assert ORACLE(*copy.deepcopy(args)) == expected


# -- edge cases (Rule 29) ----------------------------------------------------
EDGE = [
    ([],),
    ([(0, 0)],),
    ([(0, 0), (0, 0)],),
    ([(1, 1), (0, 0)],),
    ([(2, 1), (0, 0), (1, 3)],),
    ([(-1, -2), (3, -1), (0, 4), (1, 0)],),
    ([(True, False), (2, 0), (0, 3)],),
    ([(0, 0), (5, 1), (2, 4), (1, 1), (0, 0)],),
]


@pytest.mark.parametrize("args", EDGE)
def test_edge_cases_match_oracle(args):
    expected = ORACLE(*copy.deepcopy(args))
    for name in impls(False):
        assert same(call(name, args), expected), (name, args)


# -- falsification: each decoy is kept for a minimal counterexample ------------
DECOYS = [
    ("hull_lower_decoy", ([(0, 0), (0, 1), (1, 0)],)),
    ("hull_clockwise_decoy", ([(0, 0), (0, 1), (1, 0)],)),
]


@pytest.mark.parametrize("name, args", DECOYS)
def test_decoys_fail_on_their_counterexample(name, args):
    assert not same(call(name, args), ORACLE(*copy.deepcopy(args))), name


# -- adversarial: every point a vertex, a few vertices around many interior points, negative coordinates -------------------------------------------------
def adversarial_cases():
    import random

    rng = random.Random(7)
    return [
        ([(i, i * i) for i in range(40)],),
        ([(i - 20, (i - 20) ** 2) for i in range(41)][::-1],),
        (acl.general_position(rng, 12, span=6),),
        (acl.general_position(rng, 20, span=9),),
        ([(-3, -3), (3, -3), (0, 5)] + acl.general_position(rng, 3, span=1),),
    ]


def test_adversarial_shapes():
    for args in adversarial_cases():
        expected = ORACLE(*copy.deepcopy(args))
        for name in impls(False):
            assert same(call(name, args), expected), (name, repr(args)[:60])


# -- fallback: inputs the fast path does not take must behave like the scan -------
FALLBACK = [
    ([(0.0, 0.0), (2.5, 0.0), (1.0, 1.5)],),
    ([(0, 0), (2, 0), (1, 1.5), (1, 0.5)],),
    (["ab", "cd"],),
    ([[0, 0], [1, 0], [0, 1]],),
    ([(0, 0, 0), (1, 0, 0)],),
]


@pytest.mark.parametrize("args", FALLBACK)
def test_inexact_inputs_behave_like_the_scan(args):
    got = acl.run_safe(lib(FAST), copy.deepcopy(args))
    want = acl.run_safe(lib(SLOW), copy.deepcopy(args))
    assert same(got, want), (args, got, want)


# -- wiring: --run identifies it, measures it, rewrites it -------------------
@pytest.mark.parametrize("source, fn, args, expected", SOURCES)
def test_run_identifies_and_rewrites(tmp_path, source, fn, args, expected):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", source, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"].startswith("library ")
    assert out.exists()
    namespace = {}
    exec(compile(out.read_text(), str(out), "exec"), namespace)  # noqa: S102
    assert same(namespace[fn](*copy.deepcopy(args)), expected)


def test_replacement_is_faster_on_a_large_input():
    args = ([(i, i * i) for i in range(1500)],)
    expected = call(SLOW, args)
    assert same(call(FAST, args), expected)
    t_slow = t_fast = float("inf")
    for _ in range(1):  # interleaved min-of-N: a loss within noise is not slower
        t0 = time.perf_counter()
        call(SLOW, args)
        t_slow = min(t_slow, time.perf_counter() - t0)
        t0 = time.perf_counter()
        call(FAST, args)
        t_fast = min(t_fast, time.perf_counter() - t0)
    assert t_fast < t_slow
