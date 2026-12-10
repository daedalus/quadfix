"""Tests for the floyd_warshall problem: all-pairs shortest paths, zero diagonal, no negative weights."""

from __future__ import annotations

import argparse
import math
import random
import time

import pytest

import quadfix.acl as acl

SPEC = "floyd_warshall"
INF = math.inf
SOURCE_LOOP = (
    "def floyd_warshall(dist):\n"
    "    n = len(dist)\n"
    "\n"
    "    for k in range(n):\n"
    "        for i in range(n):\n"
    "            for j in range(n):\n"
    "                dist[i][j] = min(\n"
    "                    dist[i][j],\n"
    "                    dist[i][k] + dist[k][j]\n"
    "                )\n"
    "\n"
    "    return dist\n"
)
SOURCE_IF = (
    "def apsp(d):\n"
    "    n = len(d)\n"
    "\n"
    "    for k in range(n):\n"
    "        for i in range(n):\n"
    "            for j in range(n):\n"
    "                if d[i][k] + d[k][j] < d[i][j]:\n"
    "                    d[i][j] = d[i][k] + d[k][j]\n"
    "\n"
    "    return d\n"
)
SURFACE = {"loop": SOURCE_LOOP, "if": SOURCE_IF}
BIG = 20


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
        time_sizes=[500, 1000, 2000, 4000],
        budget=3_000_000,
    )
    base.update(kw)
    return argparse.Namespace(**base)


def dist_of(n, edges):
    d = [[0 if i == j else INF for j in range(n)] for i in range(n)]
    for i, j, w in edges:
        d[i][j] = w
    return d


def path(n):
    return dist_of(n, [(i, i + 1, 1) for i in range(n - 1)])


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


# -- oracle by hand, from the definition (Rule 27) ---------------------------
def test_oracle_values_by_hand():
    assert acl.oracle_floyd_warshall([]) == []
    assert acl.oracle_floyd_warshall([[0]]) == [[0]]
    # 0 -> 2 -> 1 costs 1 + 2 = 3, shorter than the direct edge of 4
    d = dist_of(3, [(0, 1, 4), (0, 2, 1), (2, 1, 2)])
    assert acl.oracle_floyd_warshall(d)[0] == [0, 3, 1]
    assert acl.oracle_floyd_warshall(path(3)) == [[0, 1, 2], [INF, 0, 1], [INF, INF, 0]]


# -- edge cases (Rule 29): empty, one node, disconnected, all equal, two cycles ---
@pytest.mark.parametrize("n", [0, 1, 2, 3, 4, BIG])
def test_edge_cases_match_the_oracle(n):
    rng = random.Random(n)
    cases = [
        path(n),
        dist_of(n, []),  # no edges at all
        [[0 if i == j else 1 for j in range(n)] for i in range(n)],  # all equal
        [[0 if i == j else rng.randint(1, 9) for j in range(n)] for i in range(n)],
        [
            [0 if i == j else (rng.randint(1, 9) if rng.random() < 0.3 else INF) for j in range(n)]
            for i in range(n)
        ],
    ]
    for d in cases:
        expected = acl.oracle_floyd_warshall(d)
        for name in impls(False):
            assert acl.run_safe(lib(name), (d,)) == ("ok", expected), (name, n)


def test_float_weights_and_large_sentinel_match_the_loop():
    rng = random.Random(5)
    n = BIG
    big = 10**9  # a finite "no edge" sentinel: nothing is skipped
    for weights in ([0.5, 1.5, 2.25], [1, 2, 3]):
        d = [[0 if i == j else rng.choice(weights + [big]) for j in range(n)] for i in range(n)]
        expected = lib("floyd_loop")([row[:] for row in d])
        assert lib("floyd_rows")([row[:] for row in d]) == expected


def test_triangle_inequality_holds_on_the_result():
    # independent of the oracle: d[i][j] <= d[i][k] + d[k][j] for every k
    rng = random.Random(8)
    d = [
        [0 if i == j else (rng.randint(1, 9) if rng.random() < 0.3 else INF) for j in range(BIG)]
        for i in range(BIG)
    ]
    for name in impls(False):
        r = lib(name)([row[:] for row in d])
        assert all(
            r[i][j] <= r[i][k] + r[k][j] for i in range(BIG) for j in range(BIG) for k in range(BIG)
        ), name


def test_result_is_the_input_object_updated_in_place():
    for name in impls(False):
        d = path(BIG)
        assert lib(name)(d) is d, name
        assert d[0][BIG - 1] == BIG - 1, name


# -- falsification: each decoy is kept for a minimal counterexample ------------
def test_decoys_fail_on_their_counterexample():
    k_inner = [[0, 1, 1, 1], [1, 0, 1, 1], [INF, INF, 0, 1], [INF, 1, 1, 0]]
    assert lib("floyd_k_inner_decoy")([r[:] for r in k_inner]) != acl.oracle_floyd_warshall(k_inner)
    skip = [[0, 1, 1], [INF, 0, 1], [1, INF, 0]]
    assert lib("floyd_break_inf_decoy")([r[:] for r in skip]) != acl.oracle_floyd_warshall(skip)


# -- adversarial: ragged and non-matrix input keeps the loop's behaviour -------
@pytest.mark.parametrize(
    "d",
    [
        [[0, 1, 2], [1, 0], [2, 1, 0]],  # short row
        [[0, 1], [1, 0], [2, 2]],  # taller than wide
        [1, 2, 3],  # not rows
    ],
)
def test_ragged_input_matches_the_reference_form(d):
    slow = acl.run_safe(lib("floyd_loop"), (d,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (d,)) == slow, name


# -- wiring: --run identifies every user form -------------------------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_rewrite_is_skipped_when_only_the_constant_factor_gains(tmp_path):
    # same O(n^3) recurrence, a constant factor faster: identified and named, never applied
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE_LOOP, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"].startswith("library floyd_")
    assert "rewrite_skipped" in dyn


# -- never slower (Rule 33): interleaved min-of-N -----------------------------------
@pytest.mark.parametrize("n", [1, 2, 3, 4, 8, 16, 32])
def test_rows_form_is_not_slower(n):
    rng = random.Random(n)
    d = [
        [0 if i == j else (rng.randint(1, 9) if rng.random() < 0.5 else INF) for j in range(n)]
        for i in range(n)
    ]
    slow, fast = lib("floyd_loop"), lib("floyd_rows")
    best_slow = best_fast = float("inf")
    for _ in range(60):
        a, b = [row[:] for row in d], [row[:] for row in d]
        t0 = time.perf_counter()
        slow(a)
        best_slow = min(best_slow, time.perf_counter() - t0)
        t0 = time.perf_counter()
        fast(b)
        best_fast = min(best_fast, time.perf_counter() - t0)
    assert best_fast < best_slow * 1.25  # a gap inside timer noise


class _Seen(int):
    """An int that records which comparison the algorithm used on it."""

    ops: list = []

    def __lt__(self, other):
        _Seen.ops.append("<")
        return int(self) < int(other)

    def __le__(self, other):
        _Seen.ops.append("<=")
        return int(self) <= int(other)


def _rows_path_taken(n):
    # floyd_loop's min() compares with <; floyd_rows' row comprehension with <=
    _Seen.ops = []
    lib("floyd_rows")([[_Seen(0 if i == j else 1) for j in range(n)] for i in range(n)])
    return "<=" in _Seen.ops


def test_regression_rows_form_keeps_the_loop_at_four():
    # Rule 33: at n = 4 the row form measured 1.07-1.13x the loop; from 5 it wins.
    assert not _rows_path_taken(4)
    assert _rows_path_taken(5)  # control: the probe does see the row path
