"""Tests for three_sum: every distinct value triple x <= y <= z summing to 0."""

from __future__ import annotations

import argparse
import itertools

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "three_sum"
SOURCE_TRIPLE = (
    "def three_sum(a):\n"
    "    out = []\n"
    "    seen = set()\n"
    "    n = len(a)\n"
    "    for i in range(n):\n"
    "        for j in range(i + 1, n):\n"
    "            for k in range(j + 1, n):\n"
    "                t = tuple(sorted((a[i], a[j], a[k])))\n"
    "                if sum(t) == 0 and t not in seen:\n"
    "                    seen.add(t)\n"
    "                    out.append(t)\n"
    "    return sorted(out)\n"
)
SOURCE_TWO_POINTER = (
    "def three_sum(a):\n"
    "    values = sorted(set(a))\n"
    "    out = []\n"
    "    for i, x in enumerate(values):\n"
    "        lo, hi = i, len(values) - 1\n"
    "        while lo <= hi:\n"
    "            y, z = values[lo], values[hi]\n"
    "            total = x + y + z\n"
    "            if total < 0:\n"
    "                lo += 1\n"
    "            elif total > 0:\n"
    "                hi -= 1\n"
    "            else:\n"
    "                if a.count(x) >= 1 + (x == y) + (x == z) and (\n"
    "                    y == x or a.count(y) >= 1 + (y == z)\n"
    "                ):\n"
    "                    out.append((x, y, z))\n"
    "                lo += 1\n"
    "                hi -= 1\n"
    "    return out\n"
)
SURFACE = {"triple": SOURCE_TRIPLE, "two_pointer": SOURCE_TWO_POINTER}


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


def namespace_of(source):
    namespace = {}
    exec(compile(source, "t.py", "exec"), namespace)  # noqa: S102
    return namespace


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
@pytest.mark.parametrize(
    "a, expected",
    [
        ([], []),
        ([-1, 0, 1], [(-1, 0, 1)]),
        ([-1, 0, 1, 2, -1, -4], [(-1, -1, 2), (-1, 0, 1)]),  # the classic
        ([0, 0, 0, 0], [(0, 0, 0)]),  # three of the four zeros
        ([-2, 2, -4, -3, 4], []),  # no realizable zero triple
        ([1, 2, 3], []),
    ],
)
def test_oracle_values_by_hand(a, expected):
    assert acl.oracle_three_sum(a) == expected


def test_oracle_matches_position_triples():
    # independent reference: sorted value tuples of three distinct positions
    def reference(a):
        seen, out = set(), []
        for i, j, k in itertools.combinations(range(len(a)), 3):
            t = tuple(sorted((a[i], a[j], a[k])))
            if sum(t) == 0 and t not in seen:
                seen.add(t)
                out.append(t)
        return sorted(out)

    import random

    rng = random.Random(11)
    for _ in range(200):
        a = [rng.randint(-4, 4) for _ in range(rng.randint(0, 9))]
        assert [tuple(t) for t in acl.oracle_three_sum(a)] == reference(a), a


# -- edge cases (Rule 29): empty, all equal, bools ----------------------------
@pytest.mark.parametrize(
    "a, expected",
    [
        ([], []),
        ([0], []),
        ([0, 0, 0], [(0, 0, 0)]),
        ([True, False, 1], []),  # 1 == True: values collapse to {False, True}, no zero triple
    ],
)
def test_edge_cases(a, expected):
    for name in impls(False):
        assert acl.run_safe(lib(name), (a,)) == ("ok", expected), (name, a)


# -- falsification: the decoy is kept for a minimal counterexample -----------
def test_decoy_fails_on_its_counterexample():
    # no deduplication: [0, 0, 0, 0] reports (0, 0, 0) twice, not once
    assert lib("three_sum_dup_decoy")([0, 0, 0, 0]) == [(0, 0, 0), (0, 0, 0)]
    assert acl.oracle_three_sum([0, 0, 0, 0]) == [(0, 0, 0)]


# -- wiring: --run identifies every user form ---------------------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    fn = next(f for f in report["functions"] if f["name"] == "three_sum")
    assert fn["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_triple_loop_to_the_sorted_scan(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE_TRIPLE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library three_sum_sorted"
    namespace = namespace_of(out.read_text())
    assert namespace["three_sum"]([-1, 0, 1, 2, -1, -4]) == [(-1, -1, 2), (-1, 0, 1)]
    assert namespace["three_sum"]([0, 0, 0, 0]) == [(0, 0, 0)]
    assert namespace["three_sum"]([]) == []


# -- growth: the triple loop is cubic in lines, the sorted scan quadratic -----
def test_growth_slow_cubic_fast_quadratic():
    spec = acl.SPECS[SPEC]
    slow = measure_growth(lib("three_sum_triples"), spec, [50, 100, 200, 400])
    fast = measure_growth(lib("three_sum_sorted"), spec, [50, 100, 200, 400])
    assert slow.slope > 2.5
    assert fast.label == "~n^2"
    assert slow.slope - fast.slope > 1  # the ranking winner is decisive


# -- adversarial: the two-pointer scan must not lose a pair -------------------
@pytest.mark.parametrize("n", range(0, 8))
def test_every_pair_at_every_length(n):
    rng = __import__("random").Random(n)
    for _ in range(20):
        a = [rng.randint(-3, 3) for _ in range(n)]
        expected = acl.oracle_three_sum(a)
        for name in ("three_sum_triples", "three_sum_sorted"):
            assert lib(name)(list(a)) == expected, (name, a)
