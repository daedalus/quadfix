"""Tests for mode: sorted distinct values with maximal frequency."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl
from quadfix.growth import growth_label, measure_growth

SPEC = "mode"
SOURCE_COUNT = (
    "def mode(a):\n"
    "    if not a:\n"
    "        return []\n"
    "    counts = [a.count(x) for x in a]\n"
    "    top = max(counts)\n"
    "    return sorted({x for x, c in zip(a, counts) if c == top})\n"
)
SOURCE_COUNTER = (
    "def mode(a):\n"
    "    if not a:\n"
    "        return []\n"
    "    from collections import Counter\n"
    "    counts = Counter(a)\n"
    "    top = max(counts.values())\n"
    "    return sorted(x for x, c in counts.items() if c == top)\n"
)
SOURCE_SUMSORT = (
    "def mode(a):\n"
    "    b = sorted(a)\n"
    "    best = []\n"
    "    top = 0\n"
    "    i = 0\n"
    "    while i < len(b):\n"
    "        j = i\n"
    "        while j < len(b) and b[j] == b[i]:\n"
    "            j += 1\n"
    "        if j - i > top:\n"
    "            top = j - i\n"
    "            best = [b[i]]\n"
    "        elif j - i == top:\n"
    "            best.append(b[i])\n"
    "        i = j\n"
    "    return best\n"
)
SURFACE = {"count": SOURCE_COUNT, "counter": SOURCE_COUNTER, "sumsort": SOURCE_SUMSORT}


def lib(name):
    src = next(s for n, _s, _d, s in acl.LIBRARY_SOURCES if n == name)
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


def test_oracle_passes_its_own_spec():
    cex, checked = acl.SPECS[SPEC].verify(acl.SPECS[SPEC].oracle)
    assert cex is None and checked >= 1


def test_library_passes_and_decoys_fail():
    assert impls(False) and impls(True)
    for name in impls(False):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is None, name
    for name in impls(True):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is not None, name


@pytest.mark.parametrize(
    "a, expected",
    [
        ([], []),
        ([5], [5]),
        ([2, 3, 4, 5, 2, 2, 4, 4, 2], [2]),
        ([2, 4], [2, 4]),
        ([3, 1, 2], [1, 2, 3]),
        ([1, 1, 2, 3], [1]),
        ([7, 7, 7], [7]),
    ],
)
def test_oracle_values_by_hand(a, expected):
    assert acl.oracle_mode(a) == expected


@pytest.mark.parametrize(
    "a, expected",
    [
        ([], []),
        ([9], [9]),
        ([4, 4, 4], [4]),
        ([True, 1, 0], [True]),  # True == 1: same value, sorted keeps first seen
        ([-1, -1, 2], [-1]),
    ],
)
def test_edge_cases(a, expected):
    for name in impls(False):
        assert acl.run_safe(lib(name), (list(a),)) == ("ok", expected), (name, a)


def test_decoy_fails_on_its_counterexample():
    # median of [1,1,2,3] is 2, the mode is [1]
    assert lib("mode_median_decoy")([1, 1, 2, 3]) == [2]
    assert acl.oracle_mode([1, 1, 2, 3]) == [1]


@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    fn = next(f for f in report["functions"] if f["name"] == "mode")
    assert fn["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_count_to_the_counter_form(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE_COUNT, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library mode_counter"
    namespace = namespace_of(out.read_text())
    assert namespace["mode"]([1, 1, 2, 3]) == [1]
    assert namespace["mode"]([2, 4]) == [2, 4]
    assert namespace["mode"]([]) == []


def test_growth_slow_quadratic_fast_linear():
    spec = acl.SPECS[SPEC]
    timed = acl.time_growth(lib("mode_count"), spec.worst, [1000, 2000, 4000, 8000])
    assert growth_label(timed["slope"]) == "~n^2"
    fast = measure_growth(lib("mode_counter"), spec, [50, 100, 200, 400])
    assert fast.label == "~n"
