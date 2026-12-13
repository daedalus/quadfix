"""Tests for weighted_interval_scheduling: largest total profit of non-overlapping jobs."""

from __future__ import annotations

import argparse
import itertools
import random

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "weighted_interval_scheduling"
SOURCE_RECURSIVE = (
    "def best_profit(jobs):\n    ordered = sorted(jobs)\n\n    def rec(i, last):\n"
    "        if i == len(ordered):\n            return 0\n"
    "        best = rec(i + 1, last)\n        s, f, p = ordered[i]\n"
    "        if last is None or s >= last:\n            best = max(best, p + rec(i + 1, f))\n"
    "        return best\n\n    return rec(0, None)\n"
)
SOURCE_QUADRATIC_DP = (
    "def best_profit(jobs):\n    ordered = sorted(jobs, key=lambda j: j[1])\n    best = []\n"
    "    for i, (s, f, p) in enumerate(ordered):\n        take = p\n"
    "        for k in range(i):\n            if ordered[k][1] <= s:\n"
    "                take = max(take, best[k] + p)\n"
    "        best.append(max(take, best[-1] if best else 0))\n"
    "    return best[-1] if best else 0\n"
)
SURFACE = {"recursive": SOURCE_RECURSIVE, "quadratic_dp": SOURCE_QUADRATIC_DP}


def reference(jobs):
    # independent of the oracle and of the library (Rule 27): DP over finish times
    # with a linear scan for the last compatible job
    ordered = sorted(jobs, key=lambda j: (j[1], j[0]))
    table = [0] * (len(ordered) + 1)
    for i, (s, _f, p) in enumerate(ordered, 1):
        prior = max((k for k in range(i) if k == 0 or ordered[k - 1][1] <= s), default=0)
        table[i] = max(table[i - 1], table[prior] + p)
    return table[-1]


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


def test_oracle_matches_the_independent_reference():
    spec = acl.SPECS[SPEC]
    for args in itertools.chain(spec._exhaustive(), spec._random(random.Random(7))):
        assert spec.oracle(*acl.copy_args(args)) == reference(*acl.copy_args(args)), args


@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][0]["dynamic"]["identified_as"] == SPEC


# -- oracle by hand, from the definition (Rule 27) ---------------------------
@pytest.mark.parametrize(
    "jobs, expected",
    [
        ([[1, 3, 5], [2, 4, 6], [3, 5, 2]], 7),  # first + third, touching at 3
        ([[0, 1, 1], [0, 2, 5]], 5),  # the profitable long job beats the early one
        ([[0, 1, 1], [1, 2, 1]], 2),  # touching is compatible
        ([], 0),
        ([[0, 5, 0]], 0),
        ([[0, 3, 4], [1, 2, 2], [2, 3, 2]], 4),  # one long job ties two short ones
    ],
)
def test_oracle_values_by_hand(jobs, expected):
    assert acl.SPECS[SPEC].oracle(jobs) == expected


# -- edge cases (Rule 29): empty, one job, identical jobs, zero profit ----------
@pytest.mark.parametrize(
    "jobs",
    [[], [[0, 1, 3]], [[0, 2, 3], [0, 2, 3]], [[0, 1, 0], [1, 2, 0]], [[5, 6, 1], [0, 1, 2]]],
)
def test_edge_cases_match_the_reference(jobs):
    for name in impls(False):
        assert acl.run_safe(lib(name), ([list(j) for j in jobs],)) == ("ok", reference(jobs)), (
            name,
            jobs,
        )


# -- falsification: each decoy is kept for a minimal counterexample ------------
@pytest.mark.parametrize(
    "decoy, jobs",
    [
        ("weighted_interval_scheduling_earliest_finish_decoy", [[0, 1, 1], [0, 2, 5]]),
        ("weighted_interval_scheduling_strict_decoy", [[0, 1, 1], [1, 2, 1]]),
    ],
)
def test_decoys_fail_on_their_counterexample(decoy, jobs):
    assert lib(decoy)([list(j) for j in jobs]) != reference(jobs)


# -- adversarial: unsorted input, the argument is not mutated ---------------------
def test_unsorted_input_and_no_mutation():
    jobs = [[3, 5, 2], [1, 3, 5], [2, 4, 6]]
    snapshot = [list(j) for j in jobs]
    for name in impls(False):
        assert lib(name)(jobs) == 7, name
        assert jobs == snapshot, name


@pytest.mark.parametrize("seed", range(5))
def test_random_jobs_match_the_reference(seed):
    rng = random.Random(seed)
    for _ in range(60):
        jobs = []
        for _ in range(rng.randint(0, 40)):
            s = rng.randint(0, 30)
            jobs.append([s, s + rng.randint(1, 8), rng.randint(0, 20)])
        assert lib("weighted_interval_scheduling_dp")(jobs) == reference(jobs), jobs


# -- wiring --------------------------------------------------------------------
def test_run_rewrites_the_recursion(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE_RECURSIVE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library weighted_interval_scheduling_dp"
    namespace = namespace_of(out.read_text())
    assert namespace["best_profit"]([[1, 3, 5], [2, 4, 6], [3, 5, 2]]) == 7
    assert namespace["best_profit"]([]) == 0


# -- growth ------------------------------------------------------------------------
def test_growth_slow_quadratic_fast_linear():
    spec = acl.SPECS[SPEC]
    slow = measure_growth(lib("weighted_interval_scheduling_rec"), spec, [50, 100, 200, 400])
    fast = measure_growth(lib("weighted_interval_scheduling_dp"), spec, [50, 100, 200, 400])
    assert slow.label == "~n^2"
    assert fast.label == "~n"
