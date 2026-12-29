"""Tests for the two_sum, unique, drain, window_sum and interleave problems."""

from __future__ import annotations

import argparse
import itertools
import math
import random
from pathlib import Path

import pytest

import quadfix.acl as acl

ROOT = Path(__file__).resolve().parents[1]
SAMPLE = ROOT / "samples" / "sample.py"
NEW = ("two_sum", "unique", "drain", "window_sum", "interleave")


def lib(name):
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)
    return acl.load(src, f"test:{name}")


def impls(spec, decoy):
    return [n for n, s, d, _src in acl.LIBRARY_SOURCES if s == spec and d == decoy]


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


# -- control first: the oracle against itself must pass (Rule 19) -----------
@pytest.mark.parametrize("spec", NEW)
def test_oracle_passes_its_own_spec(spec):
    cex, checked = acl.SPECS[spec].verify(acl.SPECS[spec].oracle)
    assert cex is None and checked >= 1


@pytest.mark.parametrize("spec", NEW)
def test_library_passes_and_decoys_fail(spec):
    assert impls(spec, False) and impls(spec, True)
    for name in impls(spec, False):
        assert acl.SPECS[spec].verify(lib(name))[0] is None, name
    for name in impls(spec, True):
        assert acl.SPECS[spec].verify(lib(name))[0] is not None, name


# -- oracles, derived by hand from the definitions -------------------------
def test_oracle_values_by_hand():
    assert acl.oracle_two_sum([0, 1, 2, 3], 3) == (0, 3)
    assert acl.oracle_two_sum([1, 1], 3) is None
    assert acl.oracle_unique([1, True, 2, 1]) == [1, 2]
    assert acl.oracle_drain([]) == 0
    assert acl.oracle_window_sum([1, 2, 3], 2) == [3, 5]
    assert acl.oracle_window_sum([1], 2) == []
    # Figure 1 of Bader-Moret-Yan, as labels: 0 1 0 1 interleave, 2 stands alone
    assert acl.oracle_interleave([0, 1, 0, 1, 2, 2]) == [0, 0, 0, 0, 4, 4]
    assert acl.oracle_interleave([0, 1, 1, 0]) == [0, 1, 1, 0]  # nested, not crossing


# -- decoys: the minimal counterexample each one is kept for ---------------
def test_regression_unique_fromkeys_guarded_keeps_order_and_unhashables():
    fn = lib("unique_fromkeys_guarded")
    assert fn([3, 1, 3, 2, 1]) == [3, 1, 2]
    assert fn([[0], [0], 1, True]) == [[0], 1]
    got = fn([acl.NAN, acl.NAN, float("nan")])
    assert len(got) == 2 and got[0] is acl.NAN and got[1] != got[1]
    assert fn(iter([1, [2], 1, [2]])) == [1, [2]]


def test_decoys_fail_on_their_counterexample():
    assert lib("two_sum_onepass_decoy")([0, 1, 2, 3], 3) == (1, 2)
    assert acl.run_safe(lib("unique_fromkeys_decoy"), ([[0]],)) == ("raise", "TypeError")
    assert lib("drain_pop_decoy")([0.1, 0.2, 0.3]) != acl.oracle_drain([0.1, 0.2, 0.3])
    assert lib("wsum_offbyone_decoy")([-1, 1], 1) == [-1, -1]
    assert acl.run_safe(lib("interleave_ownend_decoy"), ([0, 1, 0, 1],)) == (
        "raise",
        "IndexError",
    )


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "spec, args",
    [
        ("two_sum", ([], 0)),
        ("two_sum", ([1], 2)),
        ("two_sum", ([True, 1], 2)),
        ("two_sum", ([-3, -3], -6)),
        ("two_sum", ([0.1, 0.2], 0.1 + 0.2)),
        ("unique", ([],)),
        ("unique", ([acl.NAN, acl.NAN, float("nan")],)),
        ("unique", ([[0], [0], 1, True],)),
        ("drain", ([],)),
        ("drain", ([1e16, 1.0, -1e16],)),
        ("window_sum", ([], 1)),
        ("window_sum", ([1e16, 1, -1e16, 1], 2)),
        ("window_sum", ([True, True, -5], 2)),
        ("interleave", ([],)),
        ("interleave", ([7],)),
        ("interleave", ([5, 5, 5],)),
        ("interleave", ([acl.NAN, 1, acl.NAN, 1],)),
        ("interleave", ([[0], 1, [0], 1],)),
        ("interleave", ([1, "a", True, "a"],)),
    ],
)
def test_edge_cases_match_oracle(spec, args):
    expected = acl.SPECS[spec].oracle(*acl.copy_args(args))
    for name in impls(spec, False):
        assert acl.run_safe(lib(name), args) == ("ok", expected), name


# -- falsification: exactness guards, not luck (Rule 23) ---------------------
def test_regression_two_sum_float_guard():
    # 0.1 + 0.2 == t, but t - 0.1 != 0.2: a dict of complements misses it
    t = 0.1 + 0.2
    assert t - 0.1 != 0.2
    assert lib("two_sum_guarded")([0.1, 0.2], t) == (0, 1)


def test_regression_window_sum_float_guard():
    # running: 0.1 - (-1) - 1 == 0.10000000000000009, but sum([0.1]) == 0.1
    a = [-1, 0.1]
    assert lib("wsum_unguarded_decoy")(a, 1) != acl.oracle_window_sum(a, 1)
    assert lib("wsum_running")(a, 1) == acl.oracle_window_sum(a, 1)


def test_drain_empties_the_queue_like_the_original():
    for name in impls("drain", False):
        queue = [1, 2, 3]
        lib(name)(queue)
        assert queue == [], name


# -- adversarial: seeded random sequences, independent brute force ----------
def test_interleave_stack_matches_brute_force_exhaustively():
    stack = lib("interleave_stack")
    for n in range(9):
        for a in itertools.product(range(4), repeat=n):
            assert stack(list(a)) == acl.oracle_interleave(list(a)), a


def test_two_sum_adversarial_random_ints():
    rng = random.Random(7)
    fast = lib("two_sum_guarded")
    for _ in range(2000):
        a = [rng.randint(-5, 5) for _ in range(rng.randint(0, 12))]
        t = rng.randint(-10, 10)
        assert fast(a, t) == acl.oracle_two_sum(a, t), (a, t)


def test_interleave_nan_objects_are_distinct_labels():
    # two NaN objects are never ==, so [nan1, 0, nan2, 0] does not interleave
    a = [float("nan"), 0, float("nan"), 0]
    assert lib("interleave_stack")(a) == [0, 1, 2, 1]
    assert math.isnan(a[0]) and a[0] is not a[2]


# -- linear growth of the replacements ---------------------------------------
@pytest.mark.parametrize(
    "name", ["two_sum_guarded", "unique_guarded", "wsum_running", "interleave_stack"]
)
def test_replacement_measures_linear(name):
    spec = next(s for n, s, _d, _src in acl.LIBRARY_SOURCES if n == name)
    assert acl.measure_growth(lib(name), acl.SPECS[spec], [50, 100, 200]).label == "~n"


@pytest.mark.parametrize("name", ["two_sum_pairs", "interleave_arcs"])
def test_slow_version_measures_quadratic(name):
    spec = next(s for n, s, _d, _src in acl.LIBRARY_SOURCES if n == name)
    assert acl.measure_growth(lib(name), acl.SPECS[spec], [50, 100, 200]).label == "~n^2"


# -- wiring: --run identifies the sample functions -----------------------------
def test_run_identifies_new_sample_functions():
    report = acl.analyze_program(str(SAMPLE), SAMPLE.read_text(), opts())
    found = {f["name"]: (f["dynamic"] or {}).get("identified_as") for f in report["functions"]}
    assert found["two_sum"] == "two_sum"
    assert found["unique_in_order"] == "unique"
    assert found["drain"] == "drain"
    assert found["rolling_total"] == "window_sum"
    assert found["linked_groups"] == "interleave"


def test_regression_replacement_ranking_sees_c_builtin_work():
    # wsum_slices is ~n in line counts but ~n*k in time: never the replacement
    acl._REPLACEMENTS.pop("window_sum", None)
    _src, origin = acl.replacement_for("window_sum")
    assert origin == "library wsum_running"


CEGIS_SOLVED = {"unique"}  # the set_filter sketch


@pytest.mark.parametrize(
    "spec, fast",
    [
        ("two_sum", "two_sum_guarded"),
        ("unique", "unique_guarded"),
        ("drain", "drain_iter"),
        ("interleave", "interleave_stack"),
    ],
)
def test_replacement_is_the_fast_library_version(spec, fast):
    # a spec a CEGIS sketch solves takes the synthesized form instead
    expected = "synthesized by CEGIS" if spec in CEGIS_SOLVED else f"library {fast}"
    assert acl.replacement_for(spec)[1] == expected
