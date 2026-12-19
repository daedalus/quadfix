"""Tests for the tier-1 problems: prefix/suffix scans, list membership, counting, hoisting."""

from __future__ import annotations

import argparse
import ast
import math
import sys

import pytest

import quadfix.acl as acl
from quadfix.common import COMPENSATED_SUM_SINCE
from quadfix.library import load_library

NAN = acl.NAN
SPEC_NAMES = [
    "prefix_sums",
    "suffix_max",
    "prefix_min",
    "filter_in",
    "subset_check",
    "count_each",
    "normalized",
    "min_shifted",
    "max_scaled",
]
# spec -> (source a user would write, replacement the library must pick)
WIRING = {
    "prefix_sums": (
        "def run_totals(a):\n    return [sum(a[: i + 1]) for i in range(len(a))]\n",
        "library psum_running",
    ),
    "suffix_max": (
        "def tail_max(a):\n    return [max(a[i:]) for i in range(len(a))]\n",
        "synthesized by CEGIS",  # the running sketch solves it, reversed prefix max
    ),
    "prefix_min": (
        "def head_min(a):\n    return [min(a[: i + 1]) for i in range(len(a))]\n",
        "synthesized by CEGIS",  # the frontier sketch solves it, as prefix_max
    ),
    "filter_in": (
        "def keep_seen(items, seen):\n    return [x for x in items if x in seen]\n",
        "synthesized by CEGIS",  # the set_filter sketch solves it
    ),
    "subset_check": (
        "def covered(items, pool):\n    return all(x in pool for x in items)\n",
        "synthesized by CEGIS",  # the set_all sketch solves it
    ),
    "count_each": (
        "def tally(a):\n    return [a.count(x) for x in a]\n",
        "library count_each_guarded",
    ),
    "normalized": (
        "def shares(a):\n    return [x / sum(a) for x in a]\n",
        "synthesized by CEGIS",  # the hoist sketch solves it
    ),
    "min_shifted": (
        "def from_floor(a):\n    return [x - min(a) for x in a]\n",
        "synthesized by CEGIS",  # the hoist sketch solves it
    ),
    "max_scaled": (
        "def to_peak(a):\n    return [x / max(a) for x in a]\n",
        "synthesized by CEGIS",  # the hoist sketch solves it
    ),
}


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
@pytest.mark.parametrize("spec", SPEC_NAMES)
def test_oracle_passes_its_own_spec(spec):
    cex, checked = acl.SPECS[spec].verify(acl.SPECS[spec].oracle)
    assert cex is None and checked >= 1


@pytest.mark.parametrize("spec", SPEC_NAMES)
def test_library_passes_and_decoys_fail(spec):
    assert impls(spec, False) and impls(spec, True)
    for name in impls(spec, False):
        assert acl.SPECS[spec].verify(lib(name))[0] is None, name
    for name in impls(spec, True):
        assert acl.SPECS[spec].verify(lib(name))[0] is not None, name


@pytest.mark.parametrize("spec", SPEC_NAMES)
def test_every_spec_has_a_fast_library_version(spec):
    # a replacement exists and its growth is lower than the slow reference's
    acl._REPLACEMENTS.pop(spec, None)
    assert acl.replacement_for(spec)[1] == WIRING[spec][1]


# -- oracles by hand, from the definition -------------------------------------
def test_oracle_values_by_hand():
    assert acl.oracle_prefix_sums([3, -1, 2]) == [3, 2, 4]
    assert acl.oracle_prefix_sums([]) == []
    assert acl.oracle_suffix_max([1, 3, 2]) == [3, 3, 2]
    assert acl.oracle_prefix_min([3, 1, 2]) == [3, 1, 1]
    assert acl.oracle_filter_in([3, 1, 3, 2], [3]) == [3, 3]  # order and repeats kept
    assert acl.oracle_filter_in([True, 2], [1]) == [True]  # 1 == True
    assert acl.oracle_subset_check([1, 1], [1]) is True  # repeats in a are fine
    assert acl.oracle_subset_check([], []) is True
    assert acl.oracle_subset_check([1, 2], [1]) is False
    assert acl.oracle_count_each([5, 6, 5]) == [2, 1, 2]
    assert acl.oracle_normalized([1, 3]) == [0.25, 0.75]
    assert acl.oracle_min_shifted([4, 6, 5]) == [0, 2, 1]
    assert acl.oracle_max_scaled([2, 4]) == [0.5, 1.0]


# -- edge cases (Rule 29): the library must agree with the oracle ---------------
EDGES = {
    "prefix_sums": [([],), ([1],), ([2, 2, 2],), ([-1, -2],), ([0.1, 0.2, 0.3],), ([True, 1.0],)],
    "suffix_max": [([],), ([1],), ([2, 2, 2],), ([-1, -2],), ([-3, -1, -2],)],
    "prefix_min": [([],), ([1],), ([2, 2, 2],), ([-1, -2],), ([3, 5, 4],)],
    "filter_in": [
        ([], []),
        ([1], [1]),
        ([5, 5, 5], [5]),
        ([5, 5, 5], [6]),
        ([True, 1.0, 2], [1]),
        ([NAN, NAN, float("nan")], [NAN]),  # shared NaN matches by identity only
        ([[0], 1, [0]], [[0]]),  # unhashable items in both lists
        ([[0], 1], [2]),
        ([1, 2], [[0], 1]),
    ],
    "subset_check": [
        ([], []),
        ([], [1]),
        ([1], []),
        ([1, 1], [1]),
        ([True], [1]),
        ([NAN], [NAN]),
        ([float("nan")], [NAN]),
        ([[0]], [[0]]),
        ([[0], 1], [1]),
    ],
    "count_each": [
        ([],),
        ([1],),
        ([5, 5, 5],),
        ([True, 1, 1.0],),
        ([NAN, NAN, float("nan")],),
        ([[0], 1, [0]],),
        ([-1, -1, 0],),
    ],
    "normalized": [([],), ([1],), ([0],), ([1, -1],), ([0.1, 0.2, 0.7],), ([True, 3],)],
    "min_shifted": [([],), ([1],), ([-1, -2],), ([0.1, 0.7],), ([2, 2],)],
    "max_scaled": [([],), ([1],), ([0],), ([-1, -2],), ([0.1, 0.7],), ([0, 0, -1],)],
}


@pytest.mark.parametrize(
    "spec,args", [(s, a) for s, cases in EDGES.items() for a in cases], ids=lambda v: str(v)[:30]
)
def test_edge_cases_match_oracle(spec, args):
    expected = acl.run_safe(acl.SPECS[spec].oracle, args)
    for name in impls(spec, False):
        assert acl.run_safe(lib(name), args) == expected, name


# -- adversarial: the guards are what separate the fast version from the decoy ---
# sum() is a plain running total before 3.12: there the unguarded decoy is exact
COMPENSATED_SUM = pytest.mark.skipif(
    sys.version_info < COMPENSATED_SUM_SINCE, reason="sum() compensates floats only since 3.12"
)


@COMPENSATED_SUM
def test_running_sum_is_not_used_on_floats():
    # float rounding drifts from sum(): [1e16, 1.0, -1e16] -> sum of a prefix differs
    data = [1e16, 1.0, 1.0, -1e16, 0.1, 0.2]
    assert lib("psum_running")(data) == acl.oracle_prefix_sums(data)
    assert lib("psum_unguarded_decoy")(data) != acl.oracle_prefix_sums(data)


def test_regression_prefix_sums_subclass_keeps_its_own_addition():
    class Loud(int):
        def __add__(self, other):
            return 99

    data = [Loud(1), 2]
    assert lib("psum_running")(data) == acl.oracle_prefix_sums(data)


def test_regression_filter_in_keeps_generator_input():
    # the unhashable fallback rereads xs: a one-shot iterator must be listed first
    def gen():
        yield 1
        yield [2]
        yield 3

    assert lib("filter_in_guarded")(gen(), [[2], 3]) == [[2], 3]
    assert lib("filter_in_guarded")(gen(), iter([[2], 3])) == [[2], 3]


def test_regression_subset_check_keeps_generator_input():
    def gen():
        yield 1
        yield [2]

    assert lib("subset_guarded")(gen(), [[2], 1]) is True
    assert lib("subset_guarded")(gen(), iter([1])) is False


def test_count_each_nan_identity():
    shared = [NAN, NAN, float("nan")]
    assert lib("count_each_guarded")(shared) == [2, 2, 1]
    assert lib("count_each_guarded")(shared) == acl.oracle_count_each(shared)


# -- falsification: each decoy is kept for a minimal counterexample --------------
DECOY_CEX = {
    "psum_offbyone_decoy": ([1, 2],),
    "smax_forward_decoy": ([1, 3, 2],),
    "pmin_zero_decoy": ([2, 3],),
    "filter_in_hash_decoy": ([], [[0]]),
    "filter_in_inter_decoy": ([3, 1, 3], [3]),
    "subset_hash_decoy": ([], [[0]]),
    "subset_count_decoy": ([1, 1], [1]),
    "count_each_hash_decoy": ([[0]],),
    "count_each_later_decoy": ([1, 1],),
    "norm_running_decoy": ([1, 3],),
    "minshift_running_decoy": ([3, 1],),
    "maxscale_running_decoy": ([1, 3],),
}


@pytest.mark.parametrize("name", sorted(DECOY_CEX))
def test_decoys_fail_on_their_counterexample(name):
    spec = next(s for n, s, d, _ in acl.LIBRARY_SOURCES if n == name)
    args = DECOY_CEX[name]
    assert acl.run_safe(lib(name), args) != acl.run_safe(acl.SPECS[spec].oracle, args)


@COMPENSATED_SUM
def test_unguarded_float_decoy_is_in_the_library():
    assert "psum_unguarded_decoy" in impls("prefix_sums", True)


# -- hoisting keeps the exception behaviour of the slow form -----------------------
@pytest.mark.parametrize("spec", ["normalized", "max_scaled"])
def test_zero_denominator_raises_like_the_oracle(spec):
    for name in impls(spec, False):
        assert acl.run_safe(lib(name), ([0, 0],)) == ("raise", "ZeroDivisionError"), name
        assert acl.run_safe(lib(name), ([],)) == ("ok", []), name


def test_min_shifted_empty_does_not_raise():
    for name in impls("min_shifted", False):
        assert acl.run_safe(lib(name), ([],)) == ("ok", []), name


def test_normalized_values_independent_of_code_under_test():
    data = [0.1, 0.2, 0.7]
    total = math.fsum(data)  # independent of sum(): close, not bit-equal
    got = lib("norm_hoisted")(data)
    assert all(abs(g - x / total) < 1e-12 for g, x in zip(got, data, strict=True))


# -- wiring: --run identifies it, times it, rewrites it ------------------------------
@pytest.mark.parametrize("spec", SPEC_NAMES)
def test_run_identifies_and_rewrites(spec, tmp_path):
    source, origin = WIRING[spec]
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", source, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == spec
    assert dyn["replacement"]["origin"] == origin
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    fn = ns[ast.parse(source).body[0].name]  # not `deque` etc. imported by the rewrite
    args = acl.SPECS[spec].cases()[1][0][0]
    assert acl.run_safe(fn, args) == acl.run_safe(acl.SPECS[spec].oracle, args)


def _library_file(tmp_path, min_python):
    path = tmp_path / "library.toml"
    path.write_text(
        '[[impl]]\nname = "plain"\nspec = "s"\ndecoy = true\nsrc = \'def f(): pass\'\n\n'
        '[[impl]]\nname = "gated"\nspec = "s"\ndecoy = true\n'
        f"min_python = \"{min_python}\"\nsrc = 'def g(): pass'\n"
    )
    return path


def test_regression_decoy_needs_its_interpreter(tmp_path):
    # a decoy whose defect only exists on a newer Python is no decoy before it:
    # psum_unguarded_decoy passes prefix_sums on 3.11, where sum() does not compensate
    newer = f"{sys.version_info[0]}.{sys.version_info[1] + 1}"
    names = [e[0] for e in load_library(_library_file(tmp_path, newer))]
    assert names == ["plain"]


def test_regression_decoy_kept_on_its_interpreter(tmp_path):
    # control: the running interpreter meets the floor, so the entry stays
    here = f"{sys.version_info[0]}.{sys.version_info[1]}"
    names = [e[0] for e in load_library(_library_file(tmp_path, here))]
    assert names == ["plain", "gated"]


def test_regression_every_library_decoy_is_caught_here():
    # Rule 19 on this interpreter: every decoy loaded must fail its spec
    for name, spec, decoy, _src in acl.LIBRARY_SOURCES:
        if decoy:
            assert acl.SPECS[spec].verify(lib(name))[0] is not None, name
