"""Tests for the problems ported from daedalus/fuzzer: reversal_distance,
edge_components, tree_distance_sums, paint_spans, overlap_count,
subtree_shapes, centered and pareto_front."""

from __future__ import annotations

import argparse
import itertools
import random

import pytest

import quadfix.acl as acl

NEW = (
    "reversal_distance",
    "edge_components",
    "tree_distance_sums",
    "paint_spans",
    "overlap_count",
    "subtree_shapes",
    "centered",
    "pareto_front",
)
SLOW_FAST = [
    ("revdist_overlap", "revdist_stack"),
    ("ecomp_propagate", "ecomp_unionfind"),
    ("tdist_bfs", "tdist_reroot"),
    ("paint_rescan", "paint_skiplist"),
    ("overlap_pairs", "overlap_bisect"),
    ("shapes_serialize", "shapes_intern"),
    ("center_rescan", "center_hoisted"),
    ("pareto_pairs", "pareto_sweep"),
]


def lib(name):
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)
    return acl.load(src, f"test:{name}")


def impls(spec, decoy):
    return [n for n, s, d, _src in acl.LIBRARY_SOURCES if s == spec and d == decoy]


def spec_of(name):
    return next(s for n, s, _d, _src in acl.LIBRARY_SOURCES if n == name)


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


# -- oracles, derived by hand from the definitions (Rule 27) ----------------
def test_oracle_values_by_hand():
    assert acl.oracle_reversal_distance([]) == 0
    assert acl.oracle_reversal_distance([-1]) == 1
    assert acl.oracle_reversal_distance([-2, -1]) == 1  # reverse everything
    assert acl.oracle_reversal_distance([2, 1]) == 3  # a hurdle
    assert acl.oracle_edge_components([[1], [1, 2], [2]]) == [0, 0, 0]
    assert acl.oracle_edge_components([[1], [], [1]]) == [0, 1, 0]
    assert acl.oracle_tree_distance_sums([-1, 0, 1]) == [3, 2, 3]  # path
    assert acl.oracle_tree_distance_sums([-1, 0, 0, 0]) == [3, 5, 5, 5]  # star
    assert acl.oracle_paint_spans([(1, 2), (0, 2)]) == [1, 0, 0]
    assert acl.oracle_paint_spans([(0, 0), (2, 1)]) == [-1, -1, 1]
    assert acl.oracle_overlap_count([(0, 2), (1, 2), (3, 1)]) == [1, 1, 0]
    # node 1 has leaves (0, 1), node 4 the same leaves mirrored: different shapes
    parents, labels = [-1, 0, 1, 1, 0, 4, 4], [0, 0, 0, 1, 0, 1, 0]
    assert acl.oracle_subtree_shapes(parents, labels) == [0, 1, 2, 3, 4, 3, 2]
    assert acl.oracle_centered([1, 2, 3]) == [-1.0, 0.0, 1.0]
    assert acl.oracle_pareto_front([(0, 1), (1, 0), (0, 0), (1, 0)]) == [0, 1, 3]


# -- decoys: the minimal counterexample each one is kept for ---------------
def test_decoys_fail_on_their_counterexample():
    assert lib("revdist_nohurdle_decoy")([2, 1]) == 2
    assert lib("ecomp_onepass_decoy")([[0], [1], [0, 1]]) == [0, 1, 0]
    assert lib("tdist_subtree_decoy")([-1, 0]) == [1, 0]
    assert lib("paint_firstbyte_decoy")([(0, 1), (0, 2)]) == [0, -1]
    assert lib("overlap_touching_decoy")([(0, 1), (1, 1)]) == [1, 1]
    assert lib("center_running_decoy")([1, -1]) == [0.0, -1.0]
    assert lib("pareto_strict_decoy")([(0, 0), (0, 0)]) == [0]
    parents, labels = [-1, 0, 1, 1, 0, 4, 4], [0, 0, 0, 1, 0, 1, 0]
    assert lib("shapes_unordered_decoy")(parents, labels) == [0, 1, 2, 3, 1, 3, 2]


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "spec, args",
    [
        ("reversal_distance", ([],)),
        ("reversal_distance", ([1],)),
        ("edge_components", ([],)),
        ("edge_components", ([[], []],)),
        ("edge_components", ([[1], [True]],)),
        ("edge_components", ([[acl.NAN], [acl.NAN]],)),
        ("edge_components", ([[float("nan")], [float("nan")]],)),
        ("edge_components", ([[-1, -1], [-1]],)),
        ("tree_distance_sums", ([],)),
        ("tree_distance_sums", ([-1],)),
        ("paint_spans", ([],)),
        ("paint_spans", ([(3, 0)],)),
        ("paint_spans", ([(0, 2)] * 3,)),
        ("overlap_count", ([],)),
        ("overlap_count", ([(-3, 1)],)),
        ("overlap_count", ([(-2, 2), (-1, 1), (0, 1)],)),
        ("subtree_shapes", ([], [])),
        ("subtree_shapes", ([-1], ["x"])),
        ("subtree_shapes", ([-1, 0, 0], [1, True, 1.0])),
        ("centered", ([],)),
        ("centered", ([7],)),
        ("centered", ([True, True, -5],)),
        ("centered", ([1e16, 1.0, -1e16],)),
        ("pareto_front", ([],)),
        ("pareto_front", ([(0.0, 1), (-0.0, 1)],)),
        ("pareto_front", ([(-1, -1), (-2, 5)],)),
    ],
)
def test_edge_cases_match_oracle(spec, args):
    expected = acl.SPECS[spec].oracle(*acl.copy_args(args))
    for name in impls(spec, False):
        assert acl.run_safe(lib(name), args) == ("ok", expected), name


# -- falsification: the spec separates near misses (Rule 23) -----------------
def test_reversal_hurdles_are_in_the_exhaustive_domain():
    # every hurdle-free permutation has d = n + 1 - cycles; the exhaustive set
    # must contain permutations where that bound is strict, or hurdles go untested
    decoy = lib("revdist_nohurdle_decoy")
    ex, _rd = acl.SPECS["reversal_distance"].cases()
    strict = [args for args, expected in ex if decoy(*args) != expected]
    assert len(strict) >= 1
    assert all(decoy(*args) < expected for args, expected in ex if decoy(*args) != expected)


def test_subtree_shapes_random_cases_reach_mirrored_children():
    # the unordered decoy is only caught where mirrored siblings occur
    _ex, rd = acl.SPECS["subtree_shapes"].cases()
    decoy = lib("shapes_unordered_decoy")
    assert any(acl.run_safe(decoy, args) != ("ok", out) for args, out in rd)


# -- adversarial: independent closed forms and brute force -------------------
def test_tree_distance_sums_on_a_long_path():
    # path of n nodes: node i reaches 1..i on one side, 1..n-1-i on the other
    n = 300
    expected = [i * (i + 1) // 2 + (n - 1 - i) * (n - i) // 2 for i in range(n)]
    assert lib("tdist_reroot")([i - 1 for i in range(n)]) == expected


def test_reversal_distance_two_hurdles():
    # (+2 +1) +3 (+5 +4): two hurdles, each one reversal above n + 1 - cycles
    p = [2, 1, 3, 5, 4]
    assert acl.oracle_reversal_distance(p) == lib("revdist_nohurdle_decoy")(p) + 2
    for name in impls("reversal_distance", False):
        assert lib(name)(p) == acl.oracle_reversal_distance(p), name


@pytest.mark.parametrize("slow, fast", SLOW_FAST)
def test_fast_matches_slow_on_seeded_worst_shapes(slow, fast):
    # beyond the oracle's reach: the slow version is the reference (n = 60)
    spec = acl.SPECS[spec_of(slow)]
    s, f = lib(slow), lib(fast)
    for args in spec.worst(60, random.Random(60)):
        reference = acl.run_safe(s, args)
        assert reference == acl.run_safe(s, args) and reference[0] == "ok", args  # control
        assert acl.run_safe(f, args) == reference, args


def test_paint_skiplist_exhaustive_small():
    fast = lib("paint_skiplist")
    pieces = [(o, z) for o in range(4) for z in range(4)]
    for k in range(4):
        for spans in itertools.product(pieces, repeat=k):
            assert fast(list(spans)) == acl.oracle_paint_spans(list(spans)), spans


# -- growth: slow ~n^2, replacement ~n ----------------------------------------
@pytest.mark.parametrize("slow, fast", SLOW_FAST)
def test_growth_classes(slow, fast):
    spec = acl.SPECS[spec_of(fast)]
    assert acl.measure_growth(lib(fast), spec, [50, 100, 200]).label == "~n"
    if slow != "center_rescan":  # its O(n) per element hides in sum()
        assert acl.measure_growth(lib(slow), spec, [50, 100, 200]).label == "~n^2"


# specs a CEGIS sketch now solves: the synthesized form replaces the library one
CEGIS_SOLVED = {"centered"}  # the hoist sketch


@pytest.mark.parametrize("slow, fast", SLOW_FAST)
def test_replacement_is_the_fast_library_version(slow, fast):
    src, origin = acl.replacement_for(spec_of(slow))
    if spec_of(slow) in CEGIS_SOLVED:
        assert origin == "synthesized by CEGIS"
        assert acl.SPECS[spec_of(slow)].verify(acl.load(src, f"test:rep:{fast}"))[0] is None
        return
    assert origin == f"library {fast}"
    library_src = next(s for n, _spec, _d, s in acl.LIBRARY_SOURCES if n == fast)
    assert src.strip() == library_src.strip()
    assert acl.SPECS[spec_of(slow)].verify(acl.load(src, f"test:rep:{fast}"))[0] is None


# -- wiring: --run identifies and rewrites fuzzer-shaped code -----------------
TARGET = """\
def pareto(scores):
    front = []
    for i, (a, b) in enumerate(scores):
        if not any(c >= a and d >= b and (c > a or d > b) for c, d in scores):
            front.append(i)
    return front


def deviations(entropies):
    out = []
    for e in entropies:
        out.append(e - sum(entropies) / len(entropies))
    return out
"""


def test_run_identifies_and_rewrites(tmp_path):
    path = tmp_path / "target.py"
    path.write_text(TARGET)
    opts = argparse.Namespace(
        function=None,
        run=True,
        rewrite=str(tmp_path / "out.py"),
        input_gen=None,
        sizes=[50, 100, 200],
        time_sizes=[500, 1000, 2000, 4000],
        budget=3_000_000,
    )
    report = acl.analyze_program(str(path), TARGET, opts)
    found = {f["name"]: (f["dynamic"] or {}).get("identified_as") for f in report["functions"]}
    assert found == {"pareto": "pareto_front", "deviations": "centered"}
    applied = {
        r["function"]: (r["origin"], r["verified"], r["applied"]) for r in report["rewrites"]
    }
    assert applied == {
        "pareto": ("library pareto_sweep, int-guarded", True, True),
        "deviations": ("synthesized by CEGIS", True, True),
    }
    out = (tmp_path / "out.py").read_text()
    assert "sum(entropies)" in out and "for e in entropies:" not in out
    assert "sorted(" in out

    # str points (pareto_sweep raises on them) still reach the user's own body
    original, rewritten = {}, {}
    exec(compile(TARGET, "orig", "exec"), original)  # noqa: S102
    exec(compile(out, "out", "exec"), rewritten)  # noqa: S102
    cases = [[(1, 2), (2, 1), (0, 0)], [("1", "2"), ("0", "3")]]
    for case in cases:  # control first (rule 19)
        assert acl.run_safe(original["pareto"], (case,)) == acl.run_safe(
            original["pareto"], (case,)
        )
    for case in cases:
        assert acl.run_safe(rewritten["pareto"], (case,)) == acl.run_safe(
            original["pareto"], (case,)
        )


def test_regression_shapes_serialize_labels_compare_by_equality():
    # repr() keys split 1, True and 1.0, which the definition (==) merges
    assert lib("shapes_serialize")([-1, 0, 0], [1, True, 1.0]) == [0, 1, 1]


def test_regression_pareto_sweep_nan_points():
    # NaN compares false both ways: such a point is never dominated, and
    # sorted() orders around it arbitrarily
    nan = float("nan")
    points = [(nan, 1), (0, 0), (1, nan), (0, 2)]
    assert acl.oracle_pareto_front(points) == [0, 2, 3]
    for name in impls("pareto_front", False):
        assert lib(name)(points) == [0, 2, 3], name


@pytest.mark.timeout(15)
@pytest.mark.parametrize("parents", [[0], [1, 0], [-1, 2, 1]])
def test_regression_tree_distance_oracle_stops_on_cycles(parents):
    # a parent cycle is no tree: the oracle raised nothing and walked it forever,
    # filling memory until CI runners died (other specs' cases reach it in
    # test_regression_no_two_specs_compute_the_same_function)
    assert acl.oracle_tree_distance_sums([-1, 0, 1]) == [3, 2, 3]  # control: a tree
    with pytest.raises(ValueError):
        acl.oracle_tree_distance_sums(parents)
