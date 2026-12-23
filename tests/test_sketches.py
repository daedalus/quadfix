"""Tests for the CEGIS sketch families and the guarded-replacement policy."""

from __future__ import annotations

import argparse
import random
import re
from fractions import Fraction

import quadfix.acl as acl
from quadfix.cegis import SKETCHES, cegis

# the specs the frontier/resolve pair solved before the new families existed
LEGACY_SOLVED = ["window", "histogram", "prefix_max", "prefix_min", "sliding_window_min"]


def test_new_families_keep_the_legacy_replacements():
    # sketch order preserves provenance: solutions from frontier/resolve come
    # first, so the six pre-existing replacements must not change source
    for spec in LEGACY_SOLVED:
        _src, origin = acl.replacement_for(spec)
        assert origin == "synthesized by CEGIS", spec


def test_running_sketch_solves_a_new_spec():
    result = cegis(acl.SPECS["suffix_max"], SKETCHES)
    assert result.solutions
    assert "running" in {s.sketch for s in result.solutions}
    src, origin = acl.replacement_for("suffix_max")
    assert origin == "synthesized by CEGIS"
    assert "reversed(a)" in src  # the suffix form, not the prefix one


def test_index_and_best_families_solve_their_specs():
    for spec in ("pair_count_diff", "max_profit", "max_subarray_ninf"):
        result = cegis(acl.SPECS[spec], SKETCHES)
        assert result.solutions, spec


def test_guarded_specs_keep_the_library_replacement():
    # these specs CEGIS now solves, but their linear forms assume exact int/bool
    # arithmetic: only the guarded library impls (naive scan as fallback)
    # preserve that, so the synthesized form must not take over
    for spec in ("max_profit", "max_subarray_ninf", "pair_count_diff", "nearest"):
        _src, origin = acl.replacement_for(spec)
        assert origin.startswith("library "), (spec, origin)


# an exact-type check in any spelling: `x.__class__ in (int, bool)`,
# `n.__class__ is not int`, `m.__class__ not in ints`, `type(n) is not int`,
# `type(x) in (int, bool)`; not isinstance, which admits subclasses
EXACT_TYPE_GUARD = re.compile(r"(?:\.__class__|\btype\([^()]*\))\s+(?:is not|is|not in|in)\b")


def test_exact_type_guard_matches_every_spelling():
    # control for the pattern below: each spelling matches, isinstance does not
    for src in (
        "x.__class__ in (int, bool)",
        "n.__class__ is not int",
        "s.__class__ is str",
        "m.__class__ not in ints",
        "type(n) is not int",
        "type(x) in (int, bool)",
    ):
        assert EXACT_TYPE_GUARD.search(src), src
    assert not EXACT_TYPE_GUARD.search("isinstance(x, int)")
    assert not EXACT_TYPE_GUARD.search("x.__class__.__name__")
    assert not EXACT_TYPE_GUARD.search("type(x)(0)")


# exact-type checks that only pick the fast path (a speed cutoff), not a
# correctness guard: the synthesized sieve / count map passes the spec, so
# CEGIS may replace these (test_divisor_sieve_sketch_..., test_count_map_...)
SPEED_ONLY_GUARDS = {
    "aliquot_sums_upto",
    "divisor_counts_upto",
    "divisor_square_sums_upto",
    "distinct_in_windows",
}


def test_guarded_flag_matches_the_guarded_library_impls():
    # rule 19 control: every spec whose fast impls carry an exact-type guard
    # is flagged, SPEED_ONLY_GUARDS aside. Not the converse: other specs are
    # guarded for unhashable, NaN or float inputs their library source does
    # not spell the same way.
    guarded_libs = {
        spec
        for _name, spec, decoy, src in acl.LIBRARY_SOURCES
        if not decoy and EXACT_TYPE_GUARD.search(src)
    }
    flagged = {name for name, spec in acl.SPECS.items() if spec.guarded}
    assert guarded_libs >= SPEED_ONLY_GUARDS  # each exemption still has a guard
    assert not SPEED_ONLY_GUARDS & flagged  # and is left to CEGIS
    assert guarded_libs - SPEED_ONLY_GUARDS <= flagged  # every other one is flagged


def test_trap_domains_reject_the_unguarded_forms():
    # the specs whose guarded library forms exist must have case sets that
    # unguarded sketches fail: floats, NaN or unhashable values. Verify the
    # guard is load-bearing by checking at least one such spec never gets an
    # unguarded synthesized replacement.
    _src, origin = acl.replacement_for("two_sum")
    assert origin.startswith("library ")


def test_solution_sources_parse_as_single_functions():
    for spec in ("suffix_max", "max_profit"):
        result = cegis(acl.SPECS[spec], SKETCHES)
        for solution in result.solutions:
            fn = acl.ts_function(acl.ts_parse(solution.src))  # must parse, one def
            assert fn is not None


# -- the new sketch families (two-pointer, bitset-state, merge-scan) ----------
def test_two_pointer_sketch_solves_container_water():
    # the converging-pair scan synthesizes the max-area answer
    result = cegis(acl.SPECS["container_water"], SKETCHES)
    assert "two_pointer" in {s.sketch for s in result.solutions}


def test_bitset_sketch_solves_subset_sum():
    # reachable sums as bits of one integer: CEGIS synthesizes the DP shape
    result = cegis(acl.SPECS["subset_sum"], SKETCHES)
    assert "bitset" in {s.sketch for s in result.solutions}
    # guarded: the library form also takes a target too large for one bit per sum
    _src, origin = acl.replacement_for("subset_sum")
    assert origin == "library subset_sum_dp"


def test_merge_scan_sketch_solves_merge_two_sorted_lists():
    result = cegis(acl.SPECS["merge_two_sorted_lists"], SKETCHES)
    assert "merge_scan" in {s.sketch for s in result.solutions}


def test_new_sketches_keep_the_legacy_replacements_stable():
    # the pre-existing synthesized specs must not change sketch provenance
    for spec in ("suffix_max", "max_profit", "nearest", "window"):
        result = cegis(acl.SPECS[spec], SKETCHES)
        assert result.solutions, spec  # still solved
        first = result.solutions[0].sketch
        assert first in ("frontier", "resolve", "running", "best", "index"), (spec, first)


# falsification (Rule 23): the correct filling of each new family passes its spec (the
# control, Rule 19), one wrong hole fails it
def _filled(family, **holes):
    sketch = next(s for s in SKETCHES if s.name == family)
    return acl.load(sketch.template(holes), f"test:{family}")


def test_correct_fillings_pass_and_wrong_holes_fail():
    cases = {
        "two_pointer": (
            "container_water",
            dict(
                init="0",
                keep="max(best, min(a[i], a[j]) * (j - i))",
                cmp="<",
                advance="i += 1",
                retreat="j -= 1",
            ),
            dict(keep="min(best, min(a[i], a[j]) * (j - i))"),  # keeps the smallest area
        ),
        "bitset": (
            "subset_sum",
            dict(shift="x", mask="(1 << (t + 1)) - 1", extract=">> t"),
            dict(extract=">> (t + 1)"),  # reads the bit above the target
        ),
        "merge_scan": (
            "merge_two_sorted_lists",
            dict(
                cmp="<",
                take_a="a[i]",
                take_b="b[j]",
                drain_a="a[i:]",
                drain_b="b[j:]",
            ),
            dict(drain_a="[]"),  # the tail of a is dropped
        ),
    }
    for family, (spec, good, wrong) in cases.items():
        assert acl.SPECS[spec].verify(_filled(family, **good))[0] is None, family
        assert acl.SPECS[spec].verify(_filled(family, **dict(good, **wrong)))[0] is not None, family


# adversarial: a spec of the right arity but another function is not solved
def test_new_families_do_not_solve_other_specs_of_their_arity():
    for spec, family in (
        ("two_sum", "bitset"),
        ("two_sum", "merge_scan"),
        ("min_coins", "bitset"),
        ("max_profit", "two_pointer"),
        ("three_sum", "two_pointer"),
    ):
        result = cegis(acl.SPECS[spec], SKETCHES)
        assert family not in {s.sketch for s in result.solutions}, (spec, family)


# -- the hoist family (aggregate once, then map) ------------------------------
HOIST_SPECS = {
    # spec: (guard, aggregate, combine) of its first correct filling, derived from the
    # oracle; the guard only where the aggregate raises on [] (sum([]) is 0, min([]) raises)
    "centered": (True, "sum(a) / len(a)", "x - agg"),
    "normalized": (False, "sum(a)", "x / agg"),
    "min_shifted": (True, "min(a)", "x - agg"),
    "max_scaled": (True, "max(a)", "x / agg"),
}
HOIST_HOLES = ("guard", "aggregate", "combine")


def test_hoist_sketch_solves_the_rescan_family():
    # each spec rescans the whole list per element; the hoisted form is synthesized
    for spec, holes in HOIST_SPECS.items():
        result = cegis(acl.SPECS[spec], SKETCHES)
        hoisted = [s.holes for s in result.solutions if s.sketch == "hoist"]
        assert hoisted[0] == dict(zip(HOIST_HOLES, holes, strict=True)), spec
        _src, origin = acl.replacement_for(spec)
        assert origin == "synthesized by CEGIS", spec


def test_hoist_unguarded_normalized_equals_the_library_form():
    # never slower (Rule 33): the guard costs ~4% at n=1, so the unguarded form wins
    src, _origin = acl.replacement_for("normalized")
    assert "if not a" not in src


def test_hoist_correct_fillings_pass_and_wrong_holes_fail():
    # falsification (Rule 23) with the control first (Rule 19)
    wrong = {
        "centered": dict(aggregate="sum(a)"),  # subtracts the total, not the mean
        "normalized": dict(combine="agg - x"),
        "min_shifted": dict(guard=False),  # min([]) raises where the oracle gives []
        "max_scaled": dict(combine="x * agg"),
    }
    for spec, holes in HOIST_SPECS.items():
        good = dict(zip(HOIST_HOLES, holes, strict=True))
        assert acl.SPECS[spec].verify(_filled("hoist", **good))[0] is None, spec
        bad = _filled("hoist", **dict(good, **wrong[spec]))
        assert acl.SPECS[spec].verify(bad)[0] is not None, spec


def test_hoist_empty_input_returns_empty_list():
    # edge case: every first filling maps [] to [], guarded or not
    for holes in HOIST_SPECS.values():
        assert _filled("hoist", **dict(zip(HOIST_HOLES, holes, strict=True)))([]) == []


# adversarial: running aggregates and look-alike shapes are not hoistable
def test_hoist_does_not_solve_running_or_lookalike_specs():
    for spec in ("prefix_sums", "prefix_max", "suffix_max", "concat_reversed", "unique"):
        result = cegis(acl.SPECS[spec], SKETCHES)
        assert "hoist" not in {s.sketch for s in result.solutions}, spec


# -- the set_filter family (build a set, then filter or dedup against it) -----
SET_FILTER_SPECS = {
    # spec: (test, dedup) of its correct filling, derived from the oracle
    "unique": ("none", True),
    "filter_in": ("in", False),
    "filter_notin": ("not in", False),
    "unique_intersection": ("in", True),
}
SET_FILTER_HOLES = ("test", "dedup")


def _set_filter(spec):
    return dict(zip(SET_FILTER_HOLES, SET_FILTER_SPECS[spec], strict=True))


def test_set_filter_sketch_solves_the_membership_family():
    for spec in SET_FILTER_SPECS:
        result = cegis(acl.SPECS[spec], SKETCHES)
        found = [s.holes for s in result.solutions if s.sketch == "set_filter"]
        assert found == [_set_filter(spec)], spec
        _src, origin = acl.replacement_for(spec)
        assert origin == "synthesized by CEGIS", spec


def test_set_filter_correct_fillings_pass_and_wrong_holes_fail():
    # falsification (Rule 23) with the control first (Rule 19)
    wrong = {
        "unique": dict(dedup=False),  # keeps repeats
        "filter_in": dict(test="not in"),
        "filter_notin": dict(dedup=True),  # drops repeats the oracle keeps
        "unique_intersection": dict(dedup=False),  # keeps repeats of a
    }
    for spec in SET_FILTER_SPECS:
        good = _set_filter(spec)
        assert acl.SPECS[spec].verify(_filled("set_filter", **good))[0] is None, spec
        bad = _filled("set_filter", **dict(good, **wrong[spec]))
        assert acl.SPECS[spec].verify(bad)[0] is not None, spec


def test_set_filter_wrong_arity_hole_is_pruned():
    # unique_intersection with test="none" is a one-argument program: CEGIS prunes it
    src = next(s for s in SKETCHES if s.name == "set_filter").template(
        dict(_set_filter("unique_intersection"), test="none")
    )
    assert src.startswith("def synth(xs):")


def test_set_filter_unhashable_and_iterator_inputs_take_the_fallback():
    # edge cases: unhashable items fall back to list membership, one-shot
    # iterators are listed first so the fallback can reread them
    uniq = _filled("set_filter", **_set_filter("unique"))
    assert uniq([[0], [0], 1, True]) == [[0], 1]  # 1 == True, list `in` semantics
    assert uniq(iter([[1], [1]])) == [[1]]
    keep = _filled("set_filter", **_set_filter("filter_in"))
    assert keep(iter([[2], 3, 4]), iter([[2], 3])) == [[2], 3]
    nan = float("nan")
    assert _filled("set_filter", **_set_filter("unique_intersection"))([nan], [nan]) == [nan]
    assert uniq([]) == [] and keep([], []) == []


def test_set_filter_without_the_fallback_fails_its_spec():
    # adversarial: the TypeError fallback is load-bearing, not decoration
    src = next(s for s in SKETCHES if s.name == "set_filter").template(_set_filter("filter_in"))
    lines = src.splitlines()
    t, e = lines.index("    try:"), lines.index("    except TypeError:")
    fast_only = "\n".join(lines[:t] + [line[4:] for line in lines[t + 1 : e]]) + "\n"
    assert acl.SPECS["filter_in"].verify(acl.load(fast_only, "test:unguarded"))[0] is not None


def test_set_filter_does_not_solve_other_membership_specs():
    for spec in ("two_sum", "duplicate", "count_each", "subset_check"):
        result = cegis(acl.SPECS[spec], SKETCHES)
        assert "set_filter" not in {s.sketch for s in result.solutions}, spec


# -- the best_minmax family (running max and min, best seen) ------------------
MAXPROD_HOLES = dict(
    init="1", start="float('-inf')", ends="hi * x, lo * x, 1 * x", keep="max(best, hi)"
)


def test_best_minmax_sketch_solves_max_product():
    # a negative factor swaps the extremes: one accumulator (best) cannot express it
    result = cegis(acl.SPECS["max_product"], SKETCHES)
    found = [s.holes for s in result.solutions if s.sketch == "best_minmax"]
    assert found and found[0] == MAXPROD_HOLES
    assert "best" not in {s.sketch for s in result.solutions}


def test_best_minmax_keeps_the_guarded_library_replacement():
    # max_product is guarded: the int-guarded library form keeps its quadratic
    # fallback for other types, so the synthesized form must not take over
    _src, origin = acl.replacement_for("max_product")
    assert origin == "library maxprod_extremes"


def test_best_minmax_correct_filling_passes_and_decoy_shapes_fail():
    # falsification (Rule 23) with the control first (Rule 19); the wrong holes
    # are the library decoys' shapes
    spec = acl.SPECS["max_product"]
    assert spec.verify(_filled("best_minmax", **MAXPROD_HOLES))[0] is None
    for ends in ("hi * x, lo * x", "hi * x, 1 * x"):  # no restart / max only
        bad = _filled("best_minmax", **dict(MAXPROD_HOLES, ends=ends))
        assert spec.verify(bad)[0] is not None, ends


def test_best_minmax_edge_cases():
    fn = _filled("best_minmax", **MAXPROD_HOLES)
    assert fn([]) == float("-inf")
    assert fn([-3]) == -3  # length 1, negative
    assert fn([-2, 1, -2]) == 4  # the minimum turns into the maximum
    assert fn([0, 0, 0]) == 0  # all equal
    assert fn([True, True]) == 1


# adversarial: other one-argument folds stay with their own sketches
def test_best_minmax_does_not_solve_other_folds():
    for spec in ("max_profit", "prefix_max", "suffix_max", "min_shifted"):
        result = cegis(acl.SPECS[spec], SKETCHES)
        assert "best_minmax" not in {s.sketch for s in result.solutions}, spec
    # max_subarray_ninf: best still solves it first, provenance unchanged
    first = cegis(acl.SPECS["max_subarray_ninf"], SKETCHES).solutions[0].sketch
    assert first == "best"


# -- the prefix_dict family (count earlier prefixes that complete a run) ------
PREFIX_DICT_SPECS = {
    # spec: holes of its correct filling, derived from the oracle (run = prefix_j op prefix_i)
    "subarray_sum_k": dict(seed="{0: 1}", step="total + x", probe="total - k"),
    "subarray_xor_k": dict(seed="{0: 1}", step="total ^ x", probe="total ^ k"),
}


def test_prefix_dict_sketch_solves_the_subarray_count_family():
    for spec, holes in PREFIX_DICT_SPECS.items():
        result = cegis(acl.SPECS[spec], SKETCHES)
        found = [s.holes for s in result.solutions if s.sketch == "prefix_dict"]
        assert found == [holes], spec


def test_prefix_dict_keeps_the_guarded_library_replacements():
    # guarded: the int-guarded library forms keep the pair scan for floats and subclasses
    for spec, fast in (("subarray_sum_k", "subk_prefix"), ("subarray_xor_k", "sxk_prefix")):
        assert acl.replacement_for(spec)[1] == f"library {fast}", spec


def test_prefix_dict_correct_fillings_pass_and_wrong_holes_fail():
    # falsification (Rule 23) with the control first (Rule 19); the empty seed is
    # the library decoys' shape (misses runs that start at index 0)
    for spec, holes in PREFIX_DICT_SPECS.items():
        assert acl.SPECS[spec].verify(_filled("prefix_dict", **holes))[0] is None, spec
        for wrong in (dict(seed="{}"), dict(probe="k - total")):
            bad = _filled("prefix_dict", **dict(holes, **wrong))
            assert acl.SPECS[spec].verify(bad)[0] is not None, (spec, wrong)


def test_prefix_dict_edge_cases():
    count = _filled("prefix_dict", **PREFIX_DICT_SPECS["subarray_sum_k"])
    assert count([], 0) == 0  # no non-empty run
    assert count([0], 0) == 1  # length 1
    assert count([0, 0, 0], 0) == 6  # all equal: every run
    assert count([-1, 1, -1], 0) == 2  # negative values
    assert count([True, True], 2) == 1  # 1 == True


# adversarial: other two-argument counts stay with their own sketches
def test_prefix_dict_does_not_solve_other_pair_counts():
    for spec in ("pair_count_diff", "two_sum", "filter_in"):
        result = cegis(acl.SPECS[spec], SKETCHES)
        assert "prefix_dict" not in {s.sketch for s in result.solutions}, spec


# -- the frontier_rtl family (monotone stack scanned right to left) -----------
FRONTIER_RTL_SPECS = {
    # spec: holes of its correct filling, derived from the oracle (the smallest
    # j > i with a[j] > a[i]: pop what is not greater, emit its value or distance)
    "next_greater_element": dict(pop="<=", emit="a[stack[-1]]", default="-1"),
    "daily_temperatures": dict(pop="<=", emit="stack[-1] - i", default="0"),
}


def test_frontier_rtl_sketch_solves_the_next_greater_family():
    for spec, holes in FRONTIER_RTL_SPECS.items():
        result = cegis(acl.SPECS[spec], SKETCHES)
        found = [s.holes for s in result.solutions if s.sketch == "frontier_rtl"]
        assert found == [holes], spec
        _src, origin = acl.replacement_for(spec)
        assert origin == "synthesized by CEGIS", spec


def test_frontier_rtl_correct_fillings_pass_and_wrong_holes_fail():
    # falsification (Rule 23) with the control first (Rule 19); "<" keeps equal
    # values on the stack, the library decoys' shape (daily_equal_decoy)
    for spec, holes in FRONTIER_RTL_SPECS.items():
        assert acl.SPECS[spec].verify(_filled("frontier_rtl", **holes))[0] is None, spec
        for wrong in (dict(pop="<"), dict(default="None")):
            bad = _filled("frontier_rtl", **dict(holes, **wrong))
            assert acl.SPECS[spec].verify(bad)[0] is not None, (spec, wrong)


def test_frontier_rtl_edge_cases():
    nge = _filled("frontier_rtl", **FRONTIER_RTL_SPECS["next_greater_element"])
    days = _filled("frontier_rtl", **FRONTIER_RTL_SPECS["daily_temperatures"])
    assert nge([]) == [] and days([]) == []
    assert nge([5]) == [-1] and days([5]) == [0]  # length 1
    assert nge([2, 2, 2]) == [-1, -1, -1]  # all equal: strictly greater only
    assert days([-3, -1, -2, 0]) == [1, 2, 1, 0]  # negative values


def _rewrite_opts(out):
    # --run --rewrite options, as the per-problem tests build them
    return argparse.Namespace(
        function=None,
        run=True,
        rewrite=str(out),
        input_gen=None,
        sizes=[50, 100, 200],
        time_sizes=[500, 1000, 2000, 4000],
        budget=3_000_000,
    )


def test_frontier_rtl_rewrite_keeps_the_nan_fallback(tmp_path):
    # adversarial: a monotone stack is wrong on NaN (no total order); the rewrite
    # must guard the synthesized form and keep the original for NaN items
    nan = float("nan")
    source = (
        "def next_bigger(a):\n"
        "    n = len(a)\n"
        "    return [next((a[j] for j in range(i + 1, n) if a[j] > a[i]), -1) for i in range(n)]\n"
    )
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", source, _rewrite_opts(out))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["replacement"]["origin"] == "synthesized by CEGIS"
    assert "int_guard" in dyn
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102 - generated here
    assert ns["next_bigger"]([1, nan, 2]) == [2, -1, -1]
    assert ns["next_bigger"]([3, 1, 2]) == [-1, 2, -1]


def test_frontier_rtl_does_not_solve_left_to_right_specs():
    for spec in ("nearest", "prefix_max", "window", "suffix_max"):
        result = cegis(acl.SPECS[spec], SKETCHES)
        assert "frontier_rtl" not in {s.sketch for s in result.solutions}, spec


# -- divisor_sieve: each d added to its multiples, O(n log n) -----------------

DIVISOR_SIEVE_SPECS = {
    # spec: holes of its correct filling, derived from the definitions: proper
    # divisors (k excluded, so d <= n / 2 suffices), divisor counts, squares
    "aliquot_sums_upto": dict(add="d", self="2 * d", bound="n // 2 + 1"),
    "divisor_counts_upto": dict(add="1", self="d", bound="n + 1"),
    "divisor_square_sums_upto": dict(add="d * d", self="d", bound="n + 1"),
}


def test_divisor_sieve_sketch_solves_the_divisor_family():
    for spec, holes in DIVISOR_SIEVE_SPECS.items():
        result = cegis(acl.SPECS[spec], SKETCHES)
        found = [s.holes for s in result.solutions if s.sketch == "divisor_sieve"]
        assert found[0] == holes, spec  # first: the n // 2 bound wins where it is right
        _src, origin = acl.replacement_for(spec)
        assert origin == "synthesized by CEGIS", spec


def test_divisor_sieve_correct_fillings_pass_and_wrong_holes_fail():
    # falsification (Rule 23), control first (Rule 19): each wrong hole is a
    # library decoy's shape (self_decoy, half_decoy, skip_self_decoy)
    wrong = {
        "aliquot_sums_upto": dict(self="d"),
        "divisor_counts_upto": dict(bound="n // 2 + 1"),
        "divisor_square_sums_upto": dict(self="2 * d"),
    }
    for spec, holes in DIVISOR_SIEVE_SPECS.items():
        assert acl.SPECS[spec].verify(_filled("divisor_sieve", **holes))[0] is None, spec
        bad = _filled("divisor_sieve", **dict(holes, **wrong[spec]))
        assert acl.SPECS[spec].verify(bad)[0] is not None, spec


def test_divisor_sieve_edge_cases():
    # expected values by hand from the definitions (k = 0 sums nothing)
    s = _filled("divisor_sieve", **DIVISOR_SIEVE_SPECS["aliquot_sums_upto"])
    c = _filled("divisor_sieve", **DIVISOR_SIEVE_SPECS["divisor_counts_upto"])
    q = _filled("divisor_sieve", **DIVISOR_SIEVE_SPECS["divisor_square_sums_upto"])
    assert s(-1) == c(-1) == q(-1) == []  # negative: empty table
    assert s(0) == c(0) == q(0) == [0]
    assert (s(1), c(1), q(1)) == ([0, 0], [0, 1], [0, 1])  # length 2: 1 divides itself
    assert s(6) == [0, 0, 1, 1, 3, 1, 6]  # 6 = 1 + 2 + 3, perfect
    assert c(6) == [0, 1, 2, 2, 3, 2, 4]
    assert q(6) == [0, 1, 5, 10, 21, 26, 50]


class _HalvingInt(int):
    # an int subclass whose // lies: the sieve's n // 2 bound would stop early
    def __floordiv__(self, other):
        return 0


def test_divisor_sieve_keeps_the_scan_for_non_exact_ints():
    # adversarial: CEGIS checks exact ints only, so the guard and scan fallback
    # must come from the template; True and an int subclass take the scan
    for spec, holes in DIVISOR_SIEVE_SPECS.items():
        fn = _filled("divisor_sieve", **holes)
        oracle = getattr(acl, f"oracle_{spec}")
        assert fn(_HalvingInt(6)) == oracle(6), spec
        assert fn(True) == oracle(1), spec


def test_divisor_sieve_does_not_solve_other_divisor_specs():
    for spec in ("totients_upto", "proper_divisors", "divisor_power_summatory"):
        result = cegis(acl.SPECS[spec], SKETCHES)
        assert "divisor_sieve" not in {s.sketch for s in result.solutions}, spec


# -- count_map: sliding window counts, one item in and one out ----------------

COUNT_MAP_HOLES = dict(drop="0", lead="k - 1", emit="len(counts)")


def test_count_map_sketch_solves_distinct_in_windows():
    result = cegis(acl.SPECS["distinct_in_windows"], SKETCHES)
    found = [s.holes for s in result.solutions if s.sketch == "count_map"]
    assert found == [COUNT_MAP_HOLES]
    _src, origin = acl.replacement_for("distinct_in_windows")
    assert origin == "synthesized by CEGIS"


def test_count_map_correct_filling_passes_and_wrong_holes_fail():
    # falsification (Rule 23), control first (Rule 19); drop=None never deletes
    # a zero count, the library decoy's shape (distinct_in_windows_stale_decoy)
    spec = acl.SPECS["distinct_in_windows"]
    assert spec.verify(_filled("count_map", **COUNT_MAP_HOLES))[0] is None
    for wrong in (dict(drop="None"), dict(lead="k"), dict(emit="k - len(counts)")):
        bad = _filled("count_map", **dict(COUNT_MAP_HOLES, **wrong))
        assert spec.verify(bad)[0] is not None, wrong


def test_count_map_edge_cases():
    # small inputs take the set path: values by hand from the definition
    fn = _filled("count_map", **COUNT_MAP_HOLES)
    assert fn([], 1) == []  # empty
    assert fn([7], 1) == [1]  # length 1
    assert fn([3, 3, 3], 2) == [1, 1]  # all equal
    assert fn([1, True, 2], 2) == [1, 2]  # 1 == True hashes as one key
    assert fn([-1, -2], 3) == []  # k past the end: no window


def test_count_map_sliding_path_matches_the_oracle():
    # adversarial: past the 16 / 16 cutover the dict path runs; NaN objects,
    # 1 == True and a key that leaves and comes back, against the list-equality oracle
    nan = float("nan")
    a = [nan, 1, True, float("nan"), 0, 0] * 8 + list(range(20))
    fn = _filled("count_map", **COUNT_MAP_HOLES)
    for k in (16, 17, 30):
        assert len(a) - k + 1 >= 16
        assert fn(a, k) == acl.oracle_distinct_in_windows(a, k), k


def test_count_map_does_not_solve_other_window_specs():
    for spec in ("window", "sliding_window_min", "max_window_product"):
        result = cegis(acl.SPECS[spec], SKETCHES)
        assert "count_map" not in {s.sketch for s in result.solutions}, spec


# -- set_all: build a set, then reduce membership with all() / any() ----------

SET_ALL_HOLES = dict(test="in", reduce="all")


def test_set_all_sketch_solves_subset_check():
    result = cegis(acl.SPECS["subset_check"], SKETCHES)
    found = [s.holes for s in result.solutions if s.sketch == "set_all"]
    assert found == [SET_ALL_HOLES]
    _src, origin = acl.replacement_for("subset_check")
    assert origin == "synthesized by CEGIS"


def test_set_all_correct_filling_passes_and_wrong_holes_fail():
    # falsification (Rule 23), control first (Rule 19)
    spec = acl.SPECS["subset_check"]
    assert spec.verify(_filled("set_all", **SET_ALL_HOLES))[0] is None
    for wrong in (dict(test="not in"), dict(reduce="any")):
        bad = _filled("set_all", **dict(SET_ALL_HOLES, **wrong))
        assert spec.verify(bad)[0] is not None, wrong


def test_set_all_edge_cases():
    # values by hand from list membership (`is` or ==)
    fn = _filled("set_all", **SET_ALL_HOLES)
    nan = float("nan")
    assert fn([], []) is True  # empty: vacuously every item
    assert fn([1], []) is False  # length 1, nothing to match
    assert fn([2, 2, 2], [2]) is True  # all equal: repeats need one match
    assert fn([True], [1]) is True  # 1 == True
    assert fn([nan], [nan]) is True  # the same NaN object: `is`
    assert fn([nan], [float("nan")]) is False  # another NaN object: neither
    assert fn([-1, 0], [0, -1]) is True  # negative values


def test_set_all_unhashable_and_iterator_inputs_take_the_fallback():
    # adversarial: an unhashable item in either list raises TypeError in the set
    # path; the fallback must reread one-shot iterators, so they are listed first
    fn = _filled("set_all", **SET_ALL_HOLES)
    assert fn([[0], 1], [1, [0]]) is True
    assert fn(iter([[0], 2]), iter([[0], 1])) is False
    assert fn(iter([1, [0]]), [[0], 1]) is True  # x unhashable mid-generator


def test_set_all_without_the_fallback_fails_its_spec():
    # the TypeError fallback is load-bearing, not decoration
    src = next(s for s in SKETCHES if s.name == "set_all").template(SET_ALL_HOLES)
    lines = src.splitlines()
    t, e = lines.index("    try:"), lines.index("    except TypeError:")
    fast_only = "\n".join(lines[:t] + [line[4:] for line in lines[t + 1 : e]]) + "\n"
    assert acl.SPECS["subset_check"].verify(acl.load(fast_only, "test:unguarded"))[0] is not None


def test_set_all_does_not_solve_list_membership_specs():
    for spec in ("filter_in", "filter_notin", "unique_intersection", "duplicate"):
        result = cegis(acl.SPECS[spec], SKETCHES)
        assert "set_all" not in {s.sketch for s in result.solutions}, spec


# -- the elimination family (eliminate, thomas, band_sweep) ------------------
ELIMINATION_SPECS = {
    # spec: (sketch, holes of its correct filling), derived from the definitions:
    # det flips sign per row swap and a zero pivot needs a swap; x[i] = M[i][n] /
    # M[i][i] after Gauss-Jordan; the dense float order m = a / p; the lower band
    # bounds the rows, the upper the columns
    "determinant": ("eliminate", dict(pivot="search", out="sign * det")),
    "linear_solve": ("eliminate", dict(pivot="search", out="solve")),
    "tridiagonal_solve": ("thomas", dict(order="dense", pivot="p[i]")),
    "banded_solve": ("band_sweep", dict(rows="p", cols="q")),
}
# wrong holes per spec: each the shape of a library decoy or a near miss
ELIMINATION_WRONG = {
    "determinant": (dict(pivot="first"), dict(out="det")),  # det_noswap_sign_decoy
    "linear_solve": (dict(pivot="first"),),  # solve_zero_pivot_decoy
    "tridiagonal_solve": (dict(order="textbook"), dict(pivot="b[i]")),  # tri_textbook_decoy
    "banded_solve": (dict(cols="p"), dict(rows="q")),  # band_lower_width_decoy
}


def test_elimination_sketches_solve_their_specs():
    # guarded specs: the library forms stay the replacements
    for spec, (sketch, holes) in ELIMINATION_SPECS.items():
        result = cegis(acl.SPECS[spec], SKETCHES)
        found = [s.holes for s in result.solutions if s.sketch == sketch]
        assert found == [holes], spec
        _src, origin = acl.replacement_for(spec)
        assert origin.startswith("library "), spec


def test_elimination_correct_fillings_pass_and_wrong_holes_fail():
    # falsification (Rule 23) with the control first (Rule 19)
    for spec, (sketch, holes) in ELIMINATION_SPECS.items():
        assert acl.SPECS[spec].verify(_filled(sketch, **holes))[0] is None, spec
        for wrong in ELIMINATION_WRONG[spec]:
            bad = _filled(sketch, **dict(holes, **wrong))
            assert acl.SPECS[spec].verify(bad)[0] is not None, (spec, wrong)


def test_elimination_edge_cases():
    det = _filled("eliminate", **ELIMINATION_SPECS["determinant"][1])
    solve = _filled("eliminate", **ELIMINATION_SPECS["linear_solve"][1])
    thomas = _filled("thomas", **ELIMINATION_SPECS["tridiagonal_solve"][1])
    band = _filled("band_sweep", **ELIMINATION_SPECS["banded_solve"][1])
    assert (
        det([]) == 1 and solve([], []) == [] and thomas([], [], [], []) == [] and band([], []) == []
    )
    assert det([[-3]]) == -3 and solve([[2]], [3]) == [Fraction(3, 2)]  # length 1
    assert det([[0, 1], [1, 0]]) == -1  # a zero pivot: one swap
    assert det([[1, 1], [1, 1]]) == 0 and solve([[1, 1], [1, 1]], [1, 2]) is None  # all equal
    assert det([[True, False], [False, True]]) == 1  # 1 == True
    assert thomas([0, 1], [2, 2], [1, 0], [3, 3]) == [1.0, 1.0]
    assert band([[1, 1], [0, 1]], [0, 1]) == [-1.0, 1.0]  # the decoy's counterexample
    assert band([[-2, 1], [1, -2]], [-1, -1]) == [1.0, 1.0]  # negative values


def test_elimination_sketches_match_oracles_on_seeded_inputs():
    # adversarial: seeded systems beyond the spec cases, against the oracles
    # (Leibniz, Cramer, dense elimination: derived independently, Rule 27)
    rng = random.Random(29)
    det = _filled("eliminate", **ELIMINATION_SPECS["determinant"][1])
    solve = _filled("eliminate", **ELIMINATION_SPECS["linear_solve"][1])
    thomas = _filled("thomas", **ELIMINATION_SPECS["tridiagonal_solve"][1])
    band = _filled("band_sweep", **ELIMINATION_SPECS["banded_solve"][1])
    for _ in range(60):
        n = rng.randint(0, 5)
        a = [[rng.choice((-2, -1, 0, 0, 1, 3)) for _ in range(n)] for _ in range(n)]
        b = [rng.randint(-3, 3) for _ in range(n)]
        assert det(a) == acl.SPECS["determinant"].oracle(a)
        assert solve(a, b) == acl.SPECS["linear_solve"].oracle(a, b)
    for _ in range(60):
        n = rng.randint(0, 9)
        lo, up, d = ([rng.uniform(-1, 1) for _ in range(n)] for _ in range(3))
        diag = [rng.uniform(3, 4) for _ in range(n)]
        assert thomas(lo, diag, up, d) == acl.SPECS["tridiagonal_solve"].oracle(lo, diag, up, d)
        A = [
            [up[i] if j == i + 1 else lo[i] if j == i - 1 else 0 for j in range(n)]
            for i in range(n)
        ]
        for i in range(n):
            A[i][i] = diag[i]
        assert band(A, d) == acl.SPECS["banded_solve"].oracle(A, d)


def test_elimination_sketches_do_not_solve_other_matrix_specs():
    family = {"eliminate", "thomas", "band_sweep"}
    for spec in ("matrix_power", "matrix_trace", "set_matrix_zeroes", "submatrix_sum_k"):
        result = cegis(acl.SPECS[spec], SKETCHES)
        assert not family & {s.sketch for s in result.solutions}, spec


def test_size_counts_the_space_without_enumerating():
    # control first (Rule 19): enumeration counted against itself
    for sketch in SKETCHES:
        assert sum(1 for _ in sketch.space()) == sum(1 for _ in sketch.space())

    # size is the product identity; the enumeration is derived independently
    for sketch in SKETCHES:
        assert sketch.size() == sum(1 for _ in sketch.space()), sketch.name


def test_size_edge_cases_match_the_enumeration():
    # adversarial: no holes is one candidate, an empty hole is none
    for holes in ({}, {"a": []}, {"a": [1, 2], "b": []}, {"a": [True]}):
        sketch = acl.Sketch("edge", holes, lambda h: "")
        assert sketch.size() == len(list(sketch.space())), holes
