"""Tests for the CEGIS sketch families and the guarded-replacement policy."""

from __future__ import annotations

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


def test_guarded_flag_matches_the_guarded_library_impls():
    # rule 19 control: every spec whose fast impls carry the exact-type guard
    # is flagged. Not the converse: other specs are guarded for unhashable,
    # NaN or float inputs their library source does not spell the same way.
    guarded_libs = {
        spec
        for _name, spec, decoy, src in acl.LIBRARY_SOURCES
        if not decoy and "__class__ in (int, bool)" in src
    }
    flagged = {name for name, spec in acl.SPECS.items() if spec.guarded}
    assert guarded_libs <= flagged  # every guarded impl's spec is flagged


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
    # subset_sum is unguarded: the synthesized form takes over the replacement
    _src, origin = acl.replacement_for("subset_sum")
    assert origin == "synthesized by CEGIS"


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


# -- the row-pair family (submatrix_sum_k) -----------------------------------
ROW_PAIRS_GOOD = dict(band="top", seed="{0: 1}", probe="seen.get(p - k, 0)", order="probe")


def test_row_pairs_sketch_solves_submatrix_sum_k():
    result = cegis(acl.SPECS["submatrix_sum_k"], SKETCHES)
    found = [s for s in result.solutions if s.sketch == "row_pairs"]
    assert found
    assert all(s.holes == ROW_PAIRS_GOOD for s in found)  # one correct filling
    # submatrix_sum_k is guarded: the unguarded synthesized form must not take over
    _src, origin = acl.replacement_for("submatrix_sum_k")
    assert origin == "library submat_prefix_counts"


def test_row_pairs_filling_passes_and_each_wrong_hole_fails():
    spec = acl.SPECS["submatrix_sum_k"]
    # control first (Rule 19): the correct filling passes
    assert spec.verify(_filled("row_pairs", **ROW_PAIRS_GOOD))[0] is None
    for wrong in (
        dict(band="top + 1"),  # one-row bands never counted
        dict(seed="{}"),  # runs from the first column missed: ([[1]], 1) gives 0
        dict(probe="seen.get(k - p, 0)"),  # the complement sign flipped
        dict(order="record"),  # the run ending here counted as empty: k = 0 overcounts
    ):
        bad = _filled("row_pairs", **dict(ROW_PAIRS_GOOD, **wrong))
        assert spec.verify(bad)[0] is not None, wrong


def test_row_pairs_does_not_solve_other_specs_of_its_arity():
    # adversarial: a list-of-rows shape over 1-D arity-2 specs
    for spec in ("subarray_sum_k", "two_sum", "matrix_power"):
        result = cegis(acl.SPECS[spec], SKETCHES)
        assert "row_pairs" not in {s.sketch for s in result.solutions}, spec
