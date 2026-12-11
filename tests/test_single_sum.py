"""Tests for the single_sum problem: the staircase double sum as one flat loop."""

from __future__ import annotations

import argparse
import ast

import pytest

import quadfix.acl as acl

SPEC = "single_sum"

# The five loop shapes of the pattern. The library holds the scan (the flat
# enumeration), the bisect inversion (prefix + binary search per flattened
# index) and the rescan (prefix sums recomputed inside the loop: quadratic,
# the work hidden in C-level sum(slice)). The pointer form ties the scan
# asymptotically (its O(n) static bound is unsound: g can return k * k) and
# the find_k helper form cannot be an [[impl]] (load() takes exactly one
# function), so both stay here as surface forms the analyzer must recognize.
POINTER = """def single_sum_naive(n, g, f):
    total = 0
    k = 0
    j = 0

    while k < n:
        if j < k:
            j = k

        if j < g(k):
            total += f(k, j)
            j += 1
        else:
            k += 1
            j = k

    return total
"""

HELPER = """def find_k(prefix, i, n):
    lo, hi = 0, n

    while lo < hi:
        mid = (lo + hi) // 2

        if prefix[mid + 1] <= i:
            lo = mid + 1
        else:
            hi = mid

    return lo


def single_sum(n, g, f):
    lengths = [max(0, g(k) - k) for k in range(n)]

    prefix = [0]
    for length in lengths:
        prefix.append(prefix[-1] + length)

    total = 0

    for i in range(prefix[-1]):
        k = find_k(prefix, i, n)
        j = k + i - prefix[k]
        total += f(k, j)

    return total
"""

RESCAN_USER = """def single_sum(n, g, f):
    lengths = [max(0, g(k) - k) for k in range(n)]

    total_terms = sum(lengths)
    total = 0
    k = 0

    for i in range(total_terms):
        while k < n and i >= sum(lengths[:k + 1]):
            k += 1

        j = k + i - sum(lengths[:k])

        total += f(k, j)

    return total
"""

# The user's flat enumeration, verbatim: the row widths are computed and left
# unused (the library's scan drops that dead line, which also calls g n times).
SCAN_USER = """def single_sum(n, g, f):
    lengths = [max(0, g(k) - k) for k in range(n)]

    total = 0
    k = 0
    j = 0

    while k < n:
        end = g(k)

        while j < end:
            total += f(k, j)
            j += 1

        k += 1
        j = k

    return total
"""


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


def shapes():
    """The five loop shapes: the library impls plus the surface forms."""
    for name in impls(False):
        yield lib(name)
    ns: dict = {}
    exec(POINTER, ns)  # noqa: S102
    yield ns["single_sum_naive"]
    exec(HELPER, ns)  # noqa: S102
    yield ns["single_sum"]
    exec(SCAN_USER, ns)  # noqa: S102
    yield ns["single_sum"]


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


def test_every_spec_has_a_fast_library_version():
    acl._REPLACEMENTS.pop(SPEC, None)
    assert acl.replacement_for(SPEC)[1] == "library single_sum_scan"


# -- oracle by hand, from the definition (Rule 27) --------------------------
def test_oracle_values_by_hand():
    assert acl.oracle_single_sum(0, acl.stair_wide, acl.term_count) == 0  # no rows
    assert acl.oracle_single_sum(3, lambda k: 3, acl.term_count) == 6  # the whole triangle
    assert acl.oracle_single_sum(3, acl.stair_unit, acl.term_offset) == 0  # the diagonal only
    assert acl.oracle_single_sum(3, acl.stair_wide, acl.term_offset) == 4  # 0 + (0+1) + (0+1+2)
    assert acl.oracle_single_sum(2, acl.stair_chaotic, acl.term_signed) == -18  # -2 + -16
    assert acl.oracle_single_sum(-2, acl.stair_wide, acl.term_count) == 0  # range(-2) is empty


# -- the five loop shapes agree with the oracle (Rule 27) --------------------
def test_every_loop_shape_passes_the_spec():
    for fn in shapes():
        cex, _checked = acl.SPECS[SPEC].verify(fn)
        assert cex is None, fn.__name__


@pytest.mark.parametrize("n", [0, 1, 2, 5, 17])
def test_the_full_triangle_is_the_triangular_number(n):
    # g(k) = n degenerates the staircase to the whole triangle: tri_pairs
    for fn in shapes():
        assert fn(n, lambda k: n, acl.term_count) == acl.oracle_tri_pairs(n), fn.__name__


# -- decoys: the minimal counterexample each one is kept for ------------------
def test_decoys_fail_on_their_counterexample():
    # k < j: the diagonal pair (0, 0) is dropped
    assert lib("single_sum_strict_decoy")(1, acl.stair_unit, acl.term_count) == 0
    assert acl.oracle_single_sum(1, acl.stair_unit, acl.term_count) == 1  # control
    # no max(0, .): the bounds (2, 0) make row 1 negative and the prefix non-monotone
    bounds = acl.stair_from_bounds((2, 0))
    assert acl.run_safe(lib("single_sum_unclamped_decoy"), (2, bounds, acl.term_count)) == ("ok", 1)
    assert acl.oracle_single_sum(2, bounds, acl.term_count) == 2  # control


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "args",
    [
        (0, acl.stair_wide, acl.term_count),
        (-3, acl.stair_wide, acl.term_count),
        (1, acl.stair_wide, acl.term_count),
        (4, acl.stair_empty, acl.term_count),  # every row empty: g(k) = k
        (3, lambda k: True, acl.term_count),  # a bool row bound: 1 == True
        (True, acl.stair_unit, acl.term_count),  # a bool n
        (5, acl.stair_chaotic, acl.term_signed),  # non-monotone rows, negative terms
        (4, acl.stair_from_bounds((0, 5, 2, 9)), acl.term_offset),  # repeated bounds
    ],
    ids=lambda v: str(v)[:28],
)
def test_edge_cases_match_the_oracle(args):
    expected = acl.run_safe(acl.SPECS[SPEC].oracle, args)
    for fn in shapes():
        assert acl.run_safe(fn, args) == expected, fn.__name__


# -- growth: the clock, not the line counter, exposes the rescan -------------
def test_scan_measures_linear():
    g = acl.measure_growth(lib("single_sum_scan"), acl.SPECS[SPEC], [50, 100, 200])
    assert g.label == "~n"


def test_rescan_is_quadratic_when_timed():
    # sum(lengths[:k + 1]) is one line but O(k): the lines say ~n, the clock says ~n^2
    timed = acl.time_growth(lib("single_sum_rescan"), acl.SPECS[SPEC].worst, [250, 500, 1000, 2000])
    assert timed["label"] == "~n^2"


# -- the five loop shapes converge on one behaviour ---------------------------
def test_all_loop_shapes_share_a_signature():
    assert len({acl.behaviour_signature(fn) for fn in shapes()}) == 1


# -- wiring: --run identifies it, times it, rewrites it ------------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", RESCAN_USER, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    # range(n) raises on a float n where the scan's `while k < n` does not: int-guarded
    assert report["rewrites"][0]["origin"] == "library single_sum_scan, int-guarded"
    assert report["rewrites"][0]["verified"]
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    fn = ns[ast.parse(RESCAN_USER).body[0].name]
    args = acl.SPECS[SPEC].cases()[1][0][0]
    assert acl.run_safe(fn, args) == acl.run_safe(acl.SPECS[SPEC].oracle, args)
    user: dict = {}
    exec(compile(RESCAN_USER, "user", "exec"), user)  # noqa: S102
    float_args = (-3.0, *args[1:])
    assert acl.run_safe(fn, float_args) == acl.run_safe(user[fn.__name__], float_args)


@pytest.mark.parametrize("source", [POINTER, SCAN_USER, HELPER], ids=["pointer", "scan", "helper"])
def test_run_identifies_the_fast_shapes(source):
    # every surface form of the family is identified and measures ~n in lines;
    # the spec is timed, so the clock runs too. The rewrite decision is a
    # 0.3-slope margin against wall-clock noise (the fast shapes sit well
    # inside it), so only the deterministic parts are asserted here
    report = acl.analyze_program("t.py", source, opts())
    entry = next(f for f in report["functions"] if f["dynamic"]["identified_as"] == SPEC)
    assert entry["dynamic"]["growth"]["label"] == "~n"
    assert "timing" in entry["dynamic"]
