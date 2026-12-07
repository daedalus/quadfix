"""Tests for the binom_sum problems: double sums of C(i, j) over a triangle, closed form 2^k - ..."""

from __future__ import annotations

import argparse
import math

import pytest

import quadfix.acl as acl

# spec -> (first j, exclusive bound on i and j as a function of n)
SHAPE = {
    "binom_sum_incl": (0, lambda n: n + 1),  # j = 0..n, i = j..n
    "binom_sum_excl": (0, lambda n: n),  # j = 0..n-1, i = j..n-1
    "binom_sum_pos": (1, lambda n: n + 1),  # j = 1..n, i = j..n
}
SLOW = {
    "binom_sum_incl": "binom_incl_loop",
    "binom_sum_excl": "binom_excl_loop",
    "binom_sum_pos": "binom_pos_loop",
}
FAST = {
    "binom_sum_incl": "binom_incl_pow2",
    "binom_sum_excl": "binom_excl_pow2",
    "binom_sum_pos": "binom_pos_pow2",
}
# decoy -> the smallest n it gets wrong
DECOYS = {
    "binom_sum_incl": {"binom_incl_strict_decoy": 0, "binom_incl_no_minus_decoy": 0},
    "binom_sum_excl": {"binom_excl_long_decoy": 0, "binom_excl_no_minus_decoy": 0},
    "binom_sum_pos": {"binom_pos_from_zero_decoy": 0, "binom_pos_no_minus_decoy": 0},
}
# sum written out by hand from the definition
HAND = {
    "binom_sum_incl": [(0, 1), (1, 3), (2, 7), (3, 15)],
    "binom_sum_excl": [(0, 0), (1, 1), (2, 3), (3, 7)],
    "binom_sum_pos": [(0, 0), (1, 1), (2, 4), (3, 11)],
}
# loop bounds as the user writes them
BOUNDS = {
    "binom_sum_incl": ("range(n + 1)", "range(j, n + 1)"),
    "binom_sum_excl": ("range(n)", "range(j, n)"),
    "binom_sum_pos": ("range(1, n + 1)", "range(j, n + 1)"),
}
SPEC_NAMES = sorted(SHAPE)


def lib(name):
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)
    return acl.load(src, f"test:{name}")


def impls(spec, decoy):
    return [n for n, s, d, _src in acl.LIBRARY_SOURCES if s == spec and d == decoy]


def brute(spec, n):
    # the definition with math.comb: independent of the oracle's Pascal rows
    first, bound = SHAPE[spec]
    top = bound(n)
    return sum(math.comb(i, j) for j in range(first, top) for i in range(j, top))


def surface(spec, form):
    jrange, irange = BOUNDS[spec]
    if form == "loop":
        return (
            "from math import comb\n\n\n"
            "def total(n):\n    result = 0\n"
            f"    for j in {jrange}:\n        for i in {irange}:\n            result += comb(i, j)\n"
            "    return result\n"
        )
    return (
        "from math import comb\n\n\n"
        f"def total(n):\n    return sum(comb(i, j) for j in {jrange} for i in {irange})\n"
    )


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


# -- oracle by hand and against math.comb (Rule 27) ---------------------------
@pytest.mark.parametrize("spec", SPEC_NAMES)
def test_oracle_values_by_hand(spec):
    for n, expected in HAND[spec]:
        assert acl.SPECS[spec].oracle(n) == expected, (spec, n)


@pytest.mark.parametrize("spec", SPEC_NAMES)
def test_oracle_matches_math_comb(spec):
    for n in range(40):
        assert acl.SPECS[spec].oracle(n) == brute(spec, n), (spec, n)


# -- edge cases (Rule 29): 0, 1, bools, a size past the exhaustive set -------
@pytest.mark.parametrize("spec", SPEC_NAMES)
@pytest.mark.parametrize("n", [0, 1, 2, 3, 30, True, False])
def test_edge_cases_match_math_comb(spec, n):
    for name in impls(spec, False):
        assert acl.run_safe(lib(name), (n,)) == ("ok", brute(spec, int(n))), (name, n)


@pytest.mark.parametrize("spec", SPEC_NAMES)
def test_new_row_adds_its_binomial_row_sum(spec):
    # F(n + 1) - F(n) is the row C(top, j) summed over j >= first: independent of the oracle
    first, bound = SHAPE[spec]
    for name in impls(spec, False):
        fn = lib(name)
        limit = 25 if name == SLOW[spec] else 300
        for n in range(limit):
            top = bound(n)
            row = sum(math.comb(top, j) for j in range(first, top + 1))
            assert fn(n + 1) - fn(n) == row, (name, n)


# -- falsification: each decoy is kept for a minimal counterexample ------------
@pytest.mark.parametrize("spec", SPEC_NAMES)
def test_decoys_fail_on_their_counterexample(spec):
    for name, smallest in DECOYS[spec].items():
        fn = lib(name)
        wrong = [n for n in range(12) if fn(n) != brute(spec, n)]
        assert wrong and wrong[0] == smallest, name


# -- adversarial: out-of-domain and non-int args keep the loop's behaviour -----
@pytest.mark.parametrize("spec", SPEC_NAMES)
@pytest.mark.parametrize("n", [-1, -7, 2.0, -3.5, "3", None])
def test_out_of_domain_matches_the_loop(spec, n):
    slow = acl.run_safe(lib(SLOW[spec]), (n,))
    for name in impls(spec, False):
        assert acl.run_safe(lib(name), (n,)) == slow, (name, n)


class IntLike(int):
    def __add__(self, other):  # a subclass may redefine arithmetic
        return int.__add__(self, other) + 1


@pytest.mark.parametrize("spec", SPEC_NAMES)
def test_int_subclass_keeps_the_loop_form(spec):
    expected = lib(SLOW[spec])(IntLike(5))
    for name in impls(spec, False):
        assert lib(name)(IntLike(5)) == expected, name


# -- wiring: --run identifies every user form and picks the closed form -------
@pytest.mark.parametrize("spec", SPEC_NAMES)
@pytest.mark.parametrize("form", ["loop", "gen"])
def test_run_identifies_the_surface_form(spec, form):
    report = acl.analyze_program("t.py", surface(spec, form), opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == spec


@pytest.mark.parametrize("spec", SPEC_NAMES)
def test_replacement_is_the_closed_form(spec):
    assert acl.replacement_for(spec)[1] == f"library {FAST[spec]}"


@pytest.mark.parametrize("spec", SPEC_NAMES)
def test_run_rewrites_the_loop_to_the_closed_form(spec, tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", surface(spec, "loop"), opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == spec
    assert dyn["replacement"]["origin"] == f"library {FAST[spec]}"
    total = namespace_of(out.read_text())["total"]
    for n in (0, 1, 2, 20, 150):
        assert total(n) == brute(spec, n), n


# -- growth: the loop is quadratic in executed lines, the closed form is flat ---
@pytest.mark.parametrize("spec", SPEC_NAMES)
def test_closed_form_grows_slower_than_the_loop(spec):
    sizes = [50, 100, 200]
    slow = acl.measure_growth(lib(SLOW[spec]), acl.SPECS[spec], sizes)
    fast = acl.measure_growth(lib(FAST[spec]), acl.SPECS[spec], sizes)
    assert slow.slope > 1.5
    assert fast.slope < 0.5
