"""Tests for median_pairwise_product: the median of all n^2 ordered-pair products."""

from __future__ import annotations

import argparse
import itertools
import random
import time

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "median_pairwise_product"
SURFACE = {
    # every ordered-pair product materialised, then one sort
    "all_pairs": (
        "def median_of(a):\n    products = []\n"
        "    for x in a:\n        for y in a:\n            products.append(x * y)\n"
        "    products.sort()\n    return products[len(products) // 2]\n"
    ),
    # the sort is one line, the products one comprehension: the loop hides in
    # the generator frame, so the line counter sees ~n^2 anyway
    "comprehension": (
        "def median_of(a):\n"
        "    products = sorted(x * y for x in a for y in a)\n"
        "    return products[len(products) // 2]\n"
    ),
}


def reference(a):
    # independent of the oracle and of the library (Rule 27): the products in
    # a dict keyed by value (counts), then the rank-th smallest walked off by
    # cumulative count - no sort, no index arithmetic on a sorted list
    counts = {}
    for x in a:
        for y in a:
            counts[x * y] = counts.get(x * y, 0) + 1
    rank = len(a) * len(a) // 2 + 1
    seen = 0
    for value in sorted(counts):
        seen += counts[value]
        if seen >= rank:
            return value
    raise AssertionError("unreachable")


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
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


# -- oracle by hand, from the definition (Rule 27) ---------------------------
@pytest.mark.parametrize(
    "a, expected",
    [
        ([1], 1),  # the single product 1 * 1
        ([0, 1], 0),  # products [0, 0, 0, 1]: both middles are 0 at n = 2
        ([1, 2, 3], 3),  # [1, 2, 2, 3, 3, 4, 6, 6, 9]: the exact middle
        ([2, 2], 4),  # [4, 4, 4, 4]: every slot is 4
        ([0, 0, 1], 0),  # [0] * 8 + [1]: index 4 is 0
        ([0, 1, 2], 0),  # [0] * 5 + [1, 2, 2, 4]: index 4 is 0
        ([0, 1, 2, 3], 2),  # the upper middle: index 8 is 2, the decoy's index 7 is 1
        ([3, 1, 2], 3),  # order does not matter
    ],
)
def test_oracle_values_by_hand(a, expected):
    assert acl.SPECS[SPEC].oracle(a) == expected


# -- edge cases (Rule 29): one item, all equal, zeros mixed in ----------------
@pytest.mark.parametrize("a", [[1], [5], [0, 0, 0], [0, 1, 0], [1, 1, 1, 1], [0, 2, 2, 5]])
def test_edge_cases_match_the_reference(a):
    for name in impls(False):
        assert acl.run_safe(lib(name), (a,)) == ("ok", reference(a)), (name, a)


# -- falsification: each decoy is kept for a minimal counterexample ------------
def test_decoy_takes_the_lower_middle():
    # n^2 = 16 products sorted [0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 3, 3, 4, 6, 6, 9]:
    # the upper middle (index 8) is 2, the decoy's lower middle (index 7) is 1;
    # at n = 2 the two xy copies always fill both middles, so n = 4 is minimal
    assert lib("median_pairwise_product_lower_decoy")([0, 1, 2, 3]) == 1
    assert reference([0, 1, 2, 3]) == 2


# -- adversarial: longer lists agree with the reference ------------------------
@pytest.mark.parametrize("seed", range(5))
def test_random_long_lists_match_the_reference(seed):
    rng = random.Random(seed)
    for _ in range(40):
        a = [rng.randint(0, 9) for _ in range(rng.randint(1, 40))]
        assert lib("median_pairwise_product_search")(a) == reference(a), a


def test_wide_values_match_the_reference():
    # a wide value range keeps the binary search honest across many midpoints
    rng = random.Random(3)
    for _ in range(20):
        a = [rng.randint(0, 10**6) for _ in range(rng.randint(1, 60))]
        assert lib("median_pairwise_product_search")(a) == reference(a), a


# -- wiring --------------------------------------------------------------------
def test_run_rewrites_the_all_pairs_form(tmp_path):
    # the double loop is visible to the line counter (~2n^2), so it is rewritten
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE["all_pairs"], opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library median_pairwise_product_search"
    namespace = namespace_of(out.read_text())
    for a in [[0, 1], [1, 2, 3], [7], [0, 0, 1], [4, 1, 3, 2]]:
        assert namespace["median_of"](a) == reference(a), a


# -- growth: the fast form is never slower on a large input ---------------------
def test_fast_is_faster_than_the_slow_form_on_a_large_input():
    slow, fast = lib("median_pairwise_product_all"), lib("median_pairwise_product_search")
    # the small-range list keeps the binary search short, the wide one long:
    # both must stay far ahead of the n^2 materialisation
    for a in ([0, 1, 2] * 500, list(range(1500))):
        best_slow = best_fast = float("inf")
        for _ in range(3):
            t0 = time.perf_counter()
            expected = slow(a)
            best_slow = min(best_slow, time.perf_counter() - t0)
            t0 = time.perf_counter()
            got = fast(a)
            best_fast = min(best_fast, time.perf_counter() - t0)
        assert got == expected
        assert best_fast < best_slow


def test_growth_is_linear_for_the_fast_form():
    fast = measure_growth(
        lib("median_pairwise_product_search"), acl.SPECS[SPEC], [50, 100, 200, 400]
    )
    assert fast.label == "~n"
