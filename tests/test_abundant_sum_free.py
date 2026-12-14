"""Tests for abundant_sum_free: how many k in 1..l are not the sum of two abundant numbers (Euler 23)."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "abundant_sum_free"
SURFACE = {
    "pairs": (
        "def f(l):\n"
        "    abundant = []\n"
        "    for k in range(1, l + 1):\n"
        "        if sum(d for d in range(1, k) if k % d == 0) > k:\n"
        "            abundant.append(k)\n"
        "    sums = set()\n"
        "    for x in abundant:\n"
        "        for y in abundant:\n"
        "            if x + y <= l:\n"
        "                sums.add(x + y)\n"
        "    free = 0\n"
        "    for k in range(1, l + 1):\n"
        "        if k not in sums:\n"
        "            free += 1\n"
        "    return free\n"
    ),
    "comprehension": (
        "def f(l):\n"
        "    abundant = [k for k in range(1, l + 1) if sum(d for d in range(1, k) if k % d == 0) > k]\n"
        "    sums = {x + y for x in abundant for y in abundant if x + y <= l}\n"
        "    return sum(1 for k in range(1, l + 1) if k not in sums)\n"
    ),
}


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


def reference(L):
    # independent of the oracle and of the library (Rule 27): the proper divisor
    # sum by trial division, the pairwise sums of the abundant numbers, the
    # numbers below l left out of them
    abundant = [k for k in range(1, L + 1) if sum(d for d in range(1, k) if k % d == 0) > k]
    sums = {x + y for x in abundant for y in abundant}
    return sum(1 for k in range(1, L + 1) if k not in sums)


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


# -- oracle by hand, from the definition (Rule 27) ---------------------------


@pytest.mark.parametrize(
    "L, expected",
    [
        (-1, 0),
        (0, 0),
        (1, 1),
        (11, 11),
        (12, 12),  # 12 is abundant but no pair of abundants sums to <= 12
        (23, 23),
        (24, 23),  # 24 = 12 + 12 is the first expressible number
        (30, 28),  # 24 and 30 = 12 + 18 are expressible
    ],
)
def test_oracle_values_by_hand(L, expected):
    assert acl.oracle_abundant_sum_free(L) == expected


def test_oracle_matches_the_independent_reference():
    for L in range(0, 70, 3):
        assert acl.oracle_abundant_sum_free(L) == reference(L), L


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("L", [-3, -1, 0, 1, 2, 12, 13, 24, 25, 47, 59, 60])
def test_edge_cases_match_the_reference(L):
    for name in impls(False):
        assert acl.run_safe(lib(name), (L,)) == ("ok", reference(L)), (name, L)


@pytest.mark.parametrize("L", [True, False, 12.0, None])
def test_out_of_domain_keeps_the_reference_form(L):
    slow = acl.run_safe(lib("abundant_sum_free_pairs"), (L,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (L,)) == slow, (name, L)


# -- falsification: each decoy is kept for a minimal counterexample ----------


def test_decoy_fails_on_its_counterexample():
    # the covered k counted, not the free ones: 12 has no sums, 24 has one
    assert lib("abundant_sum_free_covered_decoy")(12) == 0
    assert reference(12) == 12
    assert lib("abundant_sum_free_covered_decoy")(24) == 1
    assert reference(24) == 23


# -- adversarial -------------------------------------------------------------


def test_adversarial_euler_23():
    fast = lib("abundant_sum_free_bitset")
    # Euler 23: 1456 numbers <= 28123 are not the sum of two abundant numbers,
    # their sum is 4179871, and every number above 28123 is such a sum
    assert fast(28123) == 1456
    assert fast(0) == 0
    assert fast(100) == reference(100)


# -- wiring: --run identifies it, measures it, rewrites it --------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_slow_form(tmp_path):
    out = tmp_path / "fast.py"
    source = next(s for n, _spec, _d, s in acl.LIBRARY_SOURCES if n == "abundant_sum_free_pairs")
    report = acl.analyze_program("t.py", source.strip() + "\n", opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library abundant_sum_free_bitset"
    namespace = {}
    exec(compile(out.read_text(), "fast.py", "exec"), namespace)  # noqa: S102
    for args in [(1,), (12,), (30,)]:
        assert namespace["abundant_sum_free_pairs"](*args) == reference(*args), args


def test_fast_is_faster_on_a_large_input():
    slow, fast = lib("abundant_sum_free_pairs"), lib("abundant_sum_free_bitset")
    t0 = time.perf_counter()
    expected = slow(400)
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(400)
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
