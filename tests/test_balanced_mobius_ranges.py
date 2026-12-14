"""Tests for balanced_mobius_ranges: the interval balances of the Mobius function summed over 2 <= a <= b <= n (Euler 464)."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "balanced_mobius_ranges"
SURFACE = {
    "rescan": (
        "def f(n):\n"
        "    mu = [0] * (n + 1)\n"
        "    for m in range(1, n + 1):\n"
        "        k, factors, d = m, 0, 2\n"
        "        while d * d <= k:\n"
        "            if k % d == 0:\n"
        "                k //= d\n"
        "                if k % d == 0:\n"
        "                    factors = -1\n"
        "                    break\n"
        "                factors += 1\n"
        "            d += 1\n"
        "        if factors >= 0:\n"
        "            if k > 1:\n"
        "                factors += 1\n"
        "            mu[m] = -1 if factors % 2 else 1\n"
        "    total = 0\n"
        "    for a in range(2, n + 1):\n"
        "        for b in range(a, n + 1):\n"
        "            for m in range(a, b + 1):\n"
        "                total += mu[m]\n"
        "    return total\n"
    ),
    "fresh_mu": (
        "def mu(m):\n"
        "    k, factors, d = m, 0, 2\n"
        "    while d * d <= k:\n"
        "        if k % d == 0:\n"
        "            k //= d\n"
        "            if k % d == 0:\n"
        "                return 0\n"
        "            factors += 1\n"
        "        d += 1\n"
        "    if k > 1:\n"
        "        factors += 1\n"
        "    return -1 if factors % 2 else 1\n"
        "\n"
        "\n"
        "def f(n):\n"
        "    total = 0\n"
        "    for a in range(2, n + 1):\n"
        "        for b in range(a, n + 1):\n"
        "            for m in range(a, b + 1):\n"
        "                total += mu(m)\n"
        "    return total\n"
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


def mobius(m):
    # mu from the definition: 0 when a square divides m, else (-1)^factors
    k, factors, d = m, 0, 2
    while d * d <= k:
        if k % d == 0:
            k //= d
            if k % d == 0:
                return 0
            factors += 1
        d += 1
    if k > 1:
        factors += 1
    return -1 if factors % 2 else 1


def reference(n):
    # independent of the oracle and of the library (Rule 27): every m in 2..n
    # lies in (m - 1) * (n - m + 1) of the intervals [a, b], so the sum of the
    # interval balances is the weighted Mobius sum
    return sum(mobius(m) * (m - 1) * (n - m + 1) for m in range(2, n + 1))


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
    "n, expected",
    [
        (-1, 0),
        (0, 0),
        (1, 0),
        (2, -1),  # [2, 2]: mu(2) = -1
        (3, -4),  # -1 - 2 - 1: mu(2) = mu(3) = -1
        (4, -7),  # mu(4) = 0 adds nothing
        (5, -14),
        (10, -39),
    ],
)
def test_oracle_values_by_hand(n, expected):
    assert acl.oracle_balanced_mobius_ranges(n) == expected


def test_oracle_matches_the_independent_reference():
    for n in range(0, 51, 5):
        assert acl.oracle_balanced_mobius_ranges(n) == reference(n), n


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("n", [-3, -1, 0, 1, 2, 3, 4, 5, 6, 12, 29, 40])
def test_edge_cases_match_the_reference(n):
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == ("ok", reference(n)), (name, n)


@pytest.mark.parametrize("n", [True, False, 5.0, None])
def test_out_of_domain_keeps_the_reference_form(n):
    slow = acl.run_safe(lib("balanced_mobius_ranges_scan"), (n,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == slow, (name, n)


# -- falsification: each decoy is kept for a minimal counterexample ----------


def test_decoy_fails_on_its_counterexample():
    # the prefix one index short: the range [a + 1, b] drops m = a
    assert lib("balanced_mobius_ranges_short_decoy")(2) == 0
    assert reference(2) == -1
    assert lib("balanced_mobius_ranges_short_decoy")(4) == -2
    assert reference(4) == -7


# -- adversarial -------------------------------------------------------------


def test_adversarial_large_range_matches_the_reference():
    fast = lib("balanced_mobius_ranges_prefix")
    for n in (50, 80, 120):
        assert fast(n) == reference(n), n


# -- wiring: --run identifies it, measures it, rewrites it --------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts(sizes=[20, 40, 60]))
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_slow_form(tmp_path):
    out = tmp_path / "fast.py"
    source = next(
        s for n, _spec, _d, s in acl.LIBRARY_SOURCES if n == "balanced_mobius_ranges_scan"
    )
    report = acl.analyze_program(
        "t.py", source.strip() + "\n", opts(sizes=[20, 40, 60], rewrite=str(out))
    )
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library balanced_mobius_ranges_prefix"
    namespace = {}
    exec(compile(out.read_text(), "fast.py", "exec"), namespace)  # noqa: S102
    for args in [(2,), (5,), (30,)]:
        assert namespace["balanced_mobius_ranges_scan"](*args) == reference(*args), args


def test_fast_is_faster_on_a_large_input():
    slow, fast = lib("balanced_mobius_ranges_scan"), lib("balanced_mobius_ranges_prefix")
    t0 = time.perf_counter()
    expected = slow(80)
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(80)
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
