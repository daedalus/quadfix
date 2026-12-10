"""Tests for coprime_pair_count: how many pairs 1 <= i < j <= n are coprime (Euler 355)."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "coprime_pair_count"
SURFACE = {
    "double_loop": (
        "from math import gcd\n"
        "\n"
        "\n"
        "def f(n):\n"
        "    c = 0\n"
        "    for i in range(1, n + 1):\n"
        "        for j in range(i + 1, n + 1):\n"
        "            if gcd(i, j) == 1:\n"
        "                c += 1\n"
        "    return c\n"
    ),
    "listed_pairs": (
        "from math import gcd\n"
        "\n"
        "\n"
        "def f(n):\n"
        "    pairs = [(i, j) for j in range(2, n + 1) for i in range(1, j) if gcd(i, j) == 1]\n"
        "    return len(pairs)\n"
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


def reference(n):
    # independent of the oracle and of the library (Rule 27): Euclid's algorithm on every pair
    count = 0
    for i in range(1, n + 1):
        for j in range(i + 1, n + 1):
            a, b = j, i
            while b:
                a, b = b, a % b
            count += a == 1
    return count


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


@pytest.mark.parametrize("n, expected", [(-1, 0), (0, 0), (1, 0), (2, 1), (4, 5), (10, 31)])
def test_oracle_values_by_hand(n, expected):
    # 4: (1,2) (1,3) (1,4) (2,3) (3,4); 10: phi(2) + ... + phi(10) = 1+2+2+4+2+6+4+6+4
    assert acl.oracle_coprime_pair_count(n) == expected


def test_oracle_matches_the_independent_reference():
    for n in range(0, 60, 3):
        assert acl.oracle_coprime_pair_count(n) == reference(n), n


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("n", [-3, -1, 0, 1, 2, 3, 4, 12, 13])
def test_edge_cases_match_the_reference(n):
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == ("ok", reference(n)), (name, n)


@pytest.mark.parametrize("n", [True, False, 5.0, None])
def test_out_of_domain_keeps_the_reference_form(n):
    slow = acl.run_safe(lib("coprime_pair_count_pairs"), (n,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == slow, (name, n)


# -- falsification: each decoy is kept for a minimal counterexample ----------


def test_decoy_fails_on_its_counterexample():
    # nothing is below 1, so 1 has no pair
    assert lib("coprime_pair_count_with_one_decoy")(1) == 1
    assert reference(1) == 0
    assert lib("coprime_pair_count_with_one_decoy")(0) == reference(0)


# -- adversarial -------------------------------------------------------------


def test_adversarial_prime_boundaries_and_density():
    fast = lib("coprime_pair_count_totient")
    for n in (24, 25, 48, 49, 97, 120, 121, 400):
        assert fast(n) == reference(n), n
    from math import pi

    # the coprime share of pairs tends to 6 / pi^2
    n = 20000
    assert abs(fast(n) / (n * (n - 1) / 2) - 6 / pi**2) < 1e-3


# -- wiring: --run identifies it, measures it, rewrites it --------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_slow_form(tmp_path):
    out = tmp_path / "fast.py"
    source = next(s for n, _spec, _d, s in acl.LIBRARY_SOURCES if n == "coprime_pair_count_pairs")
    report = acl.analyze_program("t.py", source.strip() + "\n", opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library coprime_pair_count_totient"
    namespace = {}
    exec(compile(out.read_text(), "fast.py", "exec"), namespace)  # noqa: S102
    for args in [(0,), (10,), (200,)]:
        assert namespace["coprime_pair_count_pairs"](*args) == reference(*args), args


def test_fast_is_faster_on_a_large_input():
    slow, fast = lib("coprime_pair_count_pairs"), lib("coprime_pair_count_totient")
    t0 = time.perf_counter()
    expected = slow(*(1500,))
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*(1500,))
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
