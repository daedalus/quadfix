"""Tests for totients_upto: Euler's phi(k) for k = 0..n."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "totients_upto"
SURFACE = {
    "calc_phi": (
        "def phis(n):\n"
        "    from math import gcd\n"
        "\n"
        "    out = []\n"
        "    for k in range(n + 1):\n"
        "        out.append(len([j for j in range(1, k + 1) if gcd(j, k) == 1]))\n"
        "    return out\n"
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
    # independent of the oracle and of the library (Rule 27): k * prod(1 - 1/p) over its primes,
    # primes by trial division
    out = []
    for k in range(n + 1):
        phi = k
        for p in range(2, k + 1):
            if k % p == 0 and all(p % q for q in range(2, p)):
                phi = phi // p * (p - 1)
        out.append(phi)
    return out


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


def test_oracle_values_by_hand():
    # 9: 1, 2, 4, 5, 7, 8; 10: 1, 3, 7, 9
    assert acl.oracle_totients_upto(6) == [0, 1, 1, 2, 2, 4, 2]
    assert acl.oracle_totients_upto(10)[9:] == [6, 4]
    assert acl.oracle_totients_upto(0) == [0]
    assert acl.oracle_totients_upto(-1) == []


def test_oracle_matches_the_independent_reference():
    assert acl.oracle_totients_upto(300) == reference(300)


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("n", [-3, -1, 0, 1, 2, 3, 4, 16, 36, 97])
def test_edge_cases_match_the_reference(n):
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == ("ok", reference(n)), (name, n)


@pytest.mark.parametrize("n", [True, False, 5.0, None])
def test_out_of_domain_keeps_the_reference_form(n):
    slow = acl.run_safe(lib("totients_upto_gcd_count"), (n,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == slow, (name, n)


# -- falsification: each decoy is kept for a minimal counterexample ----------


def test_decoy_fails_on_its_counterexample():
    # phi(4) = 2 (1 and 3); halving once for 2 and again for 4 leaves 1
    assert lib("totients_upto_per_power_decoy")(4)[4] == 1
    assert reference(4)[4] == 2
    assert lib("totients_upto_per_power_decoy")(3) == reference(3)


# -- adversarial -------------------------------------------------------------


def test_adversarial_prime_powers_and_primorials():
    phi = lib("totients_upto_sieve")(30030)
    assert phi[1 << 14] == 1 << 13
    assert phi[3**9] == 2 * 3**8
    assert phi[30030] == 1 * 2 * 4 * 6 * 10 * 12  # 2 * 3 * 5 * 7 * 11 * 13
    assert phi[29989] == 29988  # prime


# -- wiring: --run identifies it, measures it, rewrites it --------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_slow_form(tmp_path):
    out = tmp_path / "fast.py"
    source = next(s for n, _spec, _d, s in acl.LIBRARY_SOURCES if n == "totients_upto_gcd_count")
    report = acl.analyze_program("t.py", source.strip() + "\n", opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library totients_upto_sieve"
    namespace = {}
    exec(compile(out.read_text(), "fast.py", "exec"), namespace)  # noqa: S102
    for args in [(0,), (1,), (30,)]:
        assert namespace["totients_upto_gcd_count"](*args) == reference(*args), args


def test_fast_is_faster_on_a_large_input():
    slow, fast = lib("totients_upto_gcd_count"), lib("totients_upto_sieve")
    t0 = time.perf_counter()
    expected = slow(*(1200,))
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*(1200,))
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
