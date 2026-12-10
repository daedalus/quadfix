"""Tests for aliquot_sums_upto: s(k), the divisors of k below k summed, for k = 0..n."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "aliquot_sums_upto"
SURFACE = {
    "proper_divisors": (
        "def aliquots(n):\n"
        "    out = []\n"
        "    for k in range(n + 1):\n"
        "        out.append(sum(d for d in range(1, k) if k % d == 0))\n"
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
    # independent of the oracle and of the library (Rule 27): divisor pairs (a, b), a * b = k, a < k
    out = [0] * (n + 1)
    for a in range(1, n + 1):
        for b in range(2, n // a + 1):
            out[a * b] += a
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
    # 12: 1 + 2 + 3 + 4 + 6 = 16; 220 and 284 are amicable (Euler 21)
    assert acl.oracle_aliquot_sums_upto(12)[12] == 16
    assert acl.oracle_aliquot_sums_upto(6) == [0, 0, 1, 1, 3, 1, 6]
    table = acl.oracle_aliquot_sums_upto(284)
    assert (table[220], table[284]) == (284, 220)
    assert acl.oracle_aliquot_sums_upto(0) == [0]
    assert acl.oracle_aliquot_sums_upto(-1) == []


def test_oracle_matches_the_independent_reference():
    assert acl.oracle_aliquot_sums_upto(300) == reference(300)


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("n", [-3, -1, 0, 1, 2, 3, 4, 16, 25, 97])
def test_edge_cases_match_the_reference(n):
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == ("ok", reference(n)), (name, n)


@pytest.mark.parametrize("n", [True, False, 5.0, None])
def test_out_of_domain_keeps_the_reference_form(n):
    slow = acl.run_safe(lib("aliquot_sums_upto_scan"), (n,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == slow, (name, n)


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoy_fails_on_its_counterexample():
    # 1 has no divisor below itself
    assert lib("aliquot_sums_upto_self_decoy")(1) == [0, 1]
    assert reference(1) == [0, 0]


# -- adversarial: perfect numbers, squares and primes -------------------------
def test_adversarial_perfect_squares_primes():
    sums = lib("aliquot_sums_upto_sieve")(8128)
    for perfect in (6, 28, 496, 8128):
        assert sums[perfect] == perfect, perfect
    for square in (4, 9, 49, 4096):
        assert sums[square] == reference(square)[square], square
    for prime in (2, 3, 8111):
        assert sums[prime] == 1, prime


# -- wiring: --run identifies it, measures it, rewrites it --------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_slow_form(tmp_path):
    out = tmp_path / "fast.py"
    source = next(s for n, _spec, _d, s in acl.LIBRARY_SOURCES if n == "aliquot_sums_upto_scan")
    report = acl.analyze_program("t.py", source.strip() + "\n", opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library aliquot_sums_upto_sieve"
    namespace = {}
    exec(compile(out.read_text(), "fast.py", "exec"), namespace)  # noqa: S102
    for n in (0, 1, 30):
        assert namespace["aliquot_sums_upto_scan"](n) == reference(n), n


def test_fast_is_faster_on_a_large_input():
    slow, fast = lib("aliquot_sums_upto_scan"), lib("aliquot_sums_upto_sieve")
    t0 = time.perf_counter()
    expected = slow(3000)
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(3000)
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
