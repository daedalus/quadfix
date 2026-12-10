"""Tests for divisor_counts_upto: tau(k), the number of divisors of k, for k = 0..n."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "divisor_counts_upto"
SURFACE = {
    "trial_sqrt": (
        "def taus(n):\n"
        "    out = []\n"
        "    for k in range(n + 1):\n"
        "        c = 0\n"
        "        i = 1\n"
        "        while i * i <= k:\n"
        "            if k % i == 0:\n"
        "                c += 1 if i * i == k else 2\n"
        "            i += 1\n"
        "        out.append(c)\n"
        "    return out\n"
    ),
    "comprehension": (
        "def taus(n):\n"
        "    return [len([d for d in range(1, k + 1) if k % d == 0]) for k in range(n + 1)]\n"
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
    # independent of the oracle and of the library (Rule 27): lattice points a * b = k
    out = [0] * (n + 1)
    for a in range(1, n + 1):
        for b in range(1, n // a + 1):
            out[a * b] += 1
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
    # 12: 1, 2, 3, 4, 6, 12; 36 = 2^2 3^2 has 3 * 3 divisors
    assert acl.oracle_divisor_counts_upto(6) == [0, 1, 2, 2, 3, 2, 4]
    assert acl.oracle_divisor_counts_upto(36)[12] == 6
    assert acl.oracle_divisor_counts_upto(36)[36] == 9
    assert acl.oracle_divisor_counts_upto(0) == [0]
    assert acl.oracle_divisor_counts_upto(-1) == []


def test_oracle_matches_the_independent_reference():
    assert acl.oracle_divisor_counts_upto(300) == reference(300)


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("n", [-3, -1, 0, 1, 2, 3, 4, 16, 36, 97])
def test_edge_cases_match_the_reference(n):
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == ("ok", reference(n)), (name, n)


@pytest.mark.parametrize("n", [True, False, 5.0, None])
def test_out_of_domain_keeps_the_reference_form(n):
    slow = acl.run_safe(lib("divisor_counts_upto_scan"), (n,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == slow, (name, n)


# -- falsification: each decoy is kept for a minimal counterexample ----------


def test_decoys_fail_on_their_counterexamples():
    # 1 has one divisor; 36 has 9, cfac counts its root 6 twice
    assert lib("divisor_counts_upto_pairs_decoy")(1) == [0, 2]
    assert lib("divisor_counts_upto_pairs_decoy")(36)[36] == 10
    assert lib("divisor_counts_upto_half_decoy")(1) == [0, 0]
    assert reference(1) == [0, 1]


# -- adversarial -------------------------------------------------------------


def test_adversarial_highly_composite_squares_primes():
    counts = lib("divisor_counts_upto_sieve")(5040)
    expected = reference(5040)
    for k in (5040, 2520, 4096, 3600, 5039, 2, 1):
        assert counts[k] == expected[k], k
    assert counts[5040] == 60


# -- wiring: --run identifies it, measures it, rewrites it --------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_slow_form(tmp_path):
    out = tmp_path / "fast.py"
    source = next(s for n, _spec, _d, s in acl.LIBRARY_SOURCES if n == "divisor_counts_upto_scan")
    report = acl.analyze_program("t.py", source.strip() + "\n", opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library divisor_counts_upto_sieve"
    namespace = {}
    exec(compile(out.read_text(), "fast.py", "exec"), namespace)  # noqa: S102
    for args in [(0,), (1,), (30,)]:
        assert namespace["divisor_counts_upto_scan"](*args) == reference(*args), args


def test_fast_is_faster_on_a_large_input():
    slow, fast = lib("divisor_counts_upto_scan"), lib("divisor_counts_upto_sieve")
    t0 = time.perf_counter()
    expected = slow(*(3000,))
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*(3000,))
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
