"""Tests for radicals_upto: rad(k), the product of the distinct primes dividing k, for k = 0..n."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "radicals_upto"
SURFACE = {
    "prime_list": (
        "def rads(n):\n"
        "    primes = [p for p in range(2, n + 1) if all(p % q for q in range(2, p))]\n"
        "    out = []\n"
        "    for k in range(n + 1):\n"
        "        r = 1 if k else 0\n"
        "        for p in primes:\n"
        "            if k % p == 0:\n"
        "                r *= p\n"
        "        out.append(r)\n"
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
    # independent of the oracle and of the library (Rule 27): the largest squarefree divisor of k
    def squarefree(d):
        return all(d % (q * q) for q in range(2, d + 1))

    return [
        max(d for d in range(1, k + 1) if k % d == 0 and squarefree(d)) if k else 0
        for k in range(n + 1)
    ]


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
    # 504 = 2^3 * 3^2 * 7 gives 42 (Euler 124); 8 gives 2
    assert acl.oracle_radicals_upto(6) == [0, 1, 2, 3, 2, 5, 6]
    assert acl.oracle_radicals_upto(8)[8] == 2
    assert acl.oracle_radicals_upto(504)[504] == 42
    assert acl.oracle_radicals_upto(0) == [0]
    assert acl.oracle_radicals_upto(-1) == []


def test_oracle_matches_the_independent_reference():
    assert acl.oracle_radicals_upto(200) == reference(200)


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("n", [-3, -1, 0, 1, 2, 3, 4, 16, 36, 97])
def test_edge_cases_match_the_reference(n):
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == ("ok", reference(n)), (name, n)


@pytest.mark.parametrize("n", [True, False, 5.0, None])
def test_out_of_domain_keeps_the_reference_form(n):
    slow = acl.run_safe(lib("radicals_upto_trial"), (n,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == slow, (name, n)


# -- falsification: each decoy is kept for a minimal counterexample ----------


def test_decoy_fails_on_its_counterexample():
    # 4 = 2^2: one 2, not two
    assert lib("radicals_upto_per_power_decoy")(4)[4] == 4
    assert reference(4)[4] == 2
    assert lib("radicals_upto_per_power_decoy")(3) == reference(3)


# -- adversarial -------------------------------------------------------------


def test_adversarial_prime_powers_and_primorials():
    rad = lib("radicals_upto_sieve")(30030)
    assert rad[1 << 14] == 2
    assert rad[3**9] == 3
    assert rad[30030] == 30030
    assert rad[2 * 2 * 3 * 3 * 5 * 5 * 7] == 210
    # Euler 124: sorting 1..10 by (rad, n) gives E(4) = 8 and E(6) = 9
    rad10 = lib("radicals_upto_sieve")(10)
    order = sorted(range(1, 11), key=lambda k: (rad10[k], k))
    assert order[3] == 8 and order[5] == 9


# -- wiring: --run identifies it, measures it, rewrites it --------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_slow_form(tmp_path):
    out = tmp_path / "fast.py"
    source = next(s for n, _spec, _d, s in acl.LIBRARY_SOURCES if n == "radicals_upto_trial")
    report = acl.analyze_program("t.py", source.strip() + "\n", opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library radicals_upto_sieve"
    namespace = {}
    exec(compile(out.read_text(), "fast.py", "exec"), namespace)  # noqa: S102
    for args in [(0,), (1,), (30,)]:
        assert namespace["radicals_upto_trial"](*args) == reference(*args), args


def test_fast_is_faster_on_a_large_input():
    slow, fast = lib("radicals_upto_trial"), lib("radicals_upto_sieve")
    t0 = time.perf_counter()
    expected = slow(*(5000,))
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*(5000,))
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
