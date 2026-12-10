"""Tests for mobius_upto: the Moebius function mu(k) for k = 0..n."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "mobius_upto"
SURFACE = {
    "moebius_flip": (
        "def moebius(n):\n"
        "    mu = [0] + [1] * n if n >= 0 else []\n"
        "    for p in range(2, n + 1):\n"
        "        if all(p % q for q in range(2, p)):\n"
        "            for m in range(p, n + 1, p):\n"
        "                mu[m] = -mu[m]\n"
        "            for m in range(p * p, n + 1, p * p):\n"
        "                mu[m] = 0\n"
        "    return mu\n"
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
    # independent of the oracle and of the library (Rule 27): squarefree by the squares
    # d^2 <= k, then the parity of the distinct prime factors found by trial division
    out = []
    for k in range(n + 1):
        if k == 0 or any(k % (d * d) == 0 for d in range(2, k + 1)):
            out.append(0)
            continue
        primes = [p for p in range(2, k + 1) if k % p == 0 and all(p % q for q in range(2, p))]
        out.append((-1) ** len(primes))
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
    # 30 = 2 * 3 * 5 gives -1, 12 = 2^2 * 3 gives 0, 10 = 2 * 5 gives 1
    assert acl.oracle_mobius_upto(6) == [0, 1, -1, -1, 0, -1, 1]
    table = acl.oracle_mobius_upto(30)
    assert (table[10], table[12], table[30]) == (1, 0, -1)
    assert acl.oracle_mobius_upto(0) == [0]
    assert acl.oracle_mobius_upto(-1) == []


def test_oracle_matches_the_independent_reference():
    assert acl.oracle_mobius_upto(300) == reference(300)


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("n", [-3, -1, 0, 1, 2, 3, 4, 16, 36, 97])
def test_edge_cases_match_the_reference(n):
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == ("ok", reference(n)), (name, n)


@pytest.mark.parametrize("n", [True, False, 5.0, None])
def test_out_of_domain_keeps_the_reference_form(n):
    slow = acl.run_safe(lib("mobius_upto_trial"), (n,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == slow, (name, n)


# -- falsification: each decoy is kept for a minimal counterexample ----------


def test_decoy_fails_on_its_counterexample():
    # 4 = 2^2 is not squarefree
    assert lib("mobius_upto_no_square_decoy")(4)[4] == 1
    assert reference(4)[4] == 0
    assert lib("mobius_upto_no_square_decoy")(3) == reference(3)


# -- adversarial -------------------------------------------------------------


def test_adversarial_mertens_and_primorials():
    # Mertens M(1000) = 2 (A002321); 30030 = 2 * 3 * 5 * 7 * 11 * 13, 6 primes
    mu = lib("mobius_upto_linear")(30030)
    assert sum(mu[:1001]) == 2
    assert mu[30030] == 1
    assert mu[2 * 3 * 5 * 7 * 11] == -1
    assert mu[1 << 14] == 0
    assert mu[29989] == -1  # prime


# -- wiring: --run identifies it, measures it, rewrites it --------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_slow_form(tmp_path):
    out = tmp_path / "fast.py"
    source = next(s for n, _spec, _d, s in acl.LIBRARY_SOURCES if n == "mobius_upto_trial")
    report = acl.analyze_program("t.py", source.strip() + "\n", opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library mobius_upto_linear"
    namespace = {}
    exec(compile(out.read_text(), "fast.py", "exec"), namespace)  # noqa: S102
    for args in [(0,), (1,), (30,)]:
        assert namespace["mobius_upto_trial"](*args) == reference(*args), args


def test_fast_is_faster_on_a_large_input():
    slow, fast = lib("mobius_upto_trial"), lib("mobius_upto_linear")
    t0 = time.perf_counter()
    expected = slow(*(3000,))
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*(3000,))
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
