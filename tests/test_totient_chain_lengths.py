"""Tests for totient_chain_lengths: terms of n, phi(n), phi(phi(n)), ..., 1 for every n <= L."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "totient_chain_lengths"
SOURCE = (
    "def chains(L):\n"
    "    out = [0]\n"
    "    for n in range(1, L + 1):\n"
    "        length = 1\n"
    "        m = n\n"
    "        while m > 1:\n"
    "            m = sum(1 for k in range(1, m + 1) if math.gcd(k, m) == 1)\n"
    "            length += 1\n"
    "        out.append(length)\n"
    "    return out\n"
)
PROGRAM = "import math\n\n\n" + SOURCE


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


def phi(m):
    # independent of the oracle and of the library (Rule 27): m * prod(1 - 1/p) over its primes
    out = m
    for p in range(2, m + 1):
        if m % p == 0 and all(p % q for q in range(2, p)):
            out = out // p * (p - 1)
    return out


def reference(limit):
    out = [0]
    for n in range(1, limit + 1):
        chain = [n]
        while chain[-1] != 1:
            chain.append(phi(chain[-1]))
        out.append(len(chain))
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
    # Euler 214: 5, 4, 2, 1 has length 4; 7, 6, 2, 1 too
    assert acl.oracle_totient_chain_lengths(7) == [0, 1, 2, 3, 3, 4, 3, 4]
    assert acl.oracle_totient_chain_lengths(0) == [0]
    assert acl.oracle_totient_chain_lengths(1) == [0, 1]


def test_oracle_matches_the_independent_reference():
    assert acl.oracle_totient_chain_lengths(300) == reference(300)


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("limit", [0, 1, 2, 3, 16, 17, 64, 97])
def test_edge_cases_match_the_reference(limit):
    for name in impls(False):
        assert acl.run_safe(lib(name), (limit,)) == ("ok", reference(limit)), (name, limit)


@pytest.mark.parametrize("limit", [-3, True, 5.0, None])
def test_out_of_domain_keeps_the_reference_form(limit):
    slow = acl.run_safe(lib("totient_chain_lengths_walk"), (limit,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (limit,)) == slow, (name, limit)


def test_wide_limit_powers_of_two_and_a_fermat_prime():
    # phi(2^k) = 2^(k-1): 2^16 has 17 terms; 65537 is prime, so phi(65537) = 2^16 adds one
    lengths = lib("totient_chain_lengths_sieve")(65537)
    assert lengths[1 << 16] == 17
    assert lengths[65537] == 18


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoy_fails_on_its_counterexample():
    # the chain of 1 is "1": one term, not zero
    assert lib("totient_chain_lengths_seed_decoy")(1) == [0, 0]
    assert reference(1) == [0, 1]


# -- adversarial: primes (phi = p - 1) and powers of two ----------------------
def test_adversarial_primes_and_powers_of_two():
    lengths = lib("totient_chain_lengths_sieve")(1100)
    expected = reference(1100)
    for n in (2, 3, 5, 257, 512, 1024, 1009, 1097):
        assert lengths[n] == expected[n], n


# -- wiring: --run identifies it, measures it, rewrites it --------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", PROGRAM, opts(rewrite=str(out)))
    dyn = next(f for f in report["functions"] if f["name"] == "chains")["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library totient_chain_lengths_sieve"
    namespace = {}
    exec(compile(out.read_text(), "fast.py", "exec"), namespace)  # noqa: S102
    for limit in (0, 1, 30):
        assert namespace["chains"](limit) == reference(limit), limit


def test_fast_is_faster_on_a_large_input():
    slow, fast = lib("totient_chain_lengths_walk"), lib("totient_chain_lengths_sieve")
    t0 = time.perf_counter()
    expected = slow(400)
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(400)
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
