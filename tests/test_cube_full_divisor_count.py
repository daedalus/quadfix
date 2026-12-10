"""Tests for cube_full_divisor_count: S(N), the cube-full divisors of every k in 1..N counted (Euler 694)."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "cube_full_divisor_count"
SURFACE = {
    "factor_dict": (
        "def S(N):\n"
        "    total = 0\n"
        "    for k in range(1, N + 1):\n"
        "        for d in range(1, k + 1):\n"
        "            if k % d == 0:\n"
        "                exps = {}\n"
        "                m = d\n"
        "                p = 2\n"
        "                while m > 1:\n"
        "                    while m % p == 0:\n"
        "                        exps[p] = exps.get(p, 0) + 1\n"
        "                        m //= p\n"
        "                    p += 1\n"
        "                if all(e >= 3 for e in exps.values()):\n"
        "                    total += 1\n"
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


def reference(n):
    # independent of the oracle and of the library (Rule 27): c is cube-full
    # iff p^3 divides c for every prime p dividing c; each c divides N // c of the k <= N
    def cube_full(c):
        primes = [p for p in range(2, c + 1) if c % p == 0 and all(p % q for q in range(2, p))]
        return all(c % p**3 == 0 for p in primes)

    return sum(n // c for c in range(1, n + 1) if cube_full(c))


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
    "n, expected", [(-1, 0), (0, 0), (1, 1), (7, 7), (8, 9), (16, 19), (100, 126)]
)
def test_oracle_values_by_hand(n, expected):
    # Euler 694: S(16) = 19, S(100) = 126
    assert acl.oracle_cube_full_divisor_count(n) == expected


def test_oracle_matches_the_independent_reference():
    for n in range(0, 200):
        assert acl.oracle_cube_full_divisor_count(n) == reference(n), n


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("n", [-3, -1, 0, 1, 7, 8, 15, 16, 27, 81])
def test_edge_cases_match_the_reference(n):
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == ("ok", reference(n)), (name, n)


@pytest.mark.parametrize("n", [True, False, 5.0, None])
def test_out_of_domain_keeps_the_reference_form(n):
    slow = acl.run_safe(lib("cube_full_divisor_count_scan"), (n,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == slow, (name, n)


# -- falsification: each decoy is kept for a minimal counterexample ----------


def test_decoy_fails_on_its_counterexample():
    # 16 = 2^4 is cube-full and no prime cube
    assert lib("cube_full_divisor_count_cubes_decoy")(16) == 18
    assert reference(16) == 19
    assert lib("cube_full_divisor_count_cubes_decoy")(15) == reference(15)


# -- adversarial -------------------------------------------------------------


def test_adversarial_euler_694_and_mixed_cube_full():
    fast = lib("cube_full_divisor_count_walk")
    assert fast(10**4) == 13344  # Euler 694: S(10000) = 13344
    for n in (215, 216, 217, 431, 432, 433):  # 216 = 2^3 3^3, 432 = 2^4 3^3
        assert fast(n) == reference(n), n


# -- wiring: --run identifies it, measures it, rewrites it --------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_slow_form(tmp_path):
    out = tmp_path / "fast.py"
    source = next(
        s for n, _spec, _d, s in acl.LIBRARY_SOURCES if n == "cube_full_divisor_count_scan"
    )
    report = acl.analyze_program("t.py", source.strip() + "\n", opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library cube_full_divisor_count_walk"
    namespace = {}
    exec(compile(out.read_text(), "fast.py", "exec"), namespace)  # noqa: S102
    for args in [(0,), (1,), (100,)]:
        assert namespace["cube_full_divisor_count_scan"](*args) == reference(*args), args


def test_fast_is_faster_on_a_large_input():
    slow, fast = lib("cube_full_divisor_count_scan"), lib("cube_full_divisor_count_walk")
    t0 = time.perf_counter()
    expected = slow(*(600,))
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*(600,))
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
