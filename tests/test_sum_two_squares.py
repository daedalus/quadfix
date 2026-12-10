"""Tests for sum_two_squares: how many pairs 0 <= a <= b have a^2 + b^2 = N (Euler 273)."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "sum_two_squares"
SURFACE = {
    "file_form": (
        "def f(N):\n"
        "    S = 0\n"
        "    for a in range(0, N + 1):\n"
        "        for b in range(a, N + 1):\n"
        "            x = (a * a) + (b * b)\n"
        "            if x == N:\n"
        "                S += 1\n"
        "            if x > N:\n"
        "                break\n"
        "    return S\n"
    ),
    "while_loops": (
        "def f(n):\n"
        "    c = 0\n"
        "    a = 0\n"
        "    while 2 * a * a <= n:\n"
        "        b = a\n"
        "        while a * a + b * b < n:\n"
        "            b += 1\n"
        "        if a * a + b * b == n:\n"
        "            c += 1\n"
        "        a += 1\n"
        "    return c\n"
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
    # independent of the oracle and of the library (Rule 27): all pairs (a, b) with
    # a, b in 0..n, ordered pairs halved after the diagonal is counted twice
    if n < 0:
        return 0
    ordered = sum(1 for a in range(n + 1) for b in range(n + 1) if a * a + b * b == n)
    diagonal = sum(1 for a in range(n + 1) if 2 * a * a == n)
    return (ordered + diagonal) // 2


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
    "n, expected", [(-1, 0), (0, 1), (1, 1), (2, 1), (3, 0), (25, 2), (50, 2), (325, 3)]
)
def test_oracle_values_by_hand(n, expected):
    # 50 = 1 + 49 = 25 + 25; 325 = 1 + 324 = 36 + 289 = 100 + 225
    assert acl.oracle_sum_two_squares(n) == expected


def test_oracle_matches_the_independent_reference():
    for n in range(0, 400, 7):
        assert acl.oracle_sum_two_squares(n) == reference(n), n


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("n", [-3, -1, 0, 1, 2, 3, 4, 8, 9, 49, 50])
def test_edge_cases_match_the_reference(n):
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == ("ok", reference(n)), (name, n)


@pytest.mark.parametrize("n", [True, False, None])
def test_out_of_domain_keeps_the_reference_form(n):
    slow = acl.run_safe(lib("sum_two_squares_pairs"), (n,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == slow, (name, n)


# -- falsification: each decoy is kept for a minimal counterexample ----------


def test_decoy_fails_on_its_counterexample():
    # 1 = 0^2 + 1^2 needs a = 0, which the primitive scan never tries
    assert lib("sum_two_squares_primitive_decoy")(1) == 0
    assert reference(1) == 1
    assert lib("sum_two_squares_primitive_decoy")(5) == reference(5)


# -- adversarial -------------------------------------------------------------


def test_adversarial_squares_and_many_representations():
    fast = lib("sum_two_squares_isqrt")
    # 5 * 13 * 17 * 29 = 32045 has eight, 10^6 has 4 (0 + 10^6 among them)
    assert (fast(32045), fast(10**6)) == (8, 4)
    for n in (2 * 49, 425, 625, 1105, 1250):
        assert fast(n) == reference(n), n
    # k^2 for a prime k = 1 mod 4: 0^2 + k^2 and one primitive pair (r2(k^2) = 12)
    k = 100049
    assert fast(k * k) == 2
    assert fast(4 * k * k + 3) == 0  # 3 mod 4: never a sum of two squares


# -- wiring: --run identifies it, measures it, rewrites it --------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_slow_form(tmp_path):
    out = tmp_path / "fast.py"
    source = next(s for n, _spec, _d, s in acl.LIBRARY_SOURCES if n == "sum_two_squares_pairs")
    report = acl.analyze_program("t.py", source.strip() + "\n", opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library sum_two_squares_isqrt"
    namespace = {}
    exec(compile(out.read_text(), "fast.py", "exec"), namespace)  # noqa: S102
    for args in [(0,), (25,), (325,)]:
        assert namespace["sum_two_squares_pairs"](*args) == reference(*args), args


def test_fast_is_faster_on_a_large_input():
    slow, fast = lib("sum_two_squares_pairs"), lib("sum_two_squares_isqrt")
    t0 = time.perf_counter()
    expected = slow(*(200000,))
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*(200000,))
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
