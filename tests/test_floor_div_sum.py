"""Tests for floor_div_sum: D(n), the number of divisors of 1, 2, ..., n summed (A006218)."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "floor_div_sum"
SURFACE = {
    "divisor_lists": (
        "def A006218(n):\n"
        "    total = 0\n"
        "    for k in range(1, n + 1):\n"
        "        total += len([d for d in range(1, k + 1) if k % d == 0])\n"
        "    return total\n"
    ),
    "floor_sum": "def D(n):\n    return sum(n // j for j in range(1, n + 1))\n",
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
    # independent of the oracle and of the library (Rule 27): lattice points (a, b) with a * b <= n
    return sum(1 for a in range(1, n + 1) for b in range(1, n // a + 1))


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
@pytest.mark.parametrize("n, expected", [(0, 0), (1, 1), (2, 3), (4, 8), (7, 16), (10, 27)])
def test_oracle_values_by_hand(n, expected):
    # tau(1..7) = 1, 2, 2, 3, 2, 4, 2
    assert acl.oracle_floor_div_sum(n) == expected


def test_oracle_matches_the_independent_reference():
    for n in range(0, 400):
        assert acl.oracle_floor_div_sum(n) == reference(n), n


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("n", [0, 1, 2, 3, 4, 15, 16, 17, 99, 100])
def test_edge_cases_match_the_reference(n):
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == ("ok", reference(n)), (name, n)


@pytest.mark.parametrize("n", [-5, True, 4.0, None])
def test_out_of_domain_keeps_the_reference_form(n):
    slow = acl.run_safe(lib("floor_div_sum_divisors"), (n,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == slow, (name, n)


def test_wide_value_is_exact():
    # A006218(10^6) = 13970034
    assert lib("floor_div_sum_hyperbola")(10**6) == 13970034


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoy_fails_on_its_counterexample():
    # the square s x s below the hyperbola is counted twice: 1 gives 2, not 1
    assert lib("floor_div_sum_no_square_decoy")(1) == 2
    assert reference(1) == 1


# -- adversarial: n at and around perfect squares -----------------------------
@pytest.mark.parametrize("root", [2, 3, 7, 31])
def test_adversarial_around_squares(root):
    fast = lib("floor_div_sum_hyperbola")
    for n in (root * root - 1, root * root, root * root + 1):
        assert fast(n) == reference(n), n


# -- wiring: --run identifies every user form and rewrites it ----------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_slow_form(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE["divisor_lists"], opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library floor_div_sum_hyperbola"
    namespace = {}
    exec(compile(out.read_text(), "fast.py", "exec"), namespace)  # noqa: S102
    for n in (0, 1, 10, 100):
        assert namespace["A006218"](n) == reference(n), n


def test_fast_is_faster_on_a_large_input():
    slow, fast = lib("floor_div_sum_divisors"), lib("floor_div_sum_hyperbola")
    t0 = time.perf_counter()
    expected = slow(20_000)
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(20_000)
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
