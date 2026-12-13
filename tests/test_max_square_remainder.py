"""Tests for max_square_remainder: the largest remainder of (a-1)^n + (a+1)^n mod a^2 over n >= 1 (Euler 120)."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "max_square_remainder"
SURFACE = {
    "pow_mod": (
        "def f(a):\n"
        "    best = 0\n"
        "    for n in range(1, a * a):\n"
        "        r = (pow(a - 1, n, a * a) + pow(a + 1, n, a * a)) % (a * a)\n"
        "        if r > best:\n"
        "            best = r\n"
        "    return best\n"
    ),
    "pow_star": (
        "def f(a):\n"
        "    best = 0\n"
        "    for n in range(1, 2 * a + 1):\n"
        "        r = ((a - 1) ** n + (a + 1) ** n) % (a * a)\n"
        "        if r > best:\n"
        "            best = r\n"
        "    return best\n"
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


def reference(a):
    # independent of the oracle and of the library (Rule 27): the binomial
    # expansion of (a - 1)^n + (a + 1)^n mod a^2 is 2na for odd n and 2 for
    # even n, so the maximum over n is a(a - 1) for odd a and a(a - 2) for even
    if a % 2:
        return a * (a - 1)
    return a * (a - 2)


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


@pytest.mark.parametrize("a, expected", [(3, 6), (4, 8), (5, 20), (7, 42), (25, 600)])
def test_oracle_values_by_hand(a, expected):
    # odd a: a(a - 1), even a: a(a - 2); 25 gives 25 * 24 = 600
    assert acl.oracle_max_square_remainder(a) == expected


def test_oracle_matches_the_independent_reference():
    for a in range(3, 71):
        assert acl.oracle_max_square_remainder(a) == reference(a), a


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("a", [3, 4, 5, 6, 8, 9, 25, 49, 64])
def test_edge_cases_match_the_reference(a):
    for name in impls(False):
        assert acl.run_safe(lib(name), (a,)) == ("ok", reference(a)), (name, a)


@pytest.mark.parametrize("a", [True, False, 2.0, None, 1, 2, -5])
def test_out_of_domain_keeps_the_reference_form(a):
    slow = acl.run_safe(lib("max_square_remainder_scan"), (a,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (a,)) == slow, (name, a)


# -- falsification: each decoy is kept for a minimal counterexample ----------


def test_decoy_fails_on_its_counterexample():
    # the wrong floor: 4 gives 16, not 8; odd a is unaffected
    assert lib("max_square_remainder_floor_decoy")(4) == 16
    assert reference(4) == 8
    assert lib("max_square_remainder_floor_decoy")(3) == reference(3)


# -- adversarial -------------------------------------------------------------


def test_adversarial_euler_120_sum():
    fast = lib("max_square_remainder_formula")
    # Euler 120: the sum of r_max over 3 <= a <= 1000 (the closed forms sum to
    # 333082500; a direct pow scan of every a agrees)
    assert sum(fast(a) for a in range(3, 1001)) == 333_082_500


# -- wiring: --run identifies it, measures it, rewrites it --------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_slow_form(tmp_path):
    out = tmp_path / "fast.py"
    source = next(s for n, _spec, _d, s in acl.LIBRARY_SOURCES if n == "max_square_remainder_scan")
    report = acl.analyze_program("t.py", source.strip() + "\n", opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library max_square_remainder_formula"
    namespace = {}
    exec(compile(out.read_text(), "fast.py", "exec"), namespace)  # noqa: S102
    for args in [(3,), (4,), (25,)]:
        assert namespace["max_square_remainder_scan"](*args) == reference(*args), args


def test_fast_is_faster_on_a_large_input():
    slow, fast = lib("max_square_remainder_scan"), lib("max_square_remainder_formula")
    t0 = time.perf_counter()
    expected = slow(300)
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(300)
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
