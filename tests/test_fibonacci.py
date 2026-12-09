"""Tests for the fibonacci problem: F(n) for integers n >= 0, F(0) = 0, F(1) = 1."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "fibonacci"
SOURCE_RECURSIVE = (
    "def fib(n):\n    if n < 2:\n        return n\n    return fib(n - 1) + fib(n - 2)\n"
)
SOURCE_WHILE = (
    "def fib(n):\n"
    "    a, b = 0, 1\n"
    "    while n > 0:\n"
    "        a, b = b, a + b\n"
    "        n -= 1\n"
    "    return a\n"
)
SOURCE_TABLE = (
    "def fib(n):\n"
    "    table = [0, 1]\n"
    "    for k in range(2, n + 1):\n"
    "        table.append(table[k - 1] + table[k - 2])\n"
    "    return table[n]\n"
)
SURFACE = {
    "recursive": SOURCE_RECURSIVE,
    "while": SOURCE_WHILE,
    "table": SOURCE_TABLE,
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


def namespace_of(source):
    namespace = {}
    exec(compile(source, "t.py", "exec"), namespace)  # noqa: S102
    return namespace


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
    "n, expected",
    [
        (0, 0),
        (1, 1),
        (2, 1),
        (3, 2),
        (4, 3),
        (5, 5),
        (6, 8),
        (7, 13),
        (10, 55),
        (20, 6765),
        (50, 12586269025),
    ],
)
def test_oracle_values_by_hand(n, expected):
    assert acl.oracle_fibonacci(n) == expected


def test_cassini_identity():
    # F(n-1) * F(n+1) - F(n)^2 == (-1)^n: independent of the recurrence shape
    for name in impls(False):
        fn = lib(name)
        for n in range(1, 60):
            assert fn(n - 1) * fn(n + 1) - fn(n) ** 2 == (-1) ** n, (name, n)


# -- edge cases (Rule 29): 0 and 1, bools -------------------------------------
@pytest.mark.parametrize("n", [0, 1, True, False])
def test_edge_cases(n):
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == ("ok", acl.oracle_fibonacci(int(n))), (name, n)


# -- falsification: the decoy is kept for a minimal counterexample ------------
def test_decoy_fails_on_its_counterexample():
    # seeds (1, 1) instead of (0, 1): f(0) is 1, not 0
    assert lib("fibonacci_seeds_decoy")(0) != acl.oracle_fibonacci(0)


# -- adversarial: out-of-domain args behave the same on both library forms ----
@pytest.mark.parametrize("n", [-3, 2.0, "3", None])
def test_out_of_domain_agrees_between_impls(n):
    slow = acl.run_safe(lib("fibonacci_recompute"), (n,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == slow, (name, n)


def test_spec_cases_stay_in_domain():
    # n >= 0 only: the oracle and the surface forms are defined there
    ex, rd = acl.SPECS[SPEC].cases()
    assert all(args[0] >= 0 for args, _expected in ex)
    assert all(args[0] >= 0 for args, _expected in rd)


# -- wiring: --run identifies every user form -------------------------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_recursion_to_the_loop(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE_RECURSIVE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library fibonacci_loop"
    namespace = namespace_of(out.read_text())
    assert namespace["fib"](0) == 0
    assert namespace["fib"](20) == 6765
    assert namespace["fib"](100) == 354224848179261915075


# -- growth: recomputing every prefix is quadratic, the pair loop is linear -----
def test_growth_slow_quadratic_fast_linear():
    spec = acl.SPECS[SPEC]
    slow = measure_growth(lib("fibonacci_recompute"), spec, [50, 100, 200, 400])
    fast = measure_growth(lib("fibonacci_loop"), spec, [50, 100, 200, 400])
    assert slow.label == "~n^2"
    assert fast.label == "~n"
