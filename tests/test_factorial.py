"""Tests for the factorial problem: n! for integers n >= 0."""

from __future__ import annotations

import argparse
import math
import time

import pytest

import quadfix.acl as acl

SPEC = "factorial"
SOURCE_LOOP = "def factorial(n):\n    result = 1\n    for i in range(2, n + 1):\n        result *= i\n    return result\n"
SOURCE_SPLIT = (
    "def product(a, b):\n"
    "    if a > b:\n"
    "        return 1\n"
    "    if a == b:\n"
    "        return a\n"
    "    if b - a == 1:\n"
    "        return a * b\n"
    "\n"
    "    m = (a + b) // 2\n"
    "    return product(a, m) * product(m + 1, b)\n"
    "\n"
    "\n"
    "def factorial(n):\n"
    "    return product(2, n)\n"
)
SOURCE_DP = (
    "def factorial_dp(n):\n"
    "    dp = [1] * (n + 1)\n"
    "\n"
    "    for i in range(2, n + 1):\n"
    "        dp[i] = i * dp[i - 1]\n"
    "\n"
    "    return dp[n]\n"
)
SOURCE_CACHE = (
    "from functools import cache\n"
    "\n"
    "\n"
    "@cache\n"
    "def product(i, j):\n"
    "    if i > j:\n"
    "        return 1\n"
    "    if i == j:\n"
    "        return i\n"
    "\n"
    "    m = (i + j) // 2\n"
    "    return product(i, m) * product(m + 1, j)\n"
    "\n"
    "\n"
    "def factorial(n):\n"
    "    return product(2, n)\n"
)
SURFACE = {
    "loop": SOURCE_LOOP,
    "split": SOURCE_SPLIT,
    "dp": SOURCE_DP,
    "cache": SOURCE_CACHE,
}


def lib(name):
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)
    return acl.load(src, f"test:{name}")


def impls(decoy):
    return [n for n, s, d, _src in acl.LIBRARY_SOURCES if s == SPEC and d == decoy]


def guarded():
    # factorial_dp is a reference shape: it indexes dp[n], so n < 0 raises where the loop returns 1
    return [n for n in impls(False) if n != "factorial_dp"]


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
        (0, 1),
        (1, 1),
        (2, 2),
        (3, 6),
        (4, 24),
        (5, 120),
        (10, 3628800),
        (20, 2432902008176640000),
    ],
)
def test_oracle_values_by_hand(n, expected):
    assert acl.oracle_factorial(n) == expected


# -- edge cases (Rule 29): 0 and 1, bools, odd and even counts, big ints -------
@pytest.mark.parametrize("n", [0, 1, 2, 3, 4, 5, 6, 7, 8, 511, 512, 513, 1000, True, False])
def test_edge_cases_match_math_factorial(n):
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == ("ok", math.factorial(int(n))), (name, n)


def test_recurrence_and_divisibility():
    # n! == n * (n - 1)! and (n + 1) divides (n + 1)!: independent of the oracle
    for name in impls(False):
        fn = lib(name)
        for n in range(1, 60):
            assert fn(n) == n * fn(n - 1), (name, n)
            assert fn(n + 1) % (n + 1) == 0, (name, n)


# -- falsification: each decoy is kept for a minimal counterexample ------------
def test_decoys_fail_on_their_counterexample():
    # an odd leftover factor dropped by the pairwise product: 4! is 24, not 6
    assert lib("factorial_drop_odd_decoy")(4) != acl.oracle_factorial(4)
    # range stops one short: 2! is 2, not 1
    assert lib("factorial_short_range_decoy")(2) != acl.oracle_factorial(2)


# -- adversarial: out-of-domain and non-int args keep the loop's behaviour -----
@pytest.mark.parametrize("n", [-1, -7, 2.0, "3", None])
def test_out_of_domain_matches_the_reference_form(n):
    slow = acl.run_safe(lib("factorial_loop"), (n,))
    for name in guarded():
        assert acl.run_safe(lib(name), (n,)) == slow, (name, n)


class IntLike(int):
    def __add__(self, other):  # a subclass may redefine arithmetic
        return int.__add__(self, other) + 1


def test_int_subclass_keeps_the_loop_form():
    expected = lib("factorial_loop")(IntLike(5))
    for name in guarded():
        assert lib(name)(IntLike(5)) == expected, name


# -- wiring: --run identifies every user form -------------------------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_loop_to_the_tree(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program(
        "t.py", SOURCE_LOOP, opts(rewrite=str(out), time_sizes=[8000, 16000, 32000, 64000])
    )
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library factorial_tree"
    namespace = namespace_of(out.read_text())
    assert namespace["factorial"](20) == 2432902008176640000
    assert namespace["factorial"](1000) == math.factorial(1000)


# -- growth: the loop is timed super-linearly, the tree is not worse ------------
def test_tree_is_faster_than_the_loop_on_a_large_input():
    slow, fast = lib("factorial_loop"), lib("factorial_tree")
    best_slow = best_fast = float("inf")
    for _ in range(3):
        t0 = time.perf_counter()
        expected = slow(30000)
        best_slow = min(best_slow, time.perf_counter() - t0)
        t0 = time.perf_counter()
        got = fast(30000)
        best_fast = min(best_fast, time.perf_counter() - t0)
    assert got == expected
    assert best_fast < best_slow


def test_tree_is_not_slower_on_short_input():
    # below the cutoff the tree runs the loop: it must not pay for the list of factors
    slow, fast = lib("factorial_loop"), lib("factorial_tree")
    best_slow = best_fast = float("inf")
    for _ in range(40):
        t0 = time.perf_counter()
        for n in range(1, 200):
            slow(n)
        best_slow = min(best_slow, time.perf_counter() - t0)
        t0 = time.perf_counter()
        for n in range(1, 200):
            fast(n)
        best_fast = min(best_fast, time.perf_counter() - t0)
    assert best_fast < best_slow * 1.25  # same loop: a gap inside timer noise
