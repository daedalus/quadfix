"""Tests for the ncr problem: binomial coefficient C(n, r) for 0 <= r <= n."""

from __future__ import annotations

import argparse
import sys
import time

import pytest

import quadfix.acl as acl

SPEC = "ncr"
COMB_GROWS_LIKE_FACTORIAL = (3, 12)  # measured: 3.11 times factorial steeper
SOURCE = (
    "def choose(n, r):\n"
    "    import math\n"
    "    f = math.factorial\n"
    "    return f(n) // f(r) // f(n - r)\n"
)
SOURCE_MUL = (
    "def choose(n, r):\n"
    "    r = min(r, n - r)\n"
    "    numer = 1\n"
    "    for i in range(n, n - r, -1):\n"
    "        numer *= i\n"
    "    denom = 1\n"
    "    for i in range(1, r + 1):\n"
    "        denom *= i\n"
    "    return numer // denom\n"
)
SOURCE_GCD = (
    "from math import gcd\n\n\n"
    "def choose(n, r):\n"
    "    if n < 0 or r < 0 or r > n:\n"
    "        return 0\n"
    "    r = min(r, n - r)\n"
    "    result = 1\n"
    "    for i in range(1, r + 1):\n"
    "        a = n - r + i\n"
    "        b = i\n"
    "        g = gcd(a, b)\n"
    "        a //= g\n"
    "        b //= g\n"
    "        g = gcd(result, b)\n"
    "        result //= g\n"
    "        b //= g\n"
    "        result *= a\n"
    "        result //= b\n"
    "    return result\n"
)


def lib(name):
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)
    return acl.load(src, f"test:{name}")


def impls(decoy):
    return [n for n, s, d, _src in acl.LIBRARY_SOURCES if s == SPEC and d == decoy]


def guarded():
    # ncr_gcd is a reference shape: it returns 0 outside the domain and trusts int arithmetic
    return [n for n in impls(False) if n != "ncr_gcd"]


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
    "n, r, expected",
    [
        (0, 0, 1),
        (1, 0, 1),
        (1, 1, 1),
        (4, 2, 6),
        (5, 2, 10),
        (6, 3, 20),
        (10, 5, 252),
        (52, 5, 2598960),  # poker hands
    ],
)
def test_oracle_values_by_hand(n, r, expected):
    assert acl.oracle_ncr(n, r) == expected


# -- edge cases (Rule 29): empty set, ends, symmetry, big ints, bools ----------
@pytest.mark.parametrize(
    "n, r",
    [
        (0, 0),
        (1, 0),
        (1, 1),
        (2, 1),
        (7, 0),
        (7, 7),
        (7, 3),
        (7, 4),
        (60, 30),
        (200, 100),
        (True, True),
        (True, False),
    ],
)
def test_edge_cases_match_oracle(n, r):
    expected = acl.oracle_ncr(int(n), int(r))
    for name in impls(False):
        assert acl.run_safe(lib(name), (n, r)) == ("ok", expected), (name, n, r)


def test_symmetry_and_row_sum():
    # C(n, r) == C(n, n - r) and the row sums to 2**n: independent of the oracle
    for name in impls(False):
        fn = lib(name)
        for n in range(0, 40):
            assert sum(fn(n, r) for r in range(n + 1)) == 2**n, (name, n)
            assert all(fn(n, r) == fn(n, n - r) for r in range(n + 1)), (name, n)


# -- falsification: each decoy is kept for a minimal counterexample ------------
def test_decoys_fail_on_their_counterexample():
    # division truncated before the next factor: C(4, 2) is 6, not 4
    assert lib("ncr_early_div_decoy")(4, 2) != acl.oracle_ncr(4, 2)
    # numerator one factor too long: C(2, 0) is 1, not 2
    assert lib("ncr_extra_term_decoy")(2, 0) != acl.oracle_ncr(2, 0)


# -- adversarial: out-of-domain and non-int args keep the slow behaviour --------
@pytest.mark.parametrize("args", [(3, 5), (3, -1), (-2, 0), (4.0, 2), (4, 2.0), ("4", 2)])
def test_out_of_domain_matches_the_reference_form(args):
    slow = acl.run_safe(lib("ncr_factorial"), args)
    for name in guarded():
        assert acl.run_safe(lib(name), args) == slow, (name, args)


class IntLike(int):
    def __sub__(self, other):  # a subclass may redefine arithmetic
        return int.__sub__(self, other) + 1


def test_int_subclass_keeps_the_exact_form():
    args = (IntLike(6), 3)
    expected = lib("ncr_factorial")(*args)
    for name in guarded():
        assert lib(name)(*args) == expected, name


@pytest.mark.parametrize("n", [1, 2, 63, 64, 65, 500])
def test_adversarial_shapes(n):
    for r in (0, 1, n // 2, n - 1, n):
        if not 0 <= r <= n:
            continue
        expected = acl.oracle_ncr(n, r)
        for name in impls(False):
            assert lib(name)(n, r) == expected, (name, n, r)


# -- wiring: --run identifies it, measures it, rewrites it -----------------------
@pytest.mark.parametrize("source", [SOURCE_MUL, SOURCE_GCD])
def test_run_identifies_and_rewrites(tmp_path, source):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", source, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library ncr_comb"
    assert out.exists()
    namespace = {}
    exec(compile(out.read_text(), str(out), "exec"), namespace)  # noqa: S102
    assert namespace["choose"](10, 5) == 252


def test_factorial_form_is_identified_but_rewrite_withheld(tmp_path):
    # both sides are C builtins and grow alike (~n^2 bit work): a constant factor, no rewrite
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"].startswith("library ")
    if sys.version_info < COMB_GROWS_LIKE_FACTORIAL:
        return  # 3.11: factorial times ~0.35 steeper than comb, at the 0.3 margin
    assert "rewrite_skipped" in dyn
    assert not out.exists()


def test_replacement_is_faster_on_a_large_input():
    args = (20000, 10000)
    slow, fast = lib("ncr_factorial"), lib("ncr_comb")
    best_slow = best_fast = float("inf")
    for _ in range(3):
        t0 = time.perf_counter()
        expected = slow(*args)
        best_slow = min(best_slow, time.perf_counter() - t0)
        t0 = time.perf_counter()
        got = fast(*args)
        best_fast = min(best_fast, time.perf_counter() - t0)
    assert got == expected
    assert best_fast < best_slow


# -- ranking: comb and the gcd loop tie in timed slope; noise must not pick the loop --
CI_314_SLOPES = {"ncr_gcd": 1.50, "ncr_comb": 1.55}  # gcd just below comb, as on 3.14 CI


def test_regression_ranking_keeps_comb_when_gcd_times_flatter(monkeypatch):
    from quadfix import analysis

    def timed(fn, _model, _sizes):
        return {"slope": CI_314_SLOPES.get(fn.__name__, 2.0)}

    monkeypatch.setattr(analysis, "_REPLACEMENTS", {})
    monkeypatch.setattr(analysis, "time_growth", timed)
    assert analysis.replacement_for(SPEC)[1] == "library ncr_comb"


def test_regression_ranking_control_comb_flatter_wins(monkeypatch):
    # control: with comb timed flatter, the plain minimum already picks it
    from quadfix import analysis

    def timed(fn, _model, _sizes):
        return {"slope": {"ncr_gcd": 1.75, "ncr_comb": 1.50}.get(fn.__name__, 2.0)}

    monkeypatch.setattr(analysis, "_REPLACEMENTS", {})
    monkeypatch.setattr(analysis, "time_growth", timed)
    assert analysis.replacement_for(SPEC)[1] == "library ncr_comb"
