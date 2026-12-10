"""Tests for divisor_square_sums_upto: sigma_2(k), the squares of the divisors of k summed, for k = 0..n."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "divisor_square_sums_upto"
SURFACE = {
    "sigma_list": (
        "def sigma2(n):\n"
        "    out = []\n"
        "    for k in range(n + 1):\n"
        "        divs = [d for d in range(1, k + 1) if k % d == 0]\n"
        "        out.append(sum(d ** 2 for d in divs))\n"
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
    # independent of the oracle and of the library (Rule 27): pairs a * b = k contribute a^2
    out = [0] * (n + 1)
    for a in range(1, n + 1):
        for b in range(1, n // a + 1):
            out[a * b] += a**2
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
    # 10: 1 + 4 + 25 + 100 = 130; sigma_2 of a prime p is 1 + p^2
    assert acl.oracle_divisor_square_sums_upto(4) == [0, 1, 5, 10, 21]
    assert acl.oracle_divisor_square_sums_upto(10)[10] == 130
    assert acl.oracle_divisor_square_sums_upto(7)[7] == 50
    assert acl.oracle_divisor_square_sums_upto(0) == [0]
    assert acl.oracle_divisor_square_sums_upto(-1) == []


def test_oracle_matches_the_independent_reference():
    assert acl.oracle_divisor_square_sums_upto(300) == reference(300)


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("n", [-3, -1, 0, 1, 2, 3, 4, 16, 36, 97])
def test_edge_cases_match_the_reference(n):
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == ("ok", reference(n)), (name, n)


@pytest.mark.parametrize("n", [True, False, 5.0, None])
def test_out_of_domain_keeps_the_reference_form(n):
    slow = acl.run_safe(lib("divisor_square_sums_upto_scan"), (n,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == slow, (name, n)


# -- falsification: each decoy is kept for a minimal counterexample ----------


def test_decoy_fails_on_its_counterexample():
    # 1 is its own divisor: 1^2 = 1
    assert lib("divisor_square_sums_upto_skip_self_decoy")(1) == [0, 0]
    assert reference(1) == [0, 1]


# -- adversarial -------------------------------------------------------------


def test_adversarial_square_sums_that_are_squares():
    # Euler 211: sigma_2(42) = 2500 = 50^2 and sigma_2(246) = 84100 = 290^2
    sums = lib("divisor_square_sums_upto_sieve")(1000)
    assert (sums[1], sums[42], sums[246]) == (1, 2500, 84100)
    assert sums == reference(1000)


# -- wiring: --run identifies it, measures it, rewrites it --------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_slow_form(tmp_path):
    out = tmp_path / "fast.py"
    source = next(
        s for n, _spec, _d, s in acl.LIBRARY_SOURCES if n == "divisor_square_sums_upto_scan"
    )
    report = acl.analyze_program("t.py", source.strip() + "\n", opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library divisor_square_sums_upto_sieve"
    namespace = {}
    exec(compile(out.read_text(), "fast.py", "exec"), namespace)  # noqa: S102
    for args in [(0,), (1,), (30,)]:
        assert namespace["divisor_square_sums_upto_scan"](*args) == reference(*args), args


def test_fast_is_faster_on_a_large_input():
    slow, fast = lib("divisor_square_sums_upto_scan"), lib("divisor_square_sums_upto_sieve")
    t0 = time.perf_counter()
    expected = slow(*(3000,))
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*(3000,))
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
