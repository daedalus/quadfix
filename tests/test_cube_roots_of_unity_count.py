"""Tests for cube_roots_of_unity_count: a count from n's factorization instead of every residue."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "cube_roots_of_unity_count"
SURFACE = (
    "def cube_roots(n):\n"
    "    count = 0\n"
    "    for x in range(n):\n"
    "        if pow(x, 3, n) == 1 % n:\n"
    "            count += 1\n"
    "    return count\n"
)


def reference(n):
    """Every residue cubed by multiplication (Rule 27: no pow)."""
    return sum((x * x * x - 1) % n == 0 for x in range(n)) if n > 0 else 0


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
        time_sizes=[1000, 2000, 4000],
        budget=3_000_000,
    )
    base.update(kw)
    return argparse.Namespace(**base)


# -- control first: the oracle against itself must pass (Rule 19) -----------
def test_control_the_oracle_passes_its_own_spec():
    cex, checked = acl.SPECS[SPEC].verify(acl.SPECS[SPEC].oracle)
    assert cex is None and checked >= 1


def test_library_passes_and_decoys_fail():
    assert impls(False) and impls(True)
    for name in impls(False):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is None, name
    for name in impls(True):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is not None, name


# -- hand values (Rule 27) ---------------------------------------------------
HAND = [
    (0, 0),
    (1, 1),  # x = 0: 0 == 1 (mod 1)
    (2, 1),
    (3, 1),  # 2^3 = 8 == 2 (mod 3)
    (7, 3),  # 1, 2, 4
    (9, 3),  # 1, 4, 7
    (63, 9),
    (91, 9),  # Euler 272: C(91) = 8 counts 1 < x < 91, so x = 1 adds one
]


@pytest.mark.parametrize("n, want", HAND)
def test_values_by_hand(n, want):
    assert reference(n) == want
    assert acl.SPECS[SPEC].oracle(n) == want
    for name in impls(False):
        assert lib(name)(n) == want, name


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("n", [-7, -1, 0, 1, True, False, 27, 81, 2 * 3 * 7 * 13])
def test_edge_cases_match_the_scan(n):
    # bool is outside the spec: the replacement answers as the scan does
    expected = acl.run_safe(lib("cru_scan"), (n,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == expected, name


def test_non_int_raises_like_the_reference():
    for name in impls(False):
        assert acl.run_safe(lib(name), (9.0,)) == acl.run_safe(lib("cru_scan"), (9.0,))


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoys_fail_on_their_counterexample():
    # 9 | n gives 3 roots mod 9, not 1
    assert reference(9) == 3
    assert lib("cru_nine_decoy")(9) == 1
    # 3 itself is not 1 mod 3: one root, not 3
    assert reference(3) == 1
    assert lib("cru_three_decoy")(3) == 3


# -- adversarial: every n up to 3000, prime powers and large squares -------
def test_adversarial_every_small_n():
    fast = lib("cru_factor")
    for n in range(-3, 3000):
        assert fast(n) == reference(n), n


@pytest.mark.parametrize("n", [3**7, 7**4, 13 * 13, 2**12, 997 * 991, 9 * 7 * 13 * 19])
def test_adversarial_prime_powers(n):
    assert lib("cru_factor")(n) == reference(n), n


# -- growth: every residue against trial division to sqrt(n) ---------------
def test_growth_slow_costs_more_and_grows_faster():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("cru_scan"), spec, [50, 100, 200])
    fast = acl.measure_growth(lib("cru_factor"), spec, [50, 100, 200])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope


# -- wiring: --run identifies the surface form and ranks the factorization --
def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library cru_factor"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["cube_roots"](91) == 9
