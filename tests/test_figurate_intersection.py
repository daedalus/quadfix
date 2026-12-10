"""Tests for figurate_intersection: numbers <= n that are triangular, pentagonal and hexagonal."""

from __future__ import annotations

import argparse
import math
import time

import pytest

import quadfix.acl as acl

SPEC = "figurate_intersection"
SOURCE = (
    "def tph(n):\n"
    "    tri, pent, hexa = [], [], []\n"
    "    k = 1\n"
    "    while k * (k + 1) // 2 <= n:\n"
    "        tri.append(k * (k + 1) // 2)\n"
    "        k += 1\n"
    "    k = 1\n"
    "    while k * (3 * k - 1) // 2 <= n:\n"
    "        pent.append(k * (3 * k - 1) // 2)\n"
    "        k += 1\n"
    "    k = 1\n"
    "    while k * (2 * k - 1) <= n:\n"
    "        hexa.append(k * (2 * k - 1))\n"
    "        k += 1\n"
    "    out = []\n"
    "    for t in tri:\n"
    "        if t in pent and t in hexa:\n"
    "            out.append(t)\n"
    "    return out\n"
)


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
    # independent of the oracle and of the library (Rule 27): roots of the three quadratics
    def figurate(x, a, b):
        # x = k * (a * k - b) / 2 for an integer k >= 1
        disc = b * b + 8 * a * x
        r = math.isqrt(disc)
        return r * r == disc and (b + r) % (2 * a) == 0

    return [
        x for x in range(1, n + 1) if figurate(x, 1, -1) and figurate(x, 3, 1) and figurate(x, 4, 2)
    ]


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
    "n, expected", [(0, []), (1, [1]), (40754, [1]), (40755, [1, 40755]), (-4, [])]
)
def test_oracle_values_by_hand(n, expected):
    # T(285) = P(165) = H(143) = 40755 (Euler 45)
    assert acl.oracle_figurate_intersection(n) == expected


def test_reference_matches_on_small_values():
    for n in range(0, 2000):
        assert reference(n) == acl.oracle_figurate_intersection(n), n


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("n", [-3, 0, 1, 2, 120, 40755, 100000])
def test_edge_cases_match_the_oracle(n):
    expected = acl.oracle_figurate_intersection(n)
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == ("ok", expected), (name, n)


@pytest.mark.parametrize("n", [True, 3.0, None])
def test_non_int_keeps_the_reference_form(n):
    slow = acl.run_safe(lib("figurate_intersection_lists"), (n,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == slow, (name, n)


def test_wide_value_is_exact():
    # the third common value: H(27693) = 1533776805, past any float-root shortcut's comfort
    assert lib("figurate_intersection_inverse")(1533776805) == [1, 40755, 1533776805]


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoy_fails_on_its_counterexample():
    # H(8) = 120: 1 + 24 * 120 = 2881 is no square, but isqrt(2881) + 1 = 54 is divisible by 6
    assert lib("figurate_intersection_no_square_decoy")(120) == [1, 120]
    assert acl.oracle_figurate_intersection(120) == [1]
    assert all(lib("figurate_intersection_no_square_decoy")(n) == reference(n) for n in range(120))


# -- adversarial: near-misses of the pentagonal test --------------------------
def test_adversarial_near_square_discriminants():
    fast = lib("figurate_intersection_inverse")
    for n in (119, 120, 121, 40754, 40755, 40756):
        assert fast(n) == acl.oracle_figurate_intersection(n), n


# -- wiring: --run identifies it, measures it, rewrites it --------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library figurate_intersection_inverse"
    namespace = {}
    exec(compile(out.read_text(), "fast.py", "exec"), namespace)  # noqa: S102
    for n in (0, 1, 120, 40755):
        assert namespace["tph"](n) == acl.oracle_figurate_intersection(n), n


def test_fast_is_faster_on_a_large_input():
    slow, fast = lib("figurate_intersection_lists"), lib("figurate_intersection_inverse")
    t0 = time.perf_counter()
    expected = slow(2_000_000)
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(2_000_000)
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
