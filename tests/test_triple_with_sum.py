"""Tests for triple_with_sum: the lexicographically smallest integer right triangle a < b < c with perimeter n (Euler 9)."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "triple_with_sum"
SURFACE = {
    "pairs": (
        "def f(n):\n"
        "    for a in range(1, n):\n"
        "        for b in range(a + 1, n):\n"
        "            c = n - a - b\n"
        "            if c > b and a * a + b * b == c * c:\n"
        "                return (a, b, c)\n"
        "    return None\n"
    ),
    "pairs_loose": (
        "def f(n):\n"
        "    for a in range(1, n):\n"
        "        for b in range(a, n):\n"
        "            c = n - a - b\n"
        "            if c > b and a * a + b * b == c * c:\n"
        "                return (a, b, c)\n"
        "    return None\n"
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
    # independent of the oracle and of the library (Rule 27): Euclid's
    # parametrisation k(m^2 - nn^2, 2mnn, m^2 + nn^2) with m > nn > 0 coprime
    # and of opposite parity, perimeter 2km(m + nn); the smallest triple wins
    triples = set()
    m = 2
    while 2 * m * (m + 1) <= n:
        for nn in range(1, m):
            if (m - nn) % 2 and all(m % d or nn % d for d in range(2, nn + 1)):
                per = 2 * m * (m + nn)
                if n % per == 0:
                    k = n // per
                    x, y = k * (m * m - nn * nn), k * 2 * m * nn
                    triples.add((min(x, y), max(x, y), k * (m * m + nn * nn)))
        m += 1
    return min(triples) if triples else None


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
        (-1, None),
        (0, None),
        (11, None),
        (12, (3, 4, 5)),
        (24, (6, 8, 10)),
        (60, (10, 24, 26)),
        (120, (20, 48, 52)),
        (1000, (200, 375, 425)),  # Euler 9
    ],
)
def test_oracle_values_by_hand(n, expected):
    assert acl.oracle_triple_with_sum(n) == expected


def test_oracle_matches_the_independent_reference():
    for n in range(0, 200, 3):
        assert acl.oracle_triple_with_sum(n) == reference(n), n


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("n", [-3, -1, 0, 1, 2, 3, 5, 11, 12, 13, 48, 59, 60])
def test_edge_cases_match_the_reference(n):
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == ("ok", reference(n)), (name, n)


@pytest.mark.parametrize("n", [True, False, 12.0, None])
def test_out_of_domain_keeps_the_reference_form(n):
    slow = acl.run_safe(lib("triple_with_sum_pairs"), (n,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == slow, (name, n)


# -- falsification: each decoy is kept for a minimal counterexample ----------


def test_decoy_fails_on_its_counterexample():
    # the last triple, not the first: 60 has two, 12 has one
    assert lib("triple_with_sum_last_decoy")(60) == (15, 20, 25)
    assert reference(60) == (10, 24, 26)
    assert lib("triple_with_sum_last_decoy")(12) == reference(12)


# -- adversarial -------------------------------------------------------------


def test_adversarial_euler_9_and_rich_perimeters():
    fast = lib("triple_with_sum_formula")
    # Euler 9: the perimeter-1000 triple; 840 is the richest below 1000
    assert fast(1000) == (200, 375, 425)
    for n in (120, 168, 180, 240, 840, 2520):
        assert fast(n) == reference(n), n


# -- wiring: --run identifies it, measures it, rewrites it --------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_slow_form(tmp_path):
    out = tmp_path / "fast.py"
    source = next(s for n, _spec, _d, s in acl.LIBRARY_SOURCES if n == "triple_with_sum_pairs")
    report = acl.analyze_program("t.py", source.strip() + "\n", opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library triple_with_sum_formula"
    namespace = {}
    exec(compile(out.read_text(), "fast.py", "exec"), namespace)  # noqa: S102
    for args in [(12,), (60,), (120,)]:
        assert namespace["triple_with_sum_pairs"](*args) == reference(*args), args


def test_fast_is_faster_on_a_large_input():
    slow, fast = lib("triple_with_sum_pairs"), lib("triple_with_sum_formula")
    t0 = time.perf_counter()
    expected = slow(1000)
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(1000)
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
