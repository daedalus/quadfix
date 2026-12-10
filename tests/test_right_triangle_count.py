"""Tests for right_triangle_count: how many integer right triangles a < b < c have perimeter p (Euler 39)."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "right_triangle_count"
SURFACE = {
    "file_form": (
        "def is_pythagorean_triangle(a, b, c, p):\n"
        "    return a + b + c == p and pow(a, 2) + pow(b, 2) == pow(c, 2)\n"
        "\n"
        "\n"
        "def f(p):\n"
        "    n = 0\n"
        "    sols = []\n"
        "    for a in range(1, p):\n"
        "        for b in range(a, p):\n"
        "            for c in range(b, p):\n"
        "                if is_pythagorean_triangle(a, b, c, p):\n"
        "                    if (a, b, c) not in sols:\n"
        "                        sols.append((a, b, c))\n"
        "                        n += 1\n"
        "    return n\n"
    ),
    "pairs_with_c": (
        "def f(p):\n"
        "    n = 0\n"
        "    for a in range(1, p):\n"
        "        for b in range(a + 1, p):\n"
        "            c = p - a - b\n"
        "            if c > b and a * a + b * b == c * c:\n"
        "                n += 1\n"
        "    return n\n"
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


def reference(p):
    # independent of the oracle and of the library (Rule 27): Euclid's parametrisation,
    # k (m^2 - n^2, 2mn, m^2 + n^2) with m > n > 0 coprime and of opposite parity, perimeter
    # 2km(m + n)
    found = set()
    m = 2
    while 2 * m * (m + 1) <= p:
        for n in range(1, m):
            if (m - n) % 2 and all(m % d or n % d for d in range(2, n + 1)):
                per = 2 * m * (m + n)
                if p % per == 0:
                    k = p // per
                    found.add(tuple(sorted((k * (m * m - n * n), k * 2 * m * n))))
        m += 1
    return len(found)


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
    "p, expected", [(-1, 0), (0, 0), (11, 0), (12, 1), (13, 0), (24, 1), (60, 2), (120, 3)]
)
def test_oracle_values_by_hand(p, expected):
    # 60: (10, 24, 26) and (15, 20, 25); Euler 39: 120 has three
    assert acl.oracle_right_triangle_count(p) == expected


def test_oracle_matches_the_independent_reference():
    for p in range(0, 200, 3):
        assert acl.oracle_right_triangle_count(p) == reference(p), p


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("n", [-3, -1, 0, 1, 2, 3, 11, 12, 13, 30, 60])
def test_edge_cases_match_the_reference(n):
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == ("ok", reference(n)), (name, n)


@pytest.mark.parametrize("n", [True, False, 12.0, None])
def test_out_of_domain_keeps_the_reference_form(n):
    slow = acl.run_safe(lib("right_triangle_count_triples"), (n,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == slow, (name, n)


# -- falsification: each decoy is kept for a minimal counterexample ----------


def test_decoy_fails_on_its_counterexample():
    # (3, 4, 5) and (4, 3, 5) are one triangle
    assert lib("right_triangle_count_unordered_decoy")(12) == 2
    assert reference(12) == 1
    assert lib("right_triangle_count_unordered_decoy")(11) == reference(11)


# -- adversarial -------------------------------------------------------------


def test_adversarial_euler_39_and_rich_perimeters():
    fast = lib("right_triangle_count_formula")
    # Euler 39: 840 has the most solutions below 1000, eight of them
    assert fast(840) == 8
    assert max(range(1, 1001), key=fast) == 840
    for p in (240, 420, 720, 1001, 2310):
        assert fast(p) == reference(p), p


# -- wiring: --run identifies it, measures it, rewrites it --------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_slow_form(tmp_path):
    out = tmp_path / "fast.py"
    source = next(
        s for n, _spec, _d, s in acl.LIBRARY_SOURCES if n == "right_triangle_count_triples"
    )
    report = acl.analyze_program("t.py", source.strip() + "\n", opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library right_triangle_count_formula"
    namespace = {}
    exec(compile(out.read_text(), "fast.py", "exec"), namespace)  # noqa: S102
    for args in [(0,), (12,), (120,)]:
        assert namespace["right_triangle_count_triples"](*args) == reference(*args), args


def test_fast_is_faster_on_a_large_input():
    slow, fast = lib("right_triangle_count_triples"), lib("right_triangle_count_formula")
    t0 = time.perf_counter()
    expected = slow(*(200,))
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*(200,))
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
