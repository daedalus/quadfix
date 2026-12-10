"""Tests for discrete_log: brute-force scan vs baby-step giant-step."""

from __future__ import annotations

import argparse
import random

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "discrete_log"
SOURCE_SCAN = (
    "def dlp_bruteforce(g, h, p):\n"
    "    value = 1\n"
    "    for x in range(p):\n"
    "        if value == h:\n"
    "            return x\n"
    "        value = (value * g) % p\n"
    "    return None\n"
)
SOURCE_POW = (
    "def dlp_bruteforce(g, h, p):\n"
    "    for x in range(p):\n"
    "        if pow(g, x, p) == h:\n"
    "            return x\n"
    "    return None\n"
)
SOURCE_BSGS = (
    "def dlp_bsgs(g, h, p):\n"
    "    from math import gcd, isqrt\n"
    "    if p < 2 or not 0 <= h < p or gcd(g, p) != 1:\n"
    "        value = 1\n"
    "        for x in range(p):\n"
    "            if value == h:\n"
    "                return x\n"
    "            value = (value * g) % p\n"
    "        return None\n"
    "    m = isqrt(p - 1) + 1\n"
    "    table = {}\n"
    "    value = 1\n"
    "    for j in range(m):\n"
    "        table.setdefault(value, j)\n"
    "        value = value * g % p\n"
    "    factor = pow(g, -m, p)\n"
    "    gamma = h\n"
    "    for i in range(m + 1):\n"
    "        if gamma in table:\n"
    "            return i * m + table[gamma]\n"
    "        gamma = gamma * factor % p\n"
    "    return None\n"
)
# x in range(1, p): the user's second brute force; x = 0 is never tried
SOURCE_FROM_ONE = (
    "def dlp_bruteforce(g, h, p):\n"
    "    for x in range(1, p):\n"
    "        if h == pow(g, x, p):\n"
    "            return x\n"
)
SURFACE = {
    "scan": SOURCE_SCAN,
    "pow": SOURCE_POW,
    "bsgs": SOURCE_BSGS,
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
        time_sizes=[32, 64, 128, 256],
        budget=3_000_000,
    )
    base.update(kw)
    return argparse.Namespace(**base)


def namespace_of(source):
    namespace = {}
    exec(compile(source, "t.py", "exec"), namespace)  # noqa: S102
    return namespace


def reference(g, h, p):
    # independent of the oracle and of the library (Rule 27): the set of
    # exponents hitting h, smallest one
    hits = {x for x in range(p) if pow(g, x, p) == h}
    return min(hits) if hits else None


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
    "args, expected",
    [
        ((2, 1, 5), 0),  # g^0 = 1
        ((2, 3, 5), 3),  # 8 mod 5
        ((3, 13, 17), 4),  # 81 = 4 * 17 + 13
        ((2, 0, 7), None),  # 0 is never a power of a unit
        ((2, 3, 7), None),  # powers of 2 mod 7: 1, 2, 4
        ((4, 2, 6), None),  # 4 not coprime to 6: powers 1, 4, 4, ...
        ((4, 4, 6), 1),
        ((2, 8, 5), None),  # h unreduced: never equal to a residue
    ],
)
def test_oracle_values_by_hand(args, expected):
    assert acl.SPECS[SPEC].oracle(*args) == expected


# -- edge cases (Rule 29): p = 2, h = 1, negatives, unreduced, bools ----------
@pytest.mark.parametrize(
    "args",
    [
        (1, 1, 2),
        (1, 0, 2),
        (-1, 1, 3),
        (-2, 2, 5),
        (7, 2, 5),  # g >= p
        (2, -1, 5),  # negative h
        (2, 6, 5),  # h >= p
        (0, 1, 5),  # g = 0: only x = 0
        (6, 0, 9),  # g shares a factor with p
        (2, 1, 9),  # composite p, g a unit: order 6
        (True, True, 2),  # True == 1
        (5, 1, 1009),
    ],
)
def test_edge_cases(args):
    expected = reference(*args)
    for name in impls(False):
        assert acl.run_safe(lib(name), args) == ("ok", expected), (name, args)


# -- adversarial: large primes, answers near p - 2, smallest x on small orders --
def test_adversarial_matches_reference_on_large_primes():
    rng = random.Random(7)
    bsgs = lib("discrete_log_bsgs")
    for p in (10007, 65537, 99991):
        for _ in range(4):
            g = rng.randint(2, p - 1)
            x = rng.randint(0, p - 2)
            h = pow(g, x, p)
            got = bsgs(g, h, p)
            assert pow(g, got, p) == h
            assert all(pow(g, y, p) != h for y in range(got)), (g, h, p)


# -- falsification: the decoys are kept ----------------------------------------
def test_from_one_decoy_misses_x_zero():
    # x starts at 1: h = 1 returns the order of g, not 0
    assert lib("discrete_log_from_one_decoy")(1, 1, 2) == 1
    assert reference(1, 1, 2) == 0


def test_overwrite_decoy_keeps_the_largest_baby_step():
    # table[value] = j overwrites: g = 1 has every baby step equal to 1
    assert lib("discrete_log_overwrite_decoy")(1, 1, 2) == 1
    assert reference(1, 1, 2) == 0


def test_run_does_not_identify_the_from_one_form():
    report = acl.analyze_program("t.py", SOURCE_FROM_ONE, opts())
    fn = next(f for f in report["functions"] if f["name"] == "dlp_bruteforce")
    assert fn["dynamic"]["identified_as"] != SPEC


# -- wiring: --run identifies every user form ------------------------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    fn = report["functions"][0]
    assert fn["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_scan_to_bsgs(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE_SCAN, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library discrete_log_bsgs"
    fast = namespace_of(out.read_text())["dlp_bruteforce"]
    for args in [(3, 13, 17), (2, 0, 7), (1, 1, 2), (4, 4, 6), (5, 1, 1009)]:
        assert fast(*args) == reference(*args), args


# -- growth: the scan is quadratic in size, BSGS linear --------------------------
def test_growth_slow_quadratic_fast_linear():
    spec = acl.SPECS[SPEC]
    slow = measure_growth(lib("discrete_log_scan"), spec, [50, 100, 200, 400])
    fast = measure_growth(lib("discrete_log_bsgs"), spec, [50, 100, 200, 400])
    assert slow.label == "~n^2"
    assert fast.label == "~n"
