"""Tests for chinese_remainder: a scan over 0..prod(m) against an egcd merge."""

from __future__ import annotations

import argparse
import math

import pytest

import quadfix.acl as acl

SPEC = "chinese_remainder"
SURFACE = (
    "def solve(rs, ms):\n"
    "    total = 1\n"
    "    for m in ms:\n"
    "        total *= m\n"
    "    for x in range(total):\n"
    "        good = True\n"
    "        for r, m in zip(rs, ms):\n"
    "            if (x - r) % m:\n"
    "                good = False\n"
    "        if good:\n"
    "            return x\n"
    "    return None\n"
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
        time_sizes=[250, 500, 1000],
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
    ([1, 2], [3, 5], 7),
    ([2, 3, 2], [3, 5, 7], 23),
    ([0, 1], [2, 4], None),  # x odd and even at once: no solution
    ([5], [3], 2),  # the residue 5 is the congruence class of 2
    ([], [], 0),  # every x solves the empty system; the smallest is 0
]


@pytest.mark.parametrize("rs, ms, want", HAND)
def test_values_by_hand(rs, ms, want):
    assert acl.SPECS[SPEC].oracle(rs, ms) == want
    for name in impls(False):
        assert lib(name)(rs, ms) == want, name


def test_euler271_style_answer():
    # the coprime CRT formula (p271's shape) agrees with the oracle on every
    # coprime pair below 12 and any residues, including unreduced ones
    for m1 in range(1, 13):
        for m2 in range(1, 13):
            if m1 * m2 > 140 or math.gcd(m1, m2) != 1:
                continue
            total = m1 * m2
            for r1 in (0, 1, m1 + 1):
                for r2 in (0, 2, m2 + 3):
                    want = acl.SPECS[SPEC].oracle([r1, r2], [m1, m2])
                    out = 0
                    for r, m in zip((r1, r2), (m1, m2), strict=True):
                        p = total // m
                        out += (r % m) * pow(p, -1, m) * p
                    assert out % total == want, ((r1, r2), (m1, m2))


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "rs, ms",
    [
        ([], []),
        ([0], [1]),
        ([1], [1]),  # every x works mod 1, so the smallest is 0
        ([True], [2]),  # bool is outside the spec: the replacement answers as the scan
        ([1.0], [3]),
        ([0, 0], [2, 2]),
    ],
)
def test_edge_cases_match_the_scan(rs, ms):
    expected = acl.run_safe(lib("crt_scan"), (rs, ms))
    for name in impls(False):
        assert acl.run_safe(lib(name), (rs, ms)) == expected, name


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoys_fail_on_their_counterexample():
    # the consistency check dropped: x = 0 answers an unsolvable system
    assert lib("crt_unchecked_decoy")([0, 1], [2, 4]) == 0
    assert acl.SPECS[SPEC].oracle([0, 1], [2, 4]) is None
    # x % m == r with the residue unreduced: nothing is ever congruent to 1 mod 1
    assert lib("crt_modcheck_decoy")([1], [1]) is None
    assert acl.SPECS[SPEC].oracle([1], [1]) == 0


# -- adversarial: every triple below 5 against the oracle -------------------
def test_adversarial_every_small_system():
    fast = lib("crt_merge")
    for m1 in range(1, 5):
        for m2 in range(1, 5):
            for m3 in range(1, 5):
                if m1 * m2 * m3 > 60:
                    continue
                for r1 in (0, 1, m1 + 1):
                    for r2 in (0, m2):
                        for r3 in (0, m3 - 1):
                            rs, ms = [r1, r2, r3], [m1, m2, m3]
                            assert fast(rs, ms) == acl.SPECS[SPEC].oracle(rs, ms), (rs, ms)


# -- growth: the scan's prod(m) against the merge's len(ms) ----------------
def test_growth_slow_costs_more_and_grows_faster():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("crt_scan"), spec, [50, 100, 200])
    fast = acl.measure_growth(lib("crt_merge"), spec, [50, 100, 200])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope


# -- wiring: --run identifies the surface form and ranks the merge ----------
def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library crt_merge"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["solve"]([1, 2], [3, 5]) == 7
    assert ns["solve"]([0, 1], [2, 4]) is None
