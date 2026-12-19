"""Tests for collatz_longest: a table of known chain lengths instead of every chain."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "collatz_longest"
SURFACE = (
    "def longest_start(limit):\n"
    "    best, best_len = 0, 0\n"
    "    for s in range(1, limit):\n"
    "        x, terms = s, 1\n"
    "        while x != 1:\n"
    "            if x % 2 == 0:\n"
    "                x = x // 2\n"
    "            else:\n"
    "                x = 3 * x + 1\n"
    "            terms += 1\n"
    "        if terms > best_len:\n"
    "            best, best_len = s, terms\n"
    "    return best\n"
)


def chain(s):
    """The terms from s down to 1 (Rule 27)."""
    out = [s]
    while out[-1] != 1:
        x = out[-1]
        out.append(x // 2 if x % 2 == 0 else 3 * x + 1)
    return out


def reference(ub):
    # the smallest start with the most terms: max of (terms, -start)
    return max(range(1, ub), key=lambda s: (len(chain(s)), -s), default=0)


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
    (1, 0),  # no start below 1
    (2, 1),
    (4, 3),  # 3 10 5 16 8 4 2 1
    (10, 9),  # Euler 14's 9: 20 terms
    (20, 18),  # 18 and 19 both have 21 terms: the smaller wins
    (100, 97),  # 119 terms
]


@pytest.mark.parametrize("ub, want", HAND)
def test_values_by_hand(ub, want):
    assert acl.SPECS[SPEC].oracle(ub) == want
    assert reference(ub) == want
    for name in impls(False):
        assert lib(name)(ub) == want, name


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("ub", [-5, 0, 1, 2, 3, True, False])
def test_edge_cases_match_oracle(ub):
    expected = acl.SPECS[SPEC].oracle(ub)
    for name in impls(False):
        assert acl.run_safe(lib(name), (ub,)) == ("ok", expected), name


def test_non_int_raises_like_the_reference():
    for name in impls(False):
        assert acl.run_safe(lib(name), (5.0,))[0] != "ok", name


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoys_fail_on_their_counterexample():
    # the table stops at ub: 3 -> 10 leaves it, so 3's chain counts 1 step
    assert reference(4) == 3
    assert lib("collatz_cap_decoy")(4) == 2
    # ties to the larger start: 18 and 19 both have 21 terms
    assert reference(20) == 18
    assert lib("collatz_lasttie_decoy")(20) == 19


# -- adversarial: every bound up to 600, chains far above the bound ---------
def test_adversarial_every_small_bound():
    for ub in range(600):
        assert lib("collatz_table")(ub) == reference(ub), ub


def test_adversarial_peak_far_above_the_bound():
    # 27 climbs to 9232 before it falls: the walk must leave the table and return
    assert max(chain(27)) == 9232
    assert lib("collatz_table")(28) == reference(28) == 27


# -- growth: every chain from scratch against one short walk per start ------
def test_growth_slow_costs_more_and_grows_faster():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("collatz_scan"), spec, [50, 100, 200])
    fast = acl.measure_growth(lib("collatz_table"), spec, [50, 100, 200])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope


# -- wiring: --run identifies the surface form and ranks the table ----------
def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library collatz_table"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["longest_start"](10) == 9
