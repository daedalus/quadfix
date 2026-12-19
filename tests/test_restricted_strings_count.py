"""Tests for restricted_strings_count: a state DP instead of every attendance string."""

from __future__ import annotations

import argparse
import itertools

import pytest

import quadfix.acl as acl

SPEC = "restricted_strings_count"
SURFACE = (
    "def prize_strings(days):\n"
    "    count = 0\n"
    "    for record in itertools.product('OLA', repeat=days):\n"
    "        lates = 0\n"
    "        run = 0\n"
    "        ok = True\n"
    "        for c in record:\n"
    "            if c == 'L':\n"
    "                lates += 1\n"
    "            run = run + 1 if c == 'A' else 0\n"
    "            if lates > 1 or run > 2:\n"
    "                ok = False\n"
    "                break\n"
    "        if ok:\n"
    "            count += 1\n"
    "    return count\n"
)


def reference(days):
    """Every string over O, A, L, filtered by a regex-free scan (Rule 27)."""
    good = 0
    for t in itertools.product("OAL", repeat=days):
        s = "".join(t)
        if s.count("L") <= 1 and all(s[i : i + 3] != "AAA" for i in range(len(s))):
            good += 1
    return good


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
        sizes=[200, 400, 800],
        time_sizes=[200, 400, 800],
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
    (0, 1),  # the empty record
    (1, 3),
    (2, 8),  # all 9 but LL
    (3, 19),  # 27 minus 7 with two or more L, minus AAA
    (4, 43),  # Euler 191's example
    (5, 94),
]


@pytest.mark.parametrize("days, want", HAND)
def test_values_by_hand(days, want):
    assert acl.SPECS[SPEC].oracle(days) == want
    assert reference(days) == want
    assert lib("rs_state_dp")(days) == want


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("days", [0, 1, True, False, 3, 7])
def test_edge_cases_match_oracle(days):
    expected = acl.SPECS[SPEC].oracle(days)
    for name in impls(False):
        assert acl.run_safe(lib(name), (days,)) == ("ok", expected), name


def test_negative_days_raise_like_the_scan():
    # outside the spec (days >= 0): product raises ValueError, so does the DP
    assert (
        acl.run_safe(lib("rs_state_dp"), (-1,))[0]
        == acl.run_safe(lib("rs_enumerate"), (-1,))[0]
        != "ok"
    )


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoys_fail_on_their_counterexample():
    # three absences in a row allowed (four forbidden): AAA counted
    assert lib("rs_run_offbyone_decoy")(3) == 20
    assert reference(3) == 19
    # two lates allowed: LL counted
    assert lib("rs_twolate_decoy")(2) == 9
    assert reference(2) == 8


# -- adversarial: long records the scan cannot reach ------------------------
def test_adversarial_long_record():
    assert lib("rs_state_dp")(30) == 1918080160  # Euler 191's answer
    assert lib("rs_state_dp")(9) == reference(9)


# -- growth: the scan enumerates 3^days strings, the DP six states a day ----
def test_growth_slow_costs_more_and_grows_faster():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("rs_enumerate"), spec, [200, 400, 800])
    fast = acl.measure_growth(lib("rs_state_dp"), spec, [200, 400, 800])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope


# -- wiring: --run identifies the surface form and ranks the DP impl --------
def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", "import itertools\n\n\n" + SURFACE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library rs_state_dp"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["prize_strings"](4) == 43
