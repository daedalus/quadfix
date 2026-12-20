"""Tests for stable_matching: the permutation scan against Gale-Shapley."""

from __future__ import annotations

import argparse
import itertools
import random

import pytest

import quadfix.acl as acl

SPEC = "stable_matching"
SURFACE = (
    "def match(donors, recips):\n"
    "    from itertools import permutations\n"
    "    n = len(donors)\n"
    "    if n == 0:\n"
    "        return []\n"
    "    best = None\n"
    "    for perm in permutations(range(n)):\n"
    "        stable = True\n"
    "        for d in range(n):\n"
    "            for r in donors[d]:\n"
    "                if r == perm[d]:\n"
    "                    break\n"
    "                cur = perm.index(r)\n"
    "                if donors[d].index(r) < donors[d].index(perm[d]) and (\n"
    "                    recips[r].index(d) < recips[r].index(cur)\n"
    "                ):\n"
    "                    stable = False\n"
    "        if not stable:\n"
    "            continue\n"
    "        key = [donors[d].index(perm[d]) for d in range(n)]\n"
    "        if best is None or key < best[0]:\n"
    "            best = (key, list(perm))\n"
    "    return best[1] if best else None\n"
)
# the decoy's minimal case: both donors prefer recipient 0, who prefers donor 1
PREFS = ([[0, 1], [0, 1]], [[1, 0], [0, 1]])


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


def reference_stability(donors, recips, perm):
    """Stability from the definition (Rule 27: independent of the library)."""
    n = len(perm)
    partner_of = {r: d for d, r in enumerate(perm)}
    for d in range(n):
        for r in donors[d]:
            if r == perm[d]:
                break
            if recips[r].index(d) < recips[r].index(partner_of[r]):
                return False
    return True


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
    ([], [], []),
    ([[0]], [[0]], [0]),  # a single pair
    (PREFS[0], PREFS[1], [1, 0]),  # the recipient's preference wins
    ([[1, 0], [1, 0]], [[1, 0], [0, 1]], [1, 0]),
]


@pytest.mark.parametrize("donors, recips, want", HAND)
def test_values_by_hand(donors, recips, want):
    assert acl.SPECS[SPEC].oracle(donors, recips) == want
    for name in impls(False):
        assert lib(name)(donors, recips) == want, name


def test_every_answer_is_stable_and_donor_optimal():
    # over every 3x3 profile: the answer is stable, and no stable matching
    # ranks any donor's partner higher (the donor-optimal property)
    fast = lib("gs_rankdict")
    rows = list(itertools.permutations(range(3)))
    for d_rows in itertools.product(rows, repeat=3):
        for r_rows in itertools.product(rows, repeat=3):
            donors = [list(r) for r in d_rows]
            recips = [list(r) for r in r_rows]
            got = fast(donors, recips)
            assert reference_stability(donors, recips, got), (donors, recips)
            oracle = acl.SPECS[SPEC].oracle(donors, recips)
            assert got == oracle, (donors, recips)


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "donors, recips",
    [([], []), ([[0]], [[0]]), ([[0, 1]], [[0, 1]])],
)
def test_edge_cases_match_the_scan(donors, recips):
    expected = acl.run_safe(lib("gs_perms"), (donors, recips))
    for name in impls(False):
        assert acl.run_safe(lib(name), (donors, recips)) == expected, name


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoys_fail_on_their_counterexample():
    # first fit, no displacement: the recipient's preference never counts
    assert lib("gs_firstfit_decoy")(*PREFS) == [0, 1]
    # the comparison flipped: the recipient keeps the donor she likes less
    assert lib("gs_flipped_decoy")(*PREFS) == [0, 1]
    assert acl.SPECS[SPEC].oracle(*PREFS) == [1, 0]


# -- adversarial: random profiles against the oracle -------------------------
def test_adversarial_random_profiles():
    fast = lib("gs_rankdict")
    rng = random.Random(777)
    for _ in range(200):
        n = rng.randint(0, 5)
        donors = [rng.sample(range(n), n) for _ in range(n)]
        recips = [rng.sample(range(n), n) for _ in range(n)]
        assert fast(donors, recips) == acl.SPECS[SPEC].oracle(donors, recips), (
            donors,
            recips,
        )


# -- growth: the n! scan against the proposal walk ---------------------------
def test_growth_slow_costs_more_and_grows_faster():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("gs_perms"), spec, [50, 100, 200])
    fast = acl.measure_growth(lib("gs_rankdict"), spec, [50, 100, 200])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope


# -- wiring: --run identifies the surface form and ranks Gale-Shapley -------
def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library gs_rankdict"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["match"](*PREFS) == [1, 0]
