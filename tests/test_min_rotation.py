"""Tests for min_rotation: index of the lexicographically smallest rotation of a string."""

from __future__ import annotations

import argparse
import itertools
import random
import time

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "min_rotation"
SURFACE = {
    "compare_loop": (
        "def least(s):\n    best = 0\n    for i in range(1, len(s)):\n"
        "        if s[i:] + s[:i] < s[best:] + s[:best]:\n            best = i\n    return best\n"
    ),
    "char_compare": (
        "def least(s):\n    n = len(s)\n    best = 0\n    for i in range(1, n):\n"
        "        for k in range(n):\n            a = s[(i + k) % n]\n            b = s[(best + k) % n]\n"
        "            if a != b:\n                if a < b:\n                    best = i\n"
        "                break\n    return best\n"
    ),
    "rotation_list": (
        "def least(s):\n    rots = [s[i:] + s[:i] for i in range(len(s))]\n"
        "    return rots.index(min(rots)) if rots else 0\n"
    ),
}


def reference(s):
    # independent of the oracle and of the library (Rule 27): list every rotation
    rotations = [s[i:] + s[:i] for i in range(len(s))]
    return rotations.index(min(rotations)) if rotations else 0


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


def namespace_of(source):
    namespace = {}
    exec(compile(source, "t.py", "exec"), namespace)  # noqa: S102
    return namespace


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


def test_oracle_matches_the_independent_reference():
    spec = acl.SPECS[SPEC]
    for args in itertools.chain(spec._exhaustive(), spec._random(random.Random(7))):
        assert spec.oracle(*acl.copy_args(args)) == reference(*acl.copy_args(args)), args


@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


# -- oracle by hand, from the definition (Rule 27) ---------------------------
@pytest.mark.parametrize(
    "s, expected",
    [("ba", 1), ("aa", 0), ("", 0), ("a", 0), ("abab", 0), ("baba", 1), ("cba", 2), ("abcab", 3)],
)
def test_oracle_values_by_hand(s, expected):
    assert acl.SPECS[SPEC].oracle(s) == expected


# -- edge cases (Rule 29): empty, one character, all equal, periodic ----------
@pytest.mark.parametrize("s", ["", "a", "aaaa", "abab", "baba", "abaaba", "zyx", "aab", "\u00e9a"])
def test_edge_cases_match_the_reference(s):
    for name in impls(False):
        assert acl.run_safe(lib(name), (s,)) == ("ok", reference(s)), (name, s)


# -- falsification: each decoy is kept for a minimal counterexample ------------
@pytest.mark.parametrize("decoy", ["min_rotation_last_tie_decoy", "min_rotation_suffix_decoy"])
def test_decoys_fail_on_aa(decoy):
    assert lib(decoy)("aa") == 1  # every rotation ties: the smallest index is 0
    assert reference("aa") == 0


# -- adversarial: long and periodic strings agree with the reference ----------
@pytest.mark.parametrize("seed", range(5))
def test_random_long_strings_match_the_reference(seed):
    rng = random.Random(seed)
    for _ in range(40):
        s = "".join(rng.choice("ab") for _ in range(rng.randint(0, 60)))
        assert lib("min_rotation_two_pointer")(s) == reference(s), s


def test_periodic_strings_return_the_first_rotation():
    for unit in ("ab", "aab", "ba", "cab"):
        for reps in range(1, 6):
            s = unit * reps
            assert lib("min_rotation_two_pointer")(s) == reference(s), s


# -- wiring --------------------------------------------------------------------
def test_regression_noisy_clocks_prefer_the_linear_form():
    # the O(n^2) slicing hides in C: both slopes read ~n, so the static bound breaks the tie
    from quadfix.analysis import _pick_ranked
    from quadfix.growth import bound_rank

    ranked = [
        (1.05, bound_rank("O(n^2)"), "min_rotation_all", ""),
        (1.30, bound_rank("O(n)"), "min_rotation_two_pointer", ""),
    ]
    assert _pick_ranked(ranked)[2] == "min_rotation_two_pointer"


def test_run_rewrites_the_character_compare_loop(tmp_path):
    # the quadratic cost is visible to the line counter here; a form whose cost hides in
    # string comparison (compare_loop) is identified but not rewritten unless timing shows it
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE["char_compare"], opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library min_rotation_two_pointer"
    namespace = namespace_of(out.read_text())
    for s in ["ba", "aa", "", "cabab", "abcab"]:
        assert namespace["least"](s) == reference(s), s


# -- growth: the fast form is never slower on a large input ---------------------
def test_fast_is_faster_than_the_slow_form_on_a_large_input():
    slow, fast = lib("min_rotation_all"), lib("min_rotation_two_pointer")
    for s in ("a" * 20000, "ab" * 10000):
        best_slow = best_fast = float("inf")
        for _ in range(3):
            t0 = time.perf_counter()
            expected = slow(s)
            best_slow = min(best_slow, time.perf_counter() - t0)
            t0 = time.perf_counter()
            got = fast(s)
            best_fast = min(best_fast, time.perf_counter() - t0)
        assert got == expected
        assert best_fast < best_slow


def test_growth_is_linear_for_the_fast_form():
    fast = measure_growth(lib("min_rotation_two_pointer"), acl.SPECS[SPEC], [50, 100, 200, 400])
    assert fast.label == "~n"
