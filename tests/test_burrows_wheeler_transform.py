"""Tests for burrows_wheeler_transform: the last column of the rotation matrix."""

from __future__ import annotations

import argparse
import itertools
import random
import time

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "burrows_wheeler_transform"
SURFACE = {
    # one rotation per position, all of them sorted: the copies hide in C, so
    # the measured line growth stays ~n and the rewrite gate leaves it alone
    "sort_rotations": (
        "def transform(s):\n    n = len(s)\n"
        "    order = sorted(range(n), key=lambda i: s[i:] + s[:i])\n"
        '    return "".join(s[i - 1] for i in order)\n'
    ),
    # every rotation inserted at its place, one comparison per walk step
    "insertion_rotations": (
        "def transform(s):\n    n = len(s)\n    order = []\n"
        "    for i in range(n):\n        j = len(order)\n"
        "        while j > 0 and s[order[j - 1]:] + s[:order[j - 1]] > s[i:] + s[:i]:\n"
        "            j -= 1\n        order.insert(j, i)\n"
        '    return "".join(s[i - 1] for i in order)\n'
    ),
}


def reference(s):
    # independent of the oracle and of the library (Rule 27): every rotation
    # built as a string, (rotation, index) tuples sorted, the preceding
    # character read by position
    rots = [(s[i:] + s[:i], i) for i in range(len(s))]
    rots.sort()
    out = []
    for _rot, i in rots:
        out.append(s[i - 1] if i > 0 else s[len(s) - 1])
    return "".join(out)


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
    [
        ("banana", "nnbaaa"),
        ("bab", "bba"),
        ("", ""),
        ("a", "a"),
        ("abab", "bbaa"),
        ("aaaa", "aaaa"),
    ],
)
def test_oracle_values_by_hand(s, expected):
    assert acl.SPECS[SPEC].oracle(s) == expected


# -- edge cases (Rule 29): empty, one character, all equal, periodic ----------
@pytest.mark.parametrize("s", ["", "a", "aaaa", "abab", "baba", "abaaba", "zyx", "aab", "\u00e9a"])
def test_edge_cases_match_the_reference(s):
    for name in impls(False):
        assert acl.run_safe(lib(name), (s,)) == ("ok", reference(s)), (name, s)


# -- falsification: each decoy is kept for a minimal counterexample ------------
def test_decoy_fails_on_baa():
    # suffix order needs the sentinel; without it the wrap-around reads wrong
    assert lib("bwt_suffix_order_decoy")("baa") == "aba"
    assert reference("baa") == "baa"


# -- adversarial: long and periodic strings agree with the reference ----------
@pytest.mark.parametrize("seed", range(5))
def test_random_long_strings_match_the_reference(seed):
    rng = random.Random(seed)
    for _ in range(40):
        s = "".join(rng.choice("ab") for _ in range(rng.randint(0, 60)))
        assert lib("bwt_doubling")(s) == reference(s), s


def test_periodic_strings_keep_the_index_tiebreak():
    # every rotation ties: the index order must survive the doubling
    for unit in ("ab", "aab", "ba", "cab"):
        for reps in range(1, 6):
            s = unit * reps
            assert lib("bwt_doubling")(s) == reference(s), s


# -- wiring --------------------------------------------------------------------
def test_run_rewrites_the_insertion_form(tmp_path):
    # the insertion walk is visible to the line counter (~n^2), so it is rewritten
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE["insertion_rotations"], opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library bwt_doubling"
    namespace = namespace_of(out.read_text())
    for s in ["banana", "bab", "", "abab", "baa"]:
        assert namespace["transform"](s) == reference(s), s


def test_sort_rotations_form_is_not_rewritten():
    # the sorted-rotations form's cost hides in C builtins: its measured line
    # growth stays ~n, so the rewrite gate holds it back (the doubling only
    # overtakes it around 16k characters)
    report = acl.analyze_program("t.py", SURFACE["sort_rotations"], opts())
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["growth"]["label"] == "~n"
    assert dyn.get("rewrite_skipped") == "replacement is not measurably faster"


# -- growth: the fast form is never slower on a large input ---------------------
def test_fast_is_faster_than_the_slow_form_on_a_large_input():
    slow, fast = lib("bwt_insertion"), lib("bwt_doubling")
    # periodic strings are the insertion walk's worst case: every rotation of a
    # class walks past the whole of each greater class ("b" + "a" * 999 is the
    # opposite — each new rotation slots in one comparison — so it is kept out)
    for s in ("ab" * 500, "aab" * 333):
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
    fast = measure_growth(lib("bwt_doubling"), acl.SPECS[SPEC], [50, 100, 200, 400])
    assert fast.label == "~n"
