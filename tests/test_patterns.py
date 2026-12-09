"""Tests for every spec, and regressions for the textbook-pattern specs."""

from __future__ import annotations

import builtins
import itertools
from pathlib import Path

import pytest

import quadfix.acl as acl

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src" / "quadfix"


def lib(name):
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)
    return acl.load(src, f"test:{name}")


def impls(spec, decoy):
    return [n for n, s, d, _src in acl.LIBRARY_SOURCES if s == spec and d == decoy]


# -- every spec: control first (Rule 19), then implementations and decoys ---
@pytest.mark.parametrize("spec", list(acl.SPECS))
def test_oracle_passes_its_own_spec(spec):
    cex, checked = acl.SPECS[spec].verify(acl.SPECS[spec].oracle)
    assert cex is None and checked >= 1


@pytest.mark.parametrize("spec", list(acl.SPECS))
def test_every_spec_has_passing_impls_and_failing_decoys(spec):
    assert impls(spec, False) and impls(spec, True)
    for name in impls(spec, False):
        assert acl.SPECS[spec].verify(lib(name))[0] is None, name
    for name in impls(spec, True):
        assert acl.SPECS[spec].verify(lib(name))[0] is not None, name


@pytest.mark.parametrize("spec", list(acl.SPECS))
def test_every_spec_has_exhaustive_cases(spec):
    ex, _rd = acl.SPECS[spec].cases()
    assert len(ex) >= 1


def test_every_library_entry_names_a_spec():
    assert {s for _n, s, _d, _src in acl.LIBRARY_SOURCES} <= set(acl.SPECS)


def test_regression_no_two_specs_compute_the_same_function():
    # identify() returns the first match: the later spec's oracle must fail the
    # earlier spec somewhere on the earlier spec's cases, else a correct impl
    # of the later spec is claimed by the earlier one and it can never be chosen
    for a, b in itertools.combinations(acl.SPECS.values(), 2):
        if a.arity != b.arity:
            continue
        ex, rd = a.cases()
        same = all(acl.run_safe(b.oracle, args) == ("ok", out) for args, out in ex + rd)
        assert not same, f"{b.name} agrees with {a.name} on {a.name} cases"


# -- numpy is not a dependency (Rule 10) -------------------------------------
def test_regression_identify_without_numpy(monkeypatch):
    real = builtins.__import__

    def no_numpy(name, *args, **kw):
        if name == "numpy" or name.startswith("numpy."):
            raise ModuleNotFoundError("No module named 'numpy'")
        return real(name, *args, **kw)

    monkeypatch.setattr(builtins, "__import__", no_numpy)
    for spec in acl.SPECS.values():
        monkeypatch.setattr(spec, "_cases", None)
    fn = acl.load("def f(a, b):\n    return 0\n", "test:unrelated")
    assert acl.identify(fn, 100_000)[0] is None
    for name, _spec, _decoy, src in acl.LIBRARY_SOURCES:
        assert "numpy" not in src, name


# -- oracles, derived by hand from the definitions (Rule 27) ----------------
def test_pattern_oracles_by_hand():
    assert acl.oracle_next_greater_element([1, 3, 2]) == [3, -1, -1]
    assert acl.oracle_prefix_max([0, -1, 2]) == [0, 0, 2]
    assert acl.oracle_majority_vote([1, 2, 1]) == 1
    assert acl.oracle_majority_vote([1, 2]) is None
    assert acl.oracle_merge_two_sorted_lists([1, 3], [2]) == [1, 2, 3]
    assert acl.oracle_counting_sort([2, -1, 2]) == [-1, 2, 2]
    assert acl.oracle_cycle_detection([1, 2, 1]) == 1  # 0 -> 1 -> 2 -> 1
    assert acl.oracle_levenshtein("kitten", "sitting") == 3


def test_regression_coarse_oracle_counts_blocks_of_the_longer_input():
    assert acl.oracle_levenshtein_coarse(b"", b"x" * 10) == 1
    assert acl.oracle_levenshtein_coarse(b"a", b"a" + b"x" * 100) == 2
    assert acl.oracle_levenshtein_coarse(b"x" * 100, b"x" * 100) == 0
    for name in impls("levenshtein_coarse", False):
        assert lib(name)(b"a", b"a" + b"x" * 100) == 2, name


# -- fast versions must accept what the slow versions accept ----------------
@pytest.mark.parametrize(
    "args",
    [("kitten", "sitting"), ([300, -1], [300]), ("", "abc"), (b"\x00\xff", b"\xff")],
)
def test_regression_myers_accepts_any_hashable_elements(args):
    expected = acl.oracle_levenshtein(*args)
    for name in impls("levenshtein", False):
        assert lib(name)(*args) == expected, name
    sim = acl.oracle_levenshtein_similarity(*args)
    for name in impls("levenshtein_similarity", False):
        assert lib(name)(*args) == sim, name


@pytest.mark.parametrize("a", [[5], [1, -1], [1, 2, 7], [-1, 0]])
def test_regression_floyd_walk_leaving_the_range(a):
    expected = acl.oracle_cycle_detection(a)
    assert expected == -1 or 0 <= expected < len(a)
    for name in impls("cycle_detection", False):
        assert acl.run_safe(lib(name), (a,)) == ("ok", expected), name


# -- edge cases (Rule 29) ------------------------------------------------------
@pytest.mark.parametrize(
    "spec, args",
    [
        ("prefix_max", ([],)),
        ("prefix_max", ([7],)),
        ("majority_vote", ([],)),
        ("majority_vote", ([True, 1, 2],)),
        ("next_greater_element", ([2, 2, 2],)),
        ("counting_sort", ([0],)),
        ("merge_two_sorted_lists", ([], [])),
        ("cycle_detection", ([0],)),
        ("levenshtein", ("", "")),
        ("levenshtein_similarity", ("", "")),
    ],
)
def test_pattern_edge_cases_match_oracle(spec, args):
    expected = acl.SPECS[spec].oracle(*acl.copy_args(args))
    for name in impls(spec, False):
        assert acl.run_safe(lib(name), args) == ("ok", expected), name


def test_regression_levenshtein_oracle_aliases_kept():
    # removed in the merge of the three Levenshtein specs; public via acl
    for alias in (
        acl.oracle_levenshtein_dp,
        acl.oracle_levenshtein_myers,
        acl.oracle_levenshtein_numpy,
    ):
        assert alias("kitten", "sitting") == 3
        assert alias(b"", b"ab") == 2
