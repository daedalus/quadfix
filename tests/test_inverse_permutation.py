"""Tests for inverse_permutation: one pass of writes instead of an index() per value."""

from __future__ import annotations

import argparse
import random

import pytest

import quadfix.acl as acl

SPEC = "inverse_permutation"
SURFACE = "def invert(perm):\n    return [perm.index(v) for v in range(len(perm))]\n"


def reference(perm):
    """The q that composes with perm to the identity, by sorting positions on
    their values (Rule 27)."""
    return sorted(range(len(perm)), key=lambda i: perm[i])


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
    ([], []),
    ([0], [0]),
    ([1, 0], [1, 0]),  # an involution is its own inverse
    ([1, 2, 0], [2, 0, 1]),
    ([1, 2, 3, 0], [3, 0, 1, 2]),
    ([2, 0, 3, 1], [1, 3, 0, 2]),
]


@pytest.mark.parametrize("perm, want", HAND)
def test_values_by_hand(perm, want):
    assert acl.SPECS[SPEC].oracle(perm) == want
    assert reference(perm) == want
    assert lib("invperm_scatter")(perm) == want


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "perm", [[], [0], [True, False], [False, True], [0, 1, 2, 3], [3, 2, 1, 0]]
)
def test_edge_cases_match_oracle(perm):
    expected = acl.SPECS[SPEC].oracle(*acl.copy_args((perm,)))
    for name in impls(False):
        assert acl.run_safe(lib(name), (perm,)) == ("ok", expected), name


def test_non_permutation_raises_like_the_scan():
    # outside the spec: a missing value makes index() raise ValueError on both sides
    for bad in ([1], [0, 0], ["0"]):
        got = acl.run_safe(lib("invperm_scatter"), (bad,))
        assert got[0] != "ok" and acl.same_behaviour(
            got, acl.run_safe(lib("invperm_index"), (bad,))
        ), bad


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoys_fail_on_their_counterexample():
    # the permutation applied twice: the inverse only for orders 1, 2 and 3
    assert lib("invperm_square_decoy")([1, 2, 3, 0]) == [2, 3, 0, 1]
    assert reference([1, 2, 3, 0]) == [3, 0, 1, 2]
    # perm returned as it is: right only for involutions
    assert lib("invperm_copy_decoy")([1, 2, 0]) == [1, 2, 0]
    assert reference([1, 2, 0]) == [2, 0, 1]


# -- adversarial: the inverse of the inverse, a long shuffle ---------------
def test_adversarial_double_inverse_is_identity():
    perm = list(range(500))
    random.Random(11).shuffle(perm)
    inv = lib("invperm_scatter")
    assert inv(inv(perm)) == perm
    assert inv(perm) == reference(perm)


# -- growth: index() is one line but O(n): the clock sees it ---------------
def test_growth_slow_timed_quadratic_fast_linear():
    spec = acl.SPECS[SPEC]
    slow, fast = acl.time_growths(
        [lib("invperm_index"), lib("invperm_scatter")], spec.worst, [1000, 2000, 4000]
    )
    assert slow["slope"] > fast["slope"]
    assert acl.measure_growth(lib("invperm_scatter"), spec, [200, 400, 800]).label == "~n"


# -- wiring: --run identifies the surface form and ranks the scatter impl ---
def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library invperm_scatter"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["invert"]([1, 2, 0]) == [2, 0, 1]
