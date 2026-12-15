"""Tests for inverse_burrows_wheeler_transform: recover s from its BWT, up to rotation."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "inverse_burrows_wheeler_transform"
# the table rebuild the library replaces
SURFACE = (
    "def inverse(t):\n"
    '    table = [""] * len(t)\n'
    "    for _ in range(len(t)):\n"
    "        table = sorted(t[i] + table[i] for i in range(len(t)))\n"
    '    return table[0] if table else ""\n'
)


def forward(s):
    """The BWT, written here independently of the library (Rule 27)."""
    rots = sorted((s[i:] + s[:i], i) for i in range(len(s)))
    return "".join(s[i - 1] for _rot, i in rots)


def reference(s):
    """The expected inverse: the smallest rotation of s."""
    return min((s[i:] + s[:i] for i in range(len(s))), default="")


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


# -- hand values (Rule 27): the round trip is the smallest rotation ----------
@pytest.mark.parametrize("s", ["", "a", "ab", "ba", "banana", "abab", "aaa", "mississippi"])
def test_round_trip_is_the_smallest_rotation(s):
    t = forward(s)
    assert acl.SPECS[SPEC].oracle(t) == reference(s)
    assert lib("ibwt_lf")(t) == reference(s)


def test_only_a_real_bwt_is_an_inverse():
    # "101" is no BWT (no string maps to it): the walk and the rebuild disagree
    # there, which is why the spec's inputs are forward images
    assert lib("ibwt_lf")("101") != acl.SPECS[SPEC].oracle("101")


# -- edge cases (Rule 29): empty, one element, all equal ---------------------
@pytest.mark.parametrize("s", ["", "a", "aaaa", "ab"])
def test_edge_cases(s):
    assert lib("ibwt_lf")(forward(s)) == reference(s)


# -- falsification: the decoy is kept for a minimal counterexample ----------
def test_decoy_fails_on_its_counterexample():
    s = "abab"  # periodic: the last row is another rotation
    assert lib("ibwt_last_row_decoy")(forward(s)) != reference(s)


# -- adversarial: periodic and all-equal inputs -----------------------------
@pytest.mark.parametrize("s", ["a" * 40, "ab" * 20, "aab" * 13, "abc" * 14])
def test_adversarial_periodic_inputs(s):
    assert lib("ibwt_lf")(forward(s)) == reference(s)


# -- wiring: --run identifies the surface form and ranks the linear impl ----
def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library ibwt_lf"
