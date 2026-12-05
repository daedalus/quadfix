"""Tests for the triangular pair-count problems (the four summation identities)."""

from __future__ import annotations

import argparse
from pathlib import Path

import pytest

import quadfix.acl as acl

ROOT = Path(__file__).resolve().parents[1]
NEW = ("tri_pairs", "tri_pairs_incl")

# The four identities, one per loop shape. Each scan is the left side: a double
# loop visiting the pairs of its domain one at a time. width(n) is the number of
# values in that domain; the count is width * (width + 1) / 2, so the two
# 0..n-1 / 1..n shapes and the two k<=j / j<=k orientations pair up.
IDENTITIES = [
    # sum_{k=0}^{n}   sum_{j=k}^{n}   1 = (n+1)(n+2)/2
    ("tri_pairs_incl_scan", lambda n: n + 1),
    # sum_{k=0}^{n-1} sum_{j=k}^{n-1} 1 = n(n+1)/2
    ("tri_pairs_scan", lambda n: n),
    # sum_{k=1}^{n}   sum_{j=k}^{n}   1 = n(n+1)/2
    ("tri_pairs_offset_scan", lambda n: n),
    # sum_{k=0}^{n}   sum_{j=0}^{k}   1 = (n+1)(n+2)/2
    ("tri_pairs_incl_upper_scan", lambda n: n + 1),
]


def lib(name):
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)
    return acl.load(src, f"test:{name}")


def impls(spec, decoy):
    return [n for n, s, d, _src in acl.LIBRARY_SOURCES if s == spec and d == decoy]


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


# -- control first: the oracle against itself must pass (Rule 19) -----------
@pytest.mark.parametrize("spec", NEW)
def test_oracle_passes_its_own_spec(spec):
    cex, checked = acl.SPECS[spec].verify(acl.SPECS[spec].oracle)
    assert cex is None and checked >= 1


@pytest.mark.parametrize("spec", NEW)
def test_library_passes_and_decoys_fail(spec):
    assert impls(spec, False) and impls(spec, True)
    for name in impls(spec, False):
        assert acl.SPECS[spec].verify(lib(name))[0] is None, name
    for name in impls(spec, True):
        assert acl.SPECS[spec].verify(lib(name))[0] is not None, name


# -- the identities themselves: left side against right side (Rule 27) ------
@pytest.mark.parametrize("scan, width", IDENTITIES)
def test_the_four_summation_identities(scan, width):
    fn = lib(scan)
    for n in range(-3, 31):
        m = max(width(n), 0)  # a negative domain is empty: the loops never run
        assert fn(n) == m * (m + 1) // 2, (scan, n)


# -- oracles, derived by hand from the definitions (Rule 27) ----------------
def test_oracle_values_by_hand():
    assert acl.oracle_tri_pairs(0) == 0
    assert acl.oracle_tri_pairs(1) == 1  # the pair (0, 0)
    assert acl.oracle_tri_pairs(10) == 55  # 1 + 2 + ... + 10
    assert acl.oracle_tri_pairs(-2) == 0  # range(-2) is empty
    assert acl.oracle_tri_pairs_incl(0) == 1  # the pair (0, 0)
    assert acl.oracle_tri_pairs_incl(4) == 15  # 5 + 4 + 3 + 2 + 1
    assert acl.oracle_tri_pairs_incl(-1) == 0  # no k <= j <= -1


# -- decoys: the minimal counterexample each one is kept for ---------------
def test_decoys_fail_on_their_counterexample():
    # the closed form of the inclusive bounds: n = 0 counts the pair (0, 0)
    assert lib("tri_pairs_shift_decoy")(0) == 1
    # the diagonal k == j dropped, pairs k < j only: n = 1 loses (0, 0)
    assert lib("tri_pairs_diagonal_decoy")(1) == 0
    # the closed form of the exclusive bounds: n = 0 gives T(0), not T(1)
    assert lib("tri_pairs_incl_shift_decoy")(0) == 0


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("n", [True, -(10**9), -3, -1, 0, 1, 2, 3])
def test_edge_cases_match_oracle(n):
    for spec in NEW:
        expected = acl.SPECS[spec].oracle(n)
        for name in impls(spec, False):
            assert acl.run_safe(lib(name), (n,)) == ("ok", expected), (spec, name, n)


@pytest.mark.parametrize(
    "name, expected",
    [("tri_pairs_closed", 500000500000), ("tri_pairs_incl_closed", 500001500001)],
)
def test_closed_forms_take_huge_n(name, expected):
    # T(10^6) and T(10^6 + 1): exact for every int, where the scans would
    # take 5 * 10^11 steps
    assert lib(name)(10**6) == expected


# -- growth: the scans are quadratic, the closed forms are constant ---------
@pytest.mark.parametrize(
    "name",
    ["tri_pairs_scan", "tri_pairs_offset_scan", "tri_pairs_incl_scan", "tri_pairs_incl_upper_scan"],
)
def test_slow_version_measures_quadratic(name):
    spec = next(s for n, s, _d, _src in acl.LIBRARY_SOURCES if n == name)
    assert acl.measure_growth(lib(name), acl.SPECS[spec], [50, 100, 200]).label == "~n^2"


@pytest.mark.parametrize("name", ["tri_pairs_closed", "tri_pairs_incl_closed"])
def test_replacement_measures_constant(name):
    spec = next(s for n, s, _d, _src in acl.LIBRARY_SOURCES if n == name)
    assert acl.measure_growth(lib(name), acl.SPECS[spec], [50, 100, 200]).label == "~1"


def test_replacement_is_the_closed_form():
    assert acl.replacement_for("tri_pairs")[1] == "library tri_pairs_closed"
    assert acl.replacement_for("tri_pairs_incl")[1] == "library tri_pairs_incl_closed"


# -- wiring: --run identifies the loop, --rewrite splices the closed form ----
def _triangular_program(tmp_path):
    # a user's quadratic pair counter over 1..n (the third identity's shape)
    prog = tmp_path / "prog.py"
    prog.write_text(
        "def count_pairs(n):\n"
        "    total = 0\n"
        "    for k in range(1, n + 1):\n"
        "        for j in range(k, n + 1):\n"
        "            total += 1\n"
        "    return total\n"
    )
    return prog


def test_regression_constant_cost_replacement_is_applied(tmp_path):
    # slope 0.0 was read as a missing slope ("or 9"): the O(1) closed form was
    # "not measurably faster" than the O(n^2) scan and never spliced in
    prog = _triangular_program(tmp_path)
    report = acl.analyze_program(str(prog), prog.read_text(), opts())
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == "tri_pairs"
    assert dyn["replacement"]["growth"]["label"] == "~1"
    assert "rewrite_skipped" not in dyn


def test_run_identifies_and_rewrites_a_triangular_loop(tmp_path):
    prog = _triangular_program(tmp_path)
    out = tmp_path / "fast.py"
    report = acl.analyze_program(str(prog), prog.read_text(), opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == "tri_pairs"
    rewrite = report["rewrites"][0]
    assert rewrite["verified"] and rewrite["applied"]
    assert rewrite["growth"]["label"] == "~1"
    namespace = acl.load_target(str(out), out.read_text())
    assert namespace["count_pairs"](7) == 28  # 7 + 6 + ... + 1
    assert namespace["count_pairs"](0) == 0
    assert namespace["count_pairs"](-2) == 0  # the loops never ran
