"""Tests for benjamini_hochberg: one backward minimum instead of a suffix rescan."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "benjamini_hochberg"
SURFACE = (
    "def qvalues(p):\n"
    "    m = len(p)\n"
    "    order = sorted(range(m), key=lambda i: p[i])\n"
    "    q = [0.0] * m\n"
    "    for r in range(m):\n"
    "        best = 1.0\n"
    "        for k in range(r, m):\n"
    "            term = p[order[k]] * m / (k + 1)\n"
    "            if term < best:\n"
    "                best = term\n"
    "        q[order[r]] = best\n"
    "    return q\n"
)


def reference(p):
    """Suffix minimum over the sorted values, independent of the oracle (Rule 27)."""
    m = len(p)
    ranked = sorted(p)
    out = []
    for pi in p:
        terms = [ranked[k] * m / (k + 1) for k in range(m) if ranked[k] >= pi]
        out.append(min([1.0] + terms))
    return out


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
    ([], []),
    ([0.5], [0.5]),
    ([0.01, 0.04, 0.03], [0.03, 0.04, 0.04]),  # the top term carries back
    ([0.02, 0.03], [0.03, 0.03]),  # 2 * 0.02 > 2 * 0.03 / 2
    ([0.5, 0.01], [0.5, 0.02]),
    ([1.0, 1.0], [1.0, 1.0]),
    ([0.25, 0.25, 0.25, 0.25], [0.25, 0.25, 0.25, 0.25]),  # all tied: rank 4 wins
]


@pytest.mark.parametrize("p, want", HAND)
def test_values_by_hand(p, want):
    assert acl.SPECS[SPEC].oracle(p) == want
    assert reference(p) == want
    assert lib("bh_suffix_min")(p) == want


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("p", [[0.0], [1.0], [0.0, 0.0], [1.0, 0.0], [0.1] * 7])
def test_edge_cases_match_oracle(p):
    expected = acl.SPECS[SPEC].oracle(*acl.copy_args((p,)))
    for name in impls(False):
        assert acl.run_safe(lib(name), (p,)) == ("ok", expected), name


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoys_fail_on_their_counterexample():
    # no minimum carried down: q is not monotone
    assert lib("bh_nopropagate_decoy")([0.02, 0.03]) == [0.04, 0.03]
    assert acl.SPECS[SPEC].oracle([0.02, 0.03]) == [0.03, 0.03]
    # monotone in input order, not p order
    assert lib("bh_nosort_decoy")([0.5, 0.01]) == [0.01, 0.01]
    assert acl.SPECS[SPEC].oracle([0.5, 0.01]) == [0.5, 0.02]


# -- growth: the suffix rescan is quadratic, the backward pass is not ------
def test_growth_slow_costs_more_and_grows_faster():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("bh_rescan"), spec, [50, 100, 200])
    fast = acl.measure_growth(lib("bh_suffix_min"), spec, [50, 100, 200])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope


# -- wiring: --run identifies the surface form and ranks the sweep --------
def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library bh_suffix_min"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["qvalues"]([0.01, 0.04, 0.03]) == [0.03, 0.04, 0.04]
