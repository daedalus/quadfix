"""Tests for first_true: binary search over a monotone predicate instead of a scan."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "first_true"
SOURCE = (
    "def find(lo, hi, pred):\n"
    "    x = lo\n"
    "    while x <= hi:\n"
    "        if pred(x):\n"
    "            return x\n"
    "        x += 1\n"
    "    return None\n"
)


def reference(lo, hi, predicate):
    """Linear scan is the definition; the spec wants the smallest true argument."""
    for x in range(lo, hi + 1):
        if predicate(x):
            return x
    return None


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
        time_sizes=[500, 1000, 2000],
        budget=3_000_000,
    )
    base.update(kw)
    return argparse.Namespace(**base)


def ge(t):
    return lambda x: x >= t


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


HAND = [
    (0, -1, ge(0), None),  # empty range
    (3, 2, ge(0), None),  # empty range
    (0, 10, ge(0), 0),  # first element
    (0, 10, ge(10), 10),  # last element
    (0, 10, ge(11), None),  # none
    (0, 10, lambda x: True, 0),
    (0, 10, lambda x: False, None),
    (-5, 5, ge(0), 0),  # negative lower bound
    (-5, -2, ge(-3), -3),
    (7, 7, ge(7), 7),  # one element, true
    (7, 7, ge(8), None),  # one element, false
]


@pytest.mark.parametrize("lo, hi, predicate, want", HAND)
def test_values_by_hand(lo, hi, predicate, want):
    assert acl.SPECS[SPEC].oracle(lo, hi, predicate) == want
    assert reference(lo, hi, predicate) == want
    for name in impls(False):
        assert lib(name)(lo, hi, predicate) == want, name


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "lo, hi, threshold",
    [
        (0, 0, -1),
        (0, 0, 0),
        (0, 0, 1),
        (-10, 10, -10),
        (-10, 10, 10),
        (-10, 10, 0),
        (5, 4, 5),
        (0, 100, 50),
        (0, 100, 101),
        (-100, -50, -75),
    ],
)
def test_edge_cases_match_oracle(lo, hi, threshold):
    predicate = ge(threshold)
    expected = acl.SPECS[SPEC].oracle(lo, hi, predicate)
    for name in impls(False):
        assert acl.run_safe(lib(name), (lo, hi, predicate)) == ("ok", expected), name


# -- falsification: each decoy is kept for a minimal counterexample ----------
@pytest.mark.parametrize(
    "decoy, lo, hi, threshold",
    [
        ("first_true_last_decoy", 0, 5, 2),  # returns 5, not 2
        ("first_true_exclusive_decoy", 0, 3, 3),  # misses the upper end
        ("first_true_exclusive_decoy", 0, 0, 0),  # singleton missed
    ],
)
def test_decoys_fail_on_their_counterexample(decoy, lo, hi, threshold):
    predicate = ge(threshold)
    assert lib(decoy)(lo, hi, predicate) != acl.SPECS[SPEC].oracle(lo, hi, predicate)


# -- adversarial: monotone predicates over long ranges -----------------------
@pytest.mark.parametrize("n", [2, 3, 10, 1000])
def test_adversarial_monotone_predicates(n):
    for threshold in (-1, 0, 1, n // 2, n, n + 1):
        predicate = ge(threshold)
        expected = reference(0, n, predicate)
        for name in impls(False):
            assert lib(name)(0, n, predicate) == expected, (name, n, threshold)


# -- growth: the scan is linear in calls, binary search is logarithmic --------
def test_growth_slow_linear_fast_logarithmic():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("first_true_scan"), spec, [50, 100, 200, 400])
    fast = acl.measure_growth(lib("first_true_bisect"), spec, [50, 100, 200, 400])
    assert slow.slope > 0.8, slow
    assert fast.slope < 0.5, fast


# -- wiring: --run identifies it, measures it, rewrites it --------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"].startswith("library first_true_bisect")
    assert out.exists()
    ns: dict = {}
    exec(compile(out.read_text(), "fast.py", "exec"), ns)  # noqa: S102
    assert ns["find"](0, 10, ge(5)) == 5
    assert ns["find"](0, 10, ge(11)) is None
    assert ns["find"](5, 4, ge(0)) is None


# -- --prove: a callable argument is outside the prover -----------------------
def test_prove_reports_unsupported_not_vacuous():
    pytest.importorskip("z3")
    domain = acl.SPECS[SPEC].proof_domain
    slow = lib("first_true_scan")
    assert acl.prove_equivalent(slow, lib("first_true_bisect"), domain, 3).status == "unsupported"
