"""Tests for the Rosetta Code ports: van_eck (Van Eck's sequence)."""

from __future__ import annotations

import argparse

import pytest
from timing import race

import quadfix.acl as acl

SPEC = "van_eck"
SLOW = "vaneck_scan"
FAST = "vaneck_last"
# decoy -> (minimal counterexample n, wrong terms, right terms)
DECOYS = {
    "vaneck_first_decoy": (5, [0, 0, 1, 0, 3], [0, 0, 1, 0, 2]),
    "vaneck_shift_decoy": (3, [0, 0, 0], [0, 0, 1]),
}
# A181391: first ten terms, and 991..1000 as printed on the Rosetta page.
FIRST_TEN = [0, 0, 1, 0, 2, 0, 2, 2, 1, 6]
TERMS_991_1000 = [4, 7, 30, 25, 67, 225, 488, 0, 10, 136]


def source(name):
    return next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)


def lib(name):
    return acl.load(source(name), f"test:{name}")


def opts(**kw):
    base = dict(
        function=None,
        run=True,
        rewrite=None,
        input_gen=None,
        sizes=[50, 100, 200],
        time_sizes=[200, 400, 800],
        budget=3_000_000,
    )
    base.update(kw)
    return argparse.Namespace(**base)


# -- control first: the oracle against itself must pass (Rule 19) -----------
def test_oracle_passes_its_own_spec():
    cex, checked = acl.SPECS[SPEC].verify(acl.SPECS[SPEC].oracle)
    assert cex is None and checked >= 1


@pytest.mark.parametrize("name", [SLOW, FAST])
def test_implementations_pass(name):
    assert acl.SPECS[SPEC].verify(lib(name))[0] is None


# -- falsification: each decoy fails its spec, on its minimal input ------------
@pytest.mark.parametrize("name", DECOYS)
def test_decoys_fail_on_their_counterexample(name):
    n, wrong, right = DECOYS[name]
    assert acl.SPECS[SPEC].oracle(n) == right
    assert lib(name)(n) == wrong
    assert acl.SPECS[SPEC].verify(lib(name))[0] is not None


# -- values by hand ------------------------------------------------------------
@pytest.mark.parametrize(
    "n, expected",
    [
        (-1, []),
        (0, []),
        (1, [0]),
        (2, [0, 0]),
        (3, [0, 0, 1]),  # the zero last occurred one step back
        (4, [0, 0, 1, 0]),
        (5, [0, 0, 1, 0, 2]),  # the zero last occurred two steps back
        (7, [0, 0, 1, 0, 2, 0, 2]),
        (10, FIRST_TEN),
    ],
)
def test_values_by_hand(n, expected):
    assert acl.SPECS[SPEC].oracle(n) == expected
    assert lib(SLOW)(n) == expected
    assert lib(FAST)(n) == expected


def test_rosetta_terms_991_to_1000():
    # the task's second display: terms 991..1000 of A181391
    assert lib(FAST)(1000)[-10:] == TERMS_991_1000
    assert acl.SPECS[SPEC].oracle(1000)[-10:] == TERMS_991_1000  # control


# -- edge cases (Rule 29) -------------------------------------------------------
@pytest.mark.parametrize("n", [0, -7, 1, 2, True, 2.5, float("nan")])
def test_edge_cases_match_oracle(n):
    expected = acl.run_safe(acl.SPECS[SPEC].oracle, (n,))
    for name in (SLOW, FAST):
        assert acl.run_safe(lib(name), (n,)) == expected, (name, n)


# -- adversarial: long runs agree term for term ---------------------------------
@pytest.mark.parametrize("n", [1, 2, 3, 10, 65, 300])
def test_adversarial_lengths(n):
    expected = lib(SLOW)(n)
    assert lib(FAST)(n) == expected
    assert all(type(x) is int and x >= 0 for x in expected)


# -- wiring: --run identifies the slow form and rewrites it ------------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    src = source(SLOW).replace(SLOW, "mine")
    report = acl.analyze_program("t.py", src, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == f"library {FAST}"

    namespace = {}
    exec(out.read_text(), namespace)  # noqa: S102 - the tool's own rewrite
    slow = lib(SLOW)
    for args in acl.SPECS[SPEC].worst(40, None):
        assert namespace["mine"](*args) == slow(*args)


def test_replacement_is_faster_on_a_long_sequence():
    slow, fast = lib(SLOW), lib(FAST)
    expected, got, t_slow, t_fast = race(lambda: slow(800), lambda: fast(800))
    assert got == expected
    assert t_fast < t_slow
