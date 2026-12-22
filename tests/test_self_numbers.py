"""Tests for the Rosetta Code port: self_numbers (A003052)."""

from __future__ import annotations

import argparse

import pytest
from timing import race

import quadfix.acl as acl

SPEC = "self_numbers"
SLOW = "self_scan"
FAST = "self_sieve"
# decoy -> (minimal counterexample n, wrong list, right list)
DECOYS = {
    "self_lastdigit_decoy": (11, [1, 3, 5, 7, 9, 11], [1, 3, 5, 7, 9]),
    "self_inverse_decoy": (2, [1, 2], [1]),
}
# A003052: the self numbers below 100
BELOW_100 = [1, 3, 5, 7, 9, 20, 31, 42, 53, 64, 75, 86, 97]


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
        (1, [1]),  # no j < 1 generates it
        (2, [1]),  # 2 = 1 + 1
        (9, [1, 3, 5, 7, 9]),
        (10, [1, 3, 5, 7, 9]),  # 10 = 5 + 5
        (20, [1, 3, 5, 7, 9, 20]),  # 20 is self: no j + digitsum(j) = 20
        (100, BELOW_100),
    ],
)
def test_values_by_hand(n, expected):
    assert acl.SPECS[SPEC].oracle(n) == expected
    assert lib(SLOW)(n) == expected
    assert lib(FAST)(n) == expected


# -- edge cases (Rule 29) -------------------------------------------------------
@pytest.mark.parametrize("n", [0, -7, 1, 2, True, False, 1.5, float("nan")])
def test_edge_cases_match_oracle(n):
    expected = acl.run_safe(acl.SPECS[SPEC].oracle, (n,))
    for name in (SLOW, FAST):
        assert acl.run_safe(lib(name), (n,)) == expected, (name, n)


# -- adversarial: long runs agree item for item ---------------------------------
@pytest.mark.parametrize("n", [1, 2, 3, 10, 65, 300])
def test_adversarial_lengths(n):
    expected = lib(SLOW)(n)
    assert lib(FAST)(n) == expected
    assert expected == sorted(set(expected))


# -- wiring: --run identifies the slow form and rewrites it ------------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    src = source(SLOW).replace(SLOW, "mine")
    # the quadratic reference needs a larger line budget to pass every case
    report = acl.analyze_program("t.py", src, opts(rewrite=str(out), budget=30_000_000))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == f"library {FAST}"

    namespace = {}
    exec(out.read_text(), namespace)  # noqa: S102 - the tool's own rewrite
    slow = lib(SLOW)
    for args in acl.SPECS[SPEC].worst(40, None):
        assert namespace["mine"](*args) == slow(*args)


def test_replacement_is_faster_on_a_long_input():
    slow, fast = lib(SLOW), lib(FAST)
    expected, got, t_slow, t_fast = race(lambda: slow(500), lambda: fast(500))
    assert got == expected
    assert t_fast < t_slow
