"""Tests for the Rosetta Code port: modular_inverse."""

from __future__ import annotations

import argparse

import pytest
from timing import race

import quadfix.acl as acl

SPEC = "modular_inverse"
SLOW = "modinv_scan"
FAST = "modinv_egcd"
# decoy -> (counterexample args, wrong value, right value)
DECOYS = {
    # Fermat's a^(m-2) is the inverse only for prime m
    "modinv_fermat_decoy": ((3, 10), 1, 7),
    # the Bezout coefficient returned without checking gcd(a, m) == 1
    "modinv_nogcd_decoy": ((2, 4), 1, None),
}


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


# -- falsification: each decoy fails its spec, on its counterexample ----------
@pytest.mark.parametrize("name", DECOYS)
def test_decoys_fail_on_their_counterexample(name):
    args, wrong, right = DECOYS[name]
    assert acl.SPECS[SPEC].oracle(*args) == right
    assert lib(name)(*args) == wrong
    assert acl.SPECS[SPEC].verify(lib(name))[0] is not None


# -- values by hand ------------------------------------------------------------
@pytest.mark.parametrize(
    "a, m, expected",
    [
        (3, 10, 7),  # 3 * 7 = 21 = 1 (mod 10)
        (-1, 5, 4),  # -4 = 1 (mod 5)
        (5, 6, 5),  # 25 = 1 (mod 6)
        (0, 1, 0),  # every residue is 0 mod 1, 0 is the smallest
        (7, 1, 0),
        (0, 2, None),  # 0 * x is never 1 (mod 2)
        (2, 4, None),  # gcd 2
        (4, 8, None),
        (6, 9, None),  # gcd 3
        (1, 1, 0),
    ],
)
def test_values_by_hand(a, m, expected):
    assert acl.SPECS[SPEC].oracle(a, m) == expected
    assert lib(SLOW)(a, m) == expected
    assert lib(FAST)(a, m) == expected


# -- edge cases (Rule 29) -------------------------------------------------------
@pytest.mark.parametrize(
    "args",
    [(0, 0), (1, 0), (5, -3), (True, 2), (2, True), (2.5, 5), (2, 5.0), (float("nan"), 3)],
)
def test_edge_cases_match_oracle(args):
    expected = acl.run_safe(acl.SPECS[SPEC].oracle, args)
    for name in (SLOW, FAST):
        assert acl.run_safe(lib(name), args) == expected, (name, args)


# -- adversarial: every (a, m) pair of small moduli agrees ------------------------
@pytest.mark.parametrize("m", [1, 2, 3, 7, 10, 16, 97])
def test_every_residue_agrees(m):
    slow, fast = lib(SLOW), lib(FAST)
    for a in range(-m, m + 1):
        assert fast(a, m) == slow(a, m), (a, m)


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


def test_replacement_is_faster_on_a_large_modulus():
    slow, fast = lib(SLOW), lib(FAST)
    expected, got, t_slow, t_fast = race(lambda: slow(2999, 3000), lambda: fast(2999, 3000))
    assert got == expected
    assert t_fast < t_slow
