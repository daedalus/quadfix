"""Tests for tetration_mod: the exact tower against the phi tower."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "tetration_mod"
SURFACE = (
    "def tower_mod(a, k, m):\n"
    "    if k == 0:\n"
    "        return 1 % m\n"
    "    t = a\n"
    "    for _ in range(k - 1):\n"
    "        t = a ** t\n"
    "    return t % m\n"
)
E188 = 95962097  # Euler 188: 1777 tetrated 1855 times, mod 10^8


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
    (2, 3, 3, 1),  # 2^2^2 = 16, 16 mod 3
    (2, 2, 2, 0),  # 2^2 = 4, 4 mod 2
    (0, 4, 5, 1),  # 0^0^0^0 = 1: the tower collapses to 0, 1, 0, 1
    (0, 5, 5, 0),
    (1, 7, 13, 1),
    (3, 3, 1000, 987),  # 3^27 = 7625597484987, mod 1000
    (5, 2, 7, 3),  # 5^5 = 3125, mod 7
]


@pytest.mark.parametrize("a, k, m, want", HAND)
def test_values_by_hand(a, k, m, want):
    assert acl.SPECS[SPEC].oracle(a, k, m) == want
    for name in impls(False):
        assert lib(name)(a, k, m) == want, name


def test_euler188_answer():
    # Euler 188: 1777 tetrated 1855 times, mod 10^8; only the phi tower
    # reaches it (the exact tower is incomputable)
    for name in impls(False):
        if name == "tm_phi":
            assert lib(name)(1777, 1855, 10**8) == E188


def test_p282_style_heights_terminate():
    # heights whose towers are incomputable: the phi chain stays bounded
    fast = lib("tm_phi")
    assert fast(2, 10, 10**6 + 3) == fast(2, 9, 10**6 + 3)
    assert fast(3, 100, 7625597484987) == fast(3, 9, 7625597484987)


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("a, k, m", [(2, 0, 1), (2, 0, 5), (2.0, 3, 5), (2, 3.0, 5), (2, 3, 5.0)])
def test_edge_cases_match_the_tower(a, k, m):
    # outside the spec: the replacement answers as the exact tower does
    expected = acl.run_safe(lib("tm_exact"), (a, k, m))
    for name in impls(False):
        assert acl.run_safe(lib(name), (a, k, m)) == expected, name


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoys_fail_on_their_counterexample():
    # the exponent reduced mod m: (2, 2, 2) gives 1, not 0; Euler 188's own
    # (2, 3, 3) gives 2, not 1
    assert lib("tm_exponent_decoy")(2, 2, 2) == 1
    assert lib("tm_exponent_decoy")(2, 3, 3) == 2
    assert acl.SPECS[SPEC].oracle(2, 2, 2) == 0
    # the +phi forgotten: (4, 3, 2) gives 1, not 0
    assert lib("tm_modphi_decoy")(4, 3, 2) == 1
    assert acl.SPECS[SPEC].oracle(4, 3, 2) == 0


# -- adversarial: the whole reachable tower domain against the oracle --------
def test_adversarial_the_reachable_domain():
    fast = lib("tm_phi")
    for a in range(6):
        for k in range(4):
            for m in range(1, 25):
                assert fast(a, k, m) == acl.SPECS[SPEC].oracle(a, k, m), (a, k, m)
    for k in range(4, 6):
        for m in range(1, 25):
            assert fast(2, k, m) == acl.SPECS[SPEC].oracle(2, k, m), (2, k, m)
    for a in (3, 4, 5):
        for m in range(1, 25):
            assert fast(a, 3, m) == acl.SPECS[SPEC].oracle(a, 3, m), (a, 3, m)


# -- growth: the tower hides in C, so the clock is the only measure ---------
def test_growth_slow_costs_more_and_grows_faster():
    spec = acl.SPECS[SPEC]
    slow = acl.time_growth(lib("tm_exact"), spec.worst, [250, 500, 1000])
    fast = acl.time_growth(lib("tm_phi"), spec.worst, [250, 500, 1000])
    assert slow["seconds"][-1] > fast["seconds"][-1]
    assert slow["slope"] is not None and slow["slope"] > (fast["slope"] or 0.0)


# -- wiring: --run identifies the surface form and ranks the phi tower ------
def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library tm_phi"
    assert [r["applied"] for r in report["rewrites"]] == [True]  # recursive: self-calls renamed
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["tower_mod"](2, 3, 3) == 1
    assert ns["tower_mod"](0, 4, 5) == 1
