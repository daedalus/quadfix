"""Tests for largest_idempotent: the largest a < n with a^2 == a (mod n) from n's factorization."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "largest_idempotent"
SURFACE = (
    "def largest_idem(n):\n"
    "    for a in range(n - 1, 0, -1):\n"
    "        if pow(a, 2, n) == a:\n"
    "            return a\n"
    "    return 0\n"
)


def reference(n):
    """Every residue squared by multiplication (Rule 27: no pow, no factoring)."""
    return max((a for a in range(n) if a * a % n == a), default=0) if n > 0 else 0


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
    (0, 0),
    (1, 0),  # only a = 0
    (2, 1),
    (6, 4),  # idempotents 0, 1, 3, 4
    (10, 6),  # 36 = 3 * 10 + 6
    (12, 9),  # 81 = 6 * 12 + 9
    (2048, 1),  # a prime power: only 0 and 1 (factored path)
    (2050, 1600),  # 2 * 5^2 * 41: 1600 == 0 mod 2 and 25, 1 mod 41
]


@pytest.mark.parametrize("n, want", HAND)
def test_values_by_hand(n, want):
    assert reference(n) == want
    assert acl.SPECS[SPEC].oracle(n) == want
    for name in impls(False):
        assert lib(name)(n) == want, name


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("n", [-7, -1, 0, 1, True, False, 2047, 2048, 2**12 + 1, 3**7])
def test_edge_cases_match_the_scan(n):
    # bool is outside the spec: the replacement answers as the scan does
    expected = acl.run_safe(lib("idem_scan"), (n,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == expected, name


def test_non_int_raises_like_the_reference():
    for name in impls(False):
        for bad in (6.0, 4096.0, "6"):
            assert acl.run_safe(lib(name), (bad,)) == acl.run_safe(lib("idem_scan"), (bad,))


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoys_fail_on_their_counterexample():
    # a = 1 ignored: a prime power has no other nonzero idempotent
    assert reference(2) == 1
    assert lib("idem_trivial_decoy")(2) == 0
    # the CRT inverse dropped: 2 == 2 (mod 3) is no idempotent component; 5^2 == 1 (mod 6)
    assert reference(6) == 4
    assert lib("idem_noinverse_decoy")(6) == 5


# -- adversarial: every n past the cutover, many-prime n, d(d+1) shapes ------
def test_adversarial_every_n_around_the_cutover():
    fast = lib("idem_crt")
    for n in range(-3, 5000):
        assert fast(n) == reference(n), n


@pytest.mark.parametrize(
    "n", [30030, 2 * 30030, 510510, 2**20, 3**12, 997 * 991, 2210 * 2211, 4095 * 4096 // 2]
)
def test_adversarial_many_factors_and_near_sqrt(n):
    # the scan's answer near sqrt(n) (d(d+1) shapes) or n - 1 (prime powers)
    assert lib("idem_crt")(n) == lib("idem_scan")(n), n


# -- growth: the scan over a prime against the budget scan + trial division --
def test_growth_slow_costs_more_and_grows_faster():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("idem_scan"), spec, [50, 100, 200])
    fast = acl.measure_growth(lib("idem_crt"), spec, [50, 100, 200])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope


# -- wiring: --run identifies the surface form and ranks the CRT replacement --
def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library idem_crt"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["largest_idem"](2050) == 1600
