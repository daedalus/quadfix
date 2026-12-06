"""Tests for the convolution problems: the windowed sum f(n - m) * g(m) and its difference."""

from __future__ import annotations

import pytest

import quadfix.acl as acl

CONV = "convolution"
DELTA = "convolution_delta"

# Surface forms the analyzer must recognize. The folded form pairs m with -m
# and guards M < 0; it makes the same 2M + 1 calls as the sum, so it ties the
# library impl (a tie is decided by timing noise: test form only). The split
# delta is two convolutions: same O(M), about 1.3x the work of the fused loop.
FOLDED_GUARDED = """def convolution(n, M, f, g):
    if M < 0:
        return 0

    result = f(n) * g(0)

    for m in range(1, M + 1):
        result += f(n - m) * g(m) + f(n + m) * g(-m)

    return result
"""

SPLIT_DELTA = """def convolution_delta(n, M, f, g):
    upper = sum(f(n + 1 - m) * g(m) for m in range(-M, M + 1))
    lower = sum(f(n - m) * g(m) for m in range(-M, M + 1))

    return upper - lower
"""


def lib(name):
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)
    return acl.load(src, f"test:{name}")


def impls(spec, decoy):
    return [n for n, s, d, _src in acl.LIBRARY_SOURCES if s == spec and d == decoy]


def user(source, name):
    ns: dict = {}
    exec(source, ns)  # noqa: S102
    return ns[name]


# -- control first: the oracle against itself must pass (Rule 19) -----------
@pytest.mark.parametrize("spec", [CONV, DELTA])
def test_oracle_passes_its_own_spec(spec):
    cex, checked = acl.SPECS[spec].verify(acl.SPECS[spec].oracle)
    assert cex is None and checked >= 1


@pytest.mark.parametrize("spec", [CONV, DELTA])
def test_library_passes_and_decoys_fail(spec):
    assert impls(spec, False) and impls(spec, True)
    for name in impls(spec, False):
        assert acl.SPECS[spec].verify(lib(name))[0] is None, name
    for name in impls(spec, True):
        assert acl.SPECS[spec].verify(lib(name))[0] is not None, name


@pytest.mark.parametrize("spec", [CONV, DELTA])
def test_every_spec_has_a_library_version(spec):
    acl._REPLACEMENTS.pop(spec, None)
    assert acl.replacement_for(spec)[1] == f"library {impls(spec, False)[0]}"


# -- oracle by hand, from the definition (Rule 27) --------------------------
def test_conv_oracle_values_by_hand():
    ident = acl.conv_ramp  # f(k) = k, g(k) = k + 1
    # n = 2, M = 1: m = -1, 0, 1 -> f(3) g(-1) + f(2) g(0) + f(1) g(1) = 0 + 2 + 2
    assert acl.oracle_convolution(2, 1, ident, acl.conv_shift) == 4
    assert acl.oracle_convolution(5, 0, ident, acl.conv_shift) == 5  # only m = 0: f(5) g(0)
    assert acl.oracle_convolution(5, -1, ident, acl.conv_shift) == 0  # empty window


def test_delta_oracle_values_by_hand():
    # f(k) = k: f(n + 1 - m) - f(n - m) = 1, so the delta is the sum of g over the window
    # g(k) = k + 1 over m = -1, 0, 1 -> 0 + 1 + 2
    assert acl.oracle_convolution_delta(7, 1, acl.conv_ramp, acl.conv_shift) == 3
    assert acl.oracle_convolution_delta(7, -2, acl.conv_ramp, acl.conv_shift) == 0


# -- decoys: the minimal counterexample each one is kept for ------------------
def test_unguarded_fold_fails_on_a_negative_window():
    # M = -1: the range is empty, but the fold still adds f(n) g(0); n = 0 hides it (f(0) = 0)
    args = (1, -1, acl.conv_ramp, acl.conv_shift)
    assert acl.run_safe(lib("convolution_folded_decoy"), args) == ("ok", 1)  # f(1) g(0)
    assert acl.oracle_convolution(*args) == 0  # control


def test_short_window_delta_fails_on_the_last_term():
    # range(-M, M) drops m = M: at M = 0 the window is empty, the delta is 0 not g(0)
    args = (1, 0, acl.conv_ramp, acl.conv_shift)
    assert acl.run_safe(lib("convolution_delta_short_decoy"), args) == ("ok", 0)
    assert acl.oracle_convolution_delta(*args) == 1  # control: f(2 - 0) - f(1 - 0) = 1, g(0) = 1


# -- the identity the fused delta rests on: conv(n + 1) - conv(n) -------------
@pytest.mark.parametrize("n", [-3, 0, 4])
@pytest.mark.parametrize("m", [-1, 0, 1, 5])
@pytest.mark.parametrize("f", acl.CONV_F, ids=lambda fn: fn.__name__)
def test_delta_is_the_difference_of_two_convolutions(n, m, f):
    for g in acl.CONV_G:
        want = acl.oracle_convolution(n + 1, m, f, g) - acl.oracle_convolution(n, m, f, g)
        assert acl.oracle_convolution_delta(n, m, f, g) == want


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "args",
    [
        (0, 0, acl.conv_ramp, acl.conv_shift),  # a window of one term
        (0, -1, acl.conv_ramp, acl.conv_shift),  # empty
        (0, -9, acl.conv_ramp, acl.conv_shift),  # very negative M
        (-4, 3, acl.conv_signed, acl.conv_square),  # negative n, negative values
        (True, 1, acl.conv_ramp, acl.conv_shift),  # a bool n: 1 == True
        (2, True, acl.conv_ramp, acl.conv_shift),  # a bool M
        (3, 2, lambda k: 0, acl.conv_shift),  # f all zero
        (3, 2, acl.conv_ramp, lambda k: 0),  # g all zero
    ],
    ids=lambda v: str(v)[:28],
)
def test_edge_cases_match_the_oracle(args):
    for name in impls(CONV, False):
        assert acl.run_safe(lib(name), args) == acl.run_safe(acl.SPECS[CONV].oracle, args), name
    guarded = user(FOLDED_GUARDED, "convolution")
    assert acl.run_safe(guarded, args) == acl.run_safe(acl.SPECS[CONV].oracle, args)
    for name in impls(DELTA, False):
        assert acl.run_safe(lib(name), args) == acl.run_safe(acl.SPECS[DELTA].oracle, args), name
    split = user(SPLIT_DELTA, "convolution_delta")
    assert acl.run_safe(split, args) == acl.run_safe(acl.SPECS[DELTA].oracle, args)


def test_a_callable_that_raises_raises_in_every_shape():
    def boom(k):
        raise ValueError(k)

    args = (0, 1, boom, acl.conv_shift)
    expected = acl.run_safe(acl.SPECS[CONV].oracle, args)
    assert expected[0] != "ok"
    for fn in (lib(n) for n in impls(CONV, False)):
        assert acl.run_safe(fn, args) == expected


# -- surface forms the analyzer must accept -----------------------------------
def test_surface_forms_pass_the_spec():
    assert acl.SPECS[CONV].verify(user(FOLDED_GUARDED, "convolution"))[0] is None
    assert acl.SPECS[DELTA].verify(user(SPLIT_DELTA, "convolution_delta"))[0] is None


# -- growth: both are linear in M, in lines and on the clock --------------------
@pytest.mark.parametrize("spec", [CONV, DELTA])
def test_library_measures_linear(spec):
    g = acl.measure_growth(lib(impls(spec, False)[0]), acl.SPECS[spec], [50, 100, 200])
    assert g.label == "~n"


# -- same behaviour, same signature ---------------------------------------------
def test_conv_shapes_share_a_signature():
    folded = user(FOLDED_GUARDED, "convolution")
    sigs = {acl.behaviour_signature(fn) for fn in (lib(impls(CONV, False)[0]), folded)}
    assert len(sigs) == 1
    assert acl.behaviour_signature(lib("convolution_folded_decoy")) not in sigs


# -- wiring: --run identifies it -------------------------------------------------
@pytest.mark.parametrize(
    "spec, source",
    [(CONV, FOLDED_GUARDED), (DELTA, SPLIT_DELTA)],
    ids=[CONV, DELTA],
)
def test_run_identifies_the_surface_form(spec, source):
    import argparse

    opts = argparse.Namespace(
        function=None,
        run=True,
        rewrite=None,
        input_gen=None,
        sizes=[50, 100, 200],
        time_sizes=[500, 1000, 2000, 4000],
        budget=3_000_000,
    )
    report = acl.analyze_program("t.py", source, opts)
    entry = next(f for f in report["functions"] if f["dynamic"]["identified_as"] == spec)
    assert entry["dynamic"]["growth"]["label"] == "~n"
