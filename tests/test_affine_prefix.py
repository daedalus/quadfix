"""Tests for affine_prefix: one carried anchor instead of a refit per prefix."""

from __future__ import annotations

import argparse
from fractions import Fraction

import pytest

import quadfix.acl as acl

SPEC = "affine_prefix"
SURFACE = (
    "def prefix_end(xs, ys):\n"
    "    points = list(zip(xs, ys))\n"
    "    end = -1\n"
    "    for k in range(len(points)):\n"
    "        x0, y0 = points[0]\n"
    "        dx = dy = None\n"
    "        ok = True\n"
    "        for x, y in points[: k + 1]:\n"
    "            if dx is None:\n"
    "                if x != x0:\n"
    "                    dx, dy = x - x0, y - y0\n"
    "                elif y != y0:\n"
    "                    ok = False\n"
    "                    break\n"
    "            elif dx * (y - y0) != dy * (x - x0):\n"
    "                ok = False\n"
    "                break\n"
    "        if not ok:\n"
    "            break\n"
    "        end = k\n"
    "    return end\n"
)


def reference(xs, ys):
    """Fraction slope carried by hand, independent of the oracle (Rule 27)."""
    points = list(zip(xs, ys, strict=False))
    end = -1
    a = b = None
    for k, (x, y) in enumerate(points):
        if a is None:
            if k and x != points[0][0]:
                a = Fraction(y - points[0][1], x - points[0][0])
                b = points[0][1] - a * points[0][0]
            elif k and y != points[0][1]:
                break
        elif a * x + b != y:
            break
        end = k
    return end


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
    ([], [], -1),  # empty
    ([0], [0], 0),  # one point
    ([0, 1], [0, 1], 1),  # two points always fit
    ([0, 1, 2], [0, 1, 3], 1),  # the third leaves y = x
    ([0, 0, 1], [0, 1, 2], 0),  # same x, different y: not affine
    ([0, 0, 0], [5, 5, 5], 2),  # the same point repeated
    ([0, 1, 2], [4, 4, 4], 2),  # horizontal line
    ([1, 0, 2], [1, 0, 2], 2),  # y = x, x not monotone
    ([0, 1, 2], [0, 2], 1),  # zip stops at the shorter list
    ([0, 1, 2], [1, 3, 5], 2),  # y = 2x + 1
]


@pytest.mark.parametrize("xs, ys, want", HAND)
def test_values_by_hand(xs, ys, want):
    assert acl.SPECS[SPEC].oracle(xs, ys) == want
    assert reference(xs, ys) == want
    assert lib("ap_anchor")(xs, ys) == want


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "args",
    [
        ([], []),
        ([], [1]),
        ([1], []),
        ([0, 0], [0, 0]),
        ([0, 0], [0, 1]),
        ([0, 0, 0], [0, 1, 2]),
        ([-1, -1, -2], [-1, 2, 2]),
        ([1, True], [1, 1]),  # 1 == True
        ([5, 5], [7]),  # ys shorter
    ],
)
def test_edge_cases_match_oracle(args):
    expected = acl.SPECS[SPEC].oracle(*acl.copy_args(args))
    for name in impls(False):
        assert acl.run_safe(lib(name), args) == ("ok", expected), name


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoys_fail_on_their_counterexample():
    # equal x with a different y is skipped instead of stopping the prefix
    assert lib("ap_skipx_decoy")([0, 0, 1], [0, 1, 1]) == 2
    assert acl.SPECS[SPEC].oracle([0, 0, 1], [0, 1, 1]) == 0
    # integer-quotiented slopes: 1//2 and 2//3 both round to 0
    assert lib("ap_floorslope_decoy")([0, 2, 3], [0, 1, 2]) == 2
    assert acl.SPECS[SPEC].oracle([0, 2, 3], [0, 1, 2]) == 1


# -- growth: the refit rescans every prefix, the anchor scans once ----------
def test_growth_slow_costs_more_and_grows_faster():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("ap_refit"), spec, [50, 100, 200])
    fast = acl.measure_growth(lib("ap_anchor"), spec, [50, 100, 200])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope


# -- wiring: --run identifies the surface form and ranks the anchor impl -----
def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library ap_anchor"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["prefix_end"]([0, 1, 2], [0, 1, 3]) == 1
