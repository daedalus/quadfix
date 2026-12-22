"""Tests for tools/tree_pipeline/crosscheck.py: no library impl grows like n^2
in counted lines while AIR reports a linear bound without a caveat."""

from __future__ import annotations

import importlib.util
from pathlib import Path

import pytest

import quadfix.acl as acl
from quadfix.specs import Spec

ROOT = Path(__file__).resolve().parents[1]
_SPEC = importlib.util.spec_from_file_location(
    "tree_crosscheck", ROOT / "tools" / "tree_pipeline" / "crosscheck.py"
)
crosscheck = importlib.util.module_from_spec(_SPEC)
_SPEC.loader.exec_module(crosscheck)

# impl -> why its silent verdict is not an AIR gap
KNOWN_SILENT = {
    "discrete_log_scan": "linear in p, and the worst-case p grows like n^2",
}


def toy_spec() -> Spec:
    """Any function of one list; worst case n items."""
    return Spec(
        "toy", 1, "toy", len, lambda: [], lambda rng: [], lambda n, rng: [(list(range(n)),)]
    )


NESTED = (
    "def f(a):\n    t = 0\n    for x in a:\n        for y in a:\n            t += 1\n    return t"
)
LINEAR = "def f(a):\n    t = 0\n    for x in a:\n        t += 1\n    return t"
RECURSIVE = (
    "def f(a, k=0):\n    for x in a:\n        pass\n    return f(a, k + 1) if k < len(a) else 0"
)


# ---- control first (Rule 19): the check can fail, and agrees with a right bound ----
def test_control_a_bound_too_low_is_silent():
    slope = crosscheck.crosscheck("f", NESTED, toy_spec())["slope"]
    assert crosscheck.verdict("O(n)", slope, []) == "silent"


@pytest.mark.parametrize("src", [NESTED, LINEAR])
def test_control_right_bounds_agree(src):
    assert crosscheck.crosscheck("f", src, toy_spec())["verdict"] == "agree"


def test_recursion_is_caveated_not_silent():
    assert crosscheck.crosscheck("f", RECURSIVE, toy_spec())["verdict"] == "caveated"


def test_unrelated_caveats_do_not_excuse_a_low_bound():
    assert crosscheck.verdict("O(n)", 2.0, ["heap operations cost O(log n) each"]) == "silent"


def test_adversarial_endless_impl_is_unmeasured():
    src = "def f(a):\n    while True:\n        pass"
    assert crosscheck.crosscheck("f", src, toy_spec(), budget=1_000)["verdict"] == "unmeasured"


# ---- the library ----------------------------------------------------------------------
@pytest.mark.parametrize(
    "spec_name", sorted({s for _n, s, d, _src in acl.LIBRARY_SOURCES if not d})
)
def test_library_bounds_are_never_silently_low(spec_name):
    silent = [
        row
        for name, s, decoy, src in acl.LIBRARY_SOURCES
        if s == spec_name and not decoy
        for row in [crosscheck.crosscheck(name, src, acl.SPECS[spec_name])]
        if row["verdict"] == "silent" and name not in KNOWN_SILENT
    ]
    assert not silent, f"quadratic in counted lines, bound says linear: {silent}"
