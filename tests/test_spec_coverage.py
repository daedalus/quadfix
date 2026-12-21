"""Tests for tools/tree_pipeline/coverage.py: every line a spec's worst-case
inputs run in a library impl is also run by the spec's own cases, so the spec
verifier checks the code that runs on large input."""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path

import pytest

import quadfix.acl as acl
from quadfix.specs import Spec

ROOT = Path(__file__).resolve().parents[1]
_SPEC = importlib.util.spec_from_file_location(
    "tree_coverage", ROOT / "tools" / "tree_pipeline" / "coverage.py"
)
coverage = importlib.util.module_from_spec(_SPEC)
_SPEC.loader.exec_module(coverage)

GATE = 50  # the toy fast path's cutoff: above every toy case, below the worst size
GATED = f"""
def first_max(a):
    if len(a) < {GATE}:
        best = a[0]
        for x in a:
            if x > best:
                best = x
        return best
    return max(a)
"""
FAST_LINE = GATED.split("\n").index("    return max(a)") + 1


def toy_spec(cases_max: int) -> Spec:
    """max of a non-empty list; cases up to cases_max items, worst case n items."""
    return Spec(
        "toy_max",
        1,
        "largest item",
        max,
        lambda: ([list(range(k))] for k in range(1, 4)),
        lambda rng: [([rng.randint(0, 9) for _ in range(cases_max)],)],
        lambda n, rng: [(list(range(n)),)],
    )


# ---- control first (Rule 19): the check can fail, and passes on identical reach ----
def test_control_a_gated_fast_path_beyond_the_cases_is_hot():
    cov = coverage.impl_coverage("first_max", GATED, toy_spec(cases_max=5))
    assert cov["hot"] == [FAST_LINE]
    assert FAST_LINE in cov["missed"]


def test_control_cases_past_the_gate_leave_nothing_hot():
    cov = coverage.impl_coverage("first_max", GATED, toy_spec(cases_max=GATE))
    assert cov["hot"] == []


def test_lines_exclude_the_def_and_include_nested_functions():
    src = "def f(a):\n    def g(x):\n        return x + 1\n    return g(a)\n"
    cov = coverage.impl_coverage("f", src, toy_spec(cases_max=1))
    assert cov["lines"] == [2, 3, 4]


# ---- adversarial: impls that raise, loop forever or swallow exceptions --------------
@pytest.mark.parametrize(
    "src",
    [
        "def f(a):\n    raise ValueError\n",
        "def f(a):\n    while True:\n        pass\n",
        "def f(a):\n    while True:\n        try:\n            a.append(0)\n        except Exception:\n            pass\n",
    ],
)
def test_worst_runs_stop_on_errors_and_at_the_budget(src):
    # the case runs of the endless forms are what a budget cannot stop: worst only
    spec = toy_spec(cases_max=1)
    spec._exhaustive, spec._random = (lambda: []), (lambda rng: [])
    cov = coverage.impl_coverage("f", src, spec, budget=1_000)
    assert cov["hot"] == cov["lines"][: len(cov["hot"])] and cov["hot"]


def test_settrace_fallback_finds_the_same_lines(monkeypatch):
    # Python 3.11 has no sys.monitoring: the settrace tracer must agree with it
    spec = toy_spec(cases_max=5)
    fast = coverage.impl_coverage("first_max", GATED, spec)
    monkeypatch.delattr(sys, "monitoring", raising=False)
    assert coverage.impl_coverage("first_max", GATED, spec) == fast


def test_tracing_is_off_afterwards():
    coverage.impl_coverage("first_max", GATED, toy_spec(cases_max=5))
    assert sys.gettrace() is None


# ---- the library: worst-case inputs run no line the spec's cases skip ---------------
@pytest.mark.parametrize(
    "spec_name", sorted({s for _n, s, d, _src in acl.LIBRARY_SOURCES if not d})
)
def test_spec_cases_reach_every_line_worst_inputs_run(spec_name):
    spec = acl.SPECS[spec_name]
    hot = {
        name: coverage.impl_coverage(name, src, spec)["hot"]
        for name, s, decoy, src in acl.LIBRARY_SOURCES
        if s == spec_name and not decoy
    }
    assert not any(hot.values()), f"lines only worst-case inputs run: {hot}"
