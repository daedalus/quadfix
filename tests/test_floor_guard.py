"""Scalar floors: a rewrite runs only on scalars its spec's cases verified.

`window` and `window_sum` verify k >= 1 only. A user's original defines what
k <= 0 does (raise, or sum negative slices), so below the floor the original
body must run, not the replacement.
"""

import argparse
import importlib.util

import pytest

import quadfix.acl as acl
from quadfix.analysis import _int_guard
from quadfix.specs import SPECS, ArgShape, ItemOrder, scalar_floors

WINDOWS = """\
def rolling_peak(series, width):
    peaks = []
    for start in range(len(series) - width + 1):
        peaks.append(max(series[start:start + width]))
    return peaks


def rolling_total(series, width):
    return [sum(series[i:i + width]) for i in range(len(series) - width + 1)]
"""
REWRITTEN = ("rolling_peak", "rolling_total")
BELOW_FLOOR = (0, -1, -3, False)  # width < 1: never verified by window / window_sum
SERIES = ([], [3], [1, 5, 2], [2, 2, 2, 2])


def opts(**kw):
    base = dict(
        function=None,
        run=True,
        rewrite=None,
        input_gen=None,
        sizes=[50, 100, 200],
        time_sizes=[500, 1000, 2000, 4000],
        budget=3_000_000,
    )
    base.update(kw)
    return argparse.Namespace(**base)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def outcome(fn, *args):
    # value, or the exception type: max([]) raises ValueError in the original
    try:
        return ("ok", fn(*args))
    except Exception as e:
        return ("raise", type(e).__name__)


@pytest.fixture(scope="module")
def rewritten(tmp_path_factory):
    d = tmp_path_factory.mktemp("floor")
    src, out = d / "windows.py", d / "windows_fast.py"
    src.write_text(WINDOWS)
    report = acl.analyze_program(str(src), WINDOWS, opts(rewrite=str(out)))
    return report, load(out, "windows_fast"), load(src, "windows_orig"), out.read_text()


def test_regression_window_rewrite_keeps_nonpositive_width(rewritten):
    report, fast, orig, _text = rewritten
    rows = {r["function"]: r for r in report["rewrites"]}
    assert all(rows[f]["applied"] and rows[f]["verified"] for f in REWRITTEN)
    for name in REWRITTEN:
        for width in BELOW_FLOOR:
            for xs in SERIES:
                want = outcome(getattr(orig, name), list(xs), width)
                # control: the original against itself
                assert outcome(getattr(orig, name), list(xs), width) == want
                assert outcome(getattr(fast, name), list(xs), width) == want, (name, xs, width)


def test_floor_guard_keeps_the_linear_form_above_the_floor(rewritten):
    """Falsification: the floor must not send verified widths to the original."""
    report, fast, orig, text = rewritten
    rows = {r["function"]: r for r in report["rewrites"]}
    assert all(rows[f]["growth"]["label"] == "~n" for f in REWRITTEN)
    assert text.count("width >= 1") == len(REWRITTEN)
    for name in REWRITTEN:
        for width in (1, 2, 5):
            for xs in SERIES:
                assert outcome(getattr(fast, name), list(xs), width) == outcome(
                    getattr(orig, name), list(xs), width
                )


def test_scalar_floors_are_the_verified_minimum():
    assert scalar_floors(SPECS["window"]) == {1: 1}
    assert scalar_floors(SPECS["window_sum"]) == {1: 1}
    # derived from the cases, not hardcoded: every floor is the smallest verified value
    for name in ("window", "window_sum", "factorial", "josephus"):
        ex, rd = SPECS[name].cases()
        every = [args for args, _ in ex + rd]
        for i, floor in scalar_floors(SPECS[name]).items():
            assert min(a[i] for a in every if type(a[i]) is int) == floor, name


def test_scalars_verified_below_zero_get_no_floor():
    """Adversarial: binary_search verifies negative targets; a floor there would
    send real lookups to the slow original."""
    assert 1 not in scalar_floors(SPECS["binary_search"])
    assert scalar_floors(SPECS["duplicate"]) == {}  # no scalar argument at all


def test_int_guard_renders_the_floor_after_the_type_check():
    # the type check first: `k >= 1` on a str would raise inside the guard
    cond = _int_guard([("k", {ArgShape.SCALAR})], floors={"k": 1})
    assert cond == "k.__class__ in (int, bool) and k >= 1"
    assert _int_guard([("k", {ArgShape.SCALAR})]) == "k.__class__ in (int, bool)"


def test_floor_only_guard_checks_no_items():
    # ItemOrder.ANY: the rewrite agreed on widened items, so only the floor is guarded
    cond = _int_guard([("k", {ArgShape.SCALAR})], ItemOrder.ANY, floors={"k": 2})
    assert cond == "k.__class__ in (int, bool) and k >= 2"
