"""A rewrite returns the original's types: 1 == True, but they print differently."""

from __future__ import annotations

import argparse
import json

import pytest

import quadfix.acl as acl
import quadfix.analysis as analysis

PAIRS = (
    "def f(a):\n    for i in range(len(a)):\n        for j in range(i):\n"
    "            if a[i] == a[j]:\n                return {yes}\n    return {no}\n"
)
SEEN = (
    "def f(a):\n    seen = []\n    for x in a:\n        if x in seen:\n"
    "            return {yes}\n        seen.append(x)\n    return {no}\n"
)
WINDOWS = (
    "def f(a, k):\n    out = []\n    for i in range(len(a) - k + 1):\n"
    "        out.append({cast}(max(a[i:i + k])))\n    return out\n"
)
RECTANGLE = (
    "def f(h):\n    best = {zero}\n    for i in range(len(h)):\n        low = h[i]\n"
    "        for j in range(i, len(h)):\n            low = min(low, h[j])\n"
    "            best = max(best, {cast}(low * (j - i + 1)))\n    return best\n"
)
LISTS = ([], [1], [1, 2, 1], [3, 4, 5, 6], list(range(50)), [*range(50), 7])


def analyzed(tmp_path, src):
    path, out = tmp_path / "t.py", tmp_path / "out.py"
    path.write_text(src)
    opts = argparse.Namespace(
        function=None,
        run=True,
        rewrite=str(out),
        input_gen=None,
        sizes=[50, 100, 200],
        time_sizes=[250, 500, 1000],
        budget=3_000_000,
    )
    report = acl.analyze_program(str(path), src, opts)
    return report, loaded(out.read_text()) if out.exists() else None


def loaded(src):
    ns = {}
    exec(src, ns)  # noqa: S102
    return ns["f"]


def same_output(old, new, *args):
    """As a caller that prints sees it."""
    return json.dumps(old(*args)) == json.dumps(new(*args))


def test_control_the_comparison_tells_1_from_true():
    one, true = (lambda: 1), (lambda: True)
    assert same_output(one, one) and same_output(true, true)
    assert one() == true() and not same_output(one, true)


@pytest.mark.parametrize("template, spec", [(PAIRS, "duplicate"), (SEEN, "repeated_item")])
@pytest.mark.parametrize(
    "yes, no, suffix",
    [("True", "False", ""), ("1", "0", "[int]"), ("1.0", "0.0", "[float]")],
)
def test_regression_flag_keeps_its_type(tmp_path, template, spec, yes, no, suffix):
    src = template.format(yes=yes, no=no)
    report, new = analyzed(tmp_path, src)
    assert report["functions"][0]["dynamic"]["identified_as"] == spec + suffix
    (row,) = report["rewrites"]
    assert row["applied"], row["counterexample"]
    assert new.__code__ != loaded(src).__code__  # rewritten, not the original
    for a in LISTS:
        assert same_output(loaded(src), new, a), a


@pytest.mark.parametrize("zero, cast, suffix", [("0", "int", ""), ("0.0", "float", "[float]")])
def test_number_keeps_its_type(tmp_path, zero, cast, suffix):
    src = RECTANGLE.format(zero=zero, cast=cast)
    report, new = analyzed(tmp_path, src)
    assert report["functions"][0]["dynamic"]["identified_as"] == "histogram" + suffix
    assert report["rewrites"][0]["applied"]
    for h in ([], [0], [2, 1, 5, 6, 2, 3]):
        assert same_output(loaded(src), new, h), h


@pytest.mark.parametrize("cast, suffix", [("int", ""), ("float", "[floats]")])
def test_list_of_numbers_keeps_its_types(tmp_path, cast, suffix):
    src = WINDOWS.format(cast=cast)
    report, new = analyzed(tmp_path, src)
    assert report["functions"][0]["dynamic"]["identified_as"] == "window" + suffix
    assert report["rewrites"][0]["applied"]
    for a in ([1, 2, 3, 4], [5]):
        assert same_output(loaded(src), new, a, 1), a


# -- falsification: no format gives mixed types, so the rewrite is withheld ----
@pytest.mark.parametrize("yes, no", [("1", "False"), ("True", "0")])
def test_mixed_types_are_withheld(tmp_path, yes, no):
    src = PAIRS.format(yes=yes, no=no)
    report, new = analyzed(tmp_path, src)
    assert "different types" in report["functions"][0]["dynamic"]["rewrite_refused"]
    assert report["rewrites"] == [] and new is None


def test_replacement_of_another_type_is_withheld():
    # the re-verification's own check: a replacement that returns 1 for True
    old = loaded(PAIRS.format(yes="True", no="False"))
    spec = acl.SPECS["duplicate"]
    assert analysis._type_difference(old, old, spec, 100_000) is None  # control
    new = loaded(PAIRS.format(yes="1", no="0"))
    assert spec.verify(new)[0] is None  # == sees nothing
    cex = analysis._type_difference(old, new, spec, 100_000)
    assert cex.expected is False and cex.actual == ("ok", 0)


# -- adversarial: True in the input, where either of two equal items may come back
def test_equal_items_of_other_types_are_no_difference(tmp_path):
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == "median_sorted")
    report, _new = analyzed(tmp_path, src.replace("def median_sorted", "def f"))
    assert report["functions"][0]["dynamic"]["identified_as"] == "running_median"
    assert report["rewrites"][0]["applied"]


def test_fragment_keeps_the_flag_type(tmp_path):
    src = (
        "def f(a):\n    total = 0\n    for x in a:\n        total += x\n    dup = 0\n"
        "    for i in range(len(a)):\n        for j in range(i + 1, len(a)):\n"
        "            if a[i] == a[j]:\n                dup = 1\n    return total, dup\n"
    )
    _report, new = analyzed(tmp_path, src)
    for a in LISTS:
        assert same_output(loaded(src), new, a), a
