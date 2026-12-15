"""Tests for rewrite, splice, and replacement logic."""

from __future__ import annotations

import argparse
from pathlib import Path

import pytest

import quadfix.acl as acl

ROOT = Path(__file__).resolve().parents[1]


def test_splice_function_basic():
    src = "def f(a):\n    x = 1\n    return x\n"
    rep_src = "def synth(a):\n    return a\n"
    tree = acl.ts_parse(src)
    fn = acl.ts_function(tree)
    new_src = acl.splice_function(src, fn, rep_src)
    assert "return a" in new_src


def test_ensure_imports_adds_missing():
    src = "def f(a):\n    return a\n"
    needed = {"deque": "from collections import deque"}
    new_src = acl.ensure_imports(src, needed)
    assert "from collections import deque" in new_src


def test_ensure_imports_skips_existing():
    src = "from collections import deque\ndef f(a):\n    return a\n"
    needed = {"deque": "from collections import deque"}
    new_src = acl.ensure_imports(src, needed)
    assert new_src.count("from collections import deque") == 1


def test_rewritten_source_adds_imports():
    src = "def f(a):\n    return a\n"
    edits = [
        (
            0,
            len(src),
            "def f(a):\n    from collections import deque\n    return a\n",
            "f",
            "test",
            "lib",
            "def test(a):\n    from collections import deque\n    return a\n",
        )
    ]
    new_src = acl._rewritten_source(src, edits)
    assert "from collections import deque" in new_src


def test_write_rewrite(tmp_path):
    # the sample has identifiable quadratic functions to rewrite
    sample = ROOT / "samples" / "sample.py"
    src = sample.read_text()
    out = tmp_path / "out.py"

    report = acl.analyze_program(
        str(sample),
        src,
        argparse.Namespace(
            function=None,
            run=True,
            rewrite=str(out),
            input_gen=None,
            sizes=[50, 100, 200],
            time_sizes=[500, 1000, 2000, 4000],
            budget=3_000_000,
            prove=None,
            prove_timeout=60.0,
        ),
    )
    assert report["rewrites"]  # something was rewritten, not just a key
    for r in report["rewrites"]:
        assert {"origin", "verified", "applied"} <= set(r)


@pytest.mark.parametrize("spec", ["nearest", "window", "histogram"])
def test_replacement_for_spec_verifies(spec):
    # the real property: whatever ranked first passes the spec it is for
    src, _origin = acl.replacement_for(spec)
    assert acl.SPECS[spec].verify(acl.load(src, "replacement"))[0] is None


def test_replacement_for_duplicate():
    src, origin = acl.replacement_for("duplicate")
    assert "library" in origin


def test_identify_none_for_unknown():
    src = "def unknown(a):\n    return len(a)\n"
    fn = acl.load(src, "unk")
    spec_name, checked, note = acl.identify(fn, 100_000)
    assert spec_name is None


def _nearest_reference(a):
    # nearest strictly smaller to the left, written from the definition
    out = []
    for i in range(len(a)):
        r = -1
        for j in range(i):
            if a[j] < a[i]:
                r = j
        out.append(r)
    return out


NAN = float("nan")
# partial orders (NaN, sets), strings, 1 == True, mixed types, empty, length 1
NON_INT_NEAREST_CASES = [
    [1.0, NAN],
    [NAN, 2.0, 1.0, NAN, 3.0],
    [{1}, {2}, {1, 2}],
    [{1, 2}, {1}, {3}],
    ["b", "a", "c", "ab"],
    [True, 1, 0, False],
    [1, "a"],
    [("a",), (), (1,)],  # () < (1,) holds, ("a",) < (1,) raises
    [],
    [NAN],
]


def test_regression_nearest_nan_partial_order():
    # the synthesized monotonic stack assumed a total order: on NaN or sets it
    # answered differently from the scan it replaced
    rep_src, _origin = acl.replacement_for("nearest")
    rep = acl.load(rep_src, "nearest_rep")

    # control first (rule 19): the reference against itself
    for case in NON_INT_NEAREST_CASES:
        assert acl.run_safe(_nearest_reference, (case,)) == acl.run_safe(
            _nearest_reference, (case,)
        )
    for case in NON_INT_NEAREST_CASES:
        assert acl.run_safe(rep, (case,)) == acl.run_safe(_nearest_reference, (case,)), case
