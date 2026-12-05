"""Tests for partial-tree matching: known algorithms inside larger functions."""

from __future__ import annotations

import argparse

import quadfix.acl as acl

EMBEDDED = """\
def report(xs, label):
    seen = []
    out = []
    for x in xs:
        if x not in seen:
            seen.append(x)
            out.append(x)
    return label, len(out), sorted(out)
"""

DECOY = """\
def report(xs, label):
    seen = []
    out = []
    for x in xs:
        if x not in seen:
            seen.append(x)
            out.append(x + 1)
    return label, len(out), sorted(out)
"""


def opts(rewrite=None):
    return argparse.Namespace(
        function=None,
        run=True,
        rewrite=rewrite,
        input_gen="lambda n, rng: [(list(range(n)), 'a')]",
        sizes=[50, 100, 200],
        time_sizes=[500, 1000, 2000, 4000],
        budget=3_000_000,
        prove=None,
        prove_timeout=60.0,
    )


def fragments_of(src, **kw):
    report = acl.analyze_program("<frag-test>", src, opts(**kw))
    return report["functions"][0]["dynamic"].get("fragments", []), report


def test_fragment_inside_larger_function_is_identified():
    frags, _ = fragments_of(EMBEDDED)
    assert [f["spec"] for f in frags] == ["unique"]
    assert frags[0]["inputs"] == ["xs"]
    assert frags[0]["output"] == "out"


def test_fragment_decoy_is_not_identified():
    frags, _ = fragments_of(DECOY)
    assert frags == []


def test_fragment_control_whole_function_still_identified():
    src = "def f(xs):\n    seen = []\n    out = []\n    for x in xs:\n        if x not in seen:\n            seen.append(x)\n            out.append(x)\n    return out\n"
    _, report = fragments_of(src)
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == "unique"
    assert "fragments" not in dyn


def test_fragment_rewrite_applies_and_preserves_behaviour(tmp_path):
    out = tmp_path / "fast.py"
    frags, report = fragments_of(EMBEDDED, rewrite=str(out))
    assert [r["verified"] for r in report["rewrites"]] == [True, True]
    new_src = out.read_text()
    assert "out = _quadfix_unique(xs)" in new_src
    assert "seen = []" not in new_src
    ns_old, ns_new = {}, {}
    exec(EMBEDDED, ns_old)  # noqa: S102
    exec(new_src, ns_new)  # noqa: S102
    for xs in ([], [1], [2, 2, 2], [3, 1, 3, 2, 1], [0, True, 1, False]):
        assert ns_new["report"](list(xs), "l") == ns_old["report"](list(xs), "l")


def test_fragment_run_that_mutates_its_input_is_not_matched(tmp_path):
    src = EMBEDDED.replace("    seen = []", "    xs.sort()\n    seen = []")
    out = tmp_path / "o.py"
    frags, _ = fragments_of(src, rewrite=str(out))
    assert frags and all(f["line"] > 2 for f in frags)
    assert "xs.sort()" in out.read_text()


def test_fragment_with_return_is_skipped():
    src = "def f(xs):\n    for x in xs:\n        if x not in xs[:0]:\n            return x\n    return 0\n"
    frags, _ = fragments_of(src)
    assert frags == []


def test_fragment_empty_and_single_statement_function():
    frags, _ = fragments_of("def f(xs):\n    pass\n")
    assert frags == []


def test_fragment_nested_in_branch_inside_loop_is_matched():
    src = (
        "def f(xs, flag):\n"
        "    total = 0\n"
        "    for _ in range(2):\n"
        "        if flag:\n"
        "            seen = []\n"
        "            out = []\n"
        "            for x in xs:\n"
        "                if x not in seen:\n"
        "                    seen.append(x)\n"
        "                    out.append(x)\n"
        "            total += len(out)\n"
        "    return total\n"
    )
    frags, _ = fragments_of(src)
    assert [f["spec"] for f in frags] == ["unique"]
    assert frags[0]["line"] == 5
