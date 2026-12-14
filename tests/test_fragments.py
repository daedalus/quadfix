"""Tests for partial-tree matching: known algorithms inside larger functions."""

from __future__ import annotations

import argparse
from pathlib import Path

import pytest

import quadfix.acl as acl
import quadfix.fragments as fragments
from quadfix.air import (
    PARSER,
    function_locals,
    is_store,
    is_variable,
    own_walk,
    ts_function,
    ts_parse,
    ts_text,
)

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


ROOT = Path(__file__).resolve().parents[1]
CORPUS = [*sorted((ROOT / "samples").glob("*.py")), ROOT / "src" / "quadfix" / "air.py"]
SMALL, LARGE = 20, 80  # statement counts; 4x apart: linear work grows ~4x, quadratic ~16x
LINEAR_SLACK = 8  # work ratio above which growth is no longer linear

LIVENESS_EDGES = """\
def carried(xs):
    total = 0
    for x in xs:
        total += last
        last = 0
        for y in xs:
            last += y
    return total


def rebound(xs):
    s = 0
    for x in xs:
        s += x
    s = 1
    return 0


def hidden(xs):
    s = 0
    for x in xs:
        s += x
    f = lambda: s
    def g():
        return s
    return f, g


def deep(xs, flag):
    while flag:
        if flag:
            a = 0
            for x in xs:
                a += x
            b = [a for _ in xs]
        flag = b


def tiny(xs):
    pass
"""


def two_output_loops(k):
    """k loops that each write two live names: no run is a fragment, so the
    MAX_FRAGMENTS cap never ends the search early."""
    lines = ["def f(xs):"]
    for i in range(k):
        lines += [f"    a{i} = 0", f"    b{i} = 0", "    for x in xs:"]
        lines += [f"        a{i} += x", f"        b{i} += x * 2"]
    lines.append("    return " + " + ".join(f"a{i} + b{i}" for i in range(k)))
    return "\n".join(lines) + "\n"


def nodes_walked(monkeypatch, src):
    """Tree nodes visited by discover_fragments: counts work without timing it."""
    count = 0

    def counting(node):
        nonlocal count
        for n in own_walk(node):
            count += 1
            yield n

    monkeypatch.setattr(fragments, "own_walk", counting)
    fn = PARSER.parse(src.encode()).root_node.children[0]
    fragments.discover_fragments(src, fn)
    return count


def test_regression_live_after_rewalks_function(monkeypatch):
    small = nodes_walked(monkeypatch, two_output_loops(SMALL))
    large = nodes_walked(monkeypatch, two_output_loops(LARGE))
    assert large < LINEAR_SLACK * small


def naive_live_after(fn, run):
    """Names read after the run, or anywhere in a loop that encloses it: a full
    walk per run. The oracle the indexed version must agree with."""
    start, end = run[0].start_byte, run[-1].end_byte
    live = {ts_text(n) for n in own_walk(fn) if is_variable(n) and n.start_byte >= end}
    node = run[0].parent
    while node is not None and node.id != fn.id:
        if node.type in ("for_statement", "while_statement"):
            live |= {
                ts_text(n)
                for n in own_walk(node)
                if is_variable(n) and not is_store(n) and not start <= n.start_byte < end
            }
        node = node.parent
    return live


def ignores_loops(fn, run):
    """A wrong oracle: forgets that the next iteration reads what the run leaves."""
    end = run[-1].end_byte
    return {ts_text(n) for n in own_walk(fn) if is_variable(n) and n.start_byte >= end}


def functions_in(node):
    for child in node.children:
        if child.type == "function_definition":
            yield child
        yield from functions_in(child)


def disagreements(live_after, src):
    """Runs where live_after(fn, run) differs from the oracle, over every function."""
    found = []
    root = PARSER.parse(src.encode()).root_node
    for fn in functions_in(root):
        body = fn.child_by_field_name("body")
        names = {ts_text(n) for n in own_walk(fn) if is_variable(n)}
        index = fragments._Liveness(fn)
        blocks = [n for n in own_walk(body) if n.type in fragments.BLOCKS]
        runs = [run for block in blocks for run in fragments._runs(block)]
        found += [
            (fn, run)
            for run in runs
            if live_after(index, fn, run, names) != naive_live_after(fn, run)
        ]
    return found


def indexed(index, fn, run, names):
    return index.after(run, names)


def oracle(index, fn, run, names):
    return naive_live_after(fn, run)


def wrong(index, fn, run, names):
    return ignores_loops(fn, run)


def test_liveness_control_oracle_agrees_with_itself():
    assert disagreements(oracle, LIVENESS_EDGES) == []


def test_liveness_wrong_oracle_is_caught():
    assert disagreements(wrong, LIVENESS_EDGES) != []


def test_liveness_index_matches_walk_on_edge_cases():
    assert disagreements(indexed, LIVENESS_EDGES) == []


@pytest.mark.parametrize("path", CORPUS, ids=lambda p: p.name)
def test_liveness_index_matches_walk_on_real_code(path):
    assert disagreements(indexed, path.read_text(encoding="utf-8")) == []


INPUT_ORDER = """\
def f(zeta, alpha, mid):
    total = zeta + alpha
    for i in mid:
        total += alpha + i
    return total
"""

INPUT_NESTED = """\
def g(a, b, c):
    x = [b for _ in range(3)] + [a]
    y = c
    return x, y
"""


def _reference_inputs(run, local):
    """The first-use order, derived one name at a time from a fresh walk."""
    bound: set[str] = set()
    inputs: list[str] = []
    for stmt in run:
        stores = fragments._stores(stmt)
        names = fragments._loads(stmt) & local - bound - stores

        def first(name, stmt=stmt):
            return next(
                n.start_byte for n in own_walk(stmt) if is_variable(n) and ts_text(n) == name
            )

        inputs += [n for n in sorted(names, key=first) if n not in inputs]
        bound |= stores
    return inputs


def _run_and_locals(src):
    fn = ts_function(ts_parse(src))
    body = fn.child_by_field_name("body")
    return list(body.named_children[:-1]), set(function_locals(fn))


def test_inputs_follow_first_use_not_alphabet():
    run, local = _run_and_locals(INPUT_ORDER)
    assert _reference_inputs(run, local) == ["zeta", "alpha", "mid"]  # control: the reference
    assert fragments._inputs(run, local) == ["zeta", "alpha", "mid"]


@pytest.mark.parametrize("src", [INPUT_ORDER, INPUT_NESTED])
def test_inputs_match_the_per_name_reference(src):
    run, local = _run_and_locals(src)
    assert fragments._inputs(run, local) == _reference_inputs(run, local)


def test_inputs_order_within_one_statement_is_source_order():
    run, local = _run_and_locals(INPUT_NESTED)
    assert fragments._inputs(run[:1], local) == ["b", "a"]


def test_inputs_single_and_empty_statements():
    run, local = _run_and_locals("def h(a):\n    b = 1\n    c = a\n    return c\n")
    assert fragments._inputs(run[:1], local) == []  # nothing read before it is bound
    assert fragments._inputs(run[1:], local) == ["a"]
