"""Dogfooding: quadfix run on its own source found quadratics in its machinery.

`quadfix analyze "src/quadfix/**/*.py"` reported `function_locals`, `_swap_hints`,
`_hints` (air.py) and `_inputs` (fragments.py) as quadratic. The fixes keep the
output identical; the scale tests below hold the new linear cost: the old code
needed more than the 15 s test timeout on the same input, the new code finishes
in seconds. The small tests pin the behaviour the refactors must preserve.
"""

from __future__ import annotations

import json
from pathlib import Path

import quadfix.acl as acl
import quadfix.fragments as fragments
from quadfix.air import PARSER, function_locals


def fn_node(src: str):
    return PARSER.parse(src.encode()).root_node.named_children[0]


def body_stmts(src: str) -> list:
    """The direct statements of the first function's body."""
    body = fn_node(src).child_by_field_name("body")
    return [c for c in body.named_children if c.type != "comment"]


# -- function_locals: one set lookup per binder, not a list scan --------------


def test_regression_function_locals_linear_in_binders():
    n = 100_000
    src = "def f(a):\n" + "".join(f"    v{i} = {i}\n" for i in range(n))
    names = function_locals(fn_node(src))
    assert names[0] == "a"
    assert names[-1] == f"v{n - 1}"
    assert len(names) == n + 1


def test_function_locals_keeps_first_binding_order():
    src = (
        "def f(a, b, v1):\n"
        "    v1 = v2\n"
        "    v2, v3 = 1, 2\n"
        "    for v4 in a:\n"
        "        v4 = v3\n"
        "        pass\n"
    )
    assert function_locals(fn_node(src)) == ["a", "b", "v1", "v2", "v3", "v4"]


def test_function_locals_without_binders_returns_params():
    assert function_locals(fn_node("def f(a, b):\n    return a\n")) == ["a", "b"]


# -- _inputs: first-use offsets in one pass, not one walk per name ------------


def test_regression_inputs_first_use_in_one_pass():
    n = 30_000
    src = "def f(z):\n    z = " + " + ".join(f"a{i}" for i in range(n)) + "\n"
    local = {f"a{i}" for i in range(n)} | {"z"}
    inputs = fragments._inputs(body_stmts(src), local)
    assert len(inputs) == n
    assert inputs[0] == "a0"
    assert inputs[-1] == f"a{n - 1}"


def test_inputs_orders_by_first_use_and_skips_bound_names():
    src = "def f(z):\n    z = b + a\n    w = a + z\n    return w\n"
    local = {"z", "b", "a", "w"}
    assert fragments._inputs(body_stmts(src), local) == ["b", "a"]


def test_inputs_empty_run_reads_nothing():
    assert fragments._inputs([], {"a"}) == []


# -- _swap_hints: compared bases in the block walk, not a body walk per swap --


TWO_ARRAYS = """
def f(a, b):
    n = len(a)
    for i in range(n):
        for j in range(i + 1, n):
            if a[j] < a[i]:
                t = a[i]
                a[i] = a[j]
                a[j] = t
            u = b[0]
            b[0] = b[1]
            b[1] = u
    return a, b
"""


def test_sort_hint_only_for_the_compared_array():
    hints = acl.extract_air(TWO_ARRAYS).hints
    sorts = [h for h in hints if "comparison sort" in h]
    assert len(sorts) == 1
    assert "over `a`" in sorts[0]
    assert not any("`b`" in h for h in sorts)
    # both swaps are still found and named
    temps = [h for h in hints if "through a temporary" in h]
    assert len(temps) == 2
    assert any("`b[0]`" in h and "`b[1]`" in h for h in temps)
    assert any("`a[i]`" in h and "`a[j]`" in h for h in temps)


# -- _hints: aggregates indexed by line, not scanned per hidden cost ----------


AGGREGATE_SLICE = """
def f(a):
    m = 0
    s = 0
    for i in range(len(a)):
        m = max(a[: i + 1])
        s += a[i + 1 :]
    return m, s
"""


def test_slice_inside_aggregate_shares_one_hint_per_line():
    hints = acl.extract_air(AGGREGATE_SLICE).hints
    by_line = {}
    for h in hints:
        if "inside a loop" in h:
            line = int(h.split(":", 1)[0].split()[1])
            by_line.setdefault(line, []).append(h)
    # `max(a[: i + 1])`: one hint covers the aggregate and its slice;
    # the plain slice on its own line keeps its own hint
    assert sorted(len(v) for v in by_line.values()) == [1, 1]
    max_line = min(by_line)
    assert any("max(" in h for h in by_line[max_line])


# -- self-run: every superlinear finding in quadfix's own source is explained --

SRC_GLOB = "src/quadfix/**/*.py"
TOOLS_GLOB = "tools/**/*.py"
QUADRATIC_FIXTURE = "def f(xs):\n    for x in xs:\n        for y in xs:\n            pass\n"


def _superlinear(argv, capsys) -> list[str]:
    """Unsuppressed functions whose bound multiplies two extents: O(n^2), O(n*m)."""
    from quadfix.analysis import run_analyze

    run_analyze([*argv, "--json"])
    out = json.loads(capsys.readouterr().out)
    reports = out if isinstance(out, list) else [out]
    return [
        f"{r['file']}:{fn['line']} {fn['name']} {fn['estimated_bound']}"
        for r in reports
        for fn in r["functions"]
        if ("^" in fn["estimated_bound"] or "*" in fn["estimated_bound"])
        and not fn["inherited_from"]  # explained at the function it comes from
    ]


def test_superlinear_check_flags_unmarked_quadratic(tmp_path, capsys):
    # control: the check must fail on a plain nested loop
    prog = tmp_path / "prog.py"
    prog.write_text(QUADRATIC_FIXTURE, encoding="utf-8")
    assert _superlinear([str(prog)], capsys)


def test_regression_self_run_has_no_unexplained_quadratic(capsys):
    root = Path(__file__).resolve().parent.parent
    assert _superlinear([str(root / SRC_GLOB)], capsys) == []


def test_regression_tools_self_run_explained(capsys):
    # tools/ too: the self-run there found best_split's rescan (tree_pipeline/analyze.py)
    root = Path(__file__).resolve().parent.parent
    assert _superlinear([str(root / TOOLS_GLOB)], capsys) == []
