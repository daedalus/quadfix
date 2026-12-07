"""Smoke and regression tests for quadfix (run: pytest -q --timeout=15)."""

import argparse
import random
import subprocess
import sys
from pathlib import Path

import pytest

import quadfix.acl as acl

ROOT = Path(__file__).resolve().parents[1]
SAMPLE = ROOT / "samples" / "sample.py"
BROKEN = ROOT / "samples" / "broken.py"


def opts(**kw):
    base = dict(
        function=None,
        run=False,
        rewrite=None,
        input_gen=None,
        sizes=[50, 100, 200],
        time_sizes=[500, 1000, 2000, 4000],
        budget=3_000_000,
    )
    base.update(kw)
    return argparse.Namespace(**base)


def by_name(report):
    return {f["name"]: f for f in report["functions"]}


@pytest.mark.timeout(180)  # the demo is an integration test, not a 15 s unit
def test_demo_self_checks_pass():
    out = subprocess.run(
        [sys.executable, "-m", "quadfix", "demo", "--quick"],
        capture_output=True,
        text=True,
        timeout=120,
    )
    assert out.returncode == 0, out.stdout[-2000:]
    assert "All self-checks passed." in out.stdout


def test_static_bounds_and_hints():
    report = acl.analyze_program(str(SAMPLE), SAMPLE.read_text(), opts())
    f = by_name(report)
    assert f["previous_lower"]["estimated_bound"] == "O(n^2)"
    assert any("monotonic stack" in h for h in f["previous_lower"]["hints"])
    assert any("dict of complements" in h for h in f["two_sum"]["hints"])
    assert f["unique_in_order"]["estimated_bound"] == "O(n^2)"
    assert f["drain"]["estimated_bound"] == "O(n^2)"
    assert {"outer.inner", "Grid.pairs", "fetch_all", "<module>"} <= set(f)


def test_amortized_stack_is_linear():
    src = acl.LIBRARY_SOURCES[1][3]  # nearest_stack
    air = acl.extract_air(src)
    assert air.naive_bound == "O(n^2)" and air.bound == "O(n)"


def test_run_identifies_known_problems():
    report = acl.analyze_program(str(SAMPLE), SAMPLE.read_text(), opts(run=True))
    f = by_name(report)
    assert f["previous_lower"]["dynamic"]["identified_as"] == "nearest"
    assert f["rolling_peak"]["dynamic"]["identified_as"] == "window"
    assert f["skyline_area"]["dynamic"]["identified_as"] == "histogram"
    assert f["has_repeat"]["dynamic"]["identified_as"] == "duplicate"
    assert f["two_sum"]["dynamic"]["identified_as"] == "two_sum"
    assert f["outer"]["dynamic"]["identified_as"] is None
    assert "skipped" in f["fetch_all"]["dynamic"]


def test_rewrite_is_reverified(tmp_path):
    out = tmp_path / "sample_fast.py"
    report = acl.analyze_program(str(SAMPLE), SAMPLE.read_text(), opts(run=True, rewrite=str(out)))
    rewritten = {r["function"]: r for r in report["rewrites"]}
    assert set(rewritten) >= {
        "previous_lower",
        "rolling_peak",
        "skyline_area",
        "has_repeat",
        "two_sum",
        "unique_in_order",
        "rolling_total",
        "linked_groups",
    }
    assert all(r["verified"] and r["growth"]["label"] == "~n" for r in rewritten.values())
    text = out.read_text()
    assert "from collections import deque" in text
    assert '"""For each day, the most recent earlier day' in text  # docstring kept


def test_broken_file_is_still_analyzed():
    report = acl.analyze_program(str(BROKEN), BROKEN.read_text(), opts())
    assert report["parse_errors"]
    assert by_name(report)["broken"]["hidden_costs"]


def test_mutants_normalize_to_their_origin():
    rng = random.Random(0)
    for _name, _spec, _decoy, src in acl.LIBRARY_SOURCES:
        src = src.strip("\n") + "\n"
        assert acl.normalized_hash(acl.mutate(src, rng)) == acl.normalized_hash(src)


def test_cegis_rejects_strict_pop_for_nearest():
    result = acl.cegis(acl.SPECS["nearest"], acl.SKETCHES)
    assert [s.holes["pop"] for s in result.solutions] == [">="]
    assert any(c.args == ([-1, -1],) for _, _, c in result.trace)


# ---- dogfooding regressions: quadfix analyzing its own source --------------


def analyze_src(tmp_path, src, **kw):
    path = tmp_path / "prog.py"
    path.write_text(src)
    return by_name(acl.analyze_program(str(path), src, opts(**kw)))


def hidden_codes(entry):
    return [h for h in entry["hints"] if "inside a loop" in h]


def test_fixed_size_slices_are_not_linear(tmp_path):
    f = analyze_src(
        tmp_path,
        """
def f(rows, a):
    for r in rows:
        x = r[:8] + r[2:5] + r[-3:] + r[-3:-1]
        y = a[1:]
        z = a[:-1]
""",
    )["f"]
    hints = " ".join(hidden_codes(f))
    assert "a[1:]" in hints and "a[:-1]" in hints
    for fixed in ("r[:8]", "r[2:5]", "r[-3:]", "r[-3:-1]"):
        assert fixed not in hints


def test_annotated_dict_parameter_is_a_hash(tmp_path):
    f = analyze_src(
        tmp_path,
        """
def f(names, table: dict[str, int], seen=set(), items: list = ()):
    out = []
    for n in names:
        if n in table and n not in seen and n in items:
            out.append(table[n] + seen[n])
    return out
""",
    )["f"]
    hints = " ".join(hidden_codes(f))
    assert "n in items" in hints
    assert "n in table" not in hints and "n not in seen" not in hints


def test_work_before_return_runs_once(tmp_path):
    f = analyze_src(
        tmp_path,
        """
def f(a, b):
    for x in a:
        for y in b:
            if x == y:
                found = sorted(a)
                return found
        rest = sorted(b)
    return None
""",
    )["f"]
    hints = " ".join(hidden_codes(f))
    assert "sorted(a)" not in hints  # runs once, on the way out
    assert "sorted(b)" in hints  # runs every outer iteration


def test_comprehension_in_return_is_still_a_loop(tmp_path):
    f = analyze_src(
        tmp_path,
        """
def f(a, k):
    return [max(a[i:i + k]) for i in range(len(a) - k + 1)]
""",
    )["f"]
    hints = hidden_codes(f)
    assert len(hints) == 1 and "max(a[i:i + k])" in hints[0]
    assert "incrementally" in hints[0]  # aggregate advice for max()


def test_copy_advice_is_not_aggregate_advice(tmp_path):
    f = analyze_src(
        tmp_path,
        """
def f(a):
    out = []
    for x in a:
        out.append(list(a))
    return out
""",
    )["f"]
    (hint,) = hidden_codes(f)
    assert "hoist" in hint and "monotonic deque" not in hint


def test_attribute_object_is_not_an_extent(tmp_path):
    f = analyze_src(
        tmp_path,
        """
def f(a, cfg):
    for k in (range(1, len(a) + 2) if cfg.with_k else (None,)):
        pass
""",
    )["f"]
    assert f["estimated_bound"] == "O(n)"


def test_regression_trace_restores_previous_tracer():
    """line_cost/trace_run must not disable an outer tracer (e.g. coverage)."""
    src = "def f(a):\n    return len(a)\n"
    fn = acl.load(src, "trace_restore")

    def previous(frame, event, arg):
        return previous

    prev = sys.gettrace()
    sys.settrace(previous)
    try:
        acl.line_cost(fn, ([1, 2, 3],))
        assert sys.gettrace() is previous
        acl.trace_run(fn, ([1, 2, 3],))
        assert sys.gettrace() is previous
    finally:
        sys.settrace(prev)


def test_run_imports_dataclasses_with_future_annotations(tmp_path):
    src = """from __future__ import annotations
from dataclasses import dataclass


@dataclass
class Point:
    x: int


def lowest(a):
    return min(a) if a else None
"""
    path = tmp_path / "dc.py"
    path.write_text(src)
    report = acl.analyze_program(str(path), src, opts(run=True))
    assert report["import_error"] is None, report["import_error"]


# ---- Sourcery review of PR #4: analyzer regressions --------------------------


def test_regression_hash_annotation_aliases():
    def kinds(sig):
        fn = acl.ts_function(acl.ts_parse(f"def f({sig}):\n    pass\n"))
        return acl.annotated_kinds(fn)

    for ann in ("Dict[str, int]", "DefaultDict[str, int]", "FrozenSet[int]", "Optional[Dict]"):
        assert kinds(f"t: {ann}") == {"t": "hash"}, ann
    assert kinds("t: Union[dict, set]") == {"t": "hash"}
    assert kinds("t: dict | frozenset") == {"t": "hash"}
    assert kinds("t: Union[List[int], Tuple]") == {"t": "list"}
    # a mixed union is neither: no kind is claimed
    assert kinds("t: Union[list, dict]") == {}
    assert kinds("t: list | dict") == {}


@pytest.mark.parametrize(
    "code, constant",
    [
        ("a[-0x3:]", True),  # 3 elements
        ("a[-3:8]", True),  # at most 3
        ("a[3:8]", True),
        ("a[--3:]", False),  # --3 == 3: a suffix
        ("a[3:-8]", False),  # up to len - 8
        ("a[:8:-1]", False),  # from the end down to 9
        ("a[8::-1]", True),  # 9 elements
        ("a[-1:-4:-1]", True),  # 3 elements
        ("a[-1:2:-1]", False),  # from the end down to 3
        ("a[::-1]", False),
        ("a[:8:k]", False),  # unknown step
        ("a[:8:2]", True),
    ],
)
def test_regression_slice_bounds_follow_python_semantics(code, constant):
    tree = acl.ts_parse(f"x = {code}\n")
    node = next(n for n in acl.ts_walk(tree.root_node) if n.type == "slice")
    assert acl.slice_is_constant(node) is constant


def test_regression_repeated_sign_slice_does_not_abort(tmp_path):
    f = analyze_src(tmp_path, "def f(a):\n    for x in a:\n        y = a[--3:]\n    return y\n")[
        "f"
    ]
    assert "a[--3:]" in " ".join(hidden_codes(f))


def test_regression_spaced_aggregate_gets_aggregate_advice(tmp_path):
    f = analyze_src(
        tmp_path, "def f(a):\n    t = 0\n    for x in a:\n        t += max (a)\n    return t\n"
    )["f"]
    (hint,) = hidden_codes(f)
    assert "incrementally" in hint


def test_regression_range_of_attribute_is_its_extent(tmp_path):
    f = analyze_src(tmp_path, "def f(a, cfg):\n    for i in range(cfg.limit):\n        pass\n")["f"]
    assert f["estimated_bound"] == "O(cfg.limit)"


@pytest.mark.parametrize(
    "body",
    [
        # a conditional continue can skip the return: the work repeats
        "        y = sorted(a)\n        if y:\n            continue\n        return y\n",
        # the raise is caught inside the loop: the work repeats
        "        try:\n            y = sorted(a)\n            raise ValueError\n"
        "        except ValueError:\n            pass\n",
    ],
)
def test_regression_conditional_exits_still_repeat(tmp_path, body):
    f = analyze_src(tmp_path, f"def f(a):\n    for x in a:\n{body}    return None\n")["f"]
    assert "sorted(a)" in " ".join(hidden_codes(f))
    assert f["estimated_bound"] == "O(n^2)"


def test_regression_work_before_break_runs_once_per_entry(tmp_path):
    f = analyze_src(
        tmp_path,
        "def f(a):\n    for x in a:\n        y = sorted(a)\n        break\n    return None\n",
    )["f"]
    assert "sorted(a)" not in " ".join(hidden_codes(f))
    g = analyze_src(
        tmp_path,
        "def g(a, b):\n    for x in a:\n        for z in b:\n"
        "            y = sorted(b)\n            break\n    return None\n",
    )["g"]
    assert "sorted(b)" in " ".join(hidden_codes(g))  # once per outer iteration


def test_regression_unrelated_slice_keeps_its_hint(tmp_path):
    f = analyze_src(
        tmp_path,
        "def f(a, b):\n    t = 0\n    for x in a:\n        t += max(a) + len(b[1:])\n    return t\n",
    )["f"]
    hints = " ".join(hidden_codes(f))
    assert "max(a)" in hints and "b[1:]" in hints
    g = analyze_src(
        tmp_path, "def g(a, k):\n    return [max(a[i:i + k]) for i in range(len(a))]\n"
    )["g"]
    assert len(hidden_codes(g)) == 1  # the slice inside max() shares its hint


def test_regression_targets_do_not_share_a_module(tmp_path):
    import sys

    sys.modules.pop("acl_target", None)
    a = tmp_path / "a.py"
    b = tmp_path / "b.py"
    ns_a = acl.load_target(str(a), "X = 1\n")
    ns_b = acl.load_target(str(b), "X = 2\n")
    assert ns_a["X"] == 1 and ns_b["X"] == 2
    assert sys.modules[ns_a["__name__"]].X == 1
    assert sys.modules[ns_b["__name__"]].X == 2
    before = set(sys.modules)
    with pytest.raises(ZeroDivisionError):
        acl.load_target(str(tmp_path / "c.py"), "1 / 0\n")
    assert set(sys.modules) == before
