"""Smoke and regression tests for quadfix (run: pytest -q --timeout=15)."""

import argparse
import random
import subprocess
import sys
import time
from pathlib import Path

import pytest

import quadfix.acl as acl
import quadfix.air as air_mod
from quadfix import analysis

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
        timeout=180,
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
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == "nearest_stack")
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


def test_regression_pop_with_default_is_dict_pop(tmp_path):
    f = analyze_src(
        tmp_path,
        """
def f(keys, meta, q, i):
    for k in keys:
        meta.pop(k, None)
        q.pop(0)
        q.pop(i)
""",
    )["f"]
    hints = " ".join(hidden_codes(f))
    assert "q.pop(0)" in hints and "q.pop(i)" in hints  # control: list pops still reported
    assert "meta.pop(k, None)" not in hints  # list.pop takes one argument


def test_regression_pop_at_an_index_does_not_recommend_a_deque(tmp_path):
    # only pop(0)/insert(0, ...) is a queue; an arbitrary index needs a
    # position structure or a rebuild, not a deque
    f = analyze_src(
        tmp_path,
        """
def f(q, i):
    for _ in range(3):
        q.pop(0)
        q.pop(i)
        q.insert(0, 1)
        q.insert(i, 1)
""",
    )["f"]
    hints = hidden_codes(f)
    queue = [h for h in hints if "q.pop(0)" in h]
    indexed = [h for h in hints if "q.pop(i)" in h]
    assert queue and "collections.deque (popleft/appendleft)" in queue[0]
    assert indexed and "deque only helps at index 0" in indexed[0]
    assert not any(
        "collections.deque (popleft/appendleft)" in h
        for h in hints
        if "q.pop(i)" in h or "q.insert(i" in h
    )


def test_pop_with_unpacked_arguments_is_still_reported(tmp_path):
    f = analyze_src(
        tmp_path,
        """
def f(keys, q, args):
    for k in keys:
        q.pop(*args)
""",
    )["f"]
    assert "q.pop(*args)" in " ".join(hidden_codes(f))  # one splat may be one index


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


def test_regression_import_keyboard_interrupt_propagates(tmp_path, monkeypatch):
    """Ctrl+C during the target's import stops quadfix, not reported as import_error."""
    monkeypatch.setattr(sys, "path", list(sys.path))
    with pytest.raises(KeyboardInterrupt):
        acl.analyze_program(str(tmp_path / "ki.py"), "raise KeyboardInterrupt\n", opts(run=True))


def test_regression_import_system_exit_still_reported(tmp_path, monkeypatch):
    """Control: a script's top-level sys.exit is a reportable import failure."""
    monkeypatch.setattr(sys, "path", list(sys.path))
    report = acl.analyze_program(str(tmp_path / "se.py"), "raise SystemExit(3)\n", opts(run=True))
    assert report["import_error"] == "SystemExit: 3"


HAS_REPEAT = (
    "def has_repeat(a):\n"
    "    for i in range(len(a)):\n"
    "        for j in range(i + 1, len(a)):\n"
    "            if a[i] == a[j]:\n"
    "                return True\n"
    "    return False\n"
)


def test_regression_rewrite_import_failure_withholds_rewrites(tmp_path, monkeypatch):
    """A rewritten file that fails to import keeps the original source, no crash."""
    monkeypatch.setattr(sys, "path", list(sys.path))
    out = tmp_path / "fast.py"
    real = analysis.load_target

    def failing(path, src, *rest):
        if path == str(out):
            raise RuntimeError("boom")
        return real(path, src, *rest)

    monkeypatch.setattr(analysis, "load_target", failing)
    report = acl.analyze_program(
        str(tmp_path / "t.py"), HAS_REPEAT, opts(run=True, rewrite=str(out))
    )
    assert report["rewrites"], "control: the function must be rewritten"
    assert all(not r["verified"] and not r["applied"] for r in report["rewrites"])
    assert "RuntimeError: boom" in report["rewrites"][0]["counterexample"]
    assert out.read_text() == HAS_REPEAT


def test_regression_rewrite_import_control_succeeds(tmp_path, monkeypatch):
    """Control: the same rewrite with a working import is verified and applied."""
    monkeypatch.setattr(sys, "path", list(sys.path))
    out = tmp_path / "fast.py"
    report = acl.analyze_program(
        str(tmp_path / "t.py"), HAS_REPEAT, opts(run=True, rewrite=str(out))
    )
    assert report["rewrites"]
    assert all(r["verified"] and r["applied"] for r in report["rewrites"])
    assert out.read_text() != HAS_REPEAT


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


def test_regression_exit_scan_walks_each_statement_once(monkeypatch):
    # k hidden calls in one loop body: the later statements are scanned for
    # break/continue once per block, not once per call (O(k^2) walks)
    k = 40
    lines = [f"        y{i} = a.count({i})" for i in range(k)]
    src = "def f(a):\n    for x in a:\n" + "\n".join(lines) + "\n    return None\n"
    walked = []
    real = air_mod._loop_transfers
    monkeypatch.setattr(air_mod, "_loop_transfers", lambda n: walked.append(n) or real(n))
    found = acl.extract_air(src)
    assert len(found.hidden) == k  # control: every call is still reported
    assert len(walked) <= k


@pytest.mark.parametrize(
    "body, reported",
    [
        # a later break lowers the call before it to once per outer iteration;
        # the call right before the return runs once
        (
            "        for z in a:\n            p = a.count(1)\n            if z:\n"
            "                break\n            q = a.count(2)\n            return p\n",
            {"a.count(1)"},
        ),
        # a later return makes earlier calls run once; a conditional continue repeats
        (
            "        p = a.count(1)\n        if x:\n            continue\n"
            "        q = a.count(2)\n        return p\n",
            {"a.count(1)"},
        ),
        # control: nothing after the calls, every call repeats
        ("        p = a.count(1)\n        q = a.count(2)\n", {"a.count(1)", "a.count(2)"}),
    ],
)
def test_regression_shared_exit_scan_keeps_per_call_verdicts(body, reported):
    found = acl.extract_air(f"def f(a):\n    for x in a:\n{body}    return None\n")
    assert {h["code"] for h in found.hidden} == reported


def test_regression_time_growth_keeps_the_fastest_repeat():
    # one slow call (a cold cache, a scheduler hiccup) must not set the size's time:
    # single-shot timings at ~30 us flipped ncr's rewrite decision run to run
    slow_first = 0.05
    seen = set()

    def fn(xs):
        if len(xs) not in seen:
            seen.add(len(xs))
            time.sleep(slow_first)

    sizes = [10, 20, 40]
    timing = analysis.time_growth(fn, lambda n, rng: [([0] * n,)], sizes)
    assert timing["sizes"] == sizes
    assert max(timing["seconds"]) < slow_first


def test_regression_time_growth_control_keeps_steady_cost():
    # control: a call that always sleeps is timed at its sleep, not below it
    sleep = 0.002
    timing = analysis.time_growth(
        lambda xs: time.sleep(sleep), lambda n, rng: [([0] * n,)], [10, 20, 40]
    )
    assert min(timing["seconds"]) >= sleep


def test_regression_time_growth_runs_without_an_outer_tracer():
    # coverage on 3.11 traces every line with sys.settrace: timed under it, Python lines
    # cost more than C builtins, timed slopes shift, and rewrites flipped on 3.11 CI
    def outer(_frame, _event, _arg):
        return None

    seen = []
    prev = sys.gettrace()
    sys.settrace(outer)
    try:
        analysis.time_growth(
            lambda xs: seen.append(sys.gettrace()), lambda n, rng: [([0] * n,)], [10, 20]
        )
        after = sys.gettrace()
    finally:
        sys.settrace(prev)
    assert seen and all(t is None for t in seen)
    assert after is outer


def test_regression_time_growth_control_no_outer_tracer():
    # control: without an outer tracer the timed call sees none and none is left behind
    seen = []
    prev = sys.gettrace()
    sys.settrace(None)
    try:
        analysis.time_growth(
            lambda xs: seen.append(sys.gettrace()), lambda n, rng: [([0] * n,)], [10, 20]
        )
        after = sys.gettrace()
    finally:
        sys.settrace(prev)
    assert seen and all(t is None for t in seen)
    assert after is None


def _logging(log, tag):
    # a function that records which of several timed functions ran
    return lambda xs: log.append(tag)


def test_regression_rewrite_timing_interleaves_calls():
    # target and replacement were timed in separate passes: runner load drift between
    # them moved slope gaps past SLOPE_MARGIN and flipped rewrites on CI
    log = []
    model = lambda n, rng: [([0] * n,), ([1] * n,)]  # noqa: E731
    analysis.time_growths([_logging(log, "f"), _logging(log, "g")], model, [10, 20])
    runs = [log[i : i + analysis.TIME_REPEATS] for i in range(0, len(log), analysis.TIME_REPEATS)]
    assert [r[0] for r in runs] == ["f", "g"] * 4
    assert all(len(set(r)) == 1 for r in runs)


def test_regression_rewrite_timing_control_single_function():
    # control: one function is timed exactly as time_growth times it
    log = []
    model = lambda n, rng: [([0] * n,)]  # noqa: E731
    one = analysis.time_growths([_logging(log, "f")], model, [10, 20, 40])[0]
    assert set(log) == {"f"}
    assert one.keys() == analysis.time_growth(lambda xs: None, model, [10, 20, 40]).keys()
    assert one["sizes"] == [10, 20, 40]


def test_time_growths_of_no_functions_is_empty():
    assert analysis.time_growths([], lambda n, rng: [([0] * n,)], [10, 20]) == []


def test_time_growths_stops_only_the_slow_function():
    # adversarial: one function runs past the limit at the second size, the other
    # keeps being measured at every size
    limit = 0.01

    def slow(xs):
        if len(xs) >= 20:
            time.sleep(limit * 2)

    fast, slowed = analysis.time_growths(
        [lambda xs: None, slow], lambda n, rng: [([0] * n,)], [10, 20, 40], limit
    )
    assert fast["sizes"] == [10, 20, 40]
    assert slowed["sizes"] == [10, 20]
    assert slowed["slope"] is None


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


def test_regression_amortized_while_rejects_a_refilled_container():
    # `q.extend(q)` grows q without a recorded push: the pop count no longer bounds it
    src = (
        "def f(q, n):\n"
        "    for i in range(n):\n"
        "        q.append(i)\n"
        "        while q:\n"
        "            q.extend(q)\n"
        "            q.pop()\n"
        "    return 0\n"
    )
    assert acl.extract_air(src).bound == "O(n^2)"


def test_regression_amortized_while_keeps_a_pop_only_stack():
    src = (
        "def f(q, n):\n"
        "    for i in range(n):\n"
        "        q.append(i)\n"
        "        while q:\n"
        "            q.pop()\n"
        "    return 0\n"
    )
    assert acl.extract_air(src).bound == "O(n)"


DEEP = 3000  # past the interpreter's default recursion limit of 1000


def test_regression_long_chain_does_not_overflow(tmp_path):
    # `x + x + ...` is a left-deep tree: the recursive AIR visitor overflowed
    chain = " + ".join(["x"] * DEEP)
    f = analyze_src(tmp_path, f"def f(a):\n    for x in a:\n        y = {chain}\n    return y\n")[
        "f"
    ]
    assert f["estimated_bound"] == "O(n)"


LONG_METHOD_CHAIN = 16_000  # ~19s when each attribute looked up its parent


def _seq_params(src):
    fn = air_mod.ts_function(air_mod.ts_parse(src))
    return air_mod.AIRExtractor(fn).seq_params


def test_regression_long_method_chain_is_linear(tmp_path):
    # `x.b().b()...`: _sequence_params asked every attribute for its parent,
    # which tree-sitter finds by walking down from the root: quadratic
    chain = "x" + ".b()" * LONG_METHOD_CHAIN
    src = f"def f(a):\n    for x in a:\n        y = {chain}\n    return a\n"
    assert analyze_src(tmp_path, src)["f"]["estimated_bound"] == "O(n)"


def test_method_call_marks_sequence_param():
    # control: `p.append(...)` makes p a sequence parameter
    assert _seq_params("def f(p, q):\n    p.append(q)\n") == {"p"}


def test_adversarial_method_passed_not_called():
    # `g(p.append)` names the method without calling it on p
    assert _seq_params("def f(p, g):\n    g(p.append)\n") == set()


def test_regression_deep_parens_do_not_overflow(tmp_path):
    # the recursive function discovery overflowed before any analysis ran
    src = (
        "x = "
        + "(" * DEEP
        + "1"
        + ")" * DEEP
        + "\ndef f(a):\n    return [b for b in a if b in a]\n"
    )
    assert analyze_src(tmp_path, src)["f"]["estimated_bound"] == "O(n^2)"


def test_regression_iterative_visit_keeps_loop_nesting(tmp_path):
    # control for the explicit-stack visitor: comprehension clauses nest, an
    # else clause and a loop header run outside the loop
    src = (
        "def f(a):\n"
        "    for x in [y for y in a for z in a]:\n"
        "        pass\n"
        "    else:\n"
        "        sorted(a)\n"
        "    return x\n"
    )
    f = analyze_src(tmp_path, src)["f"]
    assert f["nested_loop_bound"] == "O(n^2)"
    assert "sorted(a)" not in " ".join(hidden_codes(f))
