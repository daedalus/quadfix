"""Non-termination under --run: an aborted call is `unknown`, never a behaviour.

Whether a function halts is undecidable, so every call into user code runs
under a budget and the abort means "don't know". Two guards: a line budget
(code the tracer sees) and a wall-clock backstop (code it does not).
"""

from __future__ import annotations

import signal
import sys
import threading
import time
import types

import pytest

import quadfix.acl as acl
from quadfix import targets

UNTRACKED_FILE = "/nonexistent/untracked_runaway.py"  # the line tracer skips it

SPIN = "def f(a):\n    while True:\n        pass\n"
SWALLOW = (
    "def f(a):\n"
    "    try:\n"
    "        while True:\n"
    "            pass\n"
    "    except Exception:\n"
    "        pass\n"
    "    return 1\n"
)
LENGTH = "def f(a):\n    return len(a)\n"
UNKNOWN = ("unknown", "BudgetExceeded")


def untracked(src: str, name: str):
    """A function whose frames the line tracer does not count (a helper module)."""
    namespace: dict = {}
    exec(compile(src, UNTRACKED_FILE, "exec"), namespace)  # noqa: S102 - test fixture
    return namespace[name]


def model(n, rng):
    return [([0] * n,)]


# ---- gap 2: an abort is `unknown`, not a normal behaviour ---------------------


def test_regression_budget_abort_is_unknown_not_raise():
    spin = acl.load(SPIN, "budget_spin")
    got, _ = acl.trace_run(spin, ([1],), 100)
    assert acl.is_unknown(got)
    assert got[0] == "unknown"


def test_regression_budget_abort_control_terminating_call_is_ok():
    """Control: a call that finishes is still an ordinary behaviour."""
    length = acl.load(LENGTH, "budget_length")
    got, _ = acl.trace_run(length, ([1, 2, 3],), 100)
    assert got == ("ok", 3)
    assert not acl.is_unknown(got)
    assert acl.same_behaviour(got, got)  # the reference agrees with itself


def test_regression_unknown_never_equals_anything():
    """Falsification: two aborts are not 'the same behaviour'."""
    assert not acl.same_behaviour(UNKNOWN, UNKNOWN)
    assert not acl.same_behaviour(UNKNOWN, ("ok", 1))
    assert not acl.same_behaviour(("ok", 1), UNKNOWN)
    # control: the comparison still accepts equal values
    assert acl.same_behaviour(("ok", 1), ("ok", 1))
    assert acl.same_behaviour(("raise", "ValueError"), ("raise", "ValueError"))


def test_regression_target_exception_named_budget_exceeded_is_a_behaviour():
    """Adversarial: a target's own exception with that name is not an abort."""
    src = (
        "class BudgetExceeded(Exception):\n"
        "    pass\n"
        "\n"
        "\n"
        "def boom(a):\n"
        "    raise BudgetExceeded('mine')\n"
    )
    boom = acl.load(src, "boom")
    got, _ = acl.trace_run(boom, ([1],), 100)
    assert got == ("raise", "BudgetExceeded")
    assert not acl.is_unknown(got)


@pytest.mark.parametrize(
    ("old_src", "new_src"),
    [(SPIN, SPIN), (SPIN, LENGTH), (LENGTH, SPIN)],
    ids=["both-diverge", "original-diverges", "rewrite-diverges"],
)
def test_regression_fragment_difference_inconclusive_when_either_aborts(old_src, new_src):
    old = acl.load(old_src, "frag_old")
    new = acl.load(new_src, "frag_new")
    cex, checked = acl.fragment_difference(old, new, model, 200)
    assert cex is not None, "an unfinished comparison must not count as equal"
    assert checked == 0
    assert "inconclusive" in str(cex)


def test_regression_fragment_difference_control_equal_functions_pass():
    """Control: the same terminating function compared with itself is equal."""
    f = acl.load(LENGTH, "frag_same")
    cex, checked = acl.fragment_difference(f, f, model, 200)
    assert cex is None
    assert checked >= 1


def test_regression_verify_fragment_edit_withholds_when_inconclusive():
    old = acl.load(SPIN.replace("def f", "def outer"), "edit_old")
    new = acl.load(SPIN.replace("def f", "def outer"), "edit_new")
    key = f"outer{acl.FRAGMENT_MARK}0"
    opts = types.SimpleNamespace(budget=200, sizes=[4, 8])
    row = acl.verify_fragment_edit(
        key, "unique", "test", {"outer": new}, {key: old}, {key: model}, opts
    )
    assert row["verified"] is False
    assert "inconclusive" in row["counterexample"]


def test_regression_identify_reports_inconclusive_not_a_mismatch():
    spin = acl.load(SPIN, "ident_spin")
    spec, checked, note = acl.identify(spin, 200)
    assert spec is None
    assert checked == 0
    assert "inconclusive" in note


def test_regression_measure_target_over_budget_label():
    spin = acl.load(SPIN, "measure_spin")
    result = acl.measure_target(spin, model, [4, 8], 200)
    assert result["slope"] is None
    assert result["label"] == "over line budget"


# ---- gap 1: a wall-clock backstop for code the line tracer cannot see ---------


def test_regression_wall_clock_stops_untracked_python_loop():
    spin = untracked(SPIN, "f")
    start = time.perf_counter()
    got, _ = acl.trace_run(spin, ([1],), 1000, seconds=0.3)
    assert acl.is_unknown(got)
    assert time.perf_counter() - start < 10


def test_regression_wall_clock_control_fast_call_unaffected():
    length = untracked(LENGTH, "f")
    got, _ = acl.trace_run(length, ([1, 2],), 1000, seconds=0.3)
    assert got == ("ok", 2)


def test_regression_wall_clock_survives_except_exception():
    """Adversarial: a target's `except Exception` cannot swallow the abort."""
    swallow = untracked(SWALLOW, "f")
    got, _ = acl.trace_run(swallow, ([1],), 1000, seconds=0.3)
    assert acl.is_unknown(got)


def test_regression_line_budget_survives_except_exception():
    """Adversarial: the tracer stops after its first raise, so a target that
    swallowed the abort inside a loop would run on uncounted, forever."""
    src = (
        "def f(a):\n"
        "    while True:\n"
        "        try:\n"
        "            pass\n"
        "        except Exception:\n"
        "            pass\n"
    )
    loop = acl.load(src, "budget_swallow")
    got, _ = acl.trace_run(loop, ([1],), 100)
    assert acl.is_unknown(got)


def test_regression_wall_clock_restores_outer_alarm():
    """Falsification: the guard hands back the caller's handler and timer."""

    def outer(*_):
        raise AssertionError("outer alarm must not fire during this test")

    old_handler = signal.signal(signal.SIGALRM, outer)
    old_timer = signal.setitimer(signal.ITIMER_REAL, 60)
    try:
        length = untracked(LENGTH, "f")
        acl.trace_run(length, ([1],), 1000, seconds=0.5)
        assert signal.getsignal(signal.SIGALRM) is outer
        remaining, _ = signal.getitimer(signal.ITIMER_REAL)
        assert 0 < remaining <= 60
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, old_handler)
        if old_timer[0]:
            signal.setitimer(signal.ITIMER_REAL, *old_timer)


def test_regression_wall_clock_does_not_mask_an_earlier_outer_alarm():
    """Adversarial: a caller's shorter deadline still wins (e.g. pytest-timeout)."""

    class OuterAlarm(BaseException):
        pass

    def outer(*_):
        raise OuterAlarm

    old_handler = signal.signal(signal.SIGALRM, outer)
    old_timer = signal.setitimer(signal.ITIMER_REAL, 0.2)
    try:
        spin = untracked(SPIN, "f")
        with pytest.raises(OuterAlarm):
            acl.trace_run(spin, ([1],), 1000, seconds=30)
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, old_handler)
        if old_timer[0]:
            signal.setitimer(signal.ITIMER_REAL, *old_timer)


def test_wall_clock_off_the_main_thread_runs_normally():
    """Signals only reach the main thread: elsewhere the guard steps aside."""
    length = untracked(LENGTH, "f")
    out: list = []
    worker = threading.Thread(target=lambda: out.append(acl.trace_run(length, ([1, 2],), 1000)))
    worker.start()
    worker.join(timeout=10)
    assert out
    assert out[0][0] == ("ok", 2)


def test_regression_time_growth_stops_a_runaway_call(monkeypatch):
    monkeypatch.setattr(targets, "CALL_SECONDS", 0.3)
    spin = untracked(SPIN, "f")
    start = time.perf_counter()
    result = acl.time_growth(spin, model, [4, 8, 16])
    assert time.perf_counter() - start < 10
    assert result["slope"] is None, "a stopped call must not read as constant time"
    assert result["label"] == "over time limit"


def test_regression_time_growth_control_terminating_function_is_timed():
    length = untracked(LENGTH, "f")
    result = acl.time_growth(length, model, [4, 8, 16])
    assert result["sizes"] == [4, 8, 16]


# ---- gap 3: the target's own top-level code runs under the same budget --------

TOP_SPIN = "while True:\n    pass\n"
TOP_SWALLOW = "while True:\n    try:\n        pass\n    except Exception:\n        pass\n"
TOP_PLAIN = "X = sum(range(10))\n"


@pytest.fixture
def isolated_import(monkeypatch, tmp_path):
    """load_target registers the file and its directory; undo both after the test."""
    monkeypatch.setattr(targets, "TRACKED_FILES", set())
    monkeypatch.setattr(sys, "path", list(sys.path))
    return str(tmp_path / "target.py")


def test_regression_target_import_loop_is_budgeted(isolated_import):
    start = time.perf_counter()
    with pytest.raises(targets.BudgetExceeded):
        acl.load_target(isolated_import, TOP_SPIN, 1000)
    assert time.perf_counter() - start < 10


def test_regression_target_import_control_plain_module_loads(isolated_import):
    """Control: a terminating module imports under the same budget."""
    namespace = acl.load_target(isolated_import, TOP_PLAIN, 1000)
    assert namespace["X"] == sum(range(10))


def test_regression_target_import_survives_except_exception(isolated_import):
    """Adversarial: a top-level `except Exception` cannot swallow the abort."""
    with pytest.raises(targets.BudgetExceeded):
        acl.load_target(isolated_import, TOP_SWALLOW, 1000)


def test_regression_target_import_wall_clock_stops_untracked_work(isolated_import):
    """Adversarial: top-level work the tracer cannot count (C code) is still stopped."""
    src = "import time\n\ntime.sleep(60)\n"
    start = time.perf_counter()
    with pytest.raises(targets.BudgetExceeded):
        acl.load_target(isolated_import, src, 1000, 0.3)
    assert time.perf_counter() - start < 10


def test_regression_analyze_reports_import_over_budget(isolated_import):
    opts = types.SimpleNamespace(
        function=None, run=True, rewrite=None, input_gen=None, sizes=[4], budget=1000
    )
    report = acl.analyze_program(isolated_import, TOP_SPIN, opts)
    assert report["import_error"].startswith("BudgetExceeded")


RAISES = "def f(a):\n    raise TypeError('missing keyword argument')\n"


def test_regression_fragment_difference_all_raised_is_inconclusive():
    """Every input raised on both sides: nothing was compared, not 'equal'
    (gadgets._scan_x86 in the fuzzer was 'verified' this way)."""
    f = acl.load(RAISES, "frag_raises")
    cex, checked = acl.fragment_difference(f, f, model, 200)
    assert cex is not None
    assert "inconclusive" in str(cex)


def test_regression_fragment_difference_some_raised_still_compares():
    """Control: raising on some inputs is behaviour; one normal return is enough."""
    src = "def f(a):\n    if not a:\n        raise ValueError('empty')\n    return len(a)\n"
    f = acl.load(src, "frag_some_raise")
    cex, checked = acl.fragment_difference(f, f, model, 200)
    assert cex is None
    assert checked >= 1
