"""Non-termination under --run: an aborted call is `unknown`, never a behaviour.

Whether a function halts is undecidable, so every call into user code runs
under a budget and the abort means "don't know". Three guards: a line budget
(code the tracer sees), a wall-clock backstop (code it does not) and a memory
cap (what a C call allocates before returning).
"""

from __future__ import annotations

import gc
import json
import os
import signal
import subprocess
import sys
import threading
import time
import types
from pathlib import Path

import pytest

import quadfix.acl as acl
from quadfix import analysis, targets

try:
    import resource
except ImportError:  # Windows: no rlimits, so the memory cap steps aside
    resource = None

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


class AlarmAfterSettrace(BaseException):
    """A signal handled right after sys.settrace returns (pytest-timeout's alarm)."""


def settrace_then_alarm(monkeypatch):
    """sys.settrace that installs a harness tracer, then delivers SIGALRM: from
    3.12 the call re-instruments loaded code, so an alarm due meanwhile is
    handled right after it returns."""
    real = sys.settrace

    def settrace(fn):
        real(fn)
        if fn is not None and fn.__qualname__.endswith("<locals>.tracer"):
            signal.raise_signal(signal.SIGALRM)

    monkeypatch.setattr(sys, "settrace", settrace)


def on_alarm(*_):
    raise AlarmAfterSettrace


@pytest.mark.parametrize("run", [acl.trace_run, acl.line_cost])
def test_regression_trace_run_tracer_leak(monkeypatch, run):
    """An alarm right after the tracer goes in leaves the caller's tracer, not ours:
    a leaked tracer ran the next test under a spent budget (BudgetExceeded)."""
    prev = sys.gettrace()
    old_handler = signal.signal(signal.SIGALRM, on_alarm)
    settrace_then_alarm(monkeypatch)
    try:
        with pytest.raises(AlarmAfterSettrace):
            run(untracked(LENGTH, "f"), ([1],))
        assert sys.gettrace() is prev
    finally:
        monkeypatch.undo()
        sys.settrace(prev)
        signal.signal(signal.SIGALRM, old_handler)


@pytest.mark.parametrize("run", [acl.trace_run, acl.line_cost])
def test_regression_trace_run_tracer_leak_control(run):
    """Control: without the alarm the caller's tracer is back after a normal call."""
    prev = sys.gettrace()
    run(untracked(LENGTH, "f"), ([1],))
    assert sys.gettrace() is prev


def alarm_after_call(monkeypatch, owner, name, when):
    """Wrap owner.name so SIGALRM is delivered right after a call `when` accepts
    returns: an alarm due during a slow call is handled as it returns."""
    real = getattr(owner, name)

    def wrapped(*args):
        result = real(*args)
        if when(*args):
            signal.raise_signal(signal.SIGALRM)
        return result

    monkeypatch.setattr(owner, name, wrapped)


def outer_tracer(_frame, _event, _arg):
    return None  # a caller's global tracer (coverage): sees calls, traces no lines


def test_regression_trace_run_restore_stdio_skipped(monkeypatch):
    """An alarm as settrace(prev) returns in the finally still restores sys.stdout:
    a flat finally left the call's prints, and the report, on stderr."""
    stdout, prev = sys.stdout, sys.gettrace()
    restoring = lambda fn: fn is prev  # noqa: E731 - the second settrace call
    old_handler = signal.signal(signal.SIGALRM, on_alarm)
    alarm_after_call(monkeypatch, sys, "settrace", restoring)
    try:
        with pytest.raises(AlarmAfterSettrace):
            acl.trace_run(untracked(LENGTH, "f"), ([1],))
        assert sys.gettrace() is prev
        assert sys.stdout is stdout
    finally:
        monkeypatch.undo()
        sys.settrace(prev)
        sys.stdout = stdout
        signal.signal(signal.SIGALRM, old_handler)


@pytest.mark.parametrize(
    "owner, name, when",
    [
        (sys, "settrace", lambda fn: fn is None),  # the outer tracer switched off
        (analysis, "restore_stdio", lambda _saved: True),  # the streams given back
    ],
)
def test_regression_fastest_call_alarm_restores_state(monkeypatch, owner, name, when):
    """_fastest_call: an alarm after either slow step gives back the outer tracer,
    the cycle collector and sys.stdout (it left coverage off and gc disabled)."""
    stdout, prev, collecting = sys.stdout, sys.gettrace(), gc.isenabled()
    old_handler = signal.signal(signal.SIGALRM, on_alarm)
    gc.enable()
    sys.settrace(outer_tracer)
    alarm_after_call(monkeypatch, owner, name, when)
    try:
        with pytest.raises(AlarmAfterSettrace):
            analysis._fastest_call(untracked(LENGTH, "f"), ([1],), 0.5)
        assert sys.gettrace() is outer_tracer
        assert gc.isenabled()
        assert sys.stdout is stdout
    finally:
        monkeypatch.undo()
        sys.settrace(prev)
        sys.stdout = stdout
        (gc.enable if collecting else gc.disable)()
        signal.signal(signal.SIGALRM, old_handler)


def test_regression_fastest_call_alarm_control_normal_call():
    """Control: a normal timed call gives back the same tracer, gc and stdout."""
    stdout, prev, collecting = sys.stdout, sys.gettrace(), gc.isenabled()
    gc.enable()
    sys.settrace(outer_tracer)
    try:
        assert analysis._fastest_call(untracked(LENGTH, "f"), ([1],), 0.5) is not None
        assert sys.gettrace() is outer_tracer
        assert gc.isenabled()
        assert sys.stdout is stdout
    finally:
        sys.settrace(prev)
        (gc.enable if collecting else gc.disable)()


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


PKG = "qf_relpkg"  # unique top-level name: no clash with an installed package


@pytest.fixture
def relative_package(isolated_import, tmp_path):
    """tmp/qf_relpkg/{__init__,sib}.py; returns a path for the importing module.
    Drops the package's sys.modules entries afterwards."""
    pkg = tmp_path / PKG
    pkg.mkdir()
    (pkg / "__init__.py").write_text("")
    yield pkg
    for name in [m for m in sys.modules if m == PKG or m.startswith(PKG + ".")]:
        del sys.modules[name]


def test_regression_run_imports_package_relative_module(relative_package):
    """`from .sib import X` in a package file: Python's own `-m` import is the
    independent side; load_target must agree with it."""
    (relative_package / "sib.py").write_text("X = 7\n")
    src = "from .sib import X\n\nY = X + 1\n"
    namespace = acl.load_target(str(relative_package / "mod.py"), src, 1000)
    assert namespace["Y"] == 8
    assert namespace["__package__"] == PKG


def test_regression_run_package_sibling_import_is_budgeted(relative_package):
    """Adversarial: a sibling's top-level spin, reached by relative import, is
    stopped. Its lines are not the target's, so the wall clock stops it."""
    (relative_package / "sib.py").write_text(TOP_SPIN)
    start = time.perf_counter()
    with pytest.raises(targets.BudgetExceeded):
        acl.load_target(str(relative_package / "mod.py"), "from .sib import X\n", 1000, 0.3)
    assert time.perf_counter() - start < 10


def test_regression_run_module_outside_package_has_no_package(isolated_import):
    """Control: a file with no __init__.py beside it keeps an empty __package__."""
    namespace = acl.load_target(isolated_import, TOP_PLAIN, 1000)
    assert not namespace.get("__package__")


DUP = (
    "def dup(a):\n    for i in range(len(a)):\n        for j in range(i + 1, len(a)):\n"
    "            if a[i] == a[j]:\n                return True\n    return False\n"
)


def _rewrite_cli(src: str, source: Path, out: Path) -> dict:
    """The one rewrite of `source`, through the command line."""
    source.write_text(src)
    env = {**os.environ, "PYTHONPATH": str(Path(targets.__file__).parents[1])}
    command = [sys.executable, "-m", "quadfix", str(source), "--rewrite", str(out), "--json"]
    got = subprocess.run(command, capture_output=True, text=True, env=env, timeout=50, check=False)
    [row] = json.loads(got.stdout)["rewrites"]
    return row


@pytest.mark.parametrize("header", ["", "from .sib import X\n\n"], ids=["control", "relative"])
def test_regression_rewrite_keeps_package(relative_package, tmp_path, header):
    """The copy lands outside the package; its relative imports still resolve."""
    (relative_package / "sib.py").write_text("X = 7\n")
    out = tmp_path / "out" / "mod.py"
    row = _rewrite_cli(header + DUP, relative_package / "mod.py", out)
    assert row["applied"], row["counterexample"]
    assert out.read_text().startswith(header)
    assert out.read_text() != header + DUP


def test_rewrite_into_other_package_uses_source(relative_package, tmp_path):
    """Adversarial: the copy lands in a package with its own, different `sib`."""
    (relative_package / "sib.py").write_text("X = 7\n")
    other = tmp_path / "qf_other"
    other.mkdir()
    (other / "__init__.py").write_text("")
    (other / "sib.py").write_text("X = 8\n")
    src = "from .sib import X\n\nassert X == 7\n\n" + DUP
    row = _rewrite_cli(src, relative_package / "mod.py", other / "mod.py")
    assert row["applied"], row["counterexample"]


def test_rewrite_missing_sibling_is_an_error(relative_package):
    """Falsification: a sibling that does not exist still fails the import."""
    path = str(relative_package / "mod.py")
    with pytest.raises(ImportError):
        acl.load_target("elsewhere.py", "from .absent import X\n", 1000, None, path)


ARGV_AT_TOP = "import sys\n\nSEEN = list(sys.argv)\n\ndef late(xs):\n    return list(sys.argv)\n"


def test_regression_target_argv_is_its_own(isolated_import, monkeypatch):
    """quadfix's own arguments never reach the program, at import or in a call:
    a script writing to sys.argv[1] overwrote the file under analysis."""
    monkeypatch.setattr(sys, "argv", ["quadfix", "precious.py", "--run"])
    namespace = acl.load_target(isolated_import, ARGV_AT_TOP, 1000)
    assert namespace["SEEN"] == [isolated_import]
    assert targets.trace_run(namespace["late"], ([],))[0] == ("ok", [isolated_import])


def test_target_argv_restored_on_error(isolated_import, monkeypatch):
    """Adversarial: a program that rebinds sys.argv and then fails to import."""
    argv = ["quadfix", "precious.py"]
    monkeypatch.setattr(sys, "argv", argv)
    with pytest.raises(ZeroDivisionError):
        acl.load_target(isolated_import, "import sys\nsys.argv = []\n1 / 0\n", 1000)
    assert sys.argv is argv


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


# ---- gap 4: a memory backstop for what a C call allocates --------------------
#
# The line tracer counts Python lines and the wall clock raises between
# bytecodes: neither stops `open(3, "rb").read()` on /dev/urandom, which
# allocated until the OOM killer took the process (quadfix on itself).

READ_ALL = "def f(path):\n    with open(path, 'rb') as fh:\n        return fh.read()\n"
MEMORY = 8 * 1024 * 1024  # small headroom: the test reads a few MiB, not a few hundred
NEEDS_CAP = pytest.mark.skipif(
    resource is None
    or not hasattr(resource, "RLIMIT_AS")
    or not os.path.exists("/proc/self/statm"),
    reason="the memory cap needs RLIMIT_AS and /proc/self/statm (Linux)",
)


def sparse_file(tmp_path, size: int) -> str:
    """A file of `size` bytes that costs no disk: reading it still allocates `size`."""
    path = tmp_path / "sparse.bin"
    with open(path, "wb") as fh:
        fh.truncate(size)
    return str(path)


@NEEDS_CAP
def test_regression_memory_budget_stops_a_big_read(tmp_path):
    read_all = acl.load(READ_ALL, "memory_read")
    got, _ = acl.trace_run(read_all, (sparse_file(tmp_path, 16 * MEMORY),), 1000, memory=MEMORY)
    assert acl.is_unknown(got)


@NEEDS_CAP
def test_regression_memory_budget_control_small_read_is_ok(tmp_path):
    """Control: a read under the headroom is still an ordinary behaviour."""
    path = tmp_path / "small.bin"
    path.write_bytes(b"x" * 1024)
    read_all = acl.load(READ_ALL, "memory_read_small")
    got, _ = acl.trace_run(read_all, (str(path),), 1000, memory=MEMORY)
    assert got == ("ok", b"x" * 1024)


GREEDY = (
    "def f(path):\n"
    "    with open(path, 'rb') as fh:\n"
    "        try:\n"
    "            fh.read()\n"
    "        except MemoryError:\n"
    "            return 'capped'\n"
    "        return 'read it all'\n"
)


@NEEDS_CAP
def test_regression_memory_budget_holds_when_target_catches_memory_error(tmp_path):
    """Adversarial: a target's own `except MemoryError` sees the abort, and the
    process limit is handed back afterwards (the next call reads normally)."""
    greedy = acl.load(GREEDY, "memory_swallow")
    before = resource.getrlimit(resource.RLIMIT_AS)
    got, _ = acl.trace_run(greedy, (sparse_file(tmp_path, 16 * MEMORY),), 1000, memory=MEMORY)
    assert got == ("ok", "capped")
    assert resource.getrlimit(resource.RLIMIT_AS) == before


def trace_switches(monkeypatch, work):
    """How often work() turns tracing on or off (one tracer for another is neither)."""
    real, switches = sys.settrace, []

    def settrace(fn):
        if (fn is None) != (sys.gettrace() is None):
            switches.append(fn)
        real(fn)

    monkeypatch.setattr(sys, "settrace", settrace)
    try:
        work()
    finally:
        monkeypatch.undo()
    return len(switches)


@pytest.fixture
def no_outer_tracer():
    # coverage on 3.11 traces with settrace: under it nothing is ever switched
    prev = sys.gettrace()
    sys.settrace(None)
    yield
    sys.settrace(prev)


def test_regression_tracing_switched_per_call(monkeypatch, no_outer_tracer):
    """From 3.12 the interpreter counts each switch and refuses after 2**24
    (`OverflowError: events set too many times`): matching took two per case, and a
    full test run ended there. A match must not cost switches per case."""
    src = next(s for n, _spec, _d, s in acl.LIBRARY_SOURCES if n == "two_sum_pairs")
    fn = acl.load(src, "t")
    per_call = trace_switches(monkeypatch, lambda: [acl.trace_run(fn, ([1], 2)) for _ in range(9)])
    assert per_call == 18  # control: the counter sees them

    result = []
    switches = trace_switches(monkeypatch, lambda: result.append(acl.identify(fn, 3_000_000)))
    name, checked, _note = result[0]
    assert name == "two_sum" and switches < checked / 100
    spec = acl.SPECS[name]
    switches = trace_switches(
        monkeypatch, lambda: result.append(analysis.widened_difference(fn, fn, spec, 3_000_000))
    )
    assert result[1][2] > 100 and switches < result[1][2] / 100


def test_held_tracer_keeps_the_budget(no_outer_tracer):
    spin = acl.load("def spin(a):\n    while True:\n        a = a\n", "t")
    count = acl.load(
        "def count(a):\n    n = 0\n    for _ in a:\n        n += 1\n    return n\n", "t"
    )
    alone = acl.trace_run(count, ([1, 2],), 100)
    with targets.held_tracer():
        held = sys.gettrace()
        for _ in range(3):  # a spent budget unsets the tracer: the next run needs it back
            assert acl.trace_run(spin, (1,), 100)[0][0] == UNKNOWN[0]
            assert sys.gettrace() is held
            assert acl.trace_run(count, ([1, 2],), 100) == alone
    assert sys.gettrace() is None


def test_held_tracer_gives_back_the_callers(no_outer_tracer):
    outer = lambda *_: None  # noqa: E731
    sys.settrace(outer)
    with targets.held_tracer():
        assert sys.gettrace() is outer  # one is installed already: nothing to hold
    assert sys.gettrace() is outer
    sys.settrace(None)
    with pytest.raises(KeyError), targets.held_tracer(), targets.held_tracer():
        raise KeyError
    assert sys.gettrace() is None
