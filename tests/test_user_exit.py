"""`sys.exit()` in user code under --run is a behaviour, not the harness's exit.

`SystemExit` is a BaseException: `except Exception` around a call let it
through and quadfix exited with the target's status and no report.
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

from quadfix import analysis, targets
from quadfix.common import run_safe

ROOT = Path(__file__).resolve().parent.parent
ENV = {**os.environ, "PYTHONPATH": str(ROOT / "src")}
EXITED = ("raise", "SystemExit")

EXIT_IN_FUNCTION = "import sys\n\ndef bail(xs):\n    sys.exit(1)\n"
EXIT_AT_TOP = "import sys\n\nsys.exit(3)\n\ndef never(xs):\n    return xs\n"


def _bail(*_args):
    sys.exit(1)


def _bail_zero(*_args):
    sys.exit(0)


def _interrupt(*_args):
    raise KeyboardInterrupt


def _analyze(src: str, tmp_path: Path) -> subprocess.CompletedProcess:
    target = tmp_path / "target.py"
    target.write_text(src)
    return subprocess.run(
        [sys.executable, "-m", "quadfix", str(target), "--run", "--json"],
        capture_output=True,
        text=True,
        cwd=tmp_path,
        env=ENV,
        timeout=300,
        check=False,
    )


def test_control_exception_is_a_behaviour():
    assert targets.trace_run(lambda: 1 / 0, ())[0] == ("raise", "ZeroDivisionError")


@pytest.mark.parametrize("fn", [_bail, _bail_zero])
def test_regression_trace_run_sys_exit_is_a_behaviour(fn):
    assert targets.trace_run(fn, ())[0] == EXITED


@pytest.mark.parametrize("fn", [_bail, _bail_zero])
def test_regression_run_safe_sys_exit_is_a_behaviour(fn):
    assert run_safe(fn, ()) == EXITED


def test_regression_time_growth_sys_exit_is_timed():
    assert analysis._fastest_call(_bail, (), 0.01) is not None


def test_keyboard_interrupt_still_stops_quadfix():
    """Falsification: only SystemExit joins the behaviours; Ctrl-C is the user's."""
    with pytest.raises(KeyboardInterrupt):
        targets.trace_run(_interrupt, ())
    with pytest.raises(KeyboardInterrupt):
        run_safe(_interrupt, ())


def test_regression_top_level_sys_exit_is_an_import_error():
    """Adversarial: a module that exits while imported must not load half-run."""
    with pytest.raises(SystemExit):
        targets.load_target("<exit-at-top>", EXIT_AT_TOP)


def test_regression_run_sys_exit_in_function_still_reports(tmp_path):
    got = _analyze(EXIT_IN_FUNCTION, tmp_path)
    assert got.returncode == 0, got.stderr
    assert json.loads(got.stdout)["functions"][0]["name"] == "bail"


def test_regression_run_sys_exit_at_import_reports_import_error(tmp_path):
    got = _analyze(EXIT_AT_TOP, tmp_path)
    assert got.returncode == 0, got.stderr
    assert "SystemExit" in json.loads(got.stdout)["import_error"]


# -- any other BaseException: `asyncio.CancelledError`, a project's own class ---

RAISES = """
import asyncio
import sys


class Stop(BaseException):
    pass


def exits(xs):
    if len(xs) == 2:
        sys.exit(0)
    return 0


def stops(xs):
    if len(xs) == 2:
        raise Stop
    return 0


def cancels(xs):
    raise asyncio.CancelledError


def zero(xs):
    return 0
"""
STOP_AT_TOP = "class Stop(BaseException):\n    pass\n\nraise Stop\n"


class _Stop(BaseException):
    pass


def _stop(*_args):
    raise _Stop


def _over_budget(*_args):
    raise targets.BudgetExceeded("over")


def _prove(src: str, tmp_path: Path, *names: str) -> subprocess.CompletedProcess:
    target = tmp_path / "target.py"
    target.write_text(src)
    return subprocess.run(
        [sys.executable, "-m", "quadfix", "prove", str(target), *names, "-n", "3"],
        capture_output=True,
        text=True,
        cwd=tmp_path,
        env=ENV,
        timeout=60,
        check=False,
    )


def test_regression_base_exception_is_a_behaviour():
    assert targets.trace_run(_stop, ())[0] == ("raise", "_Stop")
    assert run_safe(_stop, ()) == ("raise", "_Stop")
    assert analysis._fastest_call(_stop, (), 0.01) is not None


def test_budget_abort_is_never_a_behaviour():
    """Falsification: quadfix's own abort is no answer, so it must not become one."""
    assert targets.trace_run(_over_budget, ())[0] == ("unknown", "BudgetExceeded")
    with pytest.raises(targets.BudgetExceeded):
        run_safe(_over_budget, ())


def test_regression_run_base_exception_still_reports(tmp_path):
    got = _analyze(RAISES, tmp_path)
    assert got.returncode == 0, got.stderr
    assert "cancels" in {fn["name"] for fn in json.loads(got.stdout)["functions"]}


def test_control_prove_accepts_a_function_against_itself(tmp_path):
    pytest.importorskip("z3")
    got = _prove(RAISES, tmp_path, "zero", "zero")
    assert got.returncode == 0, got.stderr
    assert "EQUIVALENT" in got.stdout


@pytest.mark.parametrize("name", ["exits", "stops"])
def test_regression_prove_target_exit_is_not_a_proof(name, tmp_path):
    """`sys.exit(0)` in a target ended `prove` with status 0: proved, no output."""
    pytest.importorskip("z3")
    got = _prove(RAISES, tmp_path, name, "zero")
    assert got.returncode == 1, got.stderr
    assert "COUNTEREXAMPLE" in got.stdout


def test_regression_prove_base_exception_at_import_is_usage_error(tmp_path):
    """Adversarial: the traceback's status 1 read as a counterexample."""
    pytest.importorskip("z3")
    got = _prove(STOP_AT_TOP, tmp_path, "f", "g")
    assert got.returncode == 2, got.stderr
    assert "Traceback" not in got.stderr
