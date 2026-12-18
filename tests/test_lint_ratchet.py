"""tools/lint_ratchet.sh: only findings missing from .github/<tool>-baseline.txt
fail, and a linter crash fails instead of reading as "no findings".

Each test runs the script in a temp project whose `uv` is a stub printing a
scripted linter report and exiting with a scripted status."""

from __future__ import annotations

import os
import stat
import subprocess
from pathlib import Path

import pytest

SCRIPT = Path(__file__).resolve().parents[1] / "tools" / "lint_ratchet.sh"
FOUND, CRASHED = 1, 2  # linter exit codes: findings, crash
LIZARD_OLD = "src/quadfix/air.py:10: warning: run has 20 NLOC, 16 CCN"
LIZARD_NEW = "src/quadfix/air.py:99: warning: serialize has 30 NLOC, 17 CCN"
MYPY_OLD = 'src/quadfix/air.py:7: error: "object" has no attribute "x"  [attr-defined]'


def _ratchet(tmp_path, tool, report, status, baseline):
    # A project dir with the baseline and a `uv` stub on PATH; returns the run.
    (tmp_path / ".github").mkdir(exist_ok=True)
    (tmp_path / ".github" / f"{tool}-baseline.txt").write_text(baseline, encoding="utf-8")
    bindir = tmp_path / "bin"
    bindir.mkdir(exist_ok=True)
    (tmp_path / "report.txt").write_text(report, encoding="utf-8")
    stub = bindir / "uv"
    stub.write_text(
        f'#!/bin/sh\ncat "{tmp_path / "report.txt"}"\nexit {status}\n', encoding="utf-8"
    )
    stub.chmod(stub.stat().st_mode | stat.S_IEXEC)
    env = {**os.environ, "PATH": f"{bindir}{os.pathsep}{os.environ['PATH']}"}
    return subprocess.run(
        ["bash", str(SCRIPT), tool],
        cwd=tmp_path,
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )


def test_control_baseline_findings_pass(tmp_path):
    # Control: the baseline's own findings pass, so a failure below is the ratchet's.
    run = _ratchet(tmp_path, "lizard", LIZARD_OLD + "\n", FOUND, "src/quadfix/air.py run\n")
    assert run.returncode == 0, run.stdout + run.stderr


def test_lizard_new_finding_fails(tmp_path):
    run = _ratchet(
        tmp_path, "lizard", f"{LIZARD_OLD}\n{LIZARD_NEW}\n", FOUND, "src/quadfix/air.py run\n"
    )
    assert run.returncode == 1
    assert "src/quadfix/air.py serialize" in run.stdout


def test_mypy_line_numbers_ignored(tmp_path):
    # Moving code shifts line numbers; identity is file + message.
    baseline = 'src/quadfix/air.py: "object" has no attribute "x"  [attr-defined]\n'
    run = _ratchet(tmp_path, "mypy", MYPY_OLD.replace(":7:", ":700:") + "\n", FOUND, baseline)
    assert run.returncode == 0, run.stdout + run.stderr


def test_fixed_finding_reported(tmp_path):
    run = _ratchet(tmp_path, "lizard", "", 0, "src/quadfix/air.py run\n")
    assert run.returncode == 0
    assert "delete from" in run.stdout


@pytest.mark.parametrize("status", [FOUND, CRASHED])
@pytest.mark.parametrize("tool", ["lizard", "mypy"])
def test_regression_linter_crash_fails(tmp_path, tool, status):
    # The inline CI ratchet piped lizard into sort and ended in `|| true`: a crash
    # printed nothing, matched the baseline, and passed. An uncaught Python
    # exception exits 1, the "findings" status, so a 1 without findings is a crash too.
    run = _ratchet(tmp_path, tool, "Traceback (most recent call last):\n", status, "")
    assert run.returncode != 0
    assert "crashed" in run.stderr


def test_adversarial_unknown_tool_rejected(tmp_path):
    run = _ratchet(tmp_path, "pylint", "", 0, "")
    assert run.returncode == CRASHED
    assert "unknown tool" in run.stderr
