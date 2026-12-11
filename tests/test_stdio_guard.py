"""User code under --run must not take the harness's stdin/stdout/stderr.

A target handed an int path runs `open(1)`: the file object wraps fd 1 and
closes it on exit, the report then fails with EBADF and quadfix exits 1
with no output. Each case runs in a subprocess, so a broken guard cannot
close pytest's own descriptors.
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
import textwrap
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
ENV = {**os.environ, "PYTHONPATH": str(ROOT / "src")}

OPEN_PATH = 'def head(path):\n    with open(path, "rb") as f:\n        return f.read(4)\n'
PLAIN = "def first(xs):\n    return xs[0] if xs else None\n"


def _python(code: str, cwd: Path) -> subprocess.CompletedProcess:
    return subprocess.run(
        [sys.executable, "-c", textwrap.dedent(code)],
        capture_output=True,
        text=True,
        cwd=cwd,
        env=ENV,
        timeout=120,
        check=False,
    )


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


CALLS = {
    "trace_run": "targets.trace_run(hurt, ())",
    "time_growth": "analysis._fastest_call(hurt, (), 0.01)",
}

HURTS = {
    "os_close": "os.close(1); os.close(2)",
    "open_int": "open(1, 'rb').close(); open(2, 'rb').close()",
    "dup2_devnull": "n = os.open(os.devnull, os.O_RDONLY); os.dup2(n, 1); os.dup2(n, 2); os.close(n)",
    "rebind_streams": "sys.stdout = io.StringIO(); sys.stderr = io.StringIO()",
    "close_low_fds": "os.closerange(0, 256)",  # also every fd a small int names
}


def _survives(call: str, hurt: str, tmp_path: Path) -> subprocess.CompletedProcess:
    return _python(
        f"""
        import io, os, sys
        from quadfix import analysis, targets
        targets.trace_run(lambda: None, ())  # the guard's copies exist from here
        def hurt():
            {hurt}
        {call}
        print("stdout alive", flush=True)
        print("stderr alive", file=sys.stderr, flush=True)
        """,
        tmp_path,
    )


def test_control_harness_prints_without_user_call(tmp_path):
    got = _survives("pass", "pass", tmp_path)
    assert got.returncode == 0 and "stdout alive" in got.stdout and "stderr alive" in got.stderr


@pytest.mark.parametrize("call", CALLS)
@pytest.mark.parametrize("hurt", HURTS)
def test_regression_user_call_cannot_close_harness_stdio(call, hurt, tmp_path):
    got = _survives(CALLS[call], HURTS[hurt], tmp_path)
    assert got.returncode == 0, got.stderr
    assert "stdout alive" in got.stdout and "stderr alive" in got.stderr


def test_regression_run_open_int_path_still_reports(tmp_path):
    got = _analyze(OPEN_PATH, tmp_path)
    assert got.returncode == 0, got.stderr
    assert json.loads(got.stdout)["functions"][0]["name"] == "head"


def test_run_control_plain_target_reports(tmp_path):
    got = _analyze(PLAIN, tmp_path)
    assert got.returncode == 0, got.stderr
    assert json.loads(got.stdout)["functions"][0]["name"] == "first"


def test_user_output_still_reaches_stdout(tmp_path):
    """Falsification: the guard restores descriptors, it does not silence the call."""
    got = _survives("targets.trace_run(hurt, ())", "print('from user', flush=True)", tmp_path)
    assert got.stdout.splitlines()[:2] == ["from user", "stdout alive"]


def test_guard_leaks_no_descriptors(tmp_path):
    """Adversarial: thousands of guarded calls, each closing fd 1, hold the fd count flat."""
    got = _python(
        """
        import os
        from quadfix import targets
        def hurt():
            os.close(1)
        targets.trace_run(hurt, ())
        before = len(os.listdir("/proc/self/fd"))
        for _ in range(2000):
            targets.trace_run(hurt, ())
        print(len(os.listdir("/proc/self/fd")) - before)
        """,
        tmp_path,
    )
    assert got.returncode == 0, got.stderr
    assert got.stdout.strip() == "0"


def test_guard_follows_harness_redirect(tmp_path):
    """Adversarial: the harness itself moves fd 1 between calls; the guard keeps the new file."""
    got = _python(
        """
        import os, sys
        from quadfix import targets
        def hurt():
            os.close(1)
        targets.trace_run(hurt, ())
        out = os.open("moved.txt", os.O_WRONLY | os.O_CREAT | os.O_TRUNC)
        os.dup2(out, 1)
        os.close(out)
        targets.trace_run(hurt, ())
        print("to moved", flush=True)
        """,
        tmp_path,
    )
    assert got.returncode == 0, got.stderr
    assert (tmp_path / "moved.txt").read_text() == "to moved\n"
