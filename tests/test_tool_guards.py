"""Importing a script of tools/ runs nothing: `--run` on it stopped at its
argument parser (`import_error: SystemExit: 2`)."""

from __future__ import annotations

import os
import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
TOOLS = ROOT / "tools"
SCRIPTS = sorted([*TOOLS.glob("*.py"), *(TOOLS / "tree_pipeline").glob("*.py")])
# modules outside the test environment's own dependencies: CI has no impactguard
NEEDS = {
    **dict.fromkeys(["cp.py", "cube.py", "rref.py", "tensor.py"], "numpy"),
    "impactguard_staged.py": "impactguard",
}
ENV = {**os.environ, "PYTHONPATH": str(ROOT / "src")}
UNGUARDED = "import argparse\nargparse.ArgumentParser().parse_args()\n"

# imported by path, with an argument that every parser rejects
IMPORT = (
    "import runpy, sys\n"
    "path = sys.argv[1]\n"
    "sys.path.insert(0, path.rpartition('/')[0])\n"
    "sys.argv = [path, '--no-such-option']\n"
    "runpy.run_path(path, run_name='imported')\n"
)


def _import(script: Path, cwd: Path) -> subprocess.CompletedProcess:
    command = [sys.executable, "-c", IMPORT, script.as_posix()]
    return subprocess.run(
        command, capture_output=True, text=True, cwd=cwd, env=ENV, timeout=50, check=False
    )


def test_control_unguarded_script_is_caught(tmp_path):
    script = tmp_path / "tool.py"
    script.write_text(UNGUARDED)
    assert _import(script, tmp_path).returncode == 2


@pytest.mark.parametrize("script", SCRIPTS, ids=lambda p: p.name)
def test_regression_tool_import_runs_nothing(script, tmp_path):
    if script.name in NEEDS:
        pytest.importorskip(NEEDS[script.name])
    got = _import(script, tmp_path)
    assert got.returncode == 0, got.stderr
    assert got.stdout == ""
    assert list(tmp_path.iterdir()) == []
