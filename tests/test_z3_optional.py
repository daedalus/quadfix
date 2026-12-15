"""Rule 10: Z3 is optional, so its tests must skip, never fail, without it."""

from __future__ import annotations

import os
import re
import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]

# The prove tests live here; the usage-error ones must keep running without Z3.
PROVE_SUITES = ["tests/test_extra.py", "tests/test_integration.py"]


@pytest.mark.timeout(120)  # a child pytest plus two CLI subprocesses
def test_regression_z3_tests_skip_without_z3(tmp_path):
    """A blocked z3 import must skip the Z3-dependent tests, never fail them."""
    # z3.py raising ModuleNotFoundError on PYTHONPATH shadows an installed z3,
    # so the control runs identically with Z3 (CI, the test extra) and without
    # it. pytest's importorskip skips only on ModuleNotFoundError (9.1+); a
    # plain ImportError would model a broken install and must keep failing.
    (tmp_path / "z3.py").write_text(
        'raise ModuleNotFoundError("No module named \'z3\'", name="z3")\n'
    )
    result = subprocess.run(
        [
            sys.executable,
            "-m",
            "pytest",
            "-q",
            "--no-cov",
            "-p",
            "no:cacheprovider",
            "-k",
            "prove",
            *(str(ROOT / name) for name in PROVE_SUITES),
        ],
        capture_output=True,
        text=True,
        timeout=100,
        cwd=ROOT,
        # extend, not replace: the child must still import quadfix (from the
        # install or the parent's PYTHONPATH); tmp_path only shadows z3
        env=dict(
            os.environ,
            PYTHONPATH=os.pathsep.join(
                filter(None, [str(tmp_path), os.environ.get("PYTHONPATH")])
            ),
        ),
    )
    assert result.returncode == 0, result.stdout + result.stderr
    # Control (Rule 19): the blocker must bite - the Z3-dependent prove tests
    # skipped instead of running on a real z3.
    skipped = re.search(r"(\d+) skipped", result.stdout)
    assert skipped and int(skipped.group(1)) >= 1, result.stdout
    # The z3-independent usage-error tests must still run and pass.
    passed = re.search(r"(\d+) passed", result.stdout)
    assert passed and int(passed.group(1)) >= 1, result.stdout
