"""Integration tests invoking the CLI via subprocess."""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
SAMPLE = ROOT / "samples" / "sample.py"
BROKEN = ROOT / "samples" / "broken.py"
PROTO = ROOT / "prototypes" / "02_monotonic_frontiers.py"


def _run(*args, timeout=120):
    return subprocess.run(
        [sys.executable, "-m", "quadfix", *args],
        capture_output=True,
        text=True,
        timeout=timeout,
    )


def test_analyze_file():
    out = _run(str(SAMPLE))
    assert out.returncode == 0
    assert "previous_lower" in out.stdout


def test_analyze_json():
    out = _run(str(SAMPLE), "--json")
    assert out.returncode == 0
    report = json.loads(out.stdout)
    assert any(f["name"] == "previous_lower" for f in report["functions"])


def test_analyze_function_filter():
    out = _run(str(SAMPLE), "-f", "previous_lower", "--json")
    report = json.loads(out.stdout)
    names = {f["name"] for f in report["functions"]}
    assert names == {"previous_lower"}


def test_analyze_broken():
    out = _run(str(BROKEN))
    assert out.returncode == 0
    assert "parse" in out.stdout.lower() or "broken" in out.stdout


def test_analyze_run():
    out = _run(str(SAMPLE), "--run", "--sizes", "30,60")
    assert out.returncode == 0


def test_analyze_prove():
    pytest.importorskip("z3")
    out = _run(
        str(SAMPLE),
        "--run",
        "--prove",
        "-f",
        "previous_lower",
        "--sizes",
        "20,40",
        "--prove-timeout",
        "10",
    )
    # the replacement is proved equivalent: no finding, exit 0 (not a crash code)
    assert out.returncode == 0, out.stderr


def test_analyze_missing_file():
    out = _run("/nonexistent/xyz.py")
    assert out.returncode == 2


@pytest.mark.timeout(180)  # the demo is an integration test, not a 15 s unit
def test_demo_quick():
    out = _run("demo", "--quick", timeout=170)
    assert out.returncode == 0
    assert "All self-checks passed" in out.stdout


@pytest.mark.timeout(180)  # --quick: the full-size demo already runs in test_pipeline
def test_demo_show_source():
    out = _run("demo", "--quick", "--show-source", timeout=170)
    assert out.returncode == 0


def test_prove_equivalent():
    pytest.importorskip("z3")
    out = _run("prove", str(PROTO), "nearest_smaller", "nearest_smaller_brute", "-n", "4")
    assert out.returncode == 0
    assert "EQUIVALENT" in out.stdout


def test_prove_counterexample():
    pytest.importorskip("z3")
    out = _run("prove", str(PROTO), "largest_rectangle", "largest_rectangle_brute", "-n", "2")
    assert out.returncode == 1
    assert "raises ValueError" in out.stdout


def test_prove_usage_error():
    out = _run("prove", str(PROTO), "nearest_smaller", "sliding_max_brute")
    assert out.returncode == 2


def test_main_help():
    out = _run("--help")
    assert out.returncode == 0
    assert "usage" in out.stdout.lower()
