"""Tests for tools/cegis_bench.py: the synthesizer benchmark that makes sketch
coverage measurable (which spec, which sketch, what cost)."""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BENCH = ROOT / "tools" / "cegis_bench.py"


def run_bench(*args):
    return subprocess.run(
        [sys.executable, str(BENCH), *args], capture_output=True, text=True, check=False
    )


def test_bench_reports_solutions_per_sketch(tmp_path):
    out = tmp_path / "bench.json"
    r = run_bench("--specs", "suffix_max,nearest", "--out", str(out))
    assert r.returncode == 0, r.stderr
    bench = json.loads(out.read_text())
    assert bench["n_specs"] == 2
    rows = {row["spec"]: row for row in bench["rows"]}
    assert rows["suffix_max"]["solved"] and "running" in rows["suffix_max"]["sketches"]
    assert rows["nearest"]["solved"] and "frontier" in rows["nearest"]["sketches"]
    assert rows["nearest"]["mechanism"] is not None
    assert all(row["seconds"] >= 0 for row in bench["rows"])


def test_bench_quiet_prints_only_the_totals():
    r = run_bench("--specs", "prefix_max", "--quiet")
    assert r.returncode == 0, r.stderr
    assert "synthesized" in r.stdout
    assert "prefix_max" not in r.stdout  # quiet: no per-spec lines


def test_bench_rejects_unknown_specs():
    r = run_bench("--specs", "no_such_spec")
    assert r.returncode != 0
    assert "unknown specs" in r.stderr
