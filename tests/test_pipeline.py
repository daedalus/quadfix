"""In-process coverage tests: run the full pipeline directly."""

from __future__ import annotations

import argparse
import io
import json
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path

import pytest

import quadfix.acl as acl

ROOT = Path(__file__).resolve().parents[1]
SAMPLE = ROOT / "samples" / "sample.py"
BROKEN = ROOT / "samples" / "broken.py"
PROTO = ROOT / "prototypes" / "02_monotonic_frontiers.py"

Opts = lambda **kw: argparse.Namespace(
    **dict(
        function=None,
        run=False,
        rewrite=None,
        input_gen=None,
        sizes=[50, 100, 200],
        time_sizes=[500, 1000, 2000, 4000],
        budget=3_000_000,
        **kw,
    )
)


def _run(fn, *args, **kw):
    out = io.StringIO()
    with redirect_stdout(out), redirect_stderr(out):
        rc = fn(*args, **kw)
    return rc, out.getvalue()


@pytest.mark.slow
@pytest.mark.timeout(300)  # full sizes take ~1 min; the global 15 s is too tight
def test_full_demo_in_process():
    rc, out = _run(acl.run_demo, [])
    assert rc == 0
    assert "All self-checks passed" in out


@pytest.mark.timeout(180)  # the demo is an integration test, not a 15 s unit
def test_demo_show_source_mutants_seed():
    rc, out = _run(acl.run_demo, ["--quick", "--show-source", "--mutants", "5", "--seed", "3"])
    assert rc == 0


def test_analyze_static_in_process():
    rc, out = _run(acl.run_analyze, [str(SAMPLE)])
    assert rc == 0
    assert "previous_lower" in out


def test_analyze_static_json():
    rc, out = _run(acl.run_analyze, [str(SAMPLE), "--json"])
    assert rc == 0
    report = json.loads(out)
    assert any(f["name"] == "previous_lower" for f in report["functions"])


def test_analyze_broken_json():
    rc, out = _run(acl.run_analyze, [str(BROKEN), "--json"])
    assert rc == 0


def test_analyze_function_filter():
    rc, out = _run(acl.run_analyze, [str(SAMPLE), "-f", "previous_lower", "--json"])
    report = json.loads(out)
    names = {f["name"] for f in report["functions"]}
    assert names == {"previous_lower"}


def test_analyze_stdin(monkeypatch):
    monkeypatch.setattr("sys.stdin", io.StringIO("def f(a):\n    return len(a)\n"))
    rc, out = _run(acl.run_analyze, ["-"])
    assert rc == 0


def test_analyze_missing_file():
    rc, out = _run(acl.run_analyze, ["/nonexistent/xyz.py"])
    assert rc == 2


def test_analyze_run_in_process():
    rc, out = _run(acl.run_analyze, [str(SAMPLE), "--run", "--sizes", "30,60"])
    assert rc == 0


def test_analyze_run_json():
    rc, out = _run(
        acl.run_analyze,
        [str(SAMPLE), "--run", "--json", "--sizes", "30,60", "--time-sizes", "300,600"],
    )
    assert rc == 0


def test_analyze_run_custom_input_gen():
    rc, out = _run(
        acl.run_analyze,
        [
            str(SAMPLE),
            "--run",
            "-f",
            "two_sum",
            "--input-gen",
            "lambda n, rng: [(list(range(n)), -1)]",
            "--sizes",
            "20,40",
        ],
    )
    assert rc == 0


def test_analyze_broken_run():
    rc, out = _run(acl.run_analyze, [str(BROKEN), "--run"])
    assert rc == 0


def test_analyze_prove_in_process():
    pytest.importorskip("z3")
    rc, out = _run(
        acl.run_analyze,
        [
            str(SAMPLE),
            "--run",
            "--prove",
            "-f",
            "previous_lower",
            "--sizes",
            "20,40",
            "--prove-timeout",
            "10",
        ],
    )
    assert rc == 0 or rc == 1


def test_prove_in_process_proved():
    pytest.importorskip("z3")
    rc, out = _run(
        acl.run_prove,
        [
            str(PROTO),
            "nearest_smaller",
            "nearest_smaller_brute",
            "-n",
            "4",
        ],
    )
    assert rc == 0 and "EQUIVALENT" in out


def test_prove_in_process_counterexample():
    pytest.importorskip("z3")
    rc, out = _run(
        acl.run_prove,
        [
            str(PROTO),
            "largest_rectangle",
            "largest_rectangle_brute",
            "-n",
            "2",
        ],
    )
    assert rc == 1 and "COUNTEREXAMPLE" in out


def test_prove_in_process_json():
    pytest.importorskip("z3")
    rc, out = _run(
        acl.run_prove,
        [
            str(PROTO),
            "nearest_smaller",
            "nearest_smaller_brute",
            "-n",
            "4",
            "--json",
        ],
    )
    assert rc == 0
    import json

    data = json.loads(out)
    assert data["status"] == "proved"


def test_prove_usage_error_one_func():
    with pytest.raises(SystemExit) as exc:
        acl.run_prove([str(PROTO), "nearest_smaller"])
    assert exc.value.code == 2


def test_prove_missing_function():
    pytest.importorskip("z3")
    rc, out = _run(acl.run_prove, [str(PROTO), "nope", "also_nope", "-n", "2"])
    assert rc == 2


def test_prove_missing_file():
    pytest.importorskip("z3")
    rc, out = _run(acl.run_prove, ["/nonexistent/zzz.py", "a", "b"])
    assert rc == 2


@pytest.mark.timeout(180)  # the demo is an integration test, not a 15 s unit
def test_main_no_args_demo_quick():
    rc, out = _run(acl.main, ["demo", "--quick"])
    assert rc == 0


def test_main_help():
    rc, out = _run(acl.main, ["--help"])
    assert rc == 0
    assert "usage" in out.lower()


def test_main_analyze_shorthand():
    rc, out = _run(acl.main, [str(SAMPLE), "--json"])
    assert rc == 0


def test_main_prove():
    pytest.importorskip("z3")
    rc, out = _run(
        acl.main,
        [
            "prove",
            str(PROTO),
            "nearest_smaller",
            "nearest_smaller_brute",
            "-n",
            "4",
        ],
    )
    assert rc == 0
