"""Smoke and regression tests for acl.py (run: pytest -q --timeout=15)."""
import argparse
import random
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

import acl  # noqa: E402

SAMPLE = ROOT / "samples" / "sample.py"
BROKEN = ROOT / "samples" / "broken.py"


def opts(**kw):
    base = dict(function=None, run=False, rewrite=None, input_gen=None,
                sizes=[50, 100, 200], time_sizes=[500, 1000, 2000, 4000],
                budget=3_000_000)
    base.update(kw)
    return argparse.Namespace(**base)


def by_name(report):
    return {f["name"]: f for f in report["functions"]}


def test_demo_self_checks_pass():
    out = subprocess.run([sys.executable, str(ROOT / "acl.py"), "demo", "--quick"],
                         capture_output=True, text=True, timeout=120)
    assert out.returncode == 0, out.stdout[-2000:]
    assert "All self-checks passed." in out.stdout


def test_static_bounds_and_hints():
    report = acl.analyze_program(str(SAMPLE), SAMPLE.read_text(), opts())
    f = by_name(report)
    assert f["previous_lower"]["estimated_bound"] == "O(n^2)"
    assert any("monotonic stack" in h for h in f["previous_lower"]["hints"])
    assert any("dict of complements" in h for h in f["two_sum"]["hints"])
    assert f["unique_in_order"]["estimated_bound"] == "O(n^2)"
    assert f["drain"]["estimated_bound"] == "O(n^2)"
    assert {"outer.inner", "Grid.pairs", "fetch_all", "<module>"} <= set(f)


def test_amortized_stack_is_linear():
    src = acl.LIBRARY_SOURCES[1][3]          # nearest_stack
    air = acl.extract_air(src)
    assert air.naive_bound == "O(n^2)" and air.bound == "O(n)"


def test_run_identifies_known_problems():
    report = acl.analyze_program(str(SAMPLE), SAMPLE.read_text(), opts(run=True))
    f = by_name(report)
    assert f["previous_lower"]["dynamic"]["identified_as"] == "nearest"
    assert f["rolling_peak"]["dynamic"]["identified_as"] == "window"
    assert f["skyline_area"]["dynamic"]["identified_as"] == "histogram"
    assert f["has_repeat"]["dynamic"]["identified_as"] == "duplicate"
    assert f["two_sum"]["dynamic"]["identified_as"] is None
    assert "skipped" in f["fetch_all"]["dynamic"]


def test_rewrite_is_reverified(tmp_path):
    out = tmp_path / "sample_fast.py"
    report = acl.analyze_program(str(SAMPLE), SAMPLE.read_text(),
                                 opts(run=True, rewrite=str(out)))
    rewritten = {r["function"]: r for r in report["rewrites"]}
    assert set(rewritten) == {"previous_lower", "rolling_peak", "skyline_area",
                              "has_repeat"}
    assert all(r["verified"] and r["growth"]["label"] == "~n"
               for r in rewritten.values())
    text = out.read_text()
    assert "from collections import deque" in text
    assert '"""For each day, the most recent earlier day' in text   # docstring kept


def test_broken_file_is_still_analyzed():
    report = acl.analyze_program(str(BROKEN), BROKEN.read_text(), opts())
    assert report["parse_errors"]
    assert by_name(report)["broken"]["hidden_costs"]


def test_mutants_normalize_to_their_origin():
    rng = random.Random(0)
    for _name, _spec, _decoy, src in acl.LIBRARY_SOURCES:
        src = src.strip("\n") + "\n"
        assert acl.normalized_hash(acl.mutate(src, rng)) == acl.normalized_hash(src)


def test_cegis_rejects_strict_pop_for_nearest():
    result = acl.cegis(acl.SPECS["nearest"], acl.SKETCHES)
    assert [s.holes["pop"] for s in result.solutions] == [">="]
    assert any(c.args == ([-1, -1],) for _, _, c in result.trace)
