"""Smoke and regression tests for quadfix (run: pytest -q --timeout=15)."""
import argparse
import random
import subprocess
import sys
from pathlib import Path

import quadfix.acl as acl

ROOT = Path(__file__).resolve().parents[1]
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
    out = subprocess.run([sys.executable, str(ROOT / "src/quadfix/acl.py"), "demo", "--quick"],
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
    assert {"outer.inner", "Grid.pairs", "fetch_all", "<module>"} <= set(f.keys())


def test_amortized_stack_is_linear():
    src = acl.LIBRARY_SOURCES[1][3]  # nearest_stack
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
    report = acl.analyze_program(str(SAMPLE), SAMPLE.read_text(), opts(run=True, rewrite=str(out)))
    rewritten = {r["function"]: r for r in report["rewrites"]}
    assert set(rewritten) == {"previous_lower", "rolling_peak", "skyline_area", "has_repeat"}
    assert all(r["verified"] and r["growth"]["label"] == "~n" for r in rewritten.values())
    text = out.read_text()
    assert "from collections import deque" in text
    assert "For each day" in text  # docstring kept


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
    assert len(result.solutions) >= 1
    assert all(s.holes["pop"] == ">=" for s in result.solutions)
    assert any(c.args == ([-1, -1],) for _, _, c in result.trace)


def test_spec_verify_finds_decoy():
    spec = acl.SPECS["nearest"]
    src = next(s for n, sp, d, s in acl.LIBRARY_SOURCES if n == "nearest_leq_decoy")
    fn = acl.load(src.strip("\n") + "\n", "decoy")
    cex, _checked = spec.verify(fn)
    assert cex is not None


def test_spec_verify_accepts_correct():
    spec = acl.SPECS["nearest"]
    src = next(s for n, sp, d, s in acl.LIBRARY_SOURCES if n == "nearest_stack")
    fn = acl.load(src.strip("\n") + "\n", "correct")
    cex, checked = spec.verify(fn)
    assert cex is None
    assert checked > 0


def test_behaviour_signature_deterministic():
    src = "def f(a):\n    return len(a)\n"
    fn = acl.load(src.strip("\n") + "\n", "sig")
    sig1 = acl.behaviour_signature(fn)
    sig2 = acl.behaviour_signature(fn)
    assert sig1 == sig2


def test_proof_domain_defaults():
    d = acl.ProofDomain()
    assert d.with_k is False
    assert d.nonneg is False


def test_growth_dataclass_label():
    g = acl.Growth(costs=[1, 2, 3], slope=1.0)
    assert g.label == "~n"


def test_counterexample_str():
    cex = acl.Counterexample(args=([1, 2],), expected=[0, -1], actual=("ok", [9]))
    assert "expected" in str(cex)
    assert "got" in str(cex)