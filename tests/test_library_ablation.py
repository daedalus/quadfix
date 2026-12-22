"""Tests for tools/library_ablation.py: detection with every library impl removed."""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import library_ablation  # noqa: E402

from quadfix import analysis, similarity  # noqa: E402
from quadfix.specs import SPECS  # noqa: E402

TOOL = ROOT / "tools" / "library_ablation.py"
NEAREST = """
def nearest_scan(a):
    result = []
    for i in range(len(a)):
        j = i - 1
        while j >= 0 and a[j] >= a[i]:
            j -= 1
        result.append(j)
    return result
"""


@pytest.fixture
def ablated(monkeypatch):
    # empty_library() assigns these; monkeypatch puts the originals back
    monkeypatch.setattr(analysis, "LIBRARY_SOURCES", analysis.LIBRARY_SOURCES)
    monkeypatch.setattr(similarity, "_impl_counts", similarity._impl_counts)
    similarity._arity_index.cache_clear()
    library_ablation.empty_library()
    yield
    similarity._arity_index.cache_clear()


def run_tool(*args):
    return subprocess.run(
        [sys.executable, str(TOOL), "--jobs", "2", *args],
        capture_output=True,
        text=True,
        check=False,
    )


def test_slow_impls_are_found_without_the_library(tmp_path):
    out = tmp_path / "rows.json"
    r = run_tool("--specs", "nearest,gcd", "--out", str(out))
    assert r.returncode == 0, r.stderr
    slow = {row["spec"]: row for row in json.loads(out.read_text()) if row["kind"] == "slow"}

    nearest = slow["nearest"]
    assert nearest["identified"] == "nearest"
    assert nearest["static"] and nearest["measured"]
    assert nearest["sketch"] == "frontier"

    # falsification: two ints, linear in a value: no bound, input model or sketch
    gcd = slow["gcd"]
    assert gcd["identified"] == "gcd"
    assert not (gcd["replacement"] or gcd["static"] or gcd["sketch"])


def test_library_is_really_gone(ablated):
    assert similarity.spec_scores({"for_statement": 1}, 1) == {}
    # gcd has no sketch, so its only replacement was a library impl
    with pytest.raises(ValueError, match="no library implementation"):
        analysis._compute_replacement("gcd")


def test_no_specs_restores_the_registry_after_an_error():
    names = list(SPECS)
    with pytest.raises(RuntimeError), library_ablation.no_specs():
        assert not SPECS
        raise RuntimeError
    assert list(SPECS) == names


def test_sketch_is_checked_against_the_spec(ablated):
    # control first: the right spec accepts the sketch, a wrong one refutes it
    assert (
        library_ablation.blind_findings("nearest_scan", "nearest", NEAREST)["sketch_wrong"] is None
    )
    assert library_ablation.blind_findings("nearest_scan", "suffix_max", NEAREST)["sketch_wrong"]


def test_leaked_decoy_is_reported():
    # adversarial: an oracle too weak to refute a decoy must not pass silently
    row = {"impl": "bad_decoy", "spec": "gcd", "kind": "decoy", "static": False}
    assert library_ablation.print_kept([row | {"identified": None}]) == []
    assert library_ablation.print_kept([row | {"identified": "gcd"}]) == ["bad_decoy"]


def test_unknown_specs_are_rejected():
    r = run_tool("--specs", "no_such_spec")
    assert r.returncode != 0
    assert "unknown specs" in r.stderr
