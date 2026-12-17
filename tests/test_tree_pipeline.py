"""Tests for tools/tree_pipeline: static analysis of the library's impl trees."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import tomllib
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
PIPE = ROOT / "tools" / "tree_pipeline"
LIBRARY = ROOT / "src" / "quadfix" / "library.toml"


def run(script, *args):
    return subprocess.run(
        [sys.executable, str(PIPE / script), *args], capture_output=True, text=True, check=False
    )


@pytest.fixture(scope="module")
def out(tmp_path_factory):
    """Run extract, analyze and report once into a scratch directory."""
    d = tmp_path_factory.mktemp("tree_pipeline")
    for script, args in (
        ("extract_features.py", ["--repo", str(ROOT), "--out", str(d)]),
        (
            "analyze.py",
            ["--features", str(d / "features.json"), "--repo", str(ROOT), "--out", str(d)],
        ),
        ("report.py", ["--out", str(d)]),
    ):
        r = run(script, *args)
        assert r.returncode == 0, r.stderr
    return d


def library_impls():
    with open(LIBRARY, "rb") as fh:
        return tomllib.load(fh)["impl"]


def test_selfcheck_passes_on_untouched_output(out):
    """Control: the gate accepts the unmodified outputs."""
    r = run("selfcheck.py", "--out", str(out))
    assert r.returncode == 0, r.stdout + r.stderr


def test_features_cover_every_impl_and_decoy(out):
    """Equivalence: counts derive from library.toml, not from the pipeline."""
    feats = json.loads((out / "features.json").read_text())
    impls = library_impls()
    assert feats["n_errors"] == 0
    assert feats["n_impls"] == len(impls)
    assert {r["name"] for r in feats["rows"]} == {e["name"] for e in impls}
    assert sum(r["decoy"] for r in feats["rows"]) == sum(1 for e in impls if e["decoy"])


def test_strata_partition_the_specs(out):
    """Every spec lands in exactly one stratum."""
    an = json.loads((out / "analysis.json").read_text())
    specs = [s for members in an["strata"].values() for s in members]
    assert len(specs) == len(set(specs))
    assert set(specs) == {e["spec"] for e in library_impls()}


def test_selfcheck_fails_on_corrupted_strata(out, tmp_path):
    """Falsification: dropping a spec from a stratum must trip the gate."""
    for name in ("features.json", "analysis.json", "report.md"):
        (tmp_path / name).write_text((out / name).read_text())
    an = json.loads((tmp_path / "analysis.json").read_text())
    stratum = next(k for k, v in an["strata"].items() if v)
    an["strata"][stratum] = an["strata"][stratum][1:]
    (tmp_path / "analysis.json").write_text(json.dumps(an))
    r = run("selfcheck.py", "--out", str(tmp_path))
    assert r.returncode != 0


def test_selfcheck_fails_on_missing_outputs(tmp_path):
    """Adversarial: an empty output directory fails, it does not crash."""
    r = run("selfcheck.py", "--out", str(tmp_path))
    assert r.returncode != 0
    assert "Traceback" not in r.stderr


def test_selfcheck_fails_on_placeholder_in_report(out, tmp_path):
    """Adversarial: a report with an unrendered placeholder is rejected."""
    for name in ("features.json", "analysis.json"):
        (tmp_path / name).write_text((out / name).read_text())
    (tmp_path / "report.md").write_text((out / "report.md").read_text() + "\nTODO\n{missing}\n")
    r = run("selfcheck.py", "--out", str(tmp_path))
    assert r.returncode != 0


def _with_subject(out, tmp_path, subject):
    # copy the outputs with the HEAD commit subject swapped for `subject`
    for name in ("analysis.json", "report.md"):
        (tmp_path / name).write_text((out / name).read_text())
    feats = json.loads((out / "features.json").read_text())
    old = feats["meta"]["head_subject"]
    feats["meta"]["head_subject"] = subject
    (tmp_path / "features.json").write_text(json.dumps(feats))
    report = (tmp_path / "report.md").read_text()
    assert old in report
    (tmp_path / "report.md").write_text(report.replace(old, subject, 1))


def test_regression_todo_in_commit_subject_is_no_placeholder(out, tmp_path):
    """The report header quotes the HEAD commit subject: "Clarify the TODO rule"
    there failed the gate on master though nothing was left unrendered."""
    _with_subject(out, tmp_path, "Clarify the TODO rule in AGENTS.md")
    r = run("selfcheck.py", "--out", str(tmp_path))
    assert r.returncode == 0, r.stdout + r.stderr


def test_regression_todo_in_subject_control_body(out, tmp_path):
    """Control: with the same subject, a TODO in the report body still fails."""
    _with_subject(out, tmp_path, "Clarify the TODO rule in AGENTS.md")
    with open(tmp_path / "report.md", "a") as fh:
        fh.write("\nTODO\n")
    r = run("selfcheck.py", "--out", str(tmp_path))
    assert r.returncode != 0


def test_regression_default_out_is_outside_repo(tmp_path):
    """AGENTS.md rule 14: with no --out, output goes to the temp dir, never the source dir."""
    cwd = tmp_path / "cwd"
    cwd.mkdir()
    env = {**os.environ, "TMPDIR": str(tmp_path)}
    r = subprocess.run(
        [sys.executable, str(PIPE / "extract_features.py")],
        capture_output=True,
        text=True,
        check=False,
        cwd=cwd,
        env=env,
    )
    assert r.returncode == 0, r.stderr
    assert (tmp_path / "quadfix-tree-pipeline" / "features.json").exists()
    assert not (cwd / "out").exists()
    assert not (ROOT / "out").exists()


def test_mechanism_matrix_joins_the_table_with_tags(out):
    """The mechanisms stage: the SPEC_MECHANISM join over slow-impl tags."""
    an = json.loads((out / "analysis.json").read_text())
    me = an["mechanisms"]
    assert me["n_table"] >= len(an["strata"]["optimizable"])
    assert me["missing_specs"] == []  # no table entry dangles
    assert me["tag_matrix"], "the matrix must not be empty"
    # membership is the strongest signal in the corpus: it resolves to the
    # indexed set/dict family
    assert me["tag_matrix"]["membership"]["an indexed set/dict pass"] >= 1


def test_selfcheck_fails_on_dangling_table_entry(out, tmp_path):
    """Falsification: a table spec absent from the library must trip the gate."""
    for name in ("features.json", "analysis.json", "report.md"):
        (tmp_path / name).write_text((out / name).read_text())
    an = json.loads((tmp_path / "analysis.json").read_text())
    an["mechanisms"]["missing_specs"] = ["no_such_spec"]
    (tmp_path / "analysis.json").write_text(json.dumps(an))
    r = run("selfcheck.py", "--out", str(tmp_path))
    assert r.returncode != 0
    assert "missing from the library" in r.stdout
