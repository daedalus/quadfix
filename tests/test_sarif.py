"""SARIF 2.1.0 export (`quadfix analyze FILE --sarif OUT`)."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from quadfix.analysis import run_analyze

SAMPLE = Path(__file__).resolve().parents[1] / "samples" / "sample.py"
QUADRATIC = "def f(xs):\n    out = []\n    for x in xs:\n        if x in out:\n            continue\n        out.append(x)\n    return out\n"
LINEAR = "def f(xs):\n    total = 0\n    for x in xs:\n        total += x\n    return total\n"


def _run(tmp_path, src, extra=()):
    prog = tmp_path / "prog.py"
    prog.write_text(src, encoding="utf-8")
    out = tmp_path / "out.sarif"
    code = run_analyze([str(prog), "--sarif", str(out), *extra])
    return code, json.loads(out.read_text(encoding="utf-8")), prog


def _report(path, capsys):
    run_analyze([str(path), "--json"])
    return json.loads(capsys.readouterr().out)


def _lines(sarif):
    return [
        r["locations"][0]["physicalLocation"]["region"]["startLine"]
        for r in sarif["runs"][0]["results"]
    ]


def test_sarif_envelope(tmp_path):
    _, sarif, _ = _run(tmp_path, QUADRATIC)
    assert sarif["version"] == "2.1.0"
    assert "sarif-schema-2.1.0" in sarif["$schema"]
    driver = sarif["runs"][0]["tool"]["driver"]
    assert driver["name"] == "quadfix"
    assert driver["version"]
    assert sarif["runs"][0]["results"]


def test_sarif_lines_match_json_report(tmp_path, capsys):
    _, sarif, prog = _run(tmp_path, QUADRATIC)
    capsys.readouterr()
    report = _report(prog, capsys)
    expected = {f["line"] for f in report["functions"] if f["estimated_bound"] == "O(n^2)"}
    expected |= {h["line"] for f in report["functions"] for h in f["hidden_costs"]}
    assert expected
    assert set(_lines(sarif)) == expected


def test_sarif_rule_index_consistent(tmp_path):
    _, sarif, _ = _run(tmp_path, QUADRATIC)
    run = sarif["runs"][0]
    ids = [r["id"] for r in run["tool"]["driver"]["rules"]]
    for res in run["results"]:
        assert ids[res["ruleIndex"]] == res["ruleId"]


def test_sarif_sample_program_has_results(tmp_path):
    prog = tmp_path / "sample.py"
    prog.write_text(SAMPLE.read_text(encoding="utf-8"), encoding="utf-8")
    out = tmp_path / "s.sarif"
    run_analyze([str(prog), "--sarif", str(out)])
    assert len(json.loads(out.read_text())["runs"][0]["results"]) >= 1


def test_sarif_falsification_linear_has_no_results(tmp_path):
    code, sarif, _ = _run(tmp_path, LINEAR)
    assert code == 0
    assert sarif["runs"][0]["results"] == []


@pytest.mark.parametrize("src", ["", "def f(:\n    for x in\n", "x = 1\n"])
def test_sarif_adversarial_inputs_stay_valid(tmp_path, src):
    _, sarif, _ = _run(tmp_path, src)
    assert sarif["version"] == "2.1.0"
    assert isinstance(sarif["runs"][0]["results"], list)


def test_sarif_adversarial_stdin_uri(tmp_path, monkeypatch):
    import io

    monkeypatch.setattr("sys.stdin", io.StringIO(QUADRATIC))
    out = tmp_path / "o.sarif"
    run_analyze(["-", "--sarif", str(out)])
    res = json.loads(out.read_text())["runs"][0]["results"]
    assert res
    uri = res[0]["locations"][0]["physicalLocation"]["artifactLocation"]["uri"]
    assert "<" not in uri


def test_sarif_does_not_change_stdout_or_exit_code(tmp_path, capsys):
    prog = tmp_path / "p.py"
    prog.write_text(QUADRATIC, encoding="utf-8")
    run_analyze([str(prog)])
    plain = capsys.readouterr().out
    code = run_analyze([str(prog), "--sarif", str(tmp_path / "o.sarif")])
    assert capsys.readouterr().out == plain
    assert code == 0


def test_sarif_unwritable_path_is_usage_error(tmp_path, capsys):
    prog = tmp_path / "p.py"
    prog.write_text(QUADRATIC, encoding="utf-8")
    code = run_analyze([str(prog), "--sarif", str(tmp_path / "no" / "dir" / "o.sarif")])
    assert code == 2
    assert "cannot write" in capsys.readouterr().err
