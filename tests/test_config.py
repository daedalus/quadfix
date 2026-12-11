"""`[tool.quadfix]` in pyproject.toml: defaults for `quadfix analyze` options."""

from __future__ import annotations

import pytest

from quadfix.analysis import run_analyze
from quadfix.config import ConfigError, config_defaults, find_pyproject, load_table

QUADRATIC = "def f(xs):\n    out = []\n    for x in xs:\n        if x in out:\n            continue\n        out.append(x)\n    return out\n"
LINEAR = "def f(xs):\n    total = 0\n    for x in xs:\n        total += x\n    return total\n"
FAIL_QUADRATIC = '[tool.quadfix]\nfail-on = ["quadratic"]\n'


def _project(tmp_path, monkeypatch, toml, src=QUADRATIC):
    # A project root with pyproject.toml and prog.py; the test runs from it.
    if toml is not None:
        (tmp_path / "pyproject.toml").write_text(toml, encoding="utf-8")
    prog = tmp_path / "prog.py"
    prog.write_text(src, encoding="utf-8")
    monkeypatch.chdir(tmp_path)
    return str(prog)


def test_control_no_config_exit_code_unchanged(tmp_path, monkeypatch):
    # Control: without a config the quadratic file passes, so a 1 below comes from the config.
    assert run_analyze([_project(tmp_path, monkeypatch, None)]) == 0
    assert run_analyze([_project(tmp_path, monkeypatch, "[project]\nname = 'x'\n")]) == 0


def test_config_fail_on_blocks(tmp_path, monkeypatch, capsys):
    prog = _project(tmp_path, monkeypatch, FAIL_QUADRATIC)
    assert run_analyze([prog]) == 1
    assert "quadfix.quadratic" in capsys.readouterr().err


def test_falsification_config_on_linear_passes(tmp_path, monkeypatch):
    assert run_analyze([_project(tmp_path, monkeypatch, FAIL_QUADRATIC, LINEAR)]) == 0


def test_config_found_from_subdirectory(tmp_path, monkeypatch):
    prog = _project(tmp_path, monkeypatch, FAIL_QUADRATIC)
    sub = tmp_path / "pkg" / "deep"
    sub.mkdir(parents=True)
    monkeypatch.chdir(sub)
    assert run_analyze([prog]) == 1


def test_explicit_config_path(tmp_path, monkeypatch):
    prog = _project(tmp_path, monkeypatch, None)
    other = tmp_path / "other.toml"
    other.write_text(FAIL_QUADRATIC, encoding="utf-8")
    assert run_analyze([prog, "--config", str(other)]) == 1


def test_cli_fail_on_adds_to_config(tmp_path, monkeypatch, capsys):
    toml = '[tool.quadfix]\nfail-on = ["hidden-cost"]\n'
    prog = _project(tmp_path, monkeypatch, toml)
    assert run_analyze([prog, "--fail-on", "quadratic"]) == 1
    err = capsys.readouterr().err
    assert "quadfix.quadratic" in err and "quadfix.hidden-cost" in err


@pytest.mark.parametrize(
    "toml",
    [
        "[tool.quadfix]\nunknown-key = 1\n",
        '[tool.quadfix]\nfail-on = ["everything"]\n',
        '[tool.quadfix]\nfail-on = "quadratic"\n',
        "[tool.quadfix]\nbudget = true\n",
        "[tool.quadfix]\nbudget = -5\n",
        '[tool.quadfix]\nsizes = ["a"]\n',
        "[tool.quadfix]\nsizes = []\n",
        "[tool.quadfix]\nprove-timeout = nan\n",
        "[tool.quadfix]\nrun = true\n",
        "[tool.quadfix\nbroken",
        "[tool]\nquadfix = 1\n",
    ],
)
def test_adversarial_bad_config_is_usage_error(tmp_path, monkeypatch, capsys, toml):
    assert run_analyze([_project(tmp_path, monkeypatch, toml)]) == 2
    assert "pyproject.toml" in capsys.readouterr().err


def test_adversarial_missing_explicit_config(tmp_path, monkeypatch):
    prog = _project(tmp_path, monkeypatch, None)
    assert run_analyze([prog, "--config", str(tmp_path / "nope.toml")]) == 2


def test_find_pyproject_none_outside_a_project(tmp_path):
    assert find_pyproject(str(tmp_path)) in (None, *_ancestors_with_pyproject(tmp_path))


def _ancestors_with_pyproject(path):
    return [str(p / "pyproject.toml") for p in path.parents if (p / "pyproject.toml").is_file()]


def test_config_defaults_converts_values():
    table = {"fail-on": ["quadratic"], "sizes": [10, 20], "budget": 7, "prove-timeout": 2}
    got = config_defaults(table)
    assert got == {"fail_on": ["quadratic"], "sizes": "10,20", "budget": 7, "prove_timeout": 2.0}


def test_load_table_without_tool_section_is_empty(tmp_path):
    path = tmp_path / "pyproject.toml"
    path.write_text("[project]\nname = 'x'\n", encoding="utf-8")
    assert load_table(str(path)) == {}


def test_load_table_malformed_raises(tmp_path):
    path = tmp_path / "pyproject.toml"
    path.write_text("[tool.quadfix\n", encoding="utf-8")
    with pytest.raises(ConfigError):
        load_table(str(path))
