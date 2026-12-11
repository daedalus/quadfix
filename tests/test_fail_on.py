"""`quadfix analyze FILE --fail-on KIND`: exit 1 on unsuppressed findings (commit blocking)."""

from __future__ import annotations

import io

import pytest

from quadfix.analysis import run_analyze

QUADRATIC = "def f(xs):\n    out = []\n    for x in xs:\n        if x in out:\n            continue\n        out.append(x)\n    return out\n"
LINEAR = "def f(xs):\n    total = 0\n    for x in xs:\n        total += x\n    return total\n"
SUPPRESSED = QUADRATIC.replace(
    "    out = []\n", "    # quadfix false positive: capped\n    out = []\n", 1
)
NESTED = "def outer(xs):\n    def inner(ys):\n        for a in ys:\n            for b in ys:\n                pass\n    return inner\n"
BROKEN = QUADRATIC + "def g(:\n    pass\n"


def _write(tmp_path, src, name="prog.py"):
    prog = tmp_path / name
    prog.write_text(src, encoding="utf-8")
    return str(prog)


def _code(tmp_path, src, *extra):
    return run_analyze([_write(tmp_path, src), *extra])


def test_control_without_flag_exit_code_unchanged(tmp_path):
    # Control: the same quadratic file exits 0 without --fail-on, so a 1 below comes from the flag.
    assert _code(tmp_path, QUADRATIC) == 0
    assert _code(tmp_path, LINEAR, "--fail-on", "quadratic") == 0


def test_quadratic_finding_blocks(tmp_path, capsys):
    prog = _write(tmp_path, QUADRATIC)
    assert run_analyze([prog, "--fail-on", "quadratic"]) == 1
    assert f"{prog}:1: quadfix.quadratic" in capsys.readouterr().err


def test_hidden_cost_finding_blocks(tmp_path, capsys):
    prog = _write(tmp_path, QUADRATIC)
    assert run_analyze([prog, "--fail-on", "hidden-cost"]) == 1
    assert f"{prog}:4: quadfix.hidden-cost" in capsys.readouterr().err


def test_falsification_linear_never_blocks(tmp_path, capsys):
    assert _code(tmp_path, LINEAR, "--fail-on", "quadratic", "--fail-on", "hidden-cost") == 0
    assert capsys.readouterr().err == ""


def test_suppressed_function_does_not_block(tmp_path, capsys):
    assert _code(tmp_path, SUPPRESSED, "--fail-on", "quadratic", "--fail-on", "hidden-cost") == 0
    assert capsys.readouterr().err == ""


def test_adversarial_nested_function_blocks(tmp_path, capsys):
    prog = _write(tmp_path, NESTED)
    assert run_analyze([prog, "--fail-on", "quadratic"]) == 1
    assert f"{prog}:2: quadfix.quadratic" in capsys.readouterr().err


def test_adversarial_syntax_error_still_analyzed(tmp_path):
    assert _code(tmp_path, BROKEN, "--fail-on", "quadratic") == 1


@pytest.mark.parametrize("src", ["", "\n", "# only a comment\n", "x = 1\n"])
def test_adversarial_trivial_files_pass(tmp_path, src):
    assert _code(tmp_path, src, "--fail-on", "quadratic") == 0


def test_adversarial_one_bad_file_of_many_blocks(tmp_path, capsys):
    good = _write(tmp_path, LINEAR, "good.py")
    bad = _write(tmp_path, QUADRATIC, "bad.py")
    assert run_analyze([good, bad, "--fail-on", "quadratic"]) == 1
    err = capsys.readouterr().err
    assert bad in err and good not in err


def test_adversarial_unreadable_file_stays_usage_error(tmp_path):
    missing = str(tmp_path / "missing.py")
    assert run_analyze([_write(tmp_path, QUADRATIC), missing, "--fail-on", "quadratic"]) == 2


def test_adversarial_stdin_blocks(monkeypatch, capsys):
    monkeypatch.setattr("sys.stdin", io.StringIO(QUADRATIC))
    assert run_analyze(["-", "--fail-on", "quadratic"]) == 1
    assert "<stdin>:1: quadfix.quadratic" in capsys.readouterr().err


def test_unknown_kind_is_rejected(tmp_path):
    with pytest.raises(SystemExit) as exc:
        _code(tmp_path, QUADRATIC, "--fail-on", "everything")
    assert exc.value.code == 2
