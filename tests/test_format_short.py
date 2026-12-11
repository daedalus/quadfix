"""`quadfix analyze FILE --format short`: one `path:line: rule message` line per finding."""

from __future__ import annotations

import io
import re
from pathlib import Path

import pytest

from quadfix.analysis import run_analyze

SAMPLE = Path(__file__).resolve().parents[1] / "samples" / "sample.py"
QUADRATIC = "def f(xs):\n    out = []\n    for x in xs:\n        if x in out:\n            continue\n        out.append(x)\n    return out\n"
LINEAR = "def f(xs):\n    total = 0\n    for x in xs:\n        total += x\n    return total\n"
SUPPRESSED = QUADRATIC.replace(
    "    out = []\n", "    # quadfix false positive: capped\n    out = []\n", 1
)
LINE = re.compile(r"^(?P<path>.+):(?P<line>\d+): (?P<rule>quadfix\.[a-z-]+) .+$")


def _write(tmp_path, src, name="prog.py"):
    prog = tmp_path / name
    prog.write_text(src, encoding="utf-8")
    return str(prog)


def _short(capsys, *argv):
    code = run_analyze([*argv, "--format", "short"])
    out, err = capsys.readouterr()
    return code, out.splitlines(), err


def test_control_text_format_unchanged(tmp_path, capsys):
    # Control: the default and an explicit `--format text` print the same full report.
    prog = _write(tmp_path, QUADRATIC)
    run_analyze([prog])
    default = capsys.readouterr().out
    run_analyze([prog, "--format", "text"])
    assert capsys.readouterr().out == default
    assert "estimated bound" in default


def test_short_lines_one_per_finding(tmp_path, capsys):
    prog = _write(tmp_path, QUADRATIC)
    code, lines, err = _short(capsys, prog)
    assert code == 0 and err == ""
    assert [(m["path"], m["line"], m["rule"]) for m in map(LINE.match, lines)] == [
        (prog, "1", "quadfix.quadratic"),
        (prog, "4", "quadfix.hidden-cost"),
    ]


def test_falsification_linear_prints_nothing(tmp_path, capsys):
    code, lines, err = _short(capsys, _write(tmp_path, LINEAR))
    assert (code, lines, err) == (0, [], "")


def test_suppressed_function_prints_nothing(tmp_path, capsys):
    assert _short(capsys, _write(tmp_path, SUPPRESSED))[1] == []


def test_lines_sorted_within_a_file(capsys):
    _, lines, _ = _short(capsys, str(SAMPLE))
    numbers = [int(LINE.match(line)["line"]) for line in lines]
    assert len(numbers) >= 2
    assert numbers == sorted(numbers)


def test_fail_on_exits_1_without_duplicate_stderr(tmp_path, capsys):
    prog = _write(tmp_path, QUADRATIC)
    code, lines, err = _short(capsys, prog, "--fail-on", "quadratic")
    assert code == 1 and err == ""
    assert any(line.startswith(f"{prog}:1: quadfix.quadratic") for line in lines)


def test_adversarial_json_and_short_conflict(tmp_path):
    with pytest.raises(SystemExit) as exc:
        run_analyze([_write(tmp_path, QUADRATIC), "--json", "--format", "short"])
    assert exc.value.code == 2


def test_adversarial_many_files_keep_their_paths(tmp_path, capsys):
    a = _write(tmp_path, QUADRATIC, "a.py")
    b = _write(tmp_path, LINEAR, "b.py")
    c = _write(tmp_path, QUADRATIC, "c.py")
    _, lines, _ = _short(capsys, a, b, c)
    assert [LINE.match(line)["path"] for line in lines] == [a, a, c, c]


def test_adversarial_stdin(monkeypatch, capsys):
    monkeypatch.setattr("sys.stdin", io.StringIO(QUADRATIC))
    _, lines, _ = _short(capsys, "-")
    assert lines[0].startswith("<stdin>:1: quadfix.quadratic")


@pytest.mark.parametrize("src", ["", "\n", "x = 1\n", "def g(:\n    pass\n"])
def test_adversarial_trivial_or_broken_files(tmp_path, capsys, src):
    code, lines, _ = _short(capsys, _write(tmp_path, src))
    assert code == 0 and lines == []


def test_adversarial_unknown_format_rejected(tmp_path):
    with pytest.raises(SystemExit) as exc:
        run_analyze([_write(tmp_path, QUADRATIC), "--format", "xml"])
    assert exc.value.code == 2
