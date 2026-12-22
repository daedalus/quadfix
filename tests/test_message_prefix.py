"""Error messages name the tool the user ran, not its old name `acl`."""

from __future__ import annotations

import re
from pathlib import Path

import pytest

from quadfix.cli import main

SRC = Path(__file__).resolve().parents[1] / "src" / "quadfix"
OLD_PREFIX = re.compile(r"""["'](acl: |ACL )""")  # not the "<acl:tag>" file names of compiled code


def test_control_old_prefix_is_matched():
    assert OLD_PREFIX.search('print(f"acl: cannot read {path}")')
    assert not OLD_PREFIX.search('filename = f"<acl:{tag}>"')


@pytest.mark.parametrize(
    "argv",
    [["absent.py"], ["no_such_*.py"], ["prove", "absent.py", "f", "g"]],
    ids=["file", "glob", "prove"],
)
def test_regression_messages_name_quadfix(argv, tmp_path, monkeypatch, capsys):
    if argv[0] == "prove":
        pytest.importorskip("z3")
    monkeypatch.chdir(tmp_path)
    assert main(argv) == 2
    assert capsys.readouterr().err.startswith("quadfix: ")


def test_regression_no_message_keeps_old_prefix():
    assert [p.name for p in SRC.glob("*.py") if OLD_PREFIX.search(p.read_text())] == []


def test_regression_help_names_quadfix(capsys):
    assert main(["--help"]) == 0
    out = capsys.readouterr().out
    assert out.lstrip().startswith("quadfix - ")
    assert not re.search(r"\bACL\b", out)
