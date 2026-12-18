"""tools/fuzz.py and tools/fuzzkit: the robustness fuzzer ported from impactguard.

Every regression mutator passes on this quadfix (control) and fails once the
behaviour it guards is broken (falsification), at a fixed case seed."""

from __future__ import annotations

import argparse
import json
import sys
from dataclasses import replace
from pathlib import Path

import pytest

TOOLS = Path(__file__).resolve().parents[1] / "tools"
CONTROL_SEEDS = range(40)


@pytest.fixture
def fuzzkit(monkeypatch):
    monkeypatch.syspath_prepend(str(TOOLS))
    import fuzzkit.regress

    return fuzzkit


@pytest.fixture
def fuzz(monkeypatch):
    monkeypatch.syspath_prepend(str(TOOLS))
    import fuzz as module

    return module


def _rewrite_text(monkeypatch, old, new):
    # Break the mechanical rewrites: every edit's text has `old` swapped for `new`.
    import quadfix.mechanical as mechanical

    real = mechanical.mechanical_edits
    broken = lambda fn: [replace(e, text=e.text.replace(old, new)) for e in real(fn)]
    monkeypatch.setattr(mechanical, "mechanical_edits", broken)


@pytest.mark.parametrize(
    "name",
    ["counting_while", "queue_list", "slice_bounds", "amortized_refill", "spaced_aggregate"],
)
def test_control_regression_mutators_pass(fuzzkit, name):
    from fuzzkit.regress import run_regression

    assert [s for s in CONTROL_SEEDS if run_regression(name, s)] == []


def test_every_regression_mutator_has_a_control(fuzzkit):
    from fuzzkit.regress import REGRESSION_MUTATORS

    covered = {
        "counting_while",
        "queue_list",
        "slice_bounds",
        "amortized_refill",
        "spaced_aggregate",
    }
    assert set(REGRESSION_MUTATORS) <= covered


def test_falsification_counting_while_off_by_one(fuzzkit, monkeypatch):
    from fuzzkit.regress import run_regression

    _rewrite_text(monkeypatch, "range(", "range(1 + ")
    assert run_regression("counting_while", 0).startswith("counting_while rewrite changed")


def test_falsification_queue_back_pop(fuzzkit, monkeypatch):
    # The bug test_regression_queue_back_pop_is_not_a_front_op fixed, inverted.
    from fuzzkit.regress import run_regression

    _rewrite_text(monkeypatch, "popleft()", "pop()")
    assert run_regression("queue_list", 1).startswith("queue_list rewrite changed")


def test_falsification_slice_always_constant(fuzzkit, monkeypatch):
    from fuzzkit.regress import run_regression

    import quadfix.air as air

    monkeypatch.setattr(air, "slice_is_constant", lambda node: True)
    assert "reported fixed-size" in run_regression("slice_bounds", 0)


def test_falsification_refill_amortized(fuzzkit, monkeypatch):
    from fuzzkit.regress import run_regression

    import quadfix.air as air

    monkeypatch.setattr(air, "extract_air", lambda src: argparse.Namespace(bound="O(n)"))
    assert run_regression("amortized_refill", 1).startswith("refilled container amortized")


def test_falsification_spacing_drops_advice(fuzzkit, monkeypatch):
    from fuzzkit.regress import run_regression

    import quadfix.analysis as analysis

    real = analysis.analyze_program

    def spacing_blind(path, src, opts):
        # advice vanishes when the call is spelled with a gap
        report = real(path, src, opts)
        if any(gap in src for gap in (" (", "\t(", "( ", ",)")):
            for fn in report["functions"]:
                fn["hints"] = []
        return report

    monkeypatch.setattr(analysis, "analyze_program", spacing_blind)
    assert "advice" in run_regression("spaced_aggregate", 0)


def test_mutate_reproducible_from_seed(fuzz, tmp_path, capsys):
    args = ["mutate", "--iterations", "60", "--seed", "7", "--crash-dir", str(tmp_path)]
    assert fuzz.main(args) == 0
    first = capsys.readouterr().out.splitlines()[:2]
    assert fuzz.main(args) == 0
    assert capsys.readouterr().out.splitlines()[:2] == first
    assert "seed=7" in first[0]


def test_replay_regress_case(fuzz, tmp_path, capsys):
    case = tmp_path / "regress-queue_list__0123456789ab.json"
    case.write_text(json.dumps({"mutator": "queue_list", "case_seed": 1}), encoding="utf-8")
    assert fuzz.main(["--replay", str(case)]) == 0
    assert "no failure reproduced" in capsys.readouterr().out


def test_replay_reports_an_oracle_violation(fuzz, tmp_path, monkeypatch, capsys):
    _rewrite_text(monkeypatch, "popleft()", "pop()")
    case = tmp_path / "regress-queue_list__0123456789ab.json"
    case.write_text(json.dumps({"mutator": "queue_list", "case_seed": 1}), encoding="utf-8")
    assert fuzz.main(["--replay", str(case)]) == 1
    assert "oracle violation" in capsys.readouterr().out


def test_adversarial_unknown_replay_target(fuzz, tmp_path):
    case = tmp_path / "nonsense__0123456789ab.bin"
    case.write_bytes(b"")
    assert fuzz.main(["--replay", str(case)]) == 2


@pytest.mark.parametrize("argv", [["nosuch"], ["mutate", "--kinds", "analyze,nope"]])
def test_adversarial_unknown_suite_or_kind(fuzz, argv):
    with pytest.raises(SystemExit) as exc:
        fuzz.main(argv)
    assert exc.value.code == 2


def test_default_crash_dir_outside_repo(fuzz):
    # AGENTS.md rule 14: no artifacts in the source dir.
    assert not fuzz.DEFAULT_CRASH_DIR.resolve().is_relative_to(TOOLS.parent)


def test_analyze_oracle_rejects_out_of_range_line(fuzzkit):
    from fuzzkit.mutators import check_report

    report = {"file": "p.py", "functions": [{"name": "f", "line": 99}]}
    assert "outside" in check_report(report, "def f():\n    pass\n")


@pytest.mark.xfail(
    strict=True,
    reason="open findings: counting-while rewrite of tab-indented code does not compile; "
    "RecursionError on deep_parens and a 3000-term chain",
)
def test_analyze_suite_clean(fuzzkit, tmp_path):
    from fuzzkit.fixed import fuzz_analyze

    assert fuzz_analyze(tmp_path, argparse.Namespace(deep=50_000)) == []


@pytest.mark.xfail(
    strict=True,
    reason="open finding: a `**` glob follows a directory symlink cycle; the directory walk does not",
)
@pytest.mark.skipif(sys.platform == "win32", reason="symlinks need privileges on Windows")
def test_paths_suite_clean(fuzzkit, tmp_path):
    from fuzzkit.fixed import fuzz_paths

    assert fuzz_paths(tmp_path, argparse.Namespace()) == []
