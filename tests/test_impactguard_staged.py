"""tools/impactguard_staged.py: ImpactGuard on the files pre-commit passes."""

import os
import sys
from pathlib import Path

import pytest

pytest.importorskip("impactguard")
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))
import impactguard_staged  # noqa: E402


def fake_pipeline(monkeypatch, blocked):
    """Record the files handed to the pipeline; answer with `blocked`."""
    seen = []

    def extract(files):
        seen.extend(files)
        return ["old"], ["new"], "/old", "/new"

    monkeypatch.setattr(impactguard_staged, "extract_staged", extract)
    monkeypatch.setattr(
        impactguard_staged, "run_pipeline", lambda **kw: {"gate": {"blocked": blocked}}
    )
    monkeypatch.setattr(impactguard_staged, "print_summary", lambda result: None)
    monkeypatch.delenv(impactguard_staged.REENTRY_ENV, raising=False)
    return seen


def test_only_the_passed_files_are_checked(monkeypatch):
    seen = fake_pipeline(monkeypatch, blocked=False)
    assert impactguard_staged.main(["src/quadfix/analysis.py"]) == 0
    assert seen == ["src/quadfix/analysis.py"]


def test_a_blocked_gate_fails_the_hook(monkeypatch):
    # falsification: the wrapper must not turn a block into a pass
    fake_pipeline(monkeypatch, blocked=True)
    assert impactguard_staged.main(["src/quadfix/analysis.py"]) == 1


def test_no_files_checks_nothing(monkeypatch):
    seen = fake_pipeline(monkeypatch, blocked=True)
    assert impactguard_staged.main([]) == 0
    assert seen == []


def test_non_python_files_are_ignored(monkeypatch):
    # adversarial: pre-commit may pass anything its `files` regex allows
    seen = fake_pipeline(monkeypatch, blocked=True)
    assert impactguard_staged.main(["README.md"]) == 0
    assert seen == []


def test_reentry_env_is_restored(monkeypatch):
    fake_pipeline(monkeypatch, blocked=False)
    impactguard_staged.main(["src/quadfix/analysis.py"])
    assert impactguard_staged.REENTRY_ENV not in os.environ
