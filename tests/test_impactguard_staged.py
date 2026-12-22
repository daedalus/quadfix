"""tools/impactguard_staged.py: ImpactGuard on the staged files outside given directories."""

import os
import subprocess
import sys
import tempfile
from pathlib import Path

import pytest

pytest.importorskip("impactguard")
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))
import impactguard_staged  # noqa: E402


def fake_pipeline(monkeypatch, staged, blocked):
    """Stage `staged`; record the files handed to the pipeline; answer with `blocked`."""
    seen = []

    def extract(files):
        seen.extend(files)
        return ["old"], ["new"], "/old", "/new"

    monkeypatch.setattr(impactguard_staged, "staged_files", lambda: staged)
    monkeypatch.setattr(impactguard_staged, "extract_staged", extract)
    monkeypatch.setattr(
        impactguard_staged, "run_pipeline", lambda **kw: {"gate": {"blocked": blocked}}
    )
    monkeypatch.setattr(impactguard_staged, "print_summary", lambda result: None)
    monkeypatch.delenv(impactguard_staged.REENTRY_ENV, raising=False)
    return seen


def test_skipped_directories_are_not_checked(monkeypatch):
    staged = ["src/quadfix/analysis.py", "tests/test_acl.py"]
    seen = fake_pipeline(monkeypatch, staged, blocked=False)
    assert impactguard_staged.main(["tests/"]) == 0
    assert seen == ["src/quadfix/analysis.py", impactguard_staged.ANCHOR]


def test_a_blocked_gate_fails_the_hook(monkeypatch):
    # falsification: the wrapper must not turn a block into a pass
    fake_pipeline(monkeypatch, ["src/quadfix/analysis.py"], blocked=True)
    assert impactguard_staged.main([]) == 1


def test_no_files_checks_nothing(monkeypatch):
    seen = fake_pipeline(monkeypatch, [], blocked=True)
    assert impactguard_staged.main([]) == 0
    assert seen == []


def test_non_python_files_are_ignored(monkeypatch):
    # adversarial: any kind of file can be staged
    seen = fake_pipeline(monkeypatch, ["README.md"], blocked=True)
    assert impactguard_staged.main([]) == 0
    assert seen == []


def test_reentry_env_is_restored(monkeypatch):
    fake_pipeline(monkeypatch, ["src/quadfix/analysis.py"], blocked=False)
    impactguard_staged.main([])
    assert impactguard_staged.REENTRY_ENV not in os.environ


# --- on a real git index ---

ANCHOR = Path(impactguard_staged.ANCHOR)
API = "def used(x):\n    return x\n"
CALLER = "from src.api import used\n\n\ndef go():\n    return used(1)\n"
NOT_API = ["tests/"]


def _git(repo: Path, *args: str) -> None:
    identity = ["-c", "user.name=t", "-c", "user.email=t@example.com", "-c", "commit.gpgsign=false"]
    subprocess.run(["git", *identity, *args], cwd=repo, check=True, capture_output=True)


@pytest.fixture
def repo(tmp_path, monkeypatch):
    """A committed API module, its caller, a test and the anchor; the cwd."""
    for var in [v for v in os.environ if v.startswith("GIT_")]:
        monkeypatch.delenv(var)
    monkeypatch.delenv(impactguard_staged.REENTRY_ENV, raising=False)
    monkeypatch.setattr(tempfile, "tempdir", str(tmp_path))

    root = tmp_path / "repo"
    files = {"src/api.py": API, "src/é.py": API, "src/caller.py": CALLER, "tests/t.py": API}
    for name, text in {**files, ANCHOR: "def main():\n    pass\n"}.items():
        (root / name).parent.mkdir(parents=True, exist_ok=True)
        (root / name).write_text(text)
    _git(root, "init", "-q")
    _git(root, "add", "-A")
    _git(root, "commit", "-qm", "base")
    monkeypatch.chdir(root)
    return root


def _check(repo: Path) -> int:
    _git(repo, "add", "-A")
    return impactguard_staged.main(NOT_API)


def test_control_unchanged_api_passes(repo):
    (repo / "src/api.py").write_text(API + "# note\n")
    assert _check(repo) == 0


@pytest.mark.parametrize("edit_other", [False, True])
@pytest.mark.parametrize("name", ["src/api.py", "src/é.py"])
def test_regression_deleted_module_blocks(repo, name, edit_other, capsys):
    (repo / name).unlink()
    if edit_other:
        (repo / "src/caller.py").write_text(CALLER + "# note\n")
    assert _check(repo) == 1
    assert f"REMOVED: {name}:used" in capsys.readouterr().out


def test_regression_emptied_module_blocks(repo, capsys):
    (repo / "src/api.py").write_text("")
    assert _check(repo) == 1
    assert "REMOVED: src/api.py:used" in capsys.readouterr().out


def test_regression_moved_module_blocks(repo, capsys):
    (repo / "lib").mkdir()
    (repo / "src/api.py").rename(repo / "lib/api.py")
    assert _check(repo) == 1
    assert "REMOVED: src/api.py:used" in capsys.readouterr().out


def test_deleted_excluded_module_passes(repo):
    (repo / "tests/t.py").unlink()
    assert _check(repo) == 0


def test_new_module_and_docs_pass(repo):
    (repo / "src/new.py").write_text("def fresh():\n    return 1\n")
    (repo / "notes.md").write_text("note\n")
    assert _check(repo) == 0
