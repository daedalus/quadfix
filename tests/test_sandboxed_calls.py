"""User code under --run works in a scratch directory with an empty stdin.

Dogfooding: `quadfix src/quadfix/cache.py --run` called ResultCache's helpers with
the guessed paths "a", "ab", ... and left 14 files in the repository; a target that
called os.chdir sent a relative `--rewrite OUT` somewhere else, reported as written; and
at a terminal the guessed path 0 (`open(0)`) or `input()` waited 20 s per call.
Each case runs in a subprocess, so a broken guard cannot move pytest's own cwd.
"""

from __future__ import annotations

import json
import os
import signal
import subprocess
import sys
import time
from pathlib import Path

import pytest

from quadfix.targets import sandboxed_calls

ROOT = Path(__file__).resolve().parent.parent
ENV = {**os.environ, "PYTHONPATH": str(ROOT / "src")}

DUP = """
    for i in range(len(a)):
        for j in range(i + 1, len(a)):
            if a[i] == a[j]:
                return True
    return False
"""
PLAIN = f"def has_dup(a):{DUP}"
HERE = "import os\n\nAWAY = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'away')\n"
MOVES = f"{HERE}\ndef move(a):\n    os.chdir(AWAY)\n\n\n{PLAIN}"  # an effect: not rewritten
MOVES_AT_TOP = f"{HERE}os.chdir(AWAY)\n\ndef has_dup(a):{DUP}"
WRITES = f"def has_dup(a):\n    open('kept.txt', 'w').close(){DUP}"
SAVE = "def save(path):\n    with open(path + '', 'w') as fh:\n        fh.write('x')\n"
REMOVE = (
    "import os\n\ndef drop(path):\n    if os.path.exists(path + ''):\n        os.remove(path)\n"
)


def _run(tmp_path: Path, src: str, *flags: str) -> dict:
    (tmp_path / "prog.py").write_text(src)
    got = subprocess.run(
        [sys.executable, "-m", "quadfix", "prog.py", "--run", "--json", *flags],
        capture_output=True,
        text=True,
        cwd=tmp_path,
        env=ENV,
        timeout=60,
        check=False,
    )
    assert got.returncode == 0, got.stderr
    return json.loads(got.stdout)


def _names(tmp_path: Path) -> list[str]:
    return sorted(p.name for p in tmp_path.iterdir())


@pytest.mark.parametrize("src", [WRITES, SAVE], ids=["fixed name", "guessed name"])
def test_regression_run_leaves_no_files_in_cwd(src, tmp_path):
    _run(tmp_path, src)
    assert _names(tmp_path) == ["prog.py"]


def test_regression_run_removes_no_file_in_cwd(tmp_path):
    mine = ["a" * 9, "a" * 50]  # guessed strings
    for name in mine:
        (tmp_path / name).write_text("mine")
    _run(tmp_path, REMOVE)
    assert _names(tmp_path) == [*sorted(mine), "prog.py"]


@pytest.mark.parametrize("src", [PLAIN, MOVES, MOVES_AT_TOP], ids=["control", "call", "import"])
def test_regression_chdir_does_not_move_the_rewrite(src, tmp_path):
    (tmp_path / "away").mkdir()
    report = _run(tmp_path, src, "--rewrite", "out.py")
    assert report["rewrites"][0]["applied"]
    assert _names(tmp_path) == ["away", "out.py", "prog.py"]
    assert not list((tmp_path / "away").iterdir())


def test_import_still_reads_files_next_to_the_cwd(tmp_path):
    """Falsification: only the calls move, top-level code and lazy imports do not."""
    (tmp_path / "limit.txt").write_text("7")
    (tmp_path / "sibling.py").write_text("SEEN = True\n")
    src = (
        "from pathlib import Path\n\nLIMIT = int(open('limit.txt').read())\n\n"
        "def has_dup(a):\n    import sibling\n"
        f"    assert LIMIT == 7 and sibling.SEEN and Path(__file__).exists(){DUP}"
    )
    report = _run(tmp_path, src)
    assert report["import_error"] is None
    assert report["functions"][-1]["dynamic"]["identified_as"] == "duplicate"


def test_adversarial_target_removes_its_working_directory(tmp_path):
    src = f"import os\n\ndef has_dup(a):\n    try:\n        os.rmdir(os.getcwd())\n    except OSError:\n        return has_dup_(a)\n    return has_dup_(a)\n\ndef has_dup_(a):{DUP}"
    report = _run(tmp_path, src, "--rewrite", "out.py")
    assert report["rewrites"]
    assert (tmp_path / "out.py").exists()


READS = {
    "control": "",
    "input": "    try:\n        input()\n    except EOFError:\n        a = list(a)\n",
    "open fd 0": "    open(0, 'rb', closefd=False).read(1)\n",
}


@pytest.mark.parametrize("name", READS)
def test_regression_open_stdin_does_not_block_the_calls(name, tmp_path):
    (tmp_path / "prog.py").write_text(f"def has_dup(a):\n{READS[name]}{DUP}")
    read_end, write_end = os.pipe()  # nobody writes: a read waits, as at a terminal
    try:
        got = subprocess.run(
            [sys.executable, "-m", "quadfix", "prog.py", "--run", "--json"],
            stdin=read_end,
            capture_output=True,
            text=True,
            cwd=tmp_path,
            env=ENV,
            timeout=12,  # below one CALL_SECONDS
            check=False,
        )
    finally:
        os.close(read_end)
        os.close(write_end)
    [entry] = json.loads(got.stdout)["functions"]
    assert entry["dynamic"]["identified_as"] == "duplicate"


def test_import_still_reads_the_callers_stdin(tmp_path):
    """Falsification: `quadfix prog.py --run < in.txt` with a top-level input()."""
    (tmp_path / "prog.py").write_text(f"N = int(input())\nassert N == 5\n\ndef has_dup(a):{DUP}")
    got = subprocess.run(
        [sys.executable, "-m", "quadfix", "prog.py", "--run", "--json"],
        input="5\n",
        capture_output=True,
        text=True,
        cwd=tmp_path,
        env=ENV,
        timeout=60,
        check=False,
    )
    assert json.loads(got.stdout)["import_error"] is None


# -- a killed run (`timeout 50 quadfix ...`, a CI job cancelled) --------------------
def _kill_mid_call(tmp_path: Path, sig: int, prefix: str = "") -> int:
    """Send `sig` while a call runs, its temporary files under tmp_path/tmp; exit code."""
    (tmp_path / "tmp").mkdir()
    src = (
        "import time\nfrom pathlib import Path\n\nHERE = Path(__file__).parent\n\n"
        f"def nap(a):\n{prefix}    (HERE / 'started').touch()\n    time.sleep(30)\n"
    )
    (tmp_path / "prog.py").write_text(src)
    run = subprocess.Popen(
        [sys.executable, "-m", "quadfix", "prog.py", "--run"],
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
        cwd=tmp_path,
        env={**ENV, "TMPDIR": str(tmp_path / "tmp")},
    )
    try:
        deadline = time.monotonic() + 12
        while not (tmp_path / "started").exists():
            assert run.poll() is None and time.monotonic() < deadline, "no call started"
            time.sleep(0.02)
        assert list((tmp_path / "tmp").iterdir())  # control: there is a directory to remove
        run.send_signal(sig)
        return run.wait(timeout=10)
    finally:
        run.kill()
        run.wait()


@pytest.mark.skipif(os.name != "posix", reason="POSIX signals")
@pytest.mark.parametrize("name", ["SIGTERM", "SIGHUP"])
def test_regression_killed_run_leaves_no_temp_dir(name, tmp_path):
    sig = getattr(signal, name)
    assert _kill_mid_call(tmp_path, sig) == -sig  # still reported as killed
    assert not list((tmp_path / "tmp").iterdir())


@pytest.mark.skipif(not hasattr(os, "fork"), reason="os.fork")
def test_adversarial_killed_child_keeps_the_parents_directory(tmp_path):
    """A target's own forked child inherits the handler: its death removes nothing."""
    child = (
        "    import os, signal\n    ready, tell = os.pipe()\n    pid = os.fork()\n"
        "    if not pid:\n        os.write(tell, b'x')\n        time.sleep(30)\n"
        "    os.read(ready, 1)\n"  # a signal during the fork itself is lost
        "    os.kill(pid, signal.SIGTERM)\n    os.waitpid(pid, 0)\n"
        "    (HERE / 'kept').write_text(str(os.path.isdir(os.getcwd())))\n"
    )
    _kill_mid_call(tmp_path, signal.SIGTERM, child)
    assert (tmp_path / "kept").read_text() == "True"


def test_signal_handlers_are_restored():
    before = signal.getsignal(signal.SIGTERM)
    with sandboxed_calls():
        assert signal.getsignal(signal.SIGTERM) is not before
        with sandboxed_calls():
            pass
        assert signal.getsignal(signal.SIGTERM) is not before
    assert signal.getsignal(signal.SIGTERM) is before
