"""tools/ci_shard.py: the CI shards run every test file, each once."""

from __future__ import annotations

import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "tools" / "ci_shard.py"
WORKFLOW = (ROOT / ".github" / "workflows" / "ci.yml").read_text(encoding="utf-8")


def shard(*args) -> subprocess.CompletedProcess:
    argv = [sys.executable, str(SCRIPT), *map(str, args)]
    return subprocess.run(argv, capture_output=True, text=True, timeout=30, check=False)


def dealt(total: int) -> Counter:
    return Counter(
        name for index in range(1, total + 1) for name in shard(index, total).stdout.split()
    )


@pytest.mark.parametrize("total", [2, 3, 4])
def test_every_test_file_runs_once(total):
    # the files pytest collects: rglob here, so a test in a subfolder is not lost
    files = {p.relative_to(ROOT).as_posix() for p in (ROOT / "tests").rglob("test_*.py")}
    assert files
    assert dealt(total) == dict.fromkeys(files, 1)


def test_falsification_a_missing_shard_loses_files():
    assert set(shard(1, 3).stdout.split()) < set(dealt(3))


def test_workflow_runs_every_shard():
    shards = re.search(r"^ +shard: \[([\d, ]+)\]", WORKFLOW, re.M)
    total = re.search(r"^ +SHARDS: (\d+)", WORKFLOW, re.M)
    assert shards and total
    assert [int(s) for s in shards[1].split(",")] == list(range(1, int(total[1]) + 1))


@pytest.mark.parametrize("args", [(0, 3), (4, 3), (1, 1), (1,), ("x", 3)])
def test_adversarial_bad_shards_fail(args):
    out = shard(*args)
    assert out.returncode == 2
    assert not out.stdout
