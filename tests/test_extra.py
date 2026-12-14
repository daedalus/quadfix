"""Tests exercising the prove and rewrite paths with Z3 to increase coverage."""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]


def test_prove_subcommand_near():
    """prove nearest_smaller vs nearest_smaller_brute exercises Z3 symbolic path."""
    pytest.importorskip("z3")
    proto = str(ROOT / "prototypes" / "02_monotonic_frontiers.py")
    result = subprocess.run(
        [
            sys.executable,
            "-m",
            "quadfix",
            "prove",
            proto,
            "nearest_smaller",
            "nearest_smaller_brute",
            "-n",
            "4",
        ],
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert result.returncode == 0
    assert "EQUIVALENT" in result.stdout


def test_prove_subcommand_counters():
    """prove largest_rectangle exercises Z3 counterexample path."""
    pytest.importorskip("z3")
    proto = str(ROOT / "prototypes" / "02_monotonic_frontiers.py")
    result = subprocess.run(
        [
            sys.executable,
            "-m",
            "quadfix",
            "prove",
            proto,
            "largest_rectangle",
            "largest_rectangle_brute",
            "-n",
            "2",
        ],
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert result.returncode == 1
    assert "raises ValueError" in result.stdout


def test_prove_subcommand_usage():
    """prove with wrong args exercises usage error path."""
    result = subprocess.run(
        [
            sys.executable,
            "-m",
            "quadfix",
            "prove",
            str(ROOT / "prototypes" / "02_monotonic_frontiers.py"),
            "nearest_smaller",
            "sliding_max_brute",
        ],
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert result.returncode == 2


def test_prove_hashing_unsupported():
    """prove dup_pairs vs dup_guarded hits the unsupported Z3 code path."""
    pytest.importorskip("z3")
    import quadfix.acl as acl

    src1 = next(s for n, _s, _d, s in acl.LIBRARY_SOURCES if n == "dup_pairs")
    src2 = next(s for n, _s, _d, s in acl.LIBRARY_SOURCES if n == "dup_guarded")
    fn1 = acl.load(src1.strip("\n") + "\n", "dup_pairs")
    fn2 = acl.load(src2.strip("\n") + "\n", "dup_guarded")
    p = acl.prove_equivalent(fn1, fn2, acl.ProofDomain(), 3)
    assert p.status == "unsupported" and "hashing" in p.reason
