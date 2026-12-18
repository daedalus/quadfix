"""Fixed-payload suites: `analyze` (adversarial sources) and `paths` (FILE expansion)."""

from __future__ import annotations

import functools
import os
import time
from typing import TYPE_CHECKING

from .corpus import SLOW_SECONDS, Failure, _err, source_payloads
from .mutators import run_analyze_target, run_mechanical_target

if TYPE_CHECKING:
    import argparse
    from collections.abc import Callable
    from pathlib import Path


def _timed(label: str, call: Callable[[], str | None], fails: list[Failure]) -> None:
    """Run one oracle; record an escape, an oracle violation or a slow call."""
    started = time.monotonic()
    try:
        problem = call()
    except Exception as exc:  # noqa: BLE001 - every escape is a finding
        problem = _err(exc)
    if problem:
        fails.append((label, problem))
    elapsed = time.monotonic() - started
    if elapsed > SLOW_SECONDS:
        fails.append((label, f"slow: {elapsed:.1f}s"))


def fuzz_analyze(workdir: Path, opts: argparse.Namespace) -> list[Failure]:
    """Every fixed payload through static analysis and the mechanical rewrites."""
    fails: list[Failure] = []
    for name, data in source_payloads(opts.deep).items():
        path = workdir / f"{name}.py"
        path.write_bytes(data)
        _timed(f"analyze {name}", functools.partial(run_analyze_target, path), fails)
        text = data.decode("utf-8", errors="replace")
        _timed(f"mechanical {name}", functools.partial(run_mechanical_target, text), fails)
    return fails


# ── paths ────────────────────────────────────────────────────────────────────

# A tree with every shape expand_paths special-cases; created under the workdir.
PATH_TREE = (
    "pkg/a.py",
    "pkg/sub/b.py",
    "pkg/sub/notes.txt",
    "pkg/.hidden/c.py",
    "pkg/__pycache__/d.py",
    "pkg/deep/er/still/e.py",
    "pkg/odd[1].py",
    "pkg/space name.py",
    "pkg/é.py",
)
DIR_NAMED_PY = "pkg/dir.py"  # a directory whose name ends in .py
LOOP_LINK = "pkg/sub/loop"  # symlink back to pkg: a cycle os.walk must not follow


def _build_tree(root: Path) -> None:
    for rel in PATH_TREE:
        path = root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("def f(a):\n    for x in a:\n        pass\n", encoding="utf-8")
    (root / DIR_NAMED_PY).mkdir()
    if hasattr(os, "symlink"):
        os.symlink(root / "pkg", root / LOOP_LINK, target_is_directory=True)


def _skipped(path: str) -> bool:
    parts = os.path.normpath(path).split(os.sep)
    return any(p.startswith(".") or p == "__pycache__" for p in parts[1:-1])


def _check_expansion(label: str, paths: list[str], fails: list[Failure]) -> None:
    """Oracle: only readable .py files outside skipped directories, no duplicates."""
    keys = [os.path.normpath(p) for p in paths]
    if len(set(keys)) != len(keys):
        fails.append((f"paths {label}", f"duplicates in {paths}"))
    for path in paths:
        if not os.path.isfile(path) or not path.endswith(".py"):
            fails.append((f"paths {label}", f"not a .py file: {path!r}"))
        elif _skipped(path):
            fails.append((f"paths {label}", f"from a skipped directory: {path!r}"))


def fuzz_paths(workdir: Path, _opts: argparse.Namespace) -> list[Failure]:
    """expand_paths over a tree of special cases, run from inside it."""
    from quadfix.paths import expand_paths

    _build_tree(workdir)
    fails: list[Failure] = []
    cwd = os.getcwd()
    os.chdir(workdir)
    try:
        cases = {
            "dir": ["pkg"],
            "dir_slash": ["pkg/"],
            "glob_rec": ["pkg/**/*.py"],
            "glob_star": ["pkg/*.py"],
            "dir_twice": ["pkg", "pkg/./", "pkg/a.py"],
        }
        expansions = {}
        for label, args in cases.items():
            try:
                expansions[label] = expand_paths(args).paths
            except Exception as exc:  # noqa: BLE001 - every escape is a finding
                fails.append((f"paths {label}", _err(exc)))
                continue
            _check_expansion(label, expansions[label], fails)
        # metamorphic: a directory and its recursive glob name the same files
        if {"dir", "glob_rec"} <= expansions.keys():
            by_dir = {os.path.normpath(p) for p in expansions["dir"]}
            by_glob = {os.path.normpath(p) for p in expansions["glob_rec"]}
            if by_dir != by_glob:
                fails.append(("paths dir~glob", f"differ: {sorted(by_dir ^ by_glob)}"))
        # a literal file wins over its glob reading
        literal = expand_paths(["pkg/odd[1].py"]).paths
        if literal != ["pkg/odd[1].py"]:
            fails.append(("paths literal_glob_chars", f"got {literal}"))
        missing = expand_paths(["nope/*.py", "nope.py"])
        if missing.unmatched != ["nope/*.py"] or missing.paths != ["nope.py"]:
            fails.append(("paths missing", f"got {missing}"))
    finally:
        os.chdir(cwd)
    return fails
