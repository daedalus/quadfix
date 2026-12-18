"""Expand file arguments for every mode that reads programs: globs, directories, `-`."""

from __future__ import annotations

import glob
import os
from dataclasses import dataclass, field

STDIN_ARG = "-"
GLOB_CHARS = frozenset("*?[")
PYTHON_SUFFIX = ".py"
HIDDEN_PREFIX = "."
SKIPPED_DIRS = frozenset({"__pycache__"})


@dataclass
class Expansion:
    paths: list[str] = field(default_factory=list)  # in argument order, duplicates dropped
    unmatched: list[str] = field(default_factory=list)  # globs and directories with no .py file


def _in_skipped_dir(path: str) -> bool:
    return any(part in SKIPPED_DIRS for part in os.path.normpath(path).split(os.sep))


def _is_python_file(path: str) -> bool:
    return path.endswith(PYTHON_SUFFIX) and os.path.isfile(path) and not _in_skipped_dir(path)


def _python_files_under(root: str) -> list[str]:
    found = []
    for base, dirs, files in os.walk(root):
        dirs[:] = sorted(
            d for d in dirs if not d.startswith(HIDDEN_PREFIX) and d not in SKIPPED_DIRS
        )
        found += [os.path.join(base, f) for f in sorted(files) if f.endswith(PYTHON_SUFFIX)]
    return found


def _literal_depth(pattern: str) -> int:
    """How many leading path components of `pattern` have no glob character."""
    parts = pattern.split(os.sep)
    return next((i for i, part in enumerate(parts) if GLOB_CHARS.intersection(part)), len(parts))


def _through_link(path: str, depth: int) -> bool:
    """Whether a directory a wildcard matched on the way to `path` is a symlink.
    `**` follows them (a link back to an ancestor repeats the tree); the
    directory walk does not, so neither does a glob."""
    parts = path.split(os.sep)
    return any(os.path.islink(os.sep.join(parts[: i + 1])) for i in range(depth, len(parts) - 1))


def _glob_files(pattern: str) -> list[str]:
    depth = _literal_depth(pattern)
    matches = glob.glob(pattern, recursive=True)
    return sorted(m for m in matches if _is_python_file(m) and not _through_link(m, depth))


def _expand_one(pattern: str) -> list[str]:
    if pattern == STDIN_ARG or os.path.isfile(pattern):
        return [pattern]  # an existing file wins, even if its name has glob characters
    if os.path.isdir(pattern):
        return _python_files_under(pattern)
    if GLOB_CHARS.intersection(pattern):
        return _glob_files(pattern)
    return [pattern]  # missing: the reader reports it


def expand_paths(patterns: list[str]) -> Expansion:
    """Resolve each argument in order. An existing file stays as given; a directory
    yields its `.py` files recursively (hidden and `__pycache__` directories
    skipped); a glob (`*`, `?`, `[...]`, `**`) yields its sorted `.py` matches, so
    quoted patterns work where the shell does not expand them. A missing literal
    path is kept so the reader reports it."""
    # quadfix false positive: reports O(n^2) for the match loop inside the pattern loop, but each
    # match is visited once, with an O(1) set lookup: linear in the total matches.
    result = Expansion()
    seen = set()
    for pattern in patterns:
        matches = _expand_one(pattern)
        if not matches:
            result.unmatched.append(pattern)
        for path in matches:
            key = path if path == STDIN_ARG else os.path.normpath(path)
            if key in seen:
                continue
            seen.add(key)
            result.paths.append(path)
    return result
