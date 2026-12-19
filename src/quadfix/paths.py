"""Expand file arguments for every mode that reads programs: globs, directories, `-`."""

from __future__ import annotations

import fnmatch
import functools
import glob
import os
import re
from collections.abc import Callable
from dataclasses import dataclass, field

STDIN_ARG = "-"
GLOB_CHARS = frozenset("*?[")
PYTHON_SUFFIX = ".py"
# names read as Python when given as a file; "" keeps extensionless shebang scripts
PYTHON_SOURCE_SUFFIXES = frozenset({"", PYTHON_SUFFIX, ".pyw", ".pyi"})
HIDDEN_PREFIX = "."
SKIPPED_DIRS = frozenset({"__pycache__"})
RECURSIVE = "**"
PATTERN_CACHE_SIZE = 64  # compiled `**` patterns kept


@dataclass
class Expansion:
    paths: list[str] = field(default_factory=list)  # in argument order, duplicates dropped
    unmatched: list[str] = field(default_factory=list)  # globs and directories with no .py file


def is_python_name(path: str) -> bool:
    """Whether a file argument's name allows Python: `x.py`, `tool`; not `x.js`, `x.rs`."""
    return os.path.splitext(path)[1].lower() in PYTHON_SOURCE_SUFFIXES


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
    glob.glob follows them; the directory walk does not, so neither does a
    glob (`**` patterns never enter them: see _walk_glob)."""
    # quadfix false positive: reports O(n*depth) for the prefix joins, but n and depth are
    # both the component count of one path: a few components, checked once per match.
    parts = path.split(os.sep)
    return any(os.path.islink(os.sep.join(parts[: i + 1])) for i in range(depth, len(parts) - 1))


Matcher = Callable[[str], object] | None  # None: a `**` component


@functools.lru_cache(maxsize=PATTERN_CACHE_SIZE)
def _matchers(pats: tuple[str, ...]) -> tuple[Matcher, ...]:
    """One compiled matcher per pattern component; glob's wildcards skip hidden
    names unless the component names the dot."""
    out: list[Matcher] = []
    for pat in pats:
        if pat == RECURSIVE:
            out.append(None)
            continue
        if not GLOB_CHARS.intersection(pat):  # a literal name: no regex
            out.append(os.path.normcase(pat).__eq__)
            continue
        match = re.compile(fnmatch.translate(os.path.normcase(pat))).match
        hidden_ok = pat.startswith(HIDDEN_PREFIX)
        out.append(match if hidden_ok else functools.partial(_visible_match, match))
    return tuple(out)


def _visible_match(match: Callable[[str], object], name: str) -> object:
    return not name.startswith(HIDDEN_PREFIX) and match(name)


def _closures(pats: tuple[Matcher, ...]) -> list[frozenset[int]]:
    """Per pattern position, the positions reached by letting each `**` from
    there match zero components."""
    # quadfix false positive: reports O(n^2) for the set unions in the loop, but n is the
    # pattern's component count (a handful), computed once per pattern.
    table = [frozenset({len(pats)})]
    for j in range(len(pats) - 1, -1, -1):
        skip = table[-1] if pats[j] is None else frozenset()
        table.append(frozenset({j}) | skip)
    return table[::-1]


def _step(states: frozenset[int], name: str, pats: tuple[Matcher, ...], closure) -> frozenset[int]:
    """Pattern states after one more path component; `**` matches any run of
    non-hidden components, as glob's recursive mode does."""
    nxt: set[int] = set()
    for j in states:
        if j == len(pats):
            continue
        match = pats[j]
        if match is None:
            if not name.startswith(HIDDEN_PREFIX):
                nxt |= closure[j]
        elif match(name):
            nxt |= closure[j + 1]
    return frozenset(nxt)


def _file_test(states: frozenset[int], pats: tuple[Matcher, ...], closure) -> Callable[[str], bool]:
    """Whether a file name, as the last component, completes the match."""
    end = len(pats)
    star = any(pats[j] is None and end in closure[j] for j in states if j < end)
    tests = [m for j in states if j < end and (m := pats[j]) and end in closure[j + 1]]
    return lambda name: bool(
        (star and not name.startswith(HIDDEN_PREFIX)) or any(t(name) for t in tests)
    )


def _walk_root(parts: list[str], depth: int) -> str:
    if depth == 0:
        return os.curdir
    return os.sep.join(parts[:depth]) or os.sep  # "/**/x": parts start with ""


def _walk_glob(pattern: str, depth: int) -> list[str]:
    """`.py` files a `**` glob matches, by directory walk: like
    glob.glob(recursive=True), but a symlinked directory is never entered (two
    link cycles made glob.glob exponential; the directory walk does not follow
    links either). Each directory's pattern states carry to its children, and
    a directory no file below can match is not entered."""
    # quadfix false positive: reports O(n^2) for the entry loop inside the directory loop, but
    # each directory is popped once and each entry listed once: linear in the tree.
    parts = pattern.split(os.sep)
    root, pats = _walk_root(parts, depth), _matchers(tuple(parts[depth:]))
    closure = _closures(pats)
    todo, found = [(root, closure[0])], []
    while todo:
        base, states = todo.pop()
        test = _file_test(states, pats, closure)
        for entry in _entries(base):
            if entry.is_dir(follow_symlinks=False):
                below = _subdir_states(entry.name, states, pats, closure)
                if below:
                    todo.append((entry.path, below))
            elif entry.name.endswith(PYTHON_SUFFIX) and test(os.path.normcase(entry.name)):
                found.append(entry.path)
    if depth == 0:  # glob names relative matches without "./"
        return [path[len(os.curdir + os.sep) :] for path in found]
    return found


def _entries(base: str) -> list[os.DirEntry]:
    try:
        with os.scandir(base) as it:
            return list(it)
    except OSError:  # unreadable or vanished: glob skips it too
        return []


def _subdir_states(name: str, states, pats: tuple[Matcher, ...], closure) -> frozenset[int]:
    """States inside directory `name`; empty when no file below can match."""
    if name in SKIPPED_DIRS:  # their files are dropped anyway
        return frozenset()
    below = _step(states, os.path.normcase(name), pats, closure)
    return below if any(j < len(pats) for j in below) else frozenset()


def _glob_files(pattern: str) -> list[str]:
    depth = _literal_depth(pattern)
    if RECURSIVE in pattern.split(os.sep)[depth:]:
        return sorted(m for m in _walk_glob(pattern, depth) if _is_python_file(m))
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
