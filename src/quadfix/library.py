"""Reference implementations as source strings (slow, fast and decoys)."""

from __future__ import annotations

import sys
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path

import tomllib

from .common import load

# ============================================================================
# 2. Implementation library (sources, so AIR and mutation can read them)
# ============================================================================


@dataclass
class Impl:
    name: str
    spec: str
    decoy: bool
    src: str
    origin: str = ""  # for mutants/synthesized: what they came from
    fn: Callable | None = None

    def __post_init__(self):
        self.src = self.src.strip("\n") + "\n"
        self.origin = self.origin or self.name
        if self.fn is None:
            self.fn = load(self.src, self.name)


LIBRARY_FILE = Path(__file__).with_name("library.toml")
MIN_PYTHON = "min_python"  # optional [[impl]] key: oldest interpreter it applies to
PREFER = "prefer"  # optional [[impl]] key: wins a ranking tie the clocks can't settle


_ALL_ENTRIES: list[dict] | None = None


def _entries(path: Path) -> list[dict]:
    """Every [[impl]] table in the library file that applies here, in order.
    The 16k-line file is parsed once per process: both views derive from it."""
    global _ALL_ENTRIES
    if path == LIBRARY_FILE and _ALL_ENTRIES is not None:
        return _ALL_ENTRIES
    with open(path, "rb") as fh:
        entries = [e for e in tomllib.load(fh)["impl"] if _applies(e)]
    if path == LIBRARY_FILE:
        _ALL_ENTRIES = entries
    return entries


def load_library(path: Path = LIBRARY_FILE) -> list[tuple[str, str, bool, str]]:
    """(name, spec, decoy, src) for every [[impl]] in the library file, in order."""
    return [(e["name"], e["spec"], e["decoy"], e["src"]) for e in _entries(path)]


def preferred_impls(path: Path = LIBRARY_FILE) -> frozenset[str]:
    """Names marked `prefer = true`: a fast path that hides its work in C (a
    memmove) measures like the slow one; the author's choice settles the tie."""
    return frozenset(e["name"] for e in _entries(path) if e.get(PREFER))


def _applies(entry: dict) -> bool:
    """`min_python = "3.12"`: the entry exists from that interpreter on. A decoy whose
    defect needs it (sum() compensates floats since 3.12) is exact, so no decoy, before."""
    floor = entry.get(MIN_PYTHON)
    if floor is None:
        return True
    try:
        needed = tuple(int(p) for p in floor.split("."))
    except ValueError:
        raise ValueError(f"library.toml: {entry['name']}: bad min_python {floor!r}") from None
    return sys.version_info >= needed


LIBRARY_SOURCES = load_library()
PREFERRED_IMPLS = preferred_impls()
