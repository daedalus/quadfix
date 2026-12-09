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


def load_library(path: Path = LIBRARY_FILE) -> list[tuple[str, str, bool, str]]:
    """(name, spec, decoy, src) for every [[impl]] in the library file, in order."""
    with open(path, "rb") as fh:
        entries = tomllib.load(fh)["impl"]
    return [(e["name"], e["spec"], e["decoy"], e["src"]) for e in entries if _applies(e)]


def _applies(entry: dict) -> bool:
    """`min_python = "3.12"`: the entry exists from that interpreter on. A decoy whose
    defect needs it (sum() compensates floats since 3.12) is exact, so no decoy, before."""
    floor = entry.get(MIN_PYTHON)
    return floor is None or sys.version_info >= tuple(int(p) for p in floor.split("."))


LIBRARY_SOURCES = load_library()
