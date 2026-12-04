"""quadfix — From O(n^2) to O(n).

Find quadratic code in Python programs and propose verified linear replacements.
"""

from __future__ import annotations

from .acl import *  # noqa: F401, F403 — all public names from the acl module

# Re-export core helpers for direct import
from .acl import (
    AIR,
    LIBRARY_SOURCES,
    SKETCHES,
    SPECS,
    CegisResult,
    Counterexample,
    Growth,
    LoopInfo,
    ProofDomain,
    Sketch,
    Solution,
    analyze_program,
    behaviour_signature,
    extract_air,
    lists,
    mutate,
    normalized_hash,
    raw_hash,
    shapes,
)

__version__ = "0.1.0"
__all__ = [
    "__version__",
    "SPECS",
    "LIBRARY_SOURCES",
    "SKETCHES",
    "ProofDomain",
    "Counterexample",
    "AIR",
    "LoopInfo",
    "Growth",
    "Sketch",
    "Solution",
    "CegisResult",
    "behaviour_signature",
    "raw_hash",
    "normalized_hash",
    "shapes",
    "lists",
    "extract_air",
    "mutate",
    "analyze_program",
]
