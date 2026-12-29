"""Structural guards for the concern split.

The package is organized by concern. These tests fail if a module imports
upward (creating a cycle) or if the compatibility facade loses a public name.
"""

from __future__ import annotations

import ast
import subprocess
import sys
from pathlib import Path

import pytest

import quadfix
import quadfix.acl as acl

PKG = Path(__file__).resolve().parents[1] / "src" / "quadfix"

# A module may import only modules with a strictly lower layer.
LAYER = {
    "common": 0,
    "paths": 0,
    "config": 0,
    "cache": 0,
    "specs": 1,
    "library": 1,
    "mechanisms": 1,
    "air": 2,
    "growth": 2,
    "signatures": 2,
    "cegis": 3,
    "targets": 3,
    "mechanical": 3,
    "fragments": 3,
    "effects": 3,
    "sarif": 3,
    "tensor": 3,
    "similarity": 3,
    "adapters": 3,
    "views": 3,
    "proof": 4,
    "oracle": 4,
    "inputs": 4,
    "analysis": 5,
    "demo": 5,
    "cli": 6,
}


def relative_imports(module: str) -> set[str]:
    tree = ast.parse((PKG / f"{module}.py").read_text(encoding="utf-8"))
    return {
        node.module
        for node in ast.walk(tree)
        if isinstance(node, ast.ImportFrom) and node.level == 1 and node.module in LAYER
    }


def test_every_module_is_layered():
    found = {path.stem for path in PKG.glob("*.py")} - {"__init__", "__main__", "acl"}
    assert found == set(LAYER), f"unlayered modules: {found ^ set(LAYER)}"


def test_modules_import_only_from_lower_layers():
    offenders = [
        f"{module} -> {dep}"
        for module, layer in LAYER.items()
        for dep in relative_imports(module)
        if LAYER[dep] >= layer
    ]
    assert not offenders, "upward/same-layer imports: " + ", ".join(offenders)


def test_facade_exposes_public_api():
    public = set(quadfix.__all__) - {"__version__"}
    missing = sorted(name for name in public if not hasattr(acl, name))
    assert not missing, f"facade missing: {missing}"


@pytest.mark.parametrize("module", sorted(LAYER))
def test_module_imports_standalone(module):
    """Import each module first in a fresh interpreter; catches import cycles."""
    result = subprocess.run(
        [sys.executable, "-c", f"import quadfix.{module}"],
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert result.returncode == 0, result.stderr
