"""Pytest configuration and shared fixtures for quadfix tests."""

from __future__ import annotations

import random
import sys
import sysconfig

import pytest

# stdlib and site-packages: a module loaded from these is no --run target, and an
# extension (numpy 2.x) refuses a second import per process
INSTALLED_PATHS = tuple(
    {sysconfig.get_path(key) for key in ("stdlib", "platstdlib", "purelib", "platlib")}
)


def stale_modules(before: set[str]) -> list[str]:
    """Modules loaded since `before`, installed ones excepted: what a test leaked."""
    return sorted(
        name
        for name in set(sys.modules) - before
        if not (getattr(sys.modules[name], "__file__", None) or "").startswith(INSTALLED_PATHS)
    )


@pytest.fixture
def sample_source():
    """Return the source of samples/sample.py."""
    from pathlib import Path

    return Path(__file__).resolve().parents[1] / "samples" / "sample.py"


@pytest.fixture
def rng():
    """Deterministic random number generator for tests."""
    return random.Random(0)


@pytest.fixture(autouse=True)
def _restore_process_state():
    """load_target leaves the target's directory on sys.path and its module in
    sys.modules (deliberate, for dataclass lookups), and sys.argv set: restore all per test so
    one --run test cannot leak into the next. Installed modules stay loaded."""
    path, modules, argv = list(sys.path), set(sys.modules), sys.argv
    yield
    sys.argv = argv
    sys.path[:] = path
    for name in stale_modules(modules):
        del sys.modules[name]


@pytest.fixture(autouse=True)
def _cap_rank_time_sizes(monkeypatch):
    """Library ranking times candidates up to n=2000: pascal_table / coprime_pairs build
    millions of entries there (~360 MB peak). 1000 still separates the growth classes."""
    from quadfix import analysis

    monkeypatch.setattr(analysis, "RANK_TIME_SIZES", [250, 500, 1000])
