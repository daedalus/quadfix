"""Pytest configuration and shared fixtures for quadfix tests."""

from __future__ import annotations

import random

import pytest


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
def _cap_rank_time_sizes(monkeypatch):
    """Library ranking times candidates up to n=2000: pascal_table / coprime_pairs build
    millions of entries there (~360 MB peak). 1000 still separates the growth classes."""
    from quadfix import analysis

    monkeypatch.setattr(analysis, "RANK_TIME_SIZES", [250, 500, 1000])
