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
