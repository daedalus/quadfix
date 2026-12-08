"""Tests for the rewrite-mechanism metadata: which fix family resolves each
problem, and which static patterns point at which family."""

from __future__ import annotations

import quadfix.acl as acl
from quadfix.mechanisms import (
    INDEXED_STATE,
    MECHANISMS,
    PATTERN_AFFINITY,
    RUNNING_STATE,
    SPEC_MECHANISM,
    affinity,
    mechanism_of,
    pattern_confidence,
    pattern_share,
)


def test_every_table_entry_names_a_spec():
    assert set(SPEC_MECHANISM) <= set(acl.SPECS)


def test_every_entry_is_a_known_mechanism():
    assert set(SPEC_MECHANISM.values()) <= set(MECHANISMS)


def test_table_covers_most_of_the_library():
    assert len(SPEC_MECHANISM) >= len(acl.SPECS) * 0.8


def test_mechanism_of_unknown_spec_is_none():
    assert mechanism_of("no_such_spec") is None
    assert affinity("no_such_spec", ["membership"]) == 0.0


def test_affinity_routes_a_strong_pattern_to_its_family():
    indexed = next(s for s, m in SPEC_MECHANISM.items() if m == INDEXED_STATE)
    running = next(s for s, m in SPEC_MECHANISM.items() if m == RUNNING_STATE)
    assert affinity(indexed, ["membership"]) > affinity(running, ["membership"])
    assert affinity(indexed, ["membership"]) == 1.0


def test_affinity_ignores_empty_patterns():
    assert affinity(next(iter(SPEC_MECHANISM)), []) == 0.0


def test_confidence_states_the_measured_share():
    confidence = pattern_confidence("membership")
    assert confidence is not None
    spread = PATTERN_AFFINITY["membership"]
    hits, total = max(spread.values()), sum(spread.values())
    assert f"{hits}/{total}" in confidence
    assert "library corpus" in confidence


def test_confidence_silent_when_a_direction_would_be_a_coin_flip():
    # the generic pairwise scan spread over every mechanism (33% dominant):
    # naming a direction would be a guess, so the hint stays silent
    assert pattern_confidence("pair_generic") is None
    # one tagged spec is an anecdote, not evidence
    assert pattern_confidence("counting_while") is None


def test_confidence_is_none_for_unknown_patterns():
    assert pattern_confidence("no_such_pattern") is None


def test_control_membership_never_points_at_a_running_state():
    # rule 19: the control must be able to fail. Membership measured 0/2 on
    # running-state rewrites; if that ever flips, the matrix drifted.
    assert pattern_share("membership", RUNNING_STATE) == 0.0
