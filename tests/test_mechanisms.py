"""Tests for the rewrite-mechanism metadata: which fix family resolves each
problem, and which static patterns point at which family."""

from __future__ import annotations

import tomllib

import quadfix.acl as acl
from quadfix.air import AIRExtractor, ts_function, ts_parse
from quadfix.library import LIBRARY_FILE
from quadfix.mechanisms import (
    CONFIDENCE_MIN_SHARE,
    INDEXED_STATE,
    MECHANISMS,
    OUTPUT_BOUND,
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
    assert affinity(indexed, ["membership"]) == pattern_share("membership", INDEXED_STATE)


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
    # the generic pairwise scan spread over every mechanism (30% dominant):
    # naming a direction would be a guess, so the hint stays silent
    assert pattern_confidence("pair_generic") is None
    # a pattern no slow library impl carries has no evidence
    assert pattern_confidence("counting_while") is None


def test_regression_spread_patterns_lose_their_hint():
    # the stale table claimed shift 4/4 and pair_sum 3/4; recounted, both
    # spread below the bar, so the hint must not name a direction
    assert pattern_confidence("shift") is None
    assert pattern_confidence("pair_sum") is None


def test_confidence_needs_more_than_one_spec(monkeypatch):
    # one tagged spec is an anecdote, not evidence, even at a 100% share
    monkeypatch.setitem(PATTERN_AFFINITY, "anecdote", {INDEXED_STATE: 1})
    assert pattern_confidence("anecdote") is None
    monkeypatch.setitem(PATTERN_AFFINITY, "anecdote", {INDEXED_STATE: 2})
    assert pattern_confidence("anecdote") is not None


def test_confidence_is_none_for_unknown_patterns():
    assert pattern_confidence("no_such_pattern") is None


def test_control_membership_never_points_at_a_running_state():
    # rule 19: the control must be able to fail. Membership resolves to a
    # running state only as a minority (missing_number: the sum formula); if
    # it ever crosses the bar, the hint would send users the wrong way.
    assert pattern_share("membership", RUNNING_STATE) < CONFIDENCE_MIN_SHARE
    assert pattern_share("membership", INDEXED_STATE) > CONFIDENCE_MIN_SHARE


# ---- drift: PATTERN_AFFINITY recounted from the library ----------------------
POWERS = ("n^", "2^")  # AIR bound factors of a slow impl, e.g. O(n^2*k), O(2^n)


def is_slow(bound: str) -> bool:
    """e.g. "O(n^2*k)" -> True, "O(n)" -> False; the tree_pipeline classes quadratic/cubic+/exponential."""
    inner = bound.replace(" ", "")[2:-1]
    return any(f.startswith(POWERS) for f in inner.split("*"))


def recount_affinity(entries) -> dict[str, dict[str, int]]:
    """Pattern tag -> {mechanism: specs}: the union of each spec's slow non-decoy impls' AIR tags."""
    spec_tags: dict[str, set[str]] = {}
    for e in entries:
        if e["decoy"] or e["spec"] not in SPEC_MECHANISM:
            continue
        air = AIRExtractor(ts_function(ts_parse(e["src"]))).run()
        if is_slow(air.bound):
            spec_tags.setdefault(e["spec"], set()).update(air.tags)

    counts: dict[str, dict[str, int]] = {}
    for spec, tags in spec_tags.items():
        for tag in tags:
            by_mech = counts.setdefault(tag, {})
            by_mech[SPEC_MECHANISM[spec]] = by_mech.get(SPEC_MECHANISM[spec], 0) + 1
    return counts


def library_entries():
    with open(LIBRARY_FILE, "rb") as fh:
        return tomllib.load(fh)["impl"]


def test_regression_pattern_affinity_matches_library():
    # the table was measured once and went stale as specs were added ("shift"
    # claimed 4/4 running-state rewrites while the library had 4/11)
    assert recount_affinity(library_entries()) == PATTERN_AFFINITY


def test_control_recount_sees_a_changed_mechanism():
    # rule 19: the recount must be able to disagree. Flip one tagged spec's
    # mechanism and the counts must move.
    entries = library_entries()
    before = recount_affinity(entries)
    slow = next(
        e
        for e in entries
        if not e["decoy"]
        and e["spec"] in SPEC_MECHANISM
        and SPEC_MECHANISM[e["spec"]] != OUTPUT_BOUND
        and is_slow((air := AIRExtractor(ts_function(ts_parse(e["src"]))).run()).bound)
        and air.tags
    )
    original = SPEC_MECHANISM[slow["spec"]]
    SPEC_MECHANISM[slow["spec"]] = OUTPUT_BOUND
    try:
        assert recount_affinity(entries) != before
    finally:
        SPEC_MECHANISM[slow["spec"]] = original


def test_is_slow_reads_bound_factors():
    assert is_slow("O(n^2)") and is_slow("O(n^5)") and is_slow("O(n^3 * k)") and is_slow("O(n^2*k)")
    assert is_slow("O(2^n)") and is_slow("O(n*2^k)")
    assert not is_slow("O(n)") and not is_slow("O(1)") and not is_slow("O(n log n)")
    assert not is_slow("O(n*k)")  # n-param, not quadratic
