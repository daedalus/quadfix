"""Tests for mechanism-routed identification: the static pattern tags reorder
the spec probes, and the result must never change (specs are pairwise
distinct)."""

from __future__ import annotations

import pytest

import quadfix.acl as acl


def lib(name):
    src = next(s for n, _spec, _d, s in acl.LIBRARY_SOURCES if n == name)
    return acl.load(src, f"test:{name}")


# (impl name, its spec, the tags its slow form carries)
ROUTED = [
    ("profit_pairs", "max_profit", ["pair_generic"]),
    ("pmax_scan", "prefix_max", ["aggregate"]),
    ("nearest_scan", "nearest", ["backward_scan"]),
]


@pytest.mark.parametrize("impl,spec,tags", ROUTED)
def test_routed_identification_returns_the_same_spec(impl, spec, tags):
    fn = lib(impl)
    assert acl.identify(fn, 100_000)[0] == spec
    assert acl.identify(fn, 100_000, tags)[0] == spec


def test_routing_survives_tags_that_point_the_wrong_way():
    # adversarial: patterns that suggest another family must not change the
    # answer, only the cost of finding it
    fn = lib("pmax_scan")
    assert acl.identify(fn, 100_000, ["membership", "pair_sum"])[0] == "prefix_max"


def test_routing_without_patterns_matches_plain_identification():
    fn = lib("profit_pairs")
    assert acl.identify(fn, 100_000, None) == acl.identify(fn, 100_000, [])


def test_routed_probes_reach_the_identified_spec_faster():
    # the observable effect: with the right tags the matching spec is probed
    # before unrelated ones. membership points at the indexed set/dict family
    # (2/2, the strongest signal in the matrix), so two_sum must move first;
    # the aggregate tag pulls the running-state family (9/14) forward.
    from quadfix.analysis import _routed_candidates

    routed = [s.name for s in _routed_candidates(2, ["membership"])]
    plain = [s.name for s in _routed_candidates(2, None)]
    assert routed[0] == "two_sum"
    assert routed.index("two_sum") < plain.index("two_sum")
    agg = [s.name for s in _routed_candidates(1, ["aggregate"])]
    no_agg = [s.name for s in _routed_candidates(1, None)]
    assert agg.index("prefix_sums") < no_agg.index("prefix_sums")
