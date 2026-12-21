"""Tests for mechanism-routed identification: the static pattern tags reorder
the spec probes, and the result must never change (of two matching specs, the
one that contains the other wins)."""

from __future__ import annotations

import copy
from graphlib import TopologicalSorter

import pytest

import quadfix.acl as acl
from quadfix import analysis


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


# -- specs that contain another spec ------------------------------------------
def containing_pairs():
    # (wider, narrower): the wider oracle is right on every case of the narrower,
    # e.g. a suffix array of a permutation is the inverse permutation
    return [
        (a.name, b.name)
        for b in acl.SPECS.values()
        for a in acl.SPECS.values()
        if a is not b
        and a.arity == b.arity
        and all(acl.run_safe(a.oracle, args) == ("ok", out) for args, out in b.iter_cases())
    ]


PAIRS = containing_pairs()


def identify_first(monkeypatch, fn, first):
    order = sorted(acl.SPECS.values(), key=lambda s: s.name != first)
    order = [s for s in order if s.arity == analysis.required_arity(fn)]
    monkeypatch.setattr(analysis, "_probe_order", lambda *_args: iter(order))
    return acl.identify(fn, 200_000)[0]


def test_containment_has_no_cycle():
    # control: the tests below are vacuous without pairs, and in a cycle no spec
    # is the widest (TopologicalSorter raises CycleError)
    assert ("suffix_array", "inverse_permutation") in PAIRS
    graph = {}
    for wider, narrower in PAIRS:
        graph.setdefault(narrower, set()).add(wider)
    assert set(graph) <= set(TopologicalSorter(graph).static_order())


@pytest.mark.parametrize("wider,narrower", PAIRS)
def test_regression_probe_order_picked_the_narrower_spec(monkeypatch, wider, narrower):
    # the first match won: a suffix array probed as inverse_permutation first was one
    fn = acl.SPECS[wider].oracle
    assert identify_first(monkeypatch, fn, wider) == wider
    assert identify_first(monkeypatch, fn, narrower) == wider


def test_a_narrow_function_keeps_the_narrow_spec(monkeypatch):
    # falsification: right on permutations only, so not a suffix array
    fn = lib("invperm_index")
    for first in ("suffix_array", "inverse_permutation"):
        assert identify_first(monkeypatch, fn, first) == "inverse_permutation"


def test_two_specs_with_one_oracle_terminate(monkeypatch):
    # adversarial: a mutual pair (a duplicate spec under development) must not loop
    twin = copy.copy(acl.SPECS["prefix_max"])
    twin.name = "twin"
    monkeypatch.setitem(acl.SPECS, "twin", twin)
    assert acl.identify(lib("pmax_scan"), 200_000)[0] in ("prefix_max", "twin")


def test_climbs_past_one_containing_spec(monkeypatch):
    # adversarial, from Identify_once_decoy.cfg: wide contains mid, mid contains
    # narrow, but wide does not contain narrow; stopping after one step gives mid
    sample = acl.SPECS["prefix_max"]
    # name -> (its case, the inputs its oracle gets wrong)
    chain = {"narrow": (1, {2, 3}), "mid": (2, {3}), "wide": (3, {1})}
    for name, (size, wrong) in chain.items():
        spec = copy.copy(sample)
        spec.name = name
        spec.oracle = lambda xs, wrong=wrong: -1 if len(xs) in wrong else len(xs)
        spec._exhaustive = lambda size=size: [([0] * size,)]
        spec._random = lambda _rng: []
        spec._cases = spec._partial = None
        monkeypatch.setitem(acl.SPECS, name, spec)
    # past length 3 it computes nothing any built-in spec does
    fn = lambda xs: len(xs) if len(xs) <= 3 else "other"  # noqa: E731
    for first in chain:
        assert identify_first(monkeypatch, fn, first) == "wide"
