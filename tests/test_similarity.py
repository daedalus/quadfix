"""Tests for similarity routing: the library impls whose trees look most like a
function decide which specs identify() probes first, never what it answers."""

from __future__ import annotations

import json
import tomllib
from pathlib import Path

import pytest

import quadfix.acl as acl
from quadfix.air import ts_function, ts_parse
from quadfix.analysis import _probe_order
from quadfix.library import LIBRARY_FILE
from quadfix.similarity import INDEX_FILE, index_lines, spec_scores, tree_features

SAMPLE = Path(__file__).resolve().parent.parent / "samples" / "sample.py"
NEAR_TOP = 5  # probes within which a sample function's spec must come up

# (sample function, its spec): code written apart from the library impls
SAMPLE_SPECS = [
    ("previous_lower", "nearest"),
    ("rolling_peak", "window"),
    ("skyline_area", "histogram"),
    ("linked_groups", "interleave"),
]


def features_of(src: str) -> dict[str, int]:
    return tree_features(ts_function(ts_parse(src)))


def sample_node(name: str):
    root = ts_parse(SAMPLE.read_text(encoding="utf-8")).root_node
    return next(
        n
        for n in root.named_children
        if n.type == "function_definition" and n.child_by_field_name("name").text.decode() == name
    )


def library_entries() -> list[dict]:
    with open(LIBRARY_FILE, "rb") as fh:
        return tomllib.load(fh)["impl"]


# ---- the committed index ------------------------------------------------------
def test_index_matches_the_library():
    assert INDEX_FILE.read_text(encoding="utf-8") == index_lines(library_entries()), (
        "stale index: run `python tools/similarity_index.py`"
    )


def test_control_index_sees_a_changed_impl():
    # rule 19: the comparison above must be able to fail
    entries = library_entries()
    changed = next(e for e in entries if not e["decoy"])
    edited = [dict(e, src=e["src"] + "    return [0]\n") if e is changed else e for e in entries]
    assert index_lines(edited) != index_lines(entries)


def test_index_holds_no_decoy():
    decoys = {e["name"] for e in library_entries() if e["decoy"]}
    assert decoys and not decoys & set(json.loads(INDEX_FILE.read_text(encoding="utf-8")))


# ---- features -----------------------------------------------------------------
def test_features_ignore_names_and_see_operators():
    base = "def f(a):\n    return a[0] < a[1]\n"
    assert features_of(base) == features_of(base.replace("a", "zz").replace("zz", "b"))
    assert features_of(base) != features_of(base.replace("<", ">"))


# ---- the probe order ----------------------------------------------------------
@pytest.mark.parametrize("name,spec", SAMPLE_SPECS)
def test_sample_functions_reach_their_spec_early(name, spec):
    node, arity = sample_node(name), acl.SPECS[spec].arity
    order = [s.name for s in _probe_order(arity, [], tree_features(node))]
    assert order.index(spec) < NEAR_TOP


def test_control_the_tree_is_what_moves_the_specs_up():
    # rule 19: without the tree the same specs come up later in total
    def total(shaped: bool) -> int:
        ranks = 0
        for name, spec in SAMPLE_SPECS:
            shape = tree_features(sample_node(name)) if shaped else None
            ranks += [s.name for s in _probe_order(acl.SPECS[spec].arity, [], shape)].index(spec)
        return ranks

    assert total(True) < total(False)


@pytest.mark.parametrize("shape", [None, {}, {"no such feature": 3}, {"no such feature": 0}])
@pytest.mark.parametrize("tags", [[], ["membership"]])
def test_every_order_probes_each_spec_once(shape, tags):
    order = [s.name for s in _probe_order(1, tags, shape)]
    expected = [name for name, spec in acl.SPECS.items() if spec.arity == 1]
    assert sorted(order) == sorted(expected)


def test_no_spec_of_this_arity_probes_nothing():
    assert list(_probe_order(99, ["membership"], {"x": 1})) == []
    assert list(_probe_order(None, ["membership"], {"x": 1})) == []


def test_the_first_routed_spec_stays_first():
    # the table's first pick is probed before the index is read: a function it
    # already routes right must not pay for the index
    shape = tree_features(sample_node("skyline_area"))
    routed = next(iter(_probe_order(2, ["membership"], None)))
    assert next(iter(_probe_order(2, ["membership"], shape))) is routed


def test_a_misleading_shape_never_changes_the_answer():
    # adversarial: another problem's tree reorders the probes, not the result
    src = next(s for n, _spec, _d, s in acl.LIBRARY_SOURCES if n == "pmax_scan")
    fn = acl.load(src, "test:pmax_scan")
    wrong = tree_features(sample_node("skyline_area"))
    assert acl.identify(fn, 100_000, ["aggregate"], wrong)[0] == "prefix_max"


def test_scores_are_bounded_and_highest_for_the_same_tree():
    src = next(s for n, _spec, _d, s in acl.LIBRARY_SOURCES if n == "pmax_scan")
    scores = spec_scores(features_of(src), 1)
    assert scores["prefix_max"] == pytest.approx(max(scores.values()))
    assert all(0 <= x <= 1 + 1e-9 for x in scores.values())
