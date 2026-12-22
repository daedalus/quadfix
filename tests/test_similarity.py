"""Tests for similarity routing: the library impls whose trees look most like a
function decide which specs identify() probes first, never what it answers."""

from __future__ import annotations

import json
import math
import sys
import tomllib
from pathlib import Path

import pytest

import quadfix.acl as acl
from quadfix import similarity
from quadfix.air import ts_function, ts_parse
from quadfix.analysis import _probe_order
from quadfix.library import LIBRARY_FILE
from quadfix.similarity import (
    CASES_FILE,
    INDEX_FILE,
    case_lines,
    index_lines,
    probe_values,
    spec_scores,
    tree_features,
)

SAMPLE = Path(__file__).resolve().parent.parent / "samples" / "sample.py"
NEAR_TOP = 5  # probes within which a sample function's spec must come up
# similarity gap below which two specs count as tied: adding one library impl moves the
# scores of near-tied specs by ~1e-3 (rolling_peak: window 0.7315, window_sum 0.7324)
TIE = 0.005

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


def shaped_rank(name: str, spec: str) -> int:
    """Probes before spec that score more than TIE above it."""
    shape, arity = tree_features(sample_node(name)), acl.SPECS[spec].arity
    order = [s.name for s in _probe_order(arity, [], shape)]
    scores = spec_scores(shape, arity)
    return sum(scores[s] > scores[spec] + TIE for s in order[: order.index(spec)])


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


def test_case_counts_match_the_specs():
    assert CASES_FILE.read_text(encoding="utf-8") == case_lines(acl.SPECS), (
        "stale case counts: run `python tools/similarity_index.py`"
    )


def test_control_case_counts_see_a_changed_spec():
    # rule 19: the comparison above must be able to fail
    fewer = dict(list(acl.SPECS.items())[1:])
    assert case_lines(fewer) != case_lines(acl.SPECS)


def test_case_count_is_what_iter_cases_yields():
    spec = acl.SPECS["prefix_max"]
    assert spec.case_count() == sum(1 for _case in spec.iter_cases())


# ---- features -----------------------------------------------------------------
def test_features_ignore_names_and_see_operators():
    base = "def f(a):\n    return a[0] < a[1]\n"
    assert features_of(base) == features_of(base.replace("a", "zz").replace("zz", "b"))
    assert features_of(base) != features_of(base.replace("<", ">"))


def test_features_see_which_children_share_a_parent():
    # falsification: the same parent>child pairs and operators, grouped differently
    mixed = "def f(a, b):\n    return [a + 1, b + 2]\n"
    sorted_out = "def f(a, b):\n    return [a + b, 1 + 2]\n"
    assert features_of(mixed) == features_of(mixed)  # control
    assert features_of(mixed) != features_of(sorted_out)


def test_features_ignore_comments():
    base = "def f(a):\n    for x in a:\n        print(x)\n    return a\n"
    noted = base.replace("    return", "    # why\n    return").replace("print(x)", "print(x)  # y")
    assert features_of(noted) == features_of(base)


def test_features_of_a_deep_tree():
    # adversarial: deeper than the recursion limit
    depth = 2 * sys.getrecursionlimit()
    assert max(features_of(f"def f(a):\n    return {'-' * depth}a\n").values()) >= depth - 1


# ---- the probe order ----------------------------------------------------------
@pytest.mark.parametrize("name,spec", SAMPLE_SPECS)
def test_sample_functions_reach_their_spec_early(name, spec):
    assert shaped_rank(name, spec) < NEAR_TOP


def test_tie_tolerance_still_ranks_a_wrong_spec_late():
    # falsification: TIE must not lift every spec to the top
    assert shaped_rank("rolling_peak", "matrix_multiply") >= NEAR_TOP
    assert shaped_rank("previous_lower", "concat_reversed") >= NEAR_TOP


def test_control_the_tree_is_what_moves_the_specs_up():
    # rule 19: without the tree the same specs come up later in total
    def total(shaped: bool) -> int:
        ranks = 0
        for name, spec in SAMPLE_SPECS:
            if shaped:
                ranks += shaped_rank(name, spec)
                continue
            plain = _probe_order(acl.SPECS[spec].arity, [], None)
            ranks += [s.name for s in plain].index(spec)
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


def test_equally_likely_specs_go_cheapest_first(monkeypatch):
    monkeypatch.setattr(similarity, "spec_scores", lambda _c, _a: {"dear": 0.5, "cheap": 0.5})
    monkeypatch.setattr(similarity, "_case_counts", lambda: {"dear": 50_000, "cheap": 300})
    values = probe_values({}, 1)
    assert values["cheap"] > values["dear"]


def test_a_likelier_spec_beats_a_cheaper_one(monkeypatch):
    # falsification: cost must not override clear evidence
    monkeypatch.setattr(similarity, "spec_scores", lambda _c, _a: {"dear": 0.9, "cheap": 0.5})
    monkeypatch.setattr(similarity, "_case_counts", lambda: {"dear": 50_000, "cheap": 300})
    values = probe_values({}, 1)
    assert values["dear"] > values["cheap"]


@pytest.mark.parametrize("counts", [{}, {"bare": 0}])
def test_a_spec_without_a_case_count_has_a_finite_value(monkeypatch, counts):
    # adversarial: a spec registered after the file was written, or with no case: no log(0)
    monkeypatch.setattr(similarity, "spec_scores", lambda _c, _a: {"bare": 0.5})
    monkeypatch.setattr(similarity, "_case_counts", lambda: counts)
    assert math.isfinite(probe_values({}, 1)["bare"])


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


def _dense_centred_scores(counts, arity):
    # reference: textbook centred cosine on full vectors, no postings
    impls = [
        (spec, c)
        for spec, c in json.loads(INDEX_FILE.read_text(encoding="utf-8")).values()
        if spec in acl.SPECS and acl.SPECS[spec].arity == arity
    ]
    feats = sorted({f for _s, c in impls for f in c})
    idf = [math.log(1 + len(impls) / sum(f in c for _s, c in impls)) for f in feats]

    def unit(v):
        norm = math.hypot(*v)
        return [x / norm for x in v]

    def weigh(c):
        return unit([math.log1p(c.get(f, 0)) * w for f, w in zip(feats, idf, strict=True)])

    rows = [weigh(c) for _s, c in impls]
    mean = [sum(col) / len(rows) for col in zip(*rows, strict=True)]
    query = unit([a - b for a, b in zip(weigh(counts), mean, strict=True)])
    best = {}
    for (spec, _c), row in zip(impls, rows, strict=True):
        centred = unit([a - b for a, b in zip(row, mean, strict=True)])
        cos = sum(a * b for a, b in zip(query, centred, strict=True))
        best[spec] = max((1 + cos) / 2, best.get(spec, 0.0))
    return best


@pytest.mark.parametrize("name,spec", SAMPLE_SPECS)
def test_scores_match_the_dense_centred_cosine(name, spec):
    shape, arity = tree_features(sample_node(name)), acl.SPECS[spec].arity
    want = _dense_centred_scores(shape, arity)
    assert _dense_centred_scores(shape, arity) == want  # control: the reference is deterministic
    assert spec_scores(shape, arity) == pytest.approx(want)


def test_unknown_features_score_every_spec_zero():
    # falsification: centring must not rank specs for a tree that shares nothing
    assert set(spec_scores({"no such feature": 3}, 1).values()) == {0.0}


def test_a_lone_impl_equal_to_the_mean_scores_finite(monkeypatch):
    # adversarial: with one impl the mean is the impl: zero-length vectors, no division
    monkeypatch.setattr(similarity, "_impl_counts", lambda: [("prefix_max", {"a": 1, "b": 2})])
    similarity._arity_index.cache_clear()
    try:
        assert all(math.isfinite(x) for x in spec_scores({"a": 1, "b": 2}, 1).values())
        assert all(math.isfinite(x) for x in spec_scores({"a": 5}, 1).values())
    finally:
        similarity._arity_index.cache_clear()
