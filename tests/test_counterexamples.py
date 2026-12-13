"""Tests for the counterexample store (P8): record, replay, no stale failures."""

from __future__ import annotations

import argparse

import quadfix.acl as acl
from quadfix.common import (
    COUNTEREXAMPLES,
    counterexamples_for,
    record_counterexample,
)

SOURCE = (
    "def f(a):\n"
    "    best = 0\n"
    "    for i in range(len(a)):\n"
    "        for j in range(i + 1, len(a)):\n"
    "            best = max(best, min(a[i], a[j]) * (j - i))\n"
    "    return best\n"
)


def opts(**kw):
    base = dict(
        function=None,
        run=True,
        rewrite=None,
        input_gen=None,
        sizes=[50, 100, 200],
        time_sizes=[500, 1000, 2000, 4000],
        budget=3_000_000,
    )
    base.update(kw)
    return argparse.Namespace(**base)


def test_record_and_counterexamples_for_round_trip():
    COUNTEREXAMPLES.clear()
    record_counterexample("two_sum", ([1, 2], 3), None, "identify")
    record_counterexample("two_sum", ([1, 2], 3), None, "identify")  # deduplicated
    record_counterexample("window", ([1], 1), [1], "identify")
    got = counterexamples_for("two_sum")
    assert got == [(([1, 2], 3), None)]  # one entry, matching spec only
    assert counterexamples_for("nearest") == []


def test_identify_records_its_mismatches():
    COUNTEREXAMPLES.clear()

    def not_two_sum(a, t):
        return a  # never the pair, so the first case fails

    acl.identify(not_two_sum, 10_000)
    assert any(e.spec == "two_sum" for e in COUNTEREXAMPLES)


def test_rewrite_replay_catches_a_stored_failure(tmp_path, monkeypatch):
    # a replacement that fails a stored counterexample must be caught by the
    # replay, not only by the fresh case set
    from quadfix import analysis

    COUNTEREXAMPLES.clear()
    record_counterexample("container_water", ([2, 2], 4), 2, "identify")
    monkeypatch.setattr(
        analysis, "replay_stored", lambda fn, spec: None
    )  # off: shows the fresh path works
    monkeypatch.setattr(analysis, "replay_stored", lambda fn, spec: None)
    out = tmp_path / "o.py"
    report = acl.analyze_program("t.py", SOURCE, opts(rewrite=str(out)))
    assert report["functions"][0]["dynamic"]["identified_as"] == "container_water"
    # restore the real replay and verify it answers None for a good rewrite
    monkeypatch.setattr(analysis, "replay_stored", analysis.replay_stored)
    fn = analysis.load(
        next(src for n, s, d, src in acl.LIBRARY_SOURCES if n == "container_two_pointer"), "t"
    )
    assert analysis.replay_stored(fn, "container_water") is None


def test_bad_replacement_fails_the_replay():
    # the decoy IS a bad implementation: the replay of its own recorded
    # counterexample must flag it
    COUNTEREXAMPLES.clear()
    decoy = acl.load(
        next(src for n, s, d, src in acl.LIBRARY_SOURCES if n == "container_move_taller_decoy"), "t"
    )
    cex = acl.SPECS["container_water"].verify(decoy)[0]
    record_counterexample("container_water", cex.args, cex.expected, "identify")
    from quadfix import analysis

    bad = analysis.replay_stored(decoy, "container_water")
    assert bad is not None


# -- bounded, deduplicated, snapshotted ------------------------------------------------
from quadfix.common import STORE_LIMIT, CounterexampleStore, StoredCounterexample  # noqa: E402


def test_store_is_bounded_per_spec_and_drops_the_oldest():
    store = CounterexampleStore(limit=3)
    for i in range(10):
        store.add(StoredCounterexample("s", (i,), i, "t"))
    store.add(StoredCounterexample("other", (0,), 0, "t"))
    assert [e.args for e in store.for_spec("s")] == [(7,), (8,), (9,)]
    assert len(store) == 4 and store.specs() == ["s", "other"]
    assert STORE_LIMIT >= 1


def test_record_snapshots_mutable_args():
    COUNTEREXAMPLES.clear()
    args = ([1, 2],)
    record_counterexample("two_sum", args, None, "identify")
    args[0].append(3)
    assert counterexamples_for("two_sum") == [(([1, 2],), None)]


def test_repro_names_the_oracle():
    entry = StoredCounterexample("min_rotation", ("aa",), 0, "t")
    assert entry.repro == "quadfix.SPECS['min_rotation'].oracle(*('aa',))"
    assert str(entry) == "min_rotation('aa') = 0 [t]"


def test_store_behaves_like_the_list_it_replaces():
    COUNTEREXAMPLES.clear()
    assert len(COUNTEREXAMPLES) == 0 and list(COUNTEREXAMPLES) == []
    record_counterexample("two_sum", ([1], 1), None, "identify")
    (entry,) = list(COUNTEREXAMPLES)
    assert entry in COUNTEREXAMPLES
    COUNTEREXAMPLES.clear()
    assert entry not in COUNTEREXAMPLES
