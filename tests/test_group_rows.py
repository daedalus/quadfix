"""Tests for group_rows: one row per distinct key tuple, first-seen order, count."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "group_rows"
SOURCE = (
    "def compress(rows, columns):\n"
    "    groups = []\n"
    "    for row in rows:\n"
    "        key = tuple(row[c] for c in columns)\n"
    "        for existing_key, existing in groups:\n"
    "            if existing_key == key:\n"
    "                existing['count'] += 1\n"
    "                break\n"
    "        else:\n"
    "            entry = {c: row[c] for c in columns}\n"
    "            entry['count'] = 1\n"
    "            groups.append((key, entry))\n"
    "    return [entry for _key, entry in groups]\n"
)


def reference(rows, columns):
    """Group by a list of keys, then count, then emit in order of first keys."""
    keys = [tuple(row[c] for c in columns) for row in rows]
    order = []
    for key in keys:
        if key not in order:
            order.append(key)
    out = []
    for key in order:
        first = rows[keys.index(key)]
        entry = {c: first[c] for c in columns}
        entry["count"] = keys.count(key)
        out.append(entry)
    return out


def lib(name):
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)
    return acl.load(src, f"test:{name}")


def impls(decoy):
    return [n for n, s, d, _src in acl.LIBRARY_SOURCES if s == SPEC and d == decoy]


def opts(**kw):
    base = dict(
        function=None,
        run=True,
        rewrite=None,
        input_gen=None,
        sizes=[50, 100, 200],
        time_sizes=[250, 500, 1000],
        budget=3_000_000,
    )
    base.update(kw)
    return argparse.Namespace(**base)


def rows(*pairs):
    return [{"a": a, "b": b} for a, b in pairs]


# -- control first: the oracle against itself must pass (Rule 19) -----------
def test_control_the_oracle_passes_its_own_spec():
    cex, checked = acl.SPECS[SPEC].verify(acl.SPECS[SPEC].oracle)
    assert cex is None and checked >= 1


def test_library_passes_and_decoys_fail():
    assert impls(False) and impls(True)
    for name in impls(False):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is None, name
    for name in impls(True):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is not None, name


HAND = [
    ([], ["a"], []),
    ([], [], []),
    (rows((1, 1), (1, 2), (2, 1)), ["a"], [{"a": 1, "count": 2}, {"a": 2, "count": 1}]),
    (
        rows((1, 1), (1, 2), (2, 1)),
        ["a", "b"],
        [{"a": 1, "b": 1, "count": 1}, {"a": 1, "b": 2, "count": 1}, {"a": 2, "b": 1, "count": 1}],
    ),
    (rows((1, 1), (1, 2), (2, 1)), ["b"], [{"b": 1, "count": 2}, {"b": 2, "count": 1}]),
    (rows((1, 1), (1, 2), (2, 1)), [], [{"count": 3}]),
    (
        [{"a": True}, {"a": 1}, {"a": 2}],
        ["a"],
        [{"a": True, "count": 2}, {"a": 2, "count": 1}],
    ),  # 1 == True
    ([{"a": None}, {"a": None}, {"a": 1}], ["a"], [{"a": None, "count": 2}, {"a": 1, "count": 1}]),
]


@pytest.mark.parametrize("rs, columns, want", HAND)
def test_values_by_hand(rs, columns, want):
    assert acl.SPECS[SPEC].oracle(rs, columns) == want
    assert reference(rs, columns) == want
    for name in impls(False):
        assert lib(name)(rs, columns) == want, name


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "rs, columns",
    [
        ([], []),
        ([{"a": 1}], []),
        ([{"a": 1}, {"a": 1}, {"a": 1}], ["a"]),
        ([{"a": 1, "b": 2}, {"a": 1, "b": 2}], ["a", "b"]),
        ([{"a": 0}, {"a": False}, {"a": 0.0}], ["a"]),  # 0 == False == 0.0
        ([{"a": "b"}, {"a": "a"}, {"a": "b"}], ["a"]),
        ([{"a": 1, "b": 2}, {"a": 1}], ["a"]),  # other column missing is fine
        ([{"a": 1}, {"a": 2}], ["b"]),  # missing grouped column raises in both
    ],
)
def test_edge_cases_match_oracle(rs, columns):
    expected = acl.run_safe(acl.SPECS[SPEC].oracle, (rs, columns))
    for name in impls(False):
        assert acl.run_safe(lib(name), (rs, columns)) == expected, name


def test_library_does_not_mutate_its_input():
    rs = rows((1, 1), (1, 2), (2, 1))
    for name in impls(False):
        lib(name)(rs, ["a"])
        assert rs == rows((1, 1), (1, 2), (2, 1)), name


# -- falsification: each decoy is kept for a minimal counterexample ----------
@pytest.mark.parametrize(
    "decoy, rs, columns",
    [
        ("group_rows_sort_decoy", rows((1, 0), (2, 0), (2, 0)), ["a"]),
        ("group_rows_first_column_decoy", rows((1, 1), (1, 2)), ["a", "b"]),
    ],
)
def test_decoys_fail_on_their_counterexample(decoy, rs, columns):
    assert lib(decoy)(rs, columns) != acl.SPECS[SPEC].oracle(rs, columns)


# -- adversarial: seeded random rows, ties and duplicate keys -----------------
def test_adversarial_random_rows():
    import random

    rng = random.Random(7)
    for _ in range(300):
        n = rng.randint(0, 25)
        rs = [{"a": rng.randint(0, 4), "b": rng.choice((0, 1, 2))} for _ in range(n)]
        columns = rng.choice((["a"], ["b"], ["a", "b"], []))
        expected = reference(rs, columns)
        for name in impls(False):
            assert lib(name)(rs, columns) == expected, (name, rs, columns)


# -- growth: the list scan is quadratic, the dict is linear -------------------
def test_growth_slow_quadratic_fast_linear():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("group_rows_scan"), spec, [50, 100, 200])
    fast = acl.measure_growth(lib("group_rows_dict"), spec, [50, 100, 200])
    assert slow.slope > 1.5, slow
    assert fast.slope < 1.5, fast


# -- wiring: --run identifies it, measures it, rewrites it --------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library group_rows_dict"
    assert out.exists()
    ns: dict = {}
    exec(compile(out.read_text(), "fast.py", "exec"), ns)  # noqa: S102
    rs = rows((2, 1), (1, 2), (2, 1), (1, 1))
    assert ns["compress"](rs, ["a"]) == [{"a": 2, "count": 2}, {"a": 1, "count": 2}]
    assert ns["compress"](rs, []) == [{"count": 4}]


# -- --prove: dict rows are outside the integer prover -----------------------
def test_prove_reports_unsupported_not_vacuous():
    pytest.importorskip("z3")
    domain = acl.SPECS[SPEC].proof_domain
    slow = lib("group_rows_scan")
    assert acl.prove_equivalent(slow, lib("group_rows_dict"), domain, 3).status == "unsupported"
