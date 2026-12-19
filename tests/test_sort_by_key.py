"""Tests for sort_by_key: dict rows sorted stably by one field."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl
from quadfix.analysis import KEYED_ROWS_MIN, _int_guard, keyed_column_source

SPEC = "sort_by_key"
NAN = float("nan")

BUBBLE = """
def by_field(rows, k):
    rows = list(rows)
    n = len(rows)
    for i in range(n):
        for j in range(n - 1 - i):
            if rows[j][k] > rows[j + 1][k]:
                rows[j], rows[j + 1] = rows[j + 1], rows[j]
    return rows
"""
# surface form: insertion sort that shifts rows right
INSERTION = """
def by_field(rows, k):
    out = []
    for r in rows:
        i = len(out)
        while i > 0 and out[i - 1][k] > r[k]:
            i -= 1
        out.insert(i, r)
    return out
"""


def reference(rows, k):
    """Repeated extraction of the first minimum, independent of sorted() (Rule 27):
    the first of equal keys leaves first, so ties keep their order."""
    rest, out = list(rows), []
    while rest:
        m = 0
        for i in range(1, len(rest)):
            if rest[i][k] < rest[m][k]:
                m = i
        out.append(rest.pop(m))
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
        time_sizes=[500, 1000, 2000],
        budget=3_000_000,
    )
    base.update(kw)
    return argparse.Namespace(**base)


def rewrite(tmp_path, src, name):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", src, opts(rewrite=str(out)))
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    return report, ns[name]


def rows(*pairs):
    return [{"a": a, "b": b} for a, b in pairs]


# -- control first: the oracle against itself must pass (Rule 19) -----------
def test_control_the_oracle_passes_its_own_spec():
    cex, checked = acl.SPECS[SPEC].verify(acl.SPECS[SPEC].oracle)
    assert cex is None and checked >= 1


def test_control_reference_passes_the_spec():
    assert acl.SPECS[SPEC].verify(reference)[0] is None


def test_library_passes_and_decoys_fail():
    assert impls(False) and impls(True)
    for name in impls(False):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is None, name
    for name in impls(True):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is not None, name


# -- hand values (Rule 27) ---------------------------------------------------
HAND = [
    ([], "a", []),
    (rows((2, 0), (1, 1)), "a", rows((1, 1), (2, 0))),
    (rows((1, 0), (0, 1), (1, 2)), "a", rows((0, 1), (1, 0), (1, 2))),  # ties keep order
    (rows((1, 1), (0, 0)), "b", rows((0, 0), (1, 1))),
    (rows(("b", 0), ("", 1), ("a", 2)), "a", rows(("", 1), ("a", 2), ("b", 0))),
    (rows((0.5, 0), (-1, 1), (True, 2)), "a", rows((-1, 1), (0.5, 0), (True, 2))),
]


@pytest.mark.parametrize("rs, k, want", HAND)
def test_values_by_hand(rs, k, want):
    assert acl.SPECS[SPEC].oracle(list(rs), k) == want
    assert reference(rs, k) == want
    for name in impls(False):
        assert lib(name)(list(rs), k) == want, name


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "rs, k",
    [
        ([], "a"),
        (rows((7, 0)), "a"),
        (rows((1, 0), (1, 1), (1, 2)), "a"),  # all equal: order kept
        (rows((-3, 0), (-1, 1), (-2, 2)), "a"),
        (rows((True, 0), (1, 1), (0, 2)), "a"),  # 1 == True: a tie
        (rows((0.0, 0), (-0.0, 1)), "a"),  # 0.0 == -0.0: a tie
        ([{"a": 1}, {"a": 0, "c": 5}], "a"),  # rows with other fields
    ],
)
def test_edge_cases_match_oracle(rs, k):
    expected = acl.SPECS[SPEC].oracle(list(rs), k)
    for name in impls(False):
        assert acl.run_safe(lib(name), (list(rs), k)) == ("ok", expected), name


def test_library_does_not_mutate_its_input():
    rs = rows((3, 0), (1, 1), (2, 2))
    for name in impls(False):
        lib(name)(rs, "a")
        assert rs == rows((3, 0), (1, 1), (2, 2)), name


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoys_fail_on_their_counterexample():
    tie = rows((0, 0), (0, 1))
    # `<=` takes the right row on a tie: the two swap
    assert lib("sbk_merge_tie_decoy")(tie, "a") == rows((0, 1), (0, 0))
    # indexing by the key keeps one row per key
    assert lib("sbk_index_decoy")(tie, "a") == rows((0, 1))
    assert acl.SPECS[SPEC].oracle(tie, "a") == tie


def test_comparison_sort_is_not_sort_by_key():
    # arity 1 against 2, and dict rows do not compare
    assert acl.SPECS[SPEC].arity == 2
    assert acl.run_safe(acl.SPECS["comparison_sort"].oracle, (rows((1, 0), (0, 1)),)) == (
        "raise",
        "TypeError",
    )


# -- growth: the slow references are quadratic in lines, merge sort is not ---
def test_slow_references_are_quadratic():
    spec = acl.SPECS[SPEC]
    for name in ("sbk_bubble", "sbk_insertion"):
        assert acl.measure_growth(lib(name), spec, [50, 100, 200]).slope > 1.5, name


def test_merge_sort_is_subquadratic():
    spec = acl.SPECS[SPEC]
    assert acl.measure_growth(lib("sbk_merge"), spec, [50, 100, 200]).slope < 1.5


# -- wiring: --run picks sort_by_key and the builtin -------------------------
def test_bubble_sort_by_field_is_identified_and_rewritten(tmp_path):
    report, fast = rewrite(tmp_path, BUBBLE, "by_field")
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"].startswith("library sbk_builtin")
    assert fast(rows((3, 0), (1, 1), (2, 2)), "a") == rows((1, 1), (2, 2), (3, 0))


def test_insertion_surface_form_is_identified():
    fn = acl.load(INSERTION, "test:insertion")
    assert acl.identify(fn, 3_000_000)[0] == SPEC


def test_keyed_rows_shape_is_widened():
    assert acl.widened_shapes(acl.SPECS[SPEC]) == {0: {acl.ArgShape.KEYED_ROWS}}
    wide = acl.widen_args((rows((1, 0)), "a"), acl.Widening.STR)
    assert wide[1] == "a" and set(wide[0][0]) == {"a", "b"}
    assert all(v.__class__ is str for v in wide[0][0].values())


# -- fast path: the guard checks the key column only -------------------------
class _Row(dict):
    def __getitem__(self, k):  # a dict subclass may answer anything
        return -dict.__getitem__(self, k)


def outcome(fn, rs, k):
    """fn's result or exception name; run_safe's copy_args would turn a dict
    subclass into a plain dict."""
    try:
        return ("ok", fn(list(rs), k))
    except (TypeError, KeyError) as e:
        return ("raise", type(e).__name__)


def counted(tmp_path):
    """The rewritten sort, with its fast helper wrapped in a call counter."""
    _report, fast = rewrite(tmp_path, BUBBLE, "by_field")
    ns = fast.__globals__
    helper = ns["_quadfix_by_field"]
    calls = []

    def spy(rs, k):
        calls.append(rs)
        return helper(rs, k)

    ns["_quadfix_by_field"] = spy
    return fast, calls


def many(*pairs):
    return rows(*pairs) * KEYED_ROWS_MIN


@pytest.mark.parametrize(
    "rs, k",
    [
        (many((3, 0), (1, 1), (2, 2)), "a"),
        (many((3, 0), (1, 1), (2, 2)), "b"),
        (many((2.5, 0), (-1, 1), (True, 2)), "a"),  # ints beside floats
        (many(("b", 0), ("", 1), ("a", 2)), "a"),
        (many((1, None), (0, "x"), (2, [3])), "a"),  # other fields are not compared
    ],
)
def test_keyed_sorts_take_the_fast_path(tmp_path, rs, k):
    fast, calls = counted(tmp_path)
    slow = acl.load(BUBBLE, "test:bubble")
    assert fast(list(rs), k) == slow(list(rs), k)
    assert len(calls) == 1


@pytest.mark.parametrize(
    "rs, k",
    [
        (many((1.0, 0), (NAN, 1), (0.0, 2)), "a"),  # no total order
        (many((1, 0), ("a", 1), (0, 2)), "a"),  # raises in the original
        (many(((1,), 0), ((0,), 1), ((2,), 2)), "a"),  # tuple values: not admitted
        (many((frozenset({1}), 0), (frozenset(), 1), (frozenset({0}), 2)), "a"),
        ([_Row(r) for r in many((1, 0), (0, 1), (2, 2))], "a"),  # a dict subclass
        (many((1, 0), (0, 1)) + [{"b": 2}], "a"),  # a row without the key
        (many((1, 0), (0, 1)), 0),  # not a str key
        (rows((1, 0), (0, 1)), "a"),  # below KEYED_ROWS_MIN
    ],
)
def test_unordered_columns_keep_the_original(tmp_path, rs, k):
    fast, calls = counted(tmp_path)
    slow = acl.load(BUBBLE, "test:bubble")
    assert repr(outcome(fast, rs, k)) == repr(outcome(slow, rs, k))
    assert calls == []


def test_regression_missing_key_in_a_single_row(tmp_path):
    # sorted(key=...) reads every key, even of one row: [{}] raised KeyError
    _report, fast = rewrite(tmp_path, BUBBLE, "by_field")
    assert fast([{}], "a") == [{}]


# -- the checker on its own, with a control (Rule 19) ------------------------
def checker():
    ns: dict = {}
    exec(keyed_column_source("chk"), ns)  # noqa: S102
    return ns["chk"]


@pytest.mark.parametrize(
    "x, k, ok",
    [
        ([], "a", True),
        (rows((1, 0), (0, 1)), "a", True),
        (rows((1.5, 0), (True, 1)), "a", True),
        (rows(("x", 0), ("", 1)), "a", True),
        (rows((1, None), (0, "z")), "a", True),  # only the key column counts
        (rows((NAN, 0), (0, 1)), "a", False),
        (rows((1, 0), ("a", 1)), "a", False),
        (rows(((1,), 0), ((0,), 1)), "a", False),
        (rows((10**400, 0), (0.5, 1)), "a", True),  # a huge int beside a float
        ([_Row({"a": 1}), {"a": 0}], "a", False),
        ([{"a": 1}, {"b": 0}], "a", False),
        ([{"a": 1}, [0]], "a", False),
        (rows((1, 0)), 0, False),
        (rows((1, 0)), ["a"], False),  # unhashable: no lookup, no raise
    ],
)
def test_keyed_column_checker(x, k, ok):
    assert checker()(x, k) is ok


def test_control_checker_admits_the_spec_cases():
    chk = checker()
    ex, rd = acl.SPECS[SPEC].cases()
    assert all(chk(*args) for args, _out in ex + rd)


def test_keyed_guard_names_the_key_argument():
    cond = _int_guard([("rs", {acl.ArgShape.KEYED_ROWS})], key_of={"rs": "k"})
    assert "rs" in cond and "k" in cond and "float" not in cond
    total = _int_guard(
        [("rs", {acl.ArgShape.KEYED_ROWS})],
        acl.ItemOrder.TOTAL,
        key_of={"rs": "k"},
        keyed_check="chk",
    )
    assert "chk(rs, k)" in total


def test_keyed_guard_without_a_key_argument_is_refused():
    with pytest.raises(ValueError):
        _int_guard([("rs", {acl.ArgShape.KEYED_ROWS})])
