"""List facts: a rewrite runs only on lists shaped like the ones its spec verified.

`merge_two_sorted_lists` and `binary_search` verify sorted lists only and
`trapping_rain_water` items >= 0 only, but a user's insertion merge, linear
search or per-bar scan is defined on every list: there the original must run.
"""

import argparse
import importlib.util
import itertools

import pytest

import quadfix.acl as acl
from quadfix.analysis import _int_guard
from quadfix.specs import (
    SPECS,
    ArgShape,
    distinct_args,
    item_floors,
    item_margins,
    sorted_args,
)

SOURCE = """\
def merged(first, second):
    out = list(first)
    for x in second:
        i = 0
        while i < len(out) and out[i] <= x:
            i += 1
        out.insert(i, x)
    return out


def water(bars):
    total = 0
    for i in range(len(bars)):
        total += min(max(bars[: i + 1]), max(bars[i:])) - bars[i]
    return total


def absent(ids):
    for x in range(len(ids) + 1):
        if x not in ids:
            return x


def find_first(items, wanted):
    for i in range(len(items)):
        if items[i] == wanted:
            return i
    return -1


def locate(items, wanted):
    label = "at"
    pos = -1
    for i in range(len(items)):
        if items[i] == wanted:
            pos = i
            break
    return label, pos
"""
REWRITTEN = ("merged", "water", "absent")
LISTS = [list(p) for n in range(4) for p in itertools.product((-2, 0, 1), repeat=n)]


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


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


@pytest.fixture(scope="module")
def rewritten(tmp_path_factory):
    d = tmp_path_factory.mktemp("facts")
    src, out = d / "lists.py", d / "lists_fast.py"
    src.write_text(SOURCE)
    report = acl.analyze_program(str(src), SOURCE, opts(rewrite=str(out)))
    return report, load(out, "lists_fast"), load(src, "lists_orig"), out.read_text()


def long_ids():
    # around the guard's shortest list: one value missing, then one item broken
    shortest = SPECS["missing_number"].min_len
    out = []
    for n in (shortest - 1, shortest, shortest + 1):
        valid = [x for x in range(n + 1) if x != 5]
        out += [valid, *([*valid[:7], bad, *valid[8:]] for bad in (-1, 0, n, n + 1))]
    return out


def calls(name):
    if name == "merged":
        return [(a, b) for a in LISTS for b in LISTS]
    if name == "water":
        return [(a,) for a in LISTS]
    if name == "absent":  # repeats, items below 0 and items above len(ids)
        short = [list(p) for n in range(4) for p in itertools.product(range(-1, 6), repeat=n)]
        return [(xs,) for xs in short + long_ids()]
    return [(a, t) for a in LISTS for t in (-2, 0, 1, 5)]


@pytest.mark.parametrize("name", ["merged", "water", "absent", "find_first", "locate"])
def test_regression_rewrite_keeps_unverified_lists(rewritten, name):
    _report, fast, orig, _text = rewritten
    for args in calls(name):
        want = getattr(orig, name)(*map(copy, args))
        # control: the original against itself
        assert getattr(orig, name)(*map(copy, args)) == want
        assert getattr(fast, name)(*map(copy, args)) == want, args


def copy(x):
    return list(x) if isinstance(x, list) else x


def test_list_facts_keep_the_linear_form_on_verified_lists(rewritten):
    """Falsification: the guards must not send verified lists to the original."""
    report, _fast, _orig, text = rewritten
    rows = {r["function"]: r for r in report["rewrites"]}
    for name in REWRITTEN:
        assert rows[name]["applied"] and rows[name]["verified"], name
        assert rows[name]["growth"]["label"] == "~n", name
    assert "first == sorted(first)" in text and "second == sorted(second)" in text
    assert "min(bars, default=0) >= 0" in text
    assert "len(set(ids)) == len(ids)" in text and "max(ids, default=0) <= len(ids)" in text
    # falsification: water verifies repeated and tall bars, so neither is checked there
    assert "set(bars)" not in text and "max(bars, default" not in text


def test_linear_original_refuses_a_sorted_check(rewritten):
    """The check is O(n): behind it, binary search gains nothing on a linear scan."""
    report, _fast, _orig, text = rewritten
    fns = {f["name"]: f["dynamic"] for f in report["functions"]}
    assert fns["find_first"]["identified_as"] == "binary_search"
    assert "sorted" in fns["find_first"]["rewrite_refused"]
    assert all("sorted" in f["rewrite"] for f in fns["locate"]["fragments"])
    assert "_quadfix_binary_search" not in text


def test_facts_are_derived_from_the_cases():
    for name in ("merge_two_sorted_lists", "binary_search", "median_two_sorted", "comparison_sort"):
        spec = SPECS[name]
        ex, rd = spec.cases()
        every = [args for args, _ in ex + rd]
        for i in range(len(every[0])):
            lists = [a[i] for a in every if isinstance(a[i], list)]
            ordered = bool(lists) and all(
                all(x <= y for x, y in itertools.pairwise(xs)) for xs in lists
            )
            assert (i in sorted_args(spec)) == ordered, (name, i)
    assert item_floors(SPECS["trapping_rain_water"]) == {0: 0}


def test_unsorted_specs_and_negative_items_carry_no_fact():
    """Adversarial: a fact inferred where cases contradict it would send real
    inputs to the slow original."""
    assert sorted_args(SPECS["nearest"]) == set()
    assert item_floors(SPECS["max_subarray"]) == {}


def test_short_lists_keep_the_original(rewritten):
    _report, fast, _orig, text = rewritten
    shortest = SPECS["missing_number"].min_len
    assert f"ids.__class__ is list and len(ids) >= {shortest} and all(" in text
    ran = []
    xor = fast._quadfix_absent
    fast._quadfix_absent = lambda ids: ran.append(len(ids)) or xor(ids)
    try:
        for n in (0, 1, shortest - 1, shortest, shortest + 1):
            assert fast.absent(list(range(n))) == n
    finally:
        fast._quadfix_absent = xor
    assert ran == [shortest, shortest + 1]


def test_min_len_specs_verify_the_replacement():
    """Adversarial: with short cases only, a rewrite would be verified on the
    original body alone."""
    floored = [s for s in SPECS.values() if s.min_len]
    assert floored
    for spec in floored:
        ex, rd = spec.cases()
        assert any(isinstance(x, list) and len(x) >= spec.min_len for a, _ in ex + rd for x in a)


def test_distinct_and_margin_facts_follow_the_cases():
    assert distinct_args(SPECS["missing_number"]) == {0}
    assert item_margins(SPECS["missing_number"]) == {0: 0}  # 0..len(a)
    assert item_margins(SPECS["inverse_permutation"]) == {0: -1}  # 0..len(a) - 1
    # adversarial: repeats and items above the length are real inputs here
    assert distinct_args(SPECS["unique"]) == set()
    assert item_margins(SPECS["trapping_rain_water"]) == {}


def test_agreeing_rewrite_gets_no_item_floor(tmp_path):
    # duplicate's cases hold items >= 0 only, yet the set form agrees below zero
    src = (
        "def has_repeat(xs):\n"
        "    for i in range(len(xs)):\n"
        "        for j in range(i + 1, len(xs)):\n"
        "            if xs[i] == xs[j]:\n"
        "                return True\n"
        "    return False\n"
    )
    path, out = tmp_path / "r.py", tmp_path / "r_fast.py"
    path.write_text(src)
    acl.analyze_program(str(path), src, opts(rewrite=str(out)))
    assert item_floors(SPECS["duplicate"]) == {0: 0}
    assert "min(xs" not in out.read_text()


def test_int_guard_renders_facts_after_the_type_check():
    # items first: sorted() or min() on mixed types would raise inside the guard
    flat = _int_guard([("a", {ArgShape.FLAT})])
    cond = _int_guard([("a", {ArgShape.FLAT})], facts={"a": ["a == sorted(a)"]})
    assert cond == flat + " and a == sorted(a)"
    # the length before the scan over the items: a short list pays one comparison
    assert _int_guard([("a", {ArgShape.FLAT})], min_len=9) == flat.replace(
        "is list and ", "is list and len(a) >= 9 and "
    )
