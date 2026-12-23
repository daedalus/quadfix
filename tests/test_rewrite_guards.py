"""What a rewrite does outside its specification's cases is what the original did.

Dogfooding the --rewrite outputs: each output ran beside its input on changed cases.
`two_sum(range(5), 1)` raised TypeError, `rotate((1, 2), 1)` returned a tuple instead of a
list, and an `ncr` that returns 0 for r > n raised ValueError.
"""

from __future__ import annotations

import argparse
from dataclasses import replace
from pathlib import Path

import pytest

import quadfix.acl as acl
from quadfix.analysis import (
    _row_conditions,
    _timed_faster,
    cases_differ,
    container_differences,
)
from quadfix.specs import SPECS, broken_order_cases, row_widths, scalar_orders, widened_cases

TWO_SUM = """\
def pair(nums, target):
    for i in range(len(nums)):
        for j in range(i + 1, len(nums)):
            if nums[i] + nums[j] == target:
                return i, j
    return None
"""
ROTATE = """\
def rotate(a, k):
    a = list(a)
    if not a:
        return a
    for _ in range(k % len(a)):
        last = a[-1]
        for i in range(len(a) - 1, 0, -1):
            a[i] = a[i - 1]
        a[0] = last
    return a
"""
NCR = """\
def choose(n, r):
    if r > n:
        return 0
    result = 1
    for i in range(1, r + 1):
        result = result * (n - r + i) // i
    return result
"""
NCR_RAISES = """\
def choose(n, r):
    from math import factorial
    return factorial(n) // factorial(r) // factorial(n - r)
"""


def run_rewrite(src: str, tmp_path: Path) -> tuple[dict, Path]:
    """(report, output path) of --run --rewrite on a program."""
    path, out = tmp_path / "prog.py", tmp_path / "out.py"
    path.write_text(src)
    opts = argparse.Namespace(
        function=None,
        run=True,
        rewrite=str(out),
        input_gen=None,
        sizes=[50, 100, 200],
        time_sizes=[250, 500, 1000],
        budget=3_000_000,
    )
    return acl.analyze_program(str(path), src, opts), out


def rewrite(src: str, tmp_path: Path) -> tuple[dict, dict, dict]:
    """(report entry, the program's namespace, the rewritten program's)."""
    report, out = run_rewrite(src, tmp_path)
    assert [r["applied"] for r in report["rewrites"]] == [True], report["functions"][0]["dynamic"]
    old, new = {}, {}
    exec(src, old)
    exec(out.read_text(), new)
    return report, old, new


SEQUENCES = {
    "two_sum": (TWO_SUM, "pair", [(range(5), 1), (range(0), 1), ((3, 1, 2), 3), ([3, 1, 2], 3)]),
    "rotate": (ROTATE, "rotate", [((1, 2, 3), 1), (range(4), 3), ((), 2), ([1, 2, 3], -1)]),
}


@pytest.mark.parametrize("name", SEQUENCES)
def test_regression_other_sequences_keep_their_result(name, tmp_path):
    src, fn, cases = SEQUENCES[name]
    report, old, new = rewrite(src, tmp_path)
    for args in cases:
        assert acl.run_safe(old[fn], args) == acl.run_safe(old[fn], args)  # control
        assert acl.run_safe(old[fn], args)[0] == "ok"
        assert acl.run_safe(new[fn], args) == acl.run_safe(old[fn], args), args
    assert "list-guarded" in report["rewrites"][0]["origin"]


def test_regression_ncr_above_n_keeps_its_result(tmp_path):
    report, old, new = rewrite(NCR, tmp_path)
    for args in [(0, 3), (3, 50), (2, 3), (3, 2), (5, 5)]:
        assert new["choose"](*args) == old["choose"](*args), args
    assert "r <= n" in report["functions"][0]["dynamic"]["int_guard"]


def test_order_is_guarded_only_where_needed():
    """Falsification: math.factorial raises above n too, so nothing is to be guarded."""
    spec = SPECS["ncr"]
    assert scalar_orders(spec) == [(1, 0)]
    cases = broken_order_cases(spec, 1, 0)
    assert cases and all(r > n for n, r in cases)
    rep = acl.load(acl.replacement_for("ncr")[0], "rep")
    raises, returns = {}, {}
    exec(NCR_RAISES, raises)
    exec(NCR, returns)
    assert not cases_differ(raises["choose"], rep, cases, 10_000)
    assert cases_differ(returns["choose"], rep, cases, 10_000)


def test_adversarial_original_that_refuses_a_container_is_no_difference():
    def strict(a, t):
        if type(a) is not list:
            raise TypeError
        return SPECS["two_sum"].oracle(a, t)

    rep = acl.load(acl.replacement_for("two_sum")[0], "rep")
    assert container_differences(strict, rep, SPECS["two_sum"], 10_000) == {}
    assert 0 in container_differences(SPECS["two_sum"].oracle, rep, SPECS["two_sum"], 10_000)


def test_regression_lower_slope_but_slower_is_not_faster():
    # sorted(range(n), key=lambda i: s[i:] + s[:i]) against prefix doubling, measured
    sizes = [1000, 2000, 4000]
    copies = {"sizes": sizes, "seconds": [0.0003, 0.0015, 0.0054], "slope": 2.0}
    doubling = {"sizes": sizes, "seconds": [0.0028, 0.0068, 0.0149], "slope": 1.2}
    assert not _timed_faster(copies, copies)  # control
    assert not _timed_faster(copies, doubling)
    ahead = {**doubling, "seconds": [0.0028, 0.0040, 0.0050]}
    assert _timed_faster(copies, ahead)
    assert not _timed_faster({**copies, "slope": None}, ahead)


# -- what a rewrite leaves in its arguments ------------------------------------
IN_PLACE_SORT = """\
def insertion(a):
    for i in range(1, len(a)):
        j = i
        while j > 0 and a[j - 1] > a[j]:
            a[j - 1], a[j] = a[j], a[j - 1]
            j -= 1
    return a
"""
SCRATCH_SORT = """\
def closest(a):
    for i in range(1, len(a)):
        j = i
        while j > 0 and a[j - 1] > a[j]:
            a[j - 1], a[j] = a[j], a[j - 1]
            j -= 1
    return list(a)
"""
JUMPS = """\
def jumps(a):
    n = len(a)
    if n <= 1:
        return 0
    best = [None] * n
    best[0] = 0
    for i in range(1, n):
        for j in range(i):
            if best[j] is not None and j + a[j] >= i:
                if best[i] is None or best[j] + 1 < best[i]:
                    best[i] = best[j] + 1
    return -1 if best[n - 1] is None else best[n - 1]
"""


def test_regression_in_place_sort_still_sorts_the_callers_list(tmp_path):
    # `return _quadfix_insertion(a)` returned a new list and left a unsorted
    _report, old, new = rewrite(IN_PLACE_SORT, tmp_path)
    for items in ([3, 1, 2], [], [1], [2, 2, 1], [2.5, 0.5, 1, 2], ["b", "a"]):
        for ns in (old, new):  # the original is the control
            a = list(items)
            assert ns["insertion"](a) is a
            assert a == sorted(items)


def test_falsification_copying_sort_is_not_written_back(tmp_path):
    src = IN_PLACE_SORT.replace("    for i in range(1", "    a = list(a)\n    for i in range(1", 1)
    _report, _old, new = rewrite(src, tmp_path)
    a = [3, 1, 2]
    assert new["insertion"](a) == [1, 2, 3] and a == [3, 1, 2]


def test_adversarial_changed_argument_not_returned_is_refused(tmp_path):
    """The list is sorted for the caller, but a copy is returned: nothing to write back."""
    report, out = run_rewrite(SCRATCH_SORT, tmp_path)
    assert "argument" in report["functions"][0]["dynamic"]["rewrite_refused"]
    assert not out.exists() or out.read_text() == SCRATCH_SORT


def test_regression_fractional_items_keep_their_result(tmp_path):
    # the float probe held whole floats and NaN: 1.5 never lands on a level's end
    _report, old, new = rewrite(JUMPS, tmp_path)
    for a in ([1.5, 2.5, 2.5, 1.5, 2.5, 0.5], [1.5, 1.5, 1.0], [2, 1, 1]):
        assert new["jumps"](a) == old["jumps"](a), a


def test_regression_library_form_is_not_rewritten_to_itself(tmp_path):
    src = next(s for n, _sp, _d, s in acl.LIBRARY_SOURCES if n == "prank_fenwick")
    report, _out = run_rewrite(src, tmp_path)
    assert not report["rewrites"]


# -- rows of another width than every case has ---------------------------------
ALL_DISTINCT = """\
def distinct(a):
    for i in range(len(a)):
        for j in range(i):
            if a[i] == a[j]:
                return False
    return True
"""


def test_regression_rows_of_another_width_keep_their_result():
    """ "All rows distinct" agrees with "closest pair is not 0" on every pair of
    coordinates: [[5], [2]] raised IndexError, [[1, 0, 4], [1, 0, 5]] gave False."""
    spec = SPECS["closest_pair_points"]
    assert row_widths(spec) == {0: 2}

    def distance(points):  # reads whole rows, not the first two coordinates
        pairs = [(p, q) for i, p in enumerate(points) for q in points[:i]]
        return min(
            (sum((x - y) ** 2 for x, y in zip(p, q, strict=True)) for p, q in pairs),
            default=float("inf"),
        )

    rep = acl.load(acl.replacement_for("closest_pair_points")[0], "rep")
    assert _row_conditions(distance, distance, spec, 1, 10_000) == []  # control
    guards = _row_conditions(distance, rep, spec, 1, 10_000)
    assert len(guards) == 1
    cond = guards[0].format(args=["a"])
    assert [eval(cond, {"a": a}) for a in ([[1, 2]], [], [[1]], [[1, 2, 3]], [1])] == [
        True,
        True,
        False,
        False,
        False,
    ]


def test_falsification_replacement_that_reads_the_same_columns_needs_no_width():
    def two_columns(points):
        pairs = [(p, q) for i, p in enumerate(points) for q in points[:i]]
        return min(
            ((p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2 for p, q in pairs), default=float("inf")
        )

    spec = SPECS["closest_pair_points"]

    def unpacked(points):
        return two_columns([(x, y) for x, y in points])  # raises on another width: not compared

    assert _row_conditions(unpacked, two_columns, spec, 1, 10_000) == []


def test_adversarial_distinct_rows_end_to_end(tmp_path):
    _report, out = run_rewrite(ALL_DISTINCT, tmp_path)
    old, new = {}, {}
    exec(ALL_DISTINCT, old)
    exec(out.read_text() if out.exists() else ALL_DISTINCT, new)
    for a in ([[5], [2]], [[1, 0, 4], [1, 0, 5]], [[1, 2], [1, 2]], [[1, 2], [2, 1]], []):
        assert acl.run_safe(new["distinct"], (a,)) == acl.run_safe(old["distinct"], (a,)), a


# -- the original body kept below a guard gets its mechanical fixes too --------
QUEUE_COUNT = """\
def count(a):
    q = []
    for x in a:
        q.insert(0, x + 1 in a)
    return len(q)
"""


def test_kept_body_is_improved_in_the_same_pass(tmp_path):
    # only a second --rewrite, of the output, turned the kept q into a deque
    report, out = run_rewrite(QUEUE_COUNT, tmp_path)
    assert all(r["applied"] for r in report["rewrites"])
    text = out.read_text()
    assert "return _quadfix_count(a)" in text and "q.appendleft(" in text
    old, new = {}, {}
    exec(QUEUE_COUNT, old)
    exec(text, new)
    for a in ([], [1, 2], [1.5, 2], [1j, 2], ("a",), ["a"], (1, 2), range(4), None):
        assert acl.run_safe(new["count"], (a,)) == acl.run_safe(old["count"], (a,)), a

    again, _out = run_rewrite(text, tmp_path)
    assert not again["rewrites"]


def test_adversarial_wrong_kept_body_is_caught_below_the_guard(tmp_path, monkeypatch):
    """The guard answers for int lists: only inputs it turns away can expose the kept body."""
    import quadfix.analysis as analysis

    real = analysis.mechanical_edits
    broken = lambda node: [
        replace(e, text=e.text.replace("appendleft", "extend")) for e in real(node)
    ]
    monkeypatch.setattr(analysis, "mechanical_edits", broken)
    report, out = run_rewrite(QUEUE_COUNT, tmp_path)
    assert "q.insert(0" in out.read_text()
    [row] = report["functions"][0]["dynamic"]["mechanical"]
    assert row["rewrite"].startswith("refused: differs")


# -- other item types beside an ordinary int size ------------------------------
DIGIT_WINDOWS = """\
def best(s, n):
    top = 0
    for i in range(len(s) - n + 1):
        product = 1
        for x in s[i : i + n]:
            product *= int(x)
        top = max(top, product)
    return top
"""


def test_regression_items_widen_beside_an_int_size(tmp_path):
    # items and size were widened together: best([1.5], 1.0) raises on both sides
    _report, old, new = rewrite(DIGIT_WINDOWS, tmp_path)
    for args in (([0.5, 1.5, 0.5], 1), (["2", "3"], 2), ([2, 3, 4], 2), ([], 1)):
        assert acl.run_safe(old["best"], args)[0] == "ok"
        assert acl.run_safe(new["best"], args) == acl.run_safe(old["best"], args), args


def test_widened_items_keep_an_int_size_in_some_cases():
    cases = [args for _kind, args in widened_cases(SPECS["max_window_product"])]
    assert any(type(k) is int and a and type(a[-1]) is not int for a, k in cases)
    assert any(type(k) is not int for _a, k in cases)  # a target is widened with its items
