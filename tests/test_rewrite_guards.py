"""What a rewrite does outside its specification's cases is what the original did.

Dogfooding the --rewrite outputs: each output ran beside its input on changed cases.
`two_sum(range(5), 1)` raised TypeError, `rotate((1, 2), 1)` returned a tuple instead of a
list, and an `ncr` that returns 0 for r > n raised ValueError.
"""

from __future__ import annotations

import argparse
from pathlib import Path

import pytest

import quadfix.acl as acl
from quadfix.analysis import _timed_faster, cases_differ, container_differences
from quadfix.specs import SPECS, broken_order_cases, scalar_orders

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


def rewrite(src: str, tmp_path: Path) -> tuple[dict, dict, dict]:
    """(report entry, the program's namespace, the rewritten program's)."""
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
    report = acl.analyze_program(str(path), src, opts)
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
