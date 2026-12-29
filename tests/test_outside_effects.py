"""A rewrite keeps what a function does beyond its result on the spec's arguments.

Dogfooding --rewrite on changed library functions: `CALLS.append(1)` was dropped, an
optional `negate=True` was ignored, and a fragment took floats its replacement does not.
"""

from __future__ import annotations

import argparse
from pathlib import Path

import pytest

import quadfix.acl as acl
from quadfix.effects import outside_effect

DUPLICATE = """\
CALLS = []


def has_dup(a{params}):
    {first}
    for i in range(len(a)):
        for j in range(i):
            if a[i] == a[j]:
                return {found}
    return {missing}
"""
SORTED_FIRST = """\
def best(s, n):
    s.sort()
    top = 0
    for i in range(len(s) - n + 1):
        product = 1
        for x in s[i : i + n]:
            product *= int(x)
        if product > top:
            top = product
    return top
"""


def duplicate(first="pass", params="", found="True", missing="False") -> str:
    return DUPLICATE.format(first=first, params=params, found=found, missing=missing)


def rewrite(src, tmp_path):
    out = tmp_path / "fast.py"
    out.unlink(missing_ok=True)
    opts = argparse.Namespace(
        function=None,
        run=True,
        rewrite=str(out),
        input_gen=None,
        sizes=[50, 100, 200],
        time_sizes=[125, 250, 500],
        budget=3_000_000,
    )
    report = acl.analyze_program("t.py", src, opts)
    old, new = {}, {}
    exec(src, old)
    exec(out.read_text() if out.exists() else src, new)
    return report, old, new


def applied(report):
    return [r["function"] for r in report["rewrites"] if r["applied"]]


def effect(src, name="f"):
    names = {}
    exec(src, names)
    return outside_effect(src, name, names)


# -- effects outside the function ----------------------------------------------
@pytest.mark.parametrize(
    "first", ["CALLS.append(1)", "print(len(a))", "global CALLS; CALLS = CALLS + [1]"]
)
def test_regression_effect_outside_was_dropped(first, tmp_path):
    report, old, new = rewrite(duplicate(first), tmp_path)
    for names in (old, new):
        assert names["has_dup"]([1, 2, 1]) is True
    assert new["CALLS"] == old["CALLS"]
    assert not applied(report)
    assert "outside" in report["functions"][0]["dynamic"]["rewrite_refused"]


def test_control_same_function_without_effect_is_rewritten(tmp_path):
    report, _old, new = rewrite(duplicate(), tmp_path)
    assert applied(report) == ["has_dup"]
    assert new["has_dup"]([1, 2, 1]) is True


@pytest.mark.parametrize(
    "body",
    [
        "LOG.append(a)",
        "LOG[0] = a",
        "LOG[0] += 1",
        "del LOG[0]",
        "x = LOG.pop()",
        "log = LOG\n    log.append(a)",
        "note(a)",
        "x = note(a)",
        "print(a)",
        "global N\n    N += 1",
        "def g():\n        LOG.append(1)\n    g()",
        "[print(x) for x in a]",
        "STATE.hits = 1",
    ],
)
def test_effects_found(body):
    src = f"LOG = [0]\nN = 0\nclass STATE: pass\ndef note(x):\n    LOG.append(x)\ndef f(a):\n    {body}\n"
    assert effect(src)


@pytest.mark.parametrize(
    "body",
    [
        "b = []\n    b.append(LOG[0])",
        "a[0] = 1",
        "import heapq\n    h = []\n    heapq.heappush(h, 1)",
        "heappush(a, 1)",
        "return pure(a)",
        "fill(a)",
        "def g(x):\n        x.append(1)\n    g(a)",
        "global N\n    return N",
        "f(a[1:])",
        "return [x for x in LOG]",
    ],
)
def test_adversarial_local_work_is_no_effect(body):
    src = (
        "from heapq import heappush\nLOG = [0]\nN = 0\ndef pure(x):\n    y = []\n    y.append(x)\n"
        f"    return y\ndef fill(x):\n    x.append(1)\ndef f(a):\n    {body}\n"
    )
    assert effect(src) is None


# -- optional parameters ------------------------------------------------------
def test_regression_optional_parameter_was_ignored(tmp_path):
    src = duplicate(params=", negate=False", found="not negate", missing="negate")
    report, old, new = rewrite(src, tmp_path)
    assert applied(report) == ["has_dup"]
    for args in (([1, 2, 1],), ([1, 2],), ([1, 2, 1], True), ([1, 2], True), ([1, 2], 0)):
        assert new["has_dup"](*args) == old["has_dup"](*args), args
    assert new["has_dup"]([1, 2], negate=True) is True


def test_falsification_unused_optional_needs_no_guard(tmp_path):
    report, _old, new = rewrite(duplicate(params=", unused=None"), tmp_path)
    assert applied(report) == ["has_dup"]
    assert "int_guard" not in report["functions"][0]["dynamic"]
    assert new["has_dup"]([1, 1], unused=3) is True


@pytest.mark.parametrize("default", ["None", "0", "'x'", "-1", "1.5"])
def test_adversarial_defaults_compare_by_type(default, tmp_path):
    src = duplicate(params=f", mark={default}", missing="mark if mark else False")
    report, old, new = rewrite(src, tmp_path)
    for mark in (None, 0, False, 0.0, "x", -1, 1.5, True, 7):
        want, got = old["has_dup"]([1, 2], mark), new["has_dup"]([1, 2], mark)
        assert (type(got), got) == (type(want), want), mark


def test_adversarial_mutable_default_is_refused(tmp_path):
    src = duplicate("seen.append(1)", params=", seen=[]")
    report, _old, _new = rewrite(src, tmp_path)
    assert not applied(report)


# -- the function's own constants ---------------------------------------------
WILDCARD = """\
def match(s, p):
    prev = [False] * (len(s) + 1)
    prev[0] = True
    for j in range(len(p)):
        cur = [False] * (len(s) + 1)
        if p[j] == "*":
            cur[1:] = [any(prev[: i + 2]) for i in range(len(s))]
        for i in range(len(s)):
            if p[j] == "?" or p[j] == s[i]:
                cur[i + 1] = prev[i]
        prev = cur
    return prev[len(s)]
"""


def test_regression_wildcards_became_equality(tmp_path):
    report, old, new = rewrite(WILDCARD, tmp_path)
    for s, p in (("ab", "a*"), ("ab", "?b"), ("ab", "ab"), ("ab", "ba")):
        assert new["match"](s, p) == old["match"](s, p), (s, p)
    assert applied(report) == ["match"]  # for int lists, where no item is "*"


@pytest.mark.parametrize(
    ("first", "case"),
    [
        ("if 99 in a: return None", [1, 99]),
        ("if len(a) > 300: return None", list(range(301))),
        ("if a and a[0] == -77: return None", [-77]),
        ("if SKIP in a: return None", [1, 55]),
        ("if a and max(a) > 1000: return None", [1001]),
        ("if a and min(a) < -1000: return None", [1, -1001]),
        ("if skipped(a): return None", [1, 56]),
    ],
)
def test_regression_own_constant_was_dropped(first, case, tmp_path):
    src = "SKIP = 55\ndef skipped(a):\n    return 56 in a\n" + duplicate(first)
    report, old, new = rewrite(src, tmp_path)
    assert old["has_dup"](case) is None
    assert new["has_dup"](case) is None
    assert not applied(report)


def test_regression_low_start_value_is_refused(tmp_path):
    src = (Path(__file__).parents[1] / "samples" / "sentinel.py").read_text()
    literal = src.replace("-width * 1000", "-1000")
    report, old, new = rewrite(literal, tmp_path)
    assert literal != src and not applied(report)
    assert new["window_peak"]([-2000], 1) == old["window_peak"]([-2000], 1) == [-1000]


def test_falsification_harmless_constants_are_rewritten(tmp_path):
    report, _old, _new = rewrite(duplicate("a = a[:]; limit = 99; name = 'x'"), tmp_path)
    assert applied(report) == ["has_dup"]


# -- fragments ------------------------------------------------------------------
def test_regression_fragment_types_were_not_probed(tmp_path):
    _report, old, new = rewrite(SORTED_FIRST, tmp_path)
    for items in ([3, 1, 2], [0.5, 1.5, 2.5], ["3", "2"], [], [2, True, 3]):
        for n in (1, 2):
            want = acl.run_safe(old["best"], (list(items), n))
            assert acl.run_safe(new["best"], (list(items), n)) == want, (items, n)


def test_fragment_with_effect_is_kept(tmp_path):
    src = SORTED_FIRST.replace("    top = 0\n", "    top = 0\n    print(n)\n")
    src = src.replace("        product = 1\n", "        print(i)\n        product = 1\n")
    report, _old, _new = rewrite(src, tmp_path)
    assert not report["rewrites"]
