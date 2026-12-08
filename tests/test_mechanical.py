"""Tests for the mechanical pattern rewrites: counting while -> for-range and
list-as-queue -> deque."""

from __future__ import annotations

import quadfix.acl as acl
from quadfix.mechanical import mechanical_edits


def edits_of(src, pattern):
    fn = acl.ts_function(acl.ts_parse(src))
    return [e for e in mechanical_edits(fn) if e.pattern == pattern]


def apply_edits(src, es):
    data = src.encode()
    for e in sorted(es, key=lambda e: -e.start):
        data = data[: e.start] + e.text.encode() + data[e.end :]
    return data.decode()


COUNTING = "def f(n):\n    total = 0\n    i = 0\n    while i < n:\n        total += i\n        i += 1\n    return total\n"


def test_counting_while_swaps_the_header_and_drops_the_increment():
    es = edits_of(COUNTING, "counting_while")
    rewritten = apply_edits(COUNTING, es)
    assert "for i in range(0, n):" in rewritten
    assert "i += 1" not in rewritten
    compile(rewritten, "<test>", "exec")


def test_variable_step_is_not_mechanical():
    # a variable step is only equivalent when positive: a fact about values,
    # not syntax, so the mechanical rewrite must refuse it
    src = "def f(n, s):\n    i = 0\n    while i < n:\n        i += s\n    return i\n"
    assert edits_of(src, "counting_while") == []


def test_equivalence_derived_independently():
    # rule 27: compare against a form computed independently of the rewrite
    import random

    rng = random.Random(0)
    rewritten = apply_edits(COUNTING, edits_of(COUNTING, "counting_while"))
    scope = {}
    exec(rewritten, scope)
    for n in [0, 1, 2, 5, 17, 100]:
        expected = sum(range(n))
        assert scope["f"](n) == expected, n
    assert rng.random() >= 0  # seeded rng stays in the test


QUEUE = (
    "def g(a):\n    q = []\n    out = []\n"
    "    for x in a:\n        q.append(x)\n        out.append(q.pop(0))\n    return out\n"
)


def test_queue_switches_the_init_and_the_front_ops():
    es = edits_of(QUEUE, "queue_list")
    rewritten = apply_edits(QUEUE, es)
    assert "q = deque()" in rewritten
    assert "q.popleft()" in rewritten
    assert "q.pop(0)" not in rewritten


def test_insert_zero_becomes_appendleft():
    src = "def h(a):\n    q = []\n    for x in a:\n        q.insert(0, x)\n    return len(q)\n"
    rewritten = apply_edits(src, edits_of(src, "queue_list"))
    assert "q.appendleft(x)" in rewritten


def test_subscript_use_blocks_the_queue_rewrite():
    src = (
        "def f(a):\n    q = []\n    for x in a:\n        q.append(x)\n"
        "        _ = q[0]\n        q.pop(0)\n    return q\n"
    )
    assert edits_of(src, "queue_list") == []


def test_returning_the_container_blocks_the_queue_rewrite():
    # re-typing a returned container is a user-visible change (isinstance
    # checks in callers), so the pattern must refuse
    src = (
        "def f(a):\n    q = []\n    for x in a:\n        q.append(x)\n"
        "        q.pop(0)\n    return q\n"
    )
    assert edits_of(src, "queue_list") == []


def test_passing_the_container_elsewhere_blocks_the_queue_rewrite():
    src = (
        "def f(a, sink):\n    q = []\n    for x in a:\n        q.append(x)\n"
        "        sink(q)\n        q.pop(0)\n    return a\n"
    )
    assert edits_of(src, "queue_list") == []


def test_end_to_end_rewrite_verifies_and_applies(tmp_path):
    src = (
        "def visit(edges):\n    q = []\n    n = 0\n    q.append(0)\n"
        "    while q:\n        cur = q.pop(0)\n        n += 1\n"
        "        for nb in edges[cur]:\n            if nb:\n                q.insert(0, nb)\n    return n\n"
    )
    sample = tmp_path / "mech.py"
    out = tmp_path / "out.py"
    sample.write_text(src)
    import subprocess
    import sys

    r = subprocess.run(
        [
            sys.executable,
            "-m",
            "quadfix",
            "analyze",
            str(sample),
            "--run",
            "--rewrite",
            str(out),
            "--input-gen",
            "lambda n, rng: [([rng.randint(0, 1) for _ in range(n)],)]",
        ],
        capture_output=True,
        text=True,
    )
    assert r.returncode == 0, r.stdout + r.stderr
    rewritten = out.read_text()
    assert "deque()" in rewritten and "popleft()" in rewritten
    assert "NOT APPLIED" not in r.stdout


def test_mechanical_refused_without_input_model():
    # an int-parameter function has no default model, so the pattern is
    # reported but its rewrite is refused rather than queued blind
    import argparse

    src = "def count_to(n):\n    total = 0\n    i = 0\n    while i < n:\n        total += i\n        i += 1\n    return total\n"
    opts = argparse.Namespace(
        function=None,
        run=True,
        rewrite="/tmp/never.py",
        input_gen=None,
        sizes=[50, 100, 200],
        budget=100_000,
        sarif=None,
        prove=0,
    )
    report = acl.analyze_program("t.py", src, opts)
    mech = report["functions"][0]["dynamic"]["mechanical"]
    assert mech and mech[0]["pattern"] == "counting_while"
    assert mech[0]["rewrite"].startswith("refused: no input model")


ATTR_READ = (
    "def g(a):\n    q = []\n    for x in a:\n        q.append(x)\n"
    "    rest = q.copy\n    return rest\n"
)


def test_regression_queue_attr_read_is_not_a_call():
    # `q.copy` is an attribute read, not a call: queue analysis must refuse
    # the container, not crash dereferencing a missing call function node
    # (control: QUEUE above still rewrites, so refusal here is the read's doing)
    assert edits_of(ATTR_READ, "queue_list") == []
    assert edits_of(QUEUE, "queue_list") != []
