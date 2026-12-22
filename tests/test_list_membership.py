"""Mechanical rewrite `expr in a` -> a set of a's items, on functions that match
no specification: what it rewrites, what it refuses, and that values outside
the guard (floats, NaN, unhashable items, sets) keep the original's behaviour."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl
from quadfix.mechanical import (
    SCAN_STEPS,
    SET_MIN,
    MechanicalEdit,
    edits_overlap,
    mechanical_edits,
)

PATTERN = "list_membership"
LOOP = (
    "def f(a, k):\n    out = []\n    for i, x in enumerate(a):\n"
    "        if k - x * 3 in a:\n            out.append(i)\n    return out\n"
)
COMPREHENSION = "def f(a, k):\n    return [x for x in a if x * 3 + k not in a]\n"


def edits_of(src):
    fn = acl.ts_function(acl.ts_parse(src))
    return [e for e in mechanical_edits(fn) if e.pattern == PATTERN]


def apply_edits(src, es):
    data = src.encode()
    for e in sorted(es, key=lambda e: -e.start):
        data = data[: e.start] + e.text.encode() + data[e.end :]
    return data.decode()


def compiled(src, name="f"):
    scope = {}
    exec(src, scope)
    return scope[name]


def outcome(fn, *args):
    try:
        return "ok", repr(fn(*args))
    except Exception as exc:  # the raised type is the outcome
        return "raise", type(exc).__name__


def loop_oracle(a, k):
    """LOOP from its definition: some item equals k - 3x, compared pair by pair."""
    return [i for i, x in enumerate(a) if any(y == k - x * 3 for y in a)]


INTS = [
    [],
    [1],
    [0] * SET_MIN,
    list(range(-SET_MIN, SET_MIN)),
    [True, False] * SET_MIN,
    [-(3**i) for i in range(SET_MIN)],
    list(range(SET_MIN - 1)),
]
NAN = float("nan")
OTHERS = [
    [0.5, NAN, 1.0] * SET_MIN,
    [[1]] * SET_MIN,  # unhashable: set(a) raises
    ["a", 1] * SET_MIN,
    [*range(SET_MIN), []],
    tuple(range(SET_MIN)),
    set(range(SET_MIN)),
    None,
]


def test_loop_and_comprehension_test_a_set():
    for src in (LOOP, COMPREHENSION):
        rewritten = apply_edits(src, edits_of(src))
        assert "in _a_set" in rewritten
        assert rewritten.count("_a_set = set(a) if ") == 1


def test_ints_match_the_definition():
    old, new = compiled(LOOP), compiled(apply_edits(LOOP, edits_of(LOOP)))
    for a in INTS:
        for k in (-2, 0, 1, True):
            want = loop_oracle(a, k)
            assert old(a, k) == want  # control: the original passes the oracle
            assert new(a, k) == want


@pytest.mark.parametrize("src", [LOOP, COMPREHENSION])
def test_adversarial_values_outside_the_guard(src):
    old, new = compiled(src), compiled(apply_edits(src, edits_of(src)))
    for a in INTS + OTHERS:
        for k in (1, 0.5, NAN, "s", [1], None):
            assert outcome(old, a, k) == outcome(old, a, k)  # control
            assert outcome(new, a, k) == outcome(old, a, k), (a, k)


def test_falsification_unguarded_set_is_caught():
    # decoy: `set(a)` with no guard. Minimal input: one unhashable item
    src = "def f(a, k):\n    return [i for i in range(len(a)) if k in a]\n"
    decoy = src.replace("return", "s = set(a); return").replace("k in a", "k in s")
    assert outcome(compiled(src), [[1]], 0) == ("ok", "[]")
    assert outcome(compiled(decoy), [[1]], 0) == ("raise", "TypeError")
    rewritten = apply_edits(src, edits_of(src))
    assert outcome(compiled(rewritten), [[1]] * SET_MIN, 0) == ("ok", "[]")


def test_unhashable_needle_never_reaches_the_set():
    # `[1] in [0, 1]` is False, `[1] in {0, 1}` raises
    src = "def f(a, b):\n    return [y for y in b if y in a]\n"
    old, new = compiled(src), compiled(apply_edits(src, edits_of(src)))
    a = list(range(SET_MIN))
    for b in ([[1]] * SET_MIN, list(range(0, 3 * SET_MIN, 2)), [1], []):
        assert outcome(new, a, b) == outcome(old, a, b)


def test_needle_through_locals():
    src = (
        "def f(a):\n    n = len(a)\n    total = 0\n    for i in range(n):\n"
        "        y = a[i] * 2\n        if -y in a:\n            total += y\n    return total\n"
    ).replace("range(n)", "range(len(a))")
    new = compiled(apply_edits(src, edits_of(src)))
    assert edits_of(src)
    for a in INTS:
        assert new(a) == sum(2 * x for x in a if any(y == -2 * x for y in a))


REFUSED = {
    "container mutated": "    for x in a:\n        if x + 1 in a:\n            a.append(x)\n",
    "container item stored": "    for i, x in enumerate(a):\n        if x + 1 in a:\n            a[i] = 0\n",
    "container rebound": "    for x in a:\n        if x + 1 in a:\n            a = b\n",
    "container grown in place": "    for x in a:\n        if x + 1 in a:\n            a += [x]\n",
    "container doubled in place": "    for x in a:\n        if x + 1 in a:\n            b *= 2\n",
    "alias mutated": "    c = a\n    for x in a:\n        if x + 1 in a:\n            c.append(x)\n",
    # f(l, l): b is the same list
    "other parameter mutated": "    for x in a:\n        if x + 1 in a:\n            b.append(x)\n",
    "nested alias mutated": (
        "    c = [b]\n    for x in a:\n        if x + 1 in a:\n            c[0] += [x]\n"
    ),
    "unknown call": "    for x in a:\n        if x + 1 in a:\n            b(x)\n",
    "method of a parameter": "    for x in a:\n        if x + 1 in a:\n            x.go()\n",
    "needle of unknown type": "    for x in a:\n        if [x] in a:\n            pass\n",
    "needle may be a float": "    for x in a:\n        if x / 2 in a:\n            pass\n",
    "step raises": "    for x in a:\n        if x + 1 in a:\n            raise ValueError\n",
    # an outer step may never reach the test, so counting steps counts no scans
    "inner loop broken before the test": (
        "    for x in a:\n        for y in a:\n            if y:\n                break\n"
        "            z = y in a\n"
    ),
    "counter name taken": "    _a_steps = 1\n    for x in a:\n        if x + 1 in a:\n            break\n",
    "one-line body": "    for x in a: return x + 1 in a\n",
    "test behind a condition": "    for x in a:\n        if x > b and x + 1 in a:\n            pass\n",
    "test in a branch": "    for x in a:\n        if x:\n            y = x + 1 in a\n",
    "test after a continue": (
        "    for x in a:\n        if x:\n            continue\n        y = x + 1 in a\n"
    ),
    "test in the else clause": "    for x in a:\n        pass\n    else:\n        x = 1 in a\n",
    "lazy generator": "    return any(x + 1 in a for x in a)\n",
    # the caller could change a before consuming it
    "escaping generator": (
        "    out = []\n    for x in a:\n        out.append(y in a for y in a)\n    return out\n"
    ),
    "two spellings of one name": "    \uff41 = b\n    for x in b:\n        y = x + 1 in a\n",
    "no loop": "    return b in a\n",
    "loop of unknown length": "    for i in range(b):\n        y = i in a\n",
    "name taken": "    _a_set = 1\n    for x in a:\n        y = x + 1 in a\n",
    "builtin rebound": "    set = len\n    for x in a:\n        y = x + 1 in a\n",
    "nested function": (
        "    def g():\n        a.append(1)\n    for x in a:\n        y = x + 1 in a\n"
    ),
    "generator": "    for x in a:\n        yield x + 1 in a\n",
}


def test_refusal_control_rewrites():
    # the shape every refusal below varies does rewrite
    assert edits_of("def f(a, b):\n    for x in a:\n        y = x + 1 in a\n")


@pytest.mark.parametrize("name", REFUSED)
def test_refuses(name):
    assert edits_of("def f(a, b):\n" + REFUSED[name]) == []


def test_facts_of_the_mutation_check_reach_the_guard():
    # `n += b` mutates nothing when b is an int, but f(l, l) with n = c = b
    # grows l in place: the guard must check b, or the set goes stale
    src = (
        "def f(a, b):\n    out = []\n    n = b\n    for i, x in enumerate(a):\n"
        "        out.append(x + 1 in a)\n        if i < 3:\n            n += [x + 1]\n    return out\n"
    )
    new = compiled(apply_edits(src, edits_of(src)))
    old = compiled(src)
    shared = lambda: [[2 * i for i in range(SET_MIN)]] * 2  # noqa: E731
    assert old(*shared()) == old(*shared())  # control
    assert any(old(*shared()))  # the growth is visible to the tests
    assert new(*shared()) == old(*shared())


def test_int_locals_that_read_each_other():
    # x and y are ints only if both are; the chain doubles its paths per line
    chain = "    v0 = 1\n" + "".join(f"    v{i + 1} = v{i} + v{i}\n" for i in range(200))
    loop = "    for x in a:\n        v1 = {last} + x\n        y = v200 in a\n"
    assert edits_of("def f(a):\n" + chain + loop.format(last="v200"))
    assert edits_of("def f(a):\n" + chain + loop.format(last="UNKNOWN")) == []


def test_long_sum_does_not_recurse():
    src = "def f(a):\n    for x in a:\n        y = x" + " + 1" * 5000 + " in a\n"
    assert edits_of(src)


def test_one_line_bodies_are_refused():
    for src in (
        "def f(a): return [x for x in a if x + 1 in a]\n",
        "def f(a):\n    b = 1; return [x for x in a if x + 1 in a]\n",
        "def f(a):\n    if a: \\\n        return [x for x in a if x + 1 in a]\n",
    ):
        assert edits_of(src) == []


def test_tab_indent_compiles():
    src = LOOP.replace("    ", "\t")
    assert compiled(apply_edits(src, edits_of(src)))([2, -6], 0) == [0]


def test_two_loops_and_two_containers():
    src = (
        "def f(a, b):\n    n = 0\n    for x in a:\n        n += (x + 1 in a) + (x in b)\n"
        "    for y in b:\n        n += y in a\n    return n\n"
    )
    # bool is a number, but a comparison's type is not known to the analysis
    src = src.replace("n += (x + 1 in a) + (x in b)", "n = n + (x + 1 in a) + (x in b)")
    src = src.replace("n += y in a", "n = n + (y in a)")
    new = compiled(apply_edits(src, edits_of(src)))
    a, b = list(range(40)), list(range(30, 90, 2))
    want = len(set(a) & {x - 1 for x in a}) + 2 * len(set(a) & set(b))
    assert compiled(src)(a, b) == want
    assert new(a, b) == want


def test_overlapping_queue_edit_wins():
    # `q.insert(0, x + 1 in a)` is replaced whole by the queue edit: an edit
    # inside it would corrupt the source
    src = "def f(a):\n    q = []\n    for x in a:\n        q.insert(0, x + 1 in a)\n    return len(q)\n"
    fn = acl.ts_function(acl.ts_parse(src))
    assert {e.pattern for e in mechanical_edits(fn)} == {"queue_list"}


def options(out, **kw):
    base = dict(
        function=None,
        run=True,
        rewrite=str(out),
        input_gen=None,
        sizes=[50, 100, 200],
        time_sizes=[250, 500, 1000, 2000],
        budget=1_000_000,
        sarif=None,
    )
    return argparse.Namespace(**{**base, **kw})


def test_end_to_end_applies_and_is_linear(tmp_path):
    report = acl.analyze_program(str(tmp_path / "t.py"), LOOP, options(tmp_path / "out.py"))
    assert report["functions"][0]["dynamic"]["identified_as"] is None
    assert [m["rewrite"] for m in report["functions"][0]["dynamic"]["mechanical"]] == ["queued"]
    assert all(r["verified"] and r["applied"] for r in report["rewrites"])
    new = compiled((tmp_path / "out.py").read_text())
    assert new(INTS[3], 1) == loop_oracle(INTS[3], 1)


def test_end_to_end_skips_when_not_faster(tmp_path):
    # every test hits the first item: the scan is already constant
    gen = "lambda n, rng: [([0] * n, 0)]"
    opts = options(tmp_path / "out.py", input_gen=gen)
    report = acl.analyze_program(str(tmp_path / "t.py"), LOOP, opts)
    (row,) = report["functions"][0]["dynamic"]["mechanical"]
    assert row["rewrite"] == "skipped: not measurably faster"
    assert report["rewrites"] == []


def test_end_to_end_refuses_a_shadowed_builtin(tmp_path):
    src = "def len(x):\n    x.append(0)\n    return 1\n\n\n" + LOOP
    opts = options(tmp_path / "out.py", function=["f"])
    report = acl.analyze_program(str(tmp_path / "t.py"), src, opts)
    (row,) = report["functions"][0]["dynamic"]["mechanical"]
    assert row["rewrite"] == "refused: the module redefines a builtin (len)"


RETURNS = "def f(a, b):\n    for x in b:\n        if x * 3 + 1 in a:\n            return x\n    return None\n"
BREAKS = (
    "def f(a, b):\n    out = []\n    for x in b:\n        # stop at a negative item\n"
    "        if x < 0:\n            break\n        if x * 3 + 1 in a:\n            out.append(x)\n"
    "    else:\n        out.append(-1)\n    return out\n"
)


def returns_oracle(a, b):
    hits = {(y - 1) // 3 for y in a if (y - 1) % 3 == 0}
    return next((x for x in b if x in hits), None)


def breaks_oracle(a, b):
    stop = next((i for i, x in enumerate(b) if x < 0), None)
    return [x for x in b[:stop] if any(y == x * 3 + 1 for y in a)] + ([-1] if stop is None else [])


# the exit falls before, on and after the step that builds the set
EXIT_STEPS = [0, 1, SCAN_STEPS - 2, SCAN_STEPS - 1, SCAN_STEPS, SCAN_STEPS + 1, 3 * SCAN_STEPS]


@pytest.mark.parametrize("src, oracle", [(RETURNS, returns_oracle), (BREAKS, breaks_oracle)])
def test_early_exit_matches_the_definition(src, oracle):
    old, new = compiled(src), compiled(apply_edits(src, edits_of(src)))
    for n in (0, 1, SCAN_STEPS, 2 * SCAN_STEPS - 1, 2 * SCAN_STEPS, 4 * SCAN_STEPS):
        for step in EXIT_STEPS:
            b = [2 * i + 5 for i in range(n)]
            if step < n:
                b[step] = -1 if src is BREAKS else 1
            for a in ([4] * SET_MIN, [*range(100, 200), 4], [4], []):
                assert old(a, b) == oracle(a, b)  # control
                assert new(a, b) == oracle(a, b), (n, step)


def test_adversarial_early_exit_outside_the_guard():
    old, new = compiled(RETURNS), compiled(apply_edits(RETURNS, edits_of(RETURNS)))
    long = 3 * SCAN_STEPS
    lists = [[i / 2 for i in range(long)], [NAN] * long, [[1]] * long, ["a"] * long, [2] * long]
    for a in lists:
        for b in lists:
            assert outcome(new, a, b) == outcome(old, a, b)


def test_early_exit_never_builds_the_set_before_the_cutover():
    # building it on step 1 made a loop that returns at once about 5x slower
    rewritten = apply_edits(RETURNS, edits_of(RETURNS))
    built = []
    scope = {"set": lambda a: built.append(len(a)) or frozenset(a)}
    exec(rewritten, scope)
    a, b = list(range(-500, -300)), [5] * (4 * SCAN_STEPS)
    b[SCAN_STEPS - 2] = -101
    assert scope["f"](a, b) == -101 and built == []
    b[SCAN_STEPS - 2] = 5
    assert scope["f"](a, b) is None and built == [len(a)]


def test_inner_break_after_the_test_rewrites():
    src = (
        "def f(a, b):\n    n = 0\n    for x in b:\n        for y in a:\n"
        "            if x + y in a:\n                n += 1\n                break\n    return n\n"
    )
    new = compiled(apply_edits(src, edits_of(src)))
    assert edits_of(src)
    a, b = list(range(0, 80, 2)), list(range(-40, 60))
    assert new(a, b) == sum(any(x + y in set(a) for y in a) for x in b)


def test_early_exit_tab_indent_compiles():
    src = RETURNS.replace("    ", "\t")
    assert compiled(apply_edits(src, edits_of(src)))([4], [1]) == 1


def test_early_exit_reaches_a_fixed_point():
    for src in (RETURNS, BREAKS):
        assert edits_of(apply_edits(src, edits_of(src))) == []


def test_end_to_end_early_exit_applies(tmp_path):
    src = RETURNS.replace("(a, b)", "(a)").replace("in b", "in a")
    report = acl.analyze_program(str(tmp_path / "t.py"), src, options(tmp_path / "out.py"))
    assert [m["rewrite"] for m in report["functions"][0]["dynamic"]["mechanical"]] == ["queued"]
    assert all(r["verified"] and r["applied"] for r in report["rewrites"])


def test_module_level_code_is_skipped():
    # the CLI also passes the module itself, which has no parameter list
    assert mechanical_edits(acl.ts_parse("for x in a:\n    y = x + 1 in a\n").root_node) == []


@pytest.mark.parametrize("loop", ["range(n)", "range(1, n)", "range(n - 1, -1, -1)"])
def test_loop_over_a_length_in_a_local(loop):
    src = (
        "def f(a):\n    n = len(a)\n    out = []\n"
        f"    for i in {loop}:\n        out.append(a[i] * 2 in a)\n    return out\n"
    )
    assert edits_of(src)
    new = compiled(apply_edits(src, edits_of(src)))
    for a in INTS:
        steps = eval(loop, {"n": len(a)})
        assert new(a) == [any(y == 2 * a[i] for y in a) for i in steps]


def test_regression_edits_overlap_matches_pairwise():
    # it compared every edit with every span; edit and span ends may touch
    spans = [(2, 2), (4, 9), (5, 6), (12, 14)]
    for start in range(16):
        for end in range(start, 17):
            edit = MechanicalEdit(start, end, "", 1, PATTERN, "", "")
            want = any(start < e and s < max(end, start + 1) for s, e in spans)
            assert edits_overlap([edit], spans) == want, (start, end)
    assert not edits_overlap([], spans)
    assert not edits_overlap([edit], [])
