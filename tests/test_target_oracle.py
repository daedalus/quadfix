"""CEGIS with the analysed function as its own oracle: found, honest, report-only."""

from __future__ import annotations

import argparse
import inspect
import itertools

import pytest

import quadfix.acl as acl

PREV_GREATER = """
def prev_greater(a):
    out = []
    for i in range(len(a)):
        found = None
        for j in range(i - 1, -1, -1):
            if a[j] > a[i]:
                found = a[j]
                break
        out.append(found)
    return out
"""

WINDOW_ARGMIN = """
def window_argmin(a, k):
    out = []
    for i in range(len(a) - k + 1):
        w = a[i:i + k]
        m = min(w)
        out.append(i + max(j for j in range(k) if w[j] == m))
    return out
"""


def analyzed(tmp_path, src, input_gen=None, rewrite=None):
    path = tmp_path / "prog.py"
    path.write_text(src)
    opts = argparse.Namespace(
        function=None,
        run=True,
        rewrite=rewrite,
        input_gen=input_gen,
        sizes=[50, 100, 200],
        time_sizes=[250, 500, 1000],
        budget=3_000_000,
    )
    return acl.analyze_program(str(path), src, opts)


def synthesis_of(tmp_path, src, input_gen=None):
    return analyzed(tmp_path, src, input_gen)["functions"][-1]["dynamic"].get("synthesis")


def loaded(src):
    namespace = {}
    exec(compile(src, "<candidate>", "exec"), namespace)  # noqa: S102 - quadfix's own output
    return namespace["synth"]


def prev_greater_reference(a):
    # from the definition, not from the code under test
    return [next((x for x in reversed(a[:i]) if x > a[i]), None) for i in range(len(a))]


def test_unknown_function_gets_a_candidate(tmp_path):
    found = synthesis_of(tmp_path, PREV_GREATER)
    assert found["sketch"] == "frontier"
    assert found["checked"] >= 1000
    assert found["growth"]["label"] == "~n"

    # the reported source runs on its own (imports included), and is right on
    # items outside the checked alphabet
    synth = loaded(found["source"])
    for case in itertools.product((-50, 0, 7, 99), repeat=4):
        a = list(case)
        assert prev_greater_reference(a) == prev_greater_reference(list(a))  # control
        assert synth(a) == prev_greater_reference(a)


def test_two_argument_function_gets_a_candidate(tmp_path):
    found = synthesis_of(tmp_path, WINDOW_ARGMIN)
    assert found["sketch"] == "frontier"
    assert "k >= 1" in found["domain"]


def test_input_gen_sets_the_domain(tmp_path):
    # the ascending list is the scan's worst case; random ones alone are ~n log n
    gen = "lambda n, rng: [([rng.randint(0, 99) for _ in range(n)],), (list(range(n)),)]"
    found = synthesis_of(tmp_path, PREV_GREATER, gen)
    assert found["sketch"] == "frontier"
    assert "--input-gen" in found["domain"]


def test_input_gen_that_rejects_small_sizes_is_survived(tmp_path):
    gen = "lambda n, rng: [([rng.randint(0, 99) // (n // 20) for _ in range(n)],)]"
    found = synthesis_of(tmp_path, PREV_GREATER, gen)
    assert found is None or found["checked"] >= acl.MIN_ORACLE_CASES


def test_report_only_never_rewrites(tmp_path):
    out = tmp_path / "out.py"
    report = analyzed(tmp_path, PREV_GREATER, rewrite=str(out))
    assert report["functions"][0]["dynamic"]["synthesis"]
    assert report["rewrites"] == []
    assert not out.exists()  # nothing to rewrite: no copy is written


def test_text_report_claims_no_proof(tmp_path, capsys):
    acl.print_report(analyzed(tmp_path, PREV_GREATER))
    text = capsys.readouterr().out
    assert "not proven, not applied" in text
    assert "def synth(a):" in text


def test_identified_function_has_no_synthesis(tmp_path):
    src = "def f(a):\n    return [max((j for j in range(i) if a[j] < a[i]), default=-1) for i in range(len(a))]\n"
    dynamic = analyzed(tmp_path, src)["functions"][0]["dynamic"]
    assert dynamic["identified_as"] == "nearest"
    assert "synthesis" not in dynamic


# ---------------------------------------------------------------- falsification


def test_near_miss_is_rejected(tmp_path):
    # wrong at one value only: every sketch filling disagrees on some input
    src = PREV_GREATER.replace("if a[j] > a[i]:", "if a[j] > a[i] and a[j] != 2:")
    assert synthesis_of(tmp_path, src) is None


def test_too_few_distinct_inputs_is_no_evidence(tmp_path):
    # one input per size: a sorted list has no greater item to the left, so any
    # all-None filling would "match"
    gen = "lambda n, rng: [(list(range(n)),)]"
    assert synthesis_of(tmp_path, PREV_GREATER, gen) is None


# ------------------------------------------------------------------ adversarial

SCAN = "    n = sum(1 for i in range(len(a)) for j in range(i))\n"


@pytest.mark.parametrize(
    "src",
    [
        # equal to everything: `==` would accept the first candidate tried
        "class Any:\n    def __eq__(self, other):\n        return True\n"
        "    def __repr__(self):\n        return 'Any'\n"
        f"def f(a):\n{SCAN}    return Any()\n",
        # state across calls: the control (the function against itself) fails
        f"seen = []\ndef f(a):\n{SCAN}    seen.append(1)\n    return len(seen)\n",
        # right output, but it also sorts its argument
        PREV_GREATER.replace("    return out", "    a.sort()\n    return out"),
        # one answer for every input
        f"def f(a):\n{SCAN}    return None\n",
        # never returns
        f"def f(a):\n{SCAN}    raise ValueError\n",
    ],
    ids=["equals_all", "stateful", "mutates", "constant", "raises"],
)
def test_unusable_oracle_yields_nothing(tmp_path, src):
    assert synthesis_of(tmp_path, src) is None
    # refused as an oracle, not merely unmatched by every sketch
    namespace = {}
    exec(src, namespace)  # noqa: S102 - the sources above
    assert oracle_of([v for v in namespace.values() if inspect.isfunction(v)][-1]) is None


def oracle_of(fn, budget=100_000, total=3_000_000):
    return acl.target_oracle(fn, "f", acl.oracle_cases(fn, None), budget, total)


def test_good_oracle_is_accepted():
    # control for the refusals below
    spec = oracle_of(acl.load(PREV_GREATER, "f"))
    assert spec.verify(acl.load(PREV_GREATER, "f"))[0] is None


def test_runaway_oracle_is_stopped():
    fn = acl.load("def f(a):\n    while len(a) > 3:\n        n = 1\n    return a\n", "f")
    assert oracle_of(fn, budget=1000) is None


def test_total_budget_bounds_the_oracle():
    assert oracle_of(acl.load(PREV_GREATER, "f"), total=500) is None


def test_raising_inputs_are_counted_not_compared():
    src = "def f(a):\n    if len(a) == 2:\n        raise ValueError\n    return a[::-1]\n"
    spec = oracle_of(acl.load(src, "f"))
    assert spec.raised >= 16
    assert all(len(args[0]) != 2 for args, _ in spec.iter_cases())


def test_int_and_bool_results_differ():
    spec = oracle_of(acl.load("def f(a):\n    return [x > 0 for x in a]\n", "f"))
    ints = acl.load("def g(a):\n    return [int(x > 0) for x in a]\n", "g")
    assert spec.verify(ints)[0] is not None
