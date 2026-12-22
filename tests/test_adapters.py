"""Known problems under swapped parameters and other return formats."""

from __future__ import annotations

import argparse
import itertools

import pytest

import quadfix.acl as acl
import quadfix.analysis as analysis

# the pair-sum scan with its header and its two returns left open
PAIR_SCAN = """
def f({params}):
    for i in range(len(a)):
        for j in range(i + 1, len(a)):
            if a[i] + a[j] == t:
                return {hit}
    return {miss}
"""

VARIANTS = {
    "swapped": ("t, a", "(i, j)", "None"),
    "as_list": ("a, t", "[i, j]", "None"),
    "found": ("a, t", "True", "False"),
    "sentinel": ("a, t", "(i, j)", "(-1, -1)"),
    "empty_list": ("a, t", "[i, j]", "[]"),
    "one_based": ("a, t", "[i + 1, j + 1]", "None"),
    "swapped_found": ("t, a", "True", "False"),
}


def variant(name, params=None):
    own, hit, miss = VARIANTS[name]
    return PAIR_SCAN.format(params=params or own, hit=hit, miss=miss)


def analyzed(tmp_path, src, rewrite=False, prove=None):
    path = tmp_path / "prog.py"
    path.write_text(src)
    opts = argparse.Namespace(
        function=None,
        run=True,
        rewrite=str(tmp_path / "out.py") if rewrite else None,
        input_gen=None,
        sizes=[50, 100, 200],
        time_sizes=[250, 500, 1000],
        budget=3_000_000,
        prove=prove,
    )
    return acl.analyze_program(str(path), src, opts)


def dynamic_of(tmp_path, src):
    return analyzed(tmp_path, src)["functions"][-1]["dynamic"]


def loaded(src):
    namespace = {}
    exec(compile(src, "<out>", "exec"), namespace)  # noqa: S102 - test sources
    return namespace["f"]


def outcome(fn, args):
    try:
        return repr(fn(*args))
    except Exception as exc:  # noqa: BLE001 - the type is the behaviour
        return type(exc).__name__


def pair_inputs(name):
    items = (-3, 0, 1.5, 2, True, 40)
    for n in range(4):
        for a in itertools.product(items, repeat=n):
            for t in (-3, 0, 1, 3.5, 80):
                yield (t, list(a)) if VARIANTS[name][0] == "t, a" else (list(a), t)
    for a in (["x", "y"], [[1], [2]], [float("nan"), 1]):
        yield (2, a) if VARIANTS[name][0] == "t, a" else (a, 2)


@pytest.mark.parametrize("name", VARIANTS)
def test_pair_sum_variant_is_rewritten(tmp_path, name):
    report = analyzed(tmp_path, variant(name), rewrite=True)
    dynamic = report["functions"][0]["dynamic"]
    assert dynamic["identified_as"].startswith("two_sum[")
    (row,) = report["rewrites"]
    assert row["verified"], row["counterexample"]
    assert row["applied"]
    assert row["growth"]["label"] == "~n"

    old, new = loaded(variant(name)), loaded((tmp_path / "out.py").read_text())
    for args in pair_inputs(name):
        assert outcome(old, args) == outcome(old, args)  # control
        assert outcome(new, args) == outcome(old, args), args


def test_quadratic_hidden_from_the_static_bound(tmp_path):
    # `x in b` on an untyped parameter counts as one step: the bound says O(n)
    src = "def f(b, a):\n    return [x for x in a if x in b]\n"
    report = analyzed(tmp_path, src, rewrite=True)
    assert report["functions"][0]["dynamic"]["identified_as"] == "filter_in[args 1,0]"
    assert report["rewrites"][0]["applied"]


def test_negated_duplicate_check(tmp_path):
    src = (
        "def f(a):\n    for i in range(len(a)):\n        for j in range(i):\n"
        "            if a[i] == a[j]:\n                return False\n    return True\n"
    )
    assert dynamic_of(tmp_path, src)["identified_as"] == "duplicate[negated]"


def test_exact_match_uses_no_adapter(tmp_path):
    src = PAIR_SCAN.format(params="a, t", hit="(i, j)", miss="None")
    assert dynamic_of(tmp_path, src)["identified_as"] == "two_sum"


def test_target_names_do_not_capture_replacement_names(tmp_path):
    # `seen`, `r` and `adapted` are names a replacement or its wrapper may use
    for names in ("seen, r", "r, seen", "adapted, i2"):
        first, second = names.split(", ")
        src = (
            f"def f({names}):\n    for i in range(len({second})):\n"
            f"        for j in range(i + 1, len({second})):\n"
            f"            if {second}[i] + {second}[j] == {first}:\n"
            "                return True\n    return False\n"
        )
        (row,) = analyzed(tmp_path, src, rewrite=True)["rewrites"]
        assert row["verified"] and row["applied"], row["counterexample"]


WINDOW_TUPLE = """
def f(k, a):
    return tuple(max(a[i : i + k]) for i in range(len(a) - k + 1))
"""


def test_swapped_rewrite_is_provable(tmp_path):
    pytest.importorskip("z3")
    report = analyzed(tmp_path, WINDOW_TUPLE, rewrite=True, prove=3)
    (row,) = report["rewrites"]
    assert row["spec"] == "window[args 1,0; tuple]"
    assert row["proof"]["status"] == "proved"


def test_swapped_proof_still_finds_a_bug():
    pytest.importorskip("z3")
    spec = acl.spec_named("window[args 1,0; tuple]")
    good = spec.proof_view(acl.load(WINDOW_TUPLE, "good"))
    bad = acl.load(
        WINDOW_TUPLE.replace("max(a[i : i + k])", "(0 if a[i] == 777 else max(a[i : i + k]))"),
        "bad",
    )
    assert acl.prove_equivalent(good, good, spec.proof_domain, 2).status == "proved"  # control
    found = acl.prove_equivalent(good, spec.proof_view(bad), spec.proof_domain, 2)
    assert found.status == "counterexample"


# ---------------------------------------------------------------- falsification


@pytest.mark.parametrize(
    "src",
    [
        # last pair, not first
        variant("as_list").replace("range(len(a))", "range(len(a) - 1, -1, -1)"),
        # one wrong value
        variant("found").replace("== t:", "== t and t != 0:"),
        # 1/0, not True/False: `==` calls them equal, a caller can tell
        PAIR_SCAN.format(params="a, t", hit="1", miss="0"),
    ],
    ids=["last_pair", "one_value", "int_flag"],
)
def test_near_miss_is_not_adapted(tmp_path, src):
    assert dynamic_of(tmp_path, src)["identified_as"] is None


def test_regression_adapted_match_on_inputs_it_is_fast_on(monkeypatch):
    # "has a repeated character" fits longest_repeating_substring[nonzero], whose
    # long inputs repeat at once: reported ~1, and the quadratic scan was missed
    src = (
        "def f(s):\n    seen = ''\n    for c in s:\n        if c in seen:\n"
        "            return True\n        seen += c\n    return False\n"
    )
    fn = acl.load(src, "t")
    assert analysis.identify_adapted(fn, 3_000_000)[0] is None
    monkeypatch.setattr(analysis, "_slow_on", lambda *_: True)  # control: the match exists
    found = analysis.identify_adapted.__wrapped__(fn, 3_000_000)[0]
    assert found == "longest_repeating_substring[nonzero]"


def test_seen_list_matches_directly(tmp_path):
    src = (
        "def f(a):\n    seen = []\n    for x in a:\n        if x in seen:\n"
        "            return True\n        seen.append(x)\n    return False\n"
    )
    report = analyzed(tmp_path, src, rewrite=True)
    dynamic = report["functions"][0]["dynamic"]
    assert dynamic["timing"]["label"] == "~n^2"
    assert dynamic["identified_as"] == "repeated_item"  # no adapter needed
    assert report["rewrites"][0]["applied"]
    old, new = loaded(src), loaded((tmp_path / "out.py").read_text())
    nan = float("nan")
    for n in range(4):
        for a in itertools.product((0, 1, 2, 1.5, True, "x", nan, None, (1,)), repeat=n):
            assert outcome(new, [list(a)]) == outcome(old, [list(a)]), a


# ------------------------------------------------------------------ adversarial


def test_constant_result_matches_nothing(tmp_path):
    # "is not None" is True on every case of a spec that never returns None
    src = "def f(a, t):\n    for i in a:\n        for j in a:\n            pass\n    return True\n"
    assert dynamic_of(tmp_path, src)["identified_as"] is None


def test_runaway_function_is_stopped():
    fn = acl.load("def f(a, t):\n    while True:\n        t = 1\n", "f")
    assert acl.identify_adapted(fn, 1000) == (None, 0)


def test_three_arguments_rotate():
    # a rotation is not its own inverse, a swap of two is
    base = acl.Spec("probe", 3, "", lambda a, b, c: [a, b, c], None, None, None)
    base._cases = ([((1, 2, 3), [1, 2, 3])], [])
    spec = acl.AdaptedSpec(base, (1, 2, 0), acl.SAME)
    assert spec.cases()[0] == [((2, 3, 1), [1, 2, 3])]
    assert spec.oracle(2, 3, 1) == [1, 2, 3]
    wrapped = acl.load(spec.wrap("def f(a, b, c):\n    return [a, b, c]\n"), "f")
    assert wrapped(2, 3, 1) == [1, 2, 3]


def test_adapted_name_round_trips():
    spec = acl.SPECS["two_sum"]
    for order in itertools.permutations(range(2)):
        for conversion in acl.CONVERSIONS:
            adapted = acl.adapted_spec(spec, order, conversion)
            again = acl.spec_named(adapted.name)
            assert (again.order, again.conversion) == (order, conversion)
