"""Tests for rewrite, splice, and replacement logic."""

from __future__ import annotations

import argparse
import ast
import symtable
from pathlib import Path

import pytest

import quadfix.acl as acl
import quadfix.analysis as analysis

ROOT = Path(__file__).resolve().parents[1]


def test_splice_function_basic():
    src = "def f(a):\n    x = 1\n    return x\n"
    rep_src = "def synth(a):\n    return a\n"
    tree = acl.ts_parse(src)
    fn = acl.ts_function(tree)
    new_src = acl.splice_function(src, fn, rep_src)
    assert "return a" in new_src


RECURSIVE = "def synth(a):\n    # synth halves\n    return a if len(a) < 2 else synth(a[1:])\n"


def test_regression_recursive_replacement_calls_its_new_name():
    # renamed without its self-calls, the helper raised NameError on every deep input
    helper = acl.helper_source(RECURSIVE, "_quadfix_f")
    fn = acl.ts_function(acl.ts_parse("def f(xs):\n    return xs[-1:]\n"))
    spliced = acl.splice_function("def f(xs):\n    return xs[-1:]\n", fn, RECURSIVE)
    for src, name in ((RECURSIVE, "synth"), (helper, "_quadfix_f"), (spliced, "f")):
        namespace = {}
        exec(src, namespace)
        # control first: the replacement under its own name
        assert namespace[name]([1, 2, 3]) == [3], name


def test_helper_rename_leaves_everything_else():
    """Falsification: attributes, strings, comments and nested defs keep their names."""
    src = (
        "def synth(a):\n"
        "    # synth\n"
        "    def inner(b):\n"
        "        return b.synth\n"
        '    return inner(a), "synth"\n'
    )
    assert acl.helper_source(src, "g") == src.replace("def synth", "def g")


def test_splice_refuses_a_shadowed_self_call():
    """Adversarial: the self-call would reach a parameter, not the function."""
    target = "def f(f):\n    return f\n"
    rep = "def synth(a):\n    best = a[1:]\n    return synth(best) if best else a\n"
    with pytest.raises(ValueError, match="shadow"):
        acl.splice_function(target, acl.ts_function(acl.ts_parse(target)), rep)
    # control: the same names are fine when the replacement does not call itself
    plain = "def synth(a):\n    best = a[1:]\n    return best\n"
    assert "best" in acl.splice_function(target, acl.ts_function(acl.ts_parse(target)), plain)


# (target parameter or function name, replacement): each name is one the replacement binds
CLASHES = {
    "local": (
        "seen",
        "def synth(a):\n    seen = set()\n    seen.update(a)\n    return len(seen)\n",
    ),
    "comprehension": ("x", "def synth(a):\n    return [x + 1 for x in a if x in a]\n"),
    "lambda": ("t", "def synth(a):\n    return sorted(a, key=lambda t, s=1: -t * s)\n"),
    "nested-def": (
        "rec",
        "def synth(a):\n    def rec(i):\n        return a[i] + rec(i + 1) if i < len(a) else 0\n"
        "    return rec(0)\n",
    ),
    "nested-parameter": (
        "i",
        "def synth(a):\n    def rec(i):\n        return a[i] + rec(i + 1) if i < len(a) else 0\n"
        "    return rec(0)\n",
    ),
    "nonlocal": (
        "n",
        "def synth(a):\n    n = 0\n    def add(x):\n        nonlocal n\n        n += x\n"
        "    for y in a:\n        add(y)\n    return n\n",
    ),
    "except-as": (
        "e",
        "def synth(a):\n    try:\n        return a[9]\n    except IndexError as e:\n"
        "        return len(a), type(e).__name__\n",
    ),
    # the first fresh name is taken too
    "taken": (
        "seen",
        "def synth(a):\n    seen = a[0]\n    seen_2 = a[1]\n    return seen - seen_2\n",
    ),
}


def _spliced(target: str, rep: str, name: str):
    """The spliced function, compiled."""
    namespace = {}
    exec(acl.splice_function(target, acl.ts_function(acl.ts_parse(target)), rep), namespace)
    return namespace[name]


@pytest.mark.parametrize("clash", CLASHES)
def test_regression_splice_renames_clashing_locals(clash):
    # `seen = set()` overwrote the parameter `seen`: duplicate([0, 0]) gave False
    name, rep = CLASHES[clash]
    items = [3, 1, 2]
    expected = acl.load(rep, "rep")(list(items))
    # control first: no clash
    assert _spliced("def f(zs):\n    return zs\n", rep, "f")(list(items)) == expected
    assert _spliced(f"def f({name}):\n    return {name}\n", rep, "f")(list(items)) == expected


def test_regression_self_call_survives_a_local_of_its_name():
    rep = "def synth(a):\n    best = a[1:]\n    return synth(best) if best else a\n"
    # control first: another function name
    assert _spliced("def f(xs):\n    return xs\n", rep, "f")([1, 2, 3]) == [3]
    assert _spliced("def best(xs):\n    return xs\n", rep, "best")([1, 2, 3]) == [3]


def test_splice_keeps_locals_without_a_clash():
    """Falsification: only the clashing name changes."""
    rep = "def synth(a):\n    seen = set(a)\n    n = len(a)\n    return len(seen) < n\n"
    target = "def f(seen):\n    return seen\n"
    assert acl.splice_function(target, acl.ts_function(acl.ts_parse(target)), rep) == (
        "def f(seen):\n    seen_2 = set(seen)\n    n = len(seen)\n    return len(seen_2) < n"
    )


def test_splice_refuses_a_shadowed_import():
    """Adversarial: `from math import gcd` cannot take a fresh name."""
    rep = "def synth(a):\n    from math import gcd\n    return gcd(*a)\n"
    target = "def f(gcd):\n    return gcd\n"
    with pytest.raises(ValueError, match="shadow"):
        acl.splice_function(target, acl.ts_function(acl.ts_parse(target)), rep)


def _compiler_globals(table) -> set[str]:
    """Global names in the functions of a module's symbol table."""
    symbols = table.get_symbols() if table.get_type() != "module" else []
    inner = (_compiler_globals(child) for child in table.get_children())
    return {s.get_name() for s in symbols if s.is_global()}.union(*inner)


def _import_names(src: str) -> set[str]:
    """Every name written in an import statement: `from math import gcd` -> math, gcd."""
    found = [n for n in ast.walk(ast.parse(src)) if isinstance(n, (ast.Import, ast.ImportFrom))]
    dotted = [a.asname or a.name for n in found for a in n.names]
    dotted += [n.module for n in found if isinstance(n, ast.ImportFrom)]
    return {part for name in dotted for part in name.split(".")}


def test_global_names_match_the_compiler():
    # names of imports inside the body count as globals: they cannot be renamed
    for name, _spec, _decoy, src in acl.LIBRARY_SOURCES:
        expected = _compiler_globals(symtable.symtable(src, name, "exec"))
        found = analysis._global_names(acl.ts_function(acl.ts_parse(src)))
        assert found - _import_names(src) == expected - _import_names(src), name


def test_ensure_imports_adds_missing():
    src = "def f(a):\n    return a\n"
    needed = {"deque": "from collections import deque"}
    new_src = acl.ensure_imports(src, needed)
    assert "from collections import deque" in new_src


def test_ensure_imports_skips_existing():
    src = "from collections import deque\ndef f(a):\n    return a\n"
    needed = {"deque": "from collections import deque"}
    new_src = acl.ensure_imports(src, needed)
    assert new_src.count("from collections import deque") == 1


def test_rewritten_source_adds_imports():
    src = "def f(a):\n    return a\n"
    edits = [
        (
            0,
            len(src),
            "def f(a):\n    from collections import deque\n    return a\n",
            "f",
            "test",
            "lib",
            "def test(a):\n    from collections import deque\n    return a\n",
        )
    ]
    new_src = acl._rewritten_source(src, edits)
    assert "from collections import deque" in new_src


# two of the sample's functions: a one- and a two-argument spec. The whole
# sample probes every spec per function and is the slow variant below
WRITE_REWRITE_FUNCTIONS = ["has_repeat", "two_sum"]


def test_write_rewrite(tmp_path):
    _check_write_rewrite(tmp_path, WRITE_REWRITE_FUNCTIONS)


@pytest.mark.slow
def test_write_rewrite_whole_sample(tmp_path):
    _check_write_rewrite(tmp_path, None)


def _check_write_rewrite(tmp_path, functions):
    # the sample has identifiable quadratic functions to rewrite
    sample = ROOT / "samples" / "sample.py"
    src = sample.read_text()
    out = tmp_path / "out.py"

    report = acl.analyze_program(
        str(sample),
        src,
        argparse.Namespace(
            function=functions,
            run=True,
            rewrite=str(out),
            input_gen=None,
            sizes=[50, 100, 200],
            time_sizes=[500, 1000, 2000, 4000],
            budget=3_000_000,
            prove=None,
            prove_timeout=60.0,
        ),
    )
    assert report["rewrites"]  # something was rewritten, not just a key
    for r in report["rewrites"]:
        assert {"origin", "verified", "applied"} <= set(r)
    if functions is not None:
        assert {r["function"] for r in report["rewrites"]} <= set(functions)


@pytest.mark.parametrize("spec", ["nearest", "window", "histogram"])
def test_replacement_for_spec_verifies(spec):
    # the real property: whatever ranked first passes the spec it is for
    src, _origin = acl.replacement_for(spec)
    assert acl.SPECS[spec].verify(acl.load(src, "replacement"))[0] is None


def test_replacement_for_duplicate():
    src, origin = acl.replacement_for("duplicate")
    assert "library" in origin


def test_identify_none_for_unknown():
    src = "def unknown(a):\n    return len(a)\n"
    fn = acl.load(src, "unk")
    spec_name, checked, note = acl.identify(fn, 100_000)
    assert spec_name is None


def _nearest_reference(a):
    # nearest strictly smaller to the left, written from the definition
    out = []
    for i in range(len(a)):
        r = -1
        for j in range(i):
            if a[j] < a[i]:
                r = j
        out.append(r)
    return out


NAN = float("nan")
# partial orders (NaN, sets), strings, 1 == True, mixed types, empty, length 1
NON_INT_NEAREST_CASES = [
    [1.0, NAN],
    [NAN, 2.0, 1.0, NAN, 3.0],
    [{1}, {2}, {1, 2}],
    [{1, 2}, {1}, {3}],
    ["b", "a", "c", "ab"],
    [True, 1, 0, False],
    [1, "a"],
    [("a",), (), (1,)],  # () < (1,) holds, ("a",) < (1,) raises
    [],
    [NAN],
]


def test_regression_nearest_nan_partial_order():
    # the synthesized monotonic stack assumed a total order: on NaN or sets it
    # answered differently from the scan it replaced
    rep_src, _origin = acl.replacement_for("nearest")
    rep = acl.load(rep_src, "nearest_rep")

    # control first (rule 19): the reference against itself
    for case in NON_INT_NEAREST_CASES:
        assert acl.run_safe(_nearest_reference, (case,)) == acl.run_safe(
            _nearest_reference, (case,)
        )
    for case in NON_INT_NEAREST_CASES:
        assert acl.run_safe(rep, (case,)) == acl.run_safe(_nearest_reference, (case,)), case


# -- idempotence: --rewrite on its own output is a fixed point -------------
# treeval: a plain library rewrite; sentinel: a CEGIS rewrite under an int
# guard, whose guarded body must not be wrapped again
IDEMPOTENT_SAMPLES = ["treeval.py", "sentinel.py"]


def _rewrite_opts(out: Path) -> argparse.Namespace:
    """--run --rewrite OUT at the sizes test_write_rewrite uses."""
    return argparse.Namespace(
        function=None,
        run=True,
        rewrite=str(out),
        input_gen=None,
        sizes=[50, 100, 200],
        time_sizes=[500, 1000, 2000, 4000],
        budget=3_000_000,
        prove=None,
        prove_timeout=60.0,
    )


def _rewrite(path: Path, out: Path) -> dict:
    """One --rewrite pass over `path`, written to `out`."""
    return acl.analyze_program(str(path), path.read_text(), _rewrite_opts(out))


@pytest.mark.parametrize("name", IDEMPOTENT_SAMPLES)
def test_rewrite_is_idempotent(tmp_path, name):
    first, second = tmp_path / "first.py", tmp_path / "second.py"

    # control first (rule 19): the original is not a fixed point
    report = _rewrite(ROOT / "samples" / name, first)
    assert any(r["applied"] for r in report["rewrites"])
    assert first.read_text() != (ROOT / "samples" / name).read_text()

    # a second pass applies nothing and writes nothing
    report = _rewrite(first, second)
    assert not any(r["applied"] for r in report["rewrites"])
    assert not second.exists()


@pytest.mark.parametrize("name", IDEMPOTENT_SAMPLES)
def test_rewrite_fixed_point_still_identified(tmp_path, name):
    # adversarial: "nothing rewritten" must not come from the rewritten code
    # going unrecognized; each rewritten function is identified again as the
    # same spec and skipped as no faster
    first = tmp_path / "first.py"
    applied = {
        r["function"]: r["spec"]
        for r in _rewrite(ROOT / "samples" / name, first)["rewrites"]
        if r["applied"]
    }
    assert applied

    report = _rewrite(first, tmp_path / "second.py")
    dynamic = {f["name"]: f.get("dynamic") or {} for f in report["functions"]}
    for function, spec in applied.items():
        assert dynamic[function]["identified_as"] == spec, function
        assert "rewrite_skipped" in dynamic[function], function


# -- a rewrite of a rewrite -------------------------------------------------------
BUBBLE = (
    "def bubble(a):\n    a = list(a)\n    for i in range(len(a)):\n"
    "        for j in range(len(a) - 1 - i):\n            if a[j] > a[j + 1]:\n"
    "                a[j], a[j + 1] = a[j + 1], a[j]\n    return a\n"
)


def test_regression_guarded_sort_is_not_rewritten_again(tmp_path):
    # the helper is one line, its guard a pass over the list: "measurably faster" again,
    # with a second copy of every helper and a second guard
    first, second = tmp_path / "first.py", tmp_path / "second.py"
    (tmp_path / "prog.py").write_text(BUBBLE)
    report = _rewrite(tmp_path / "prog.py", first)
    assert [r["applied"] for r in report["rewrites"]] == [True]  # control: rewritten once

    again = _rewrite(first, second)
    assert again["rewrites"] == []
    skipped = {f["name"]: f["dynamic"].get("rewrite_skipped") for f in again["functions"]}
    assert skipped["bubble"] == "already rewritten by quadfix"


PAIRWISE_DUPLICATE = (
    "def f(seen):\n    for i in range(len(seen)):\n        for j in range(i + 1, len(seen)):\n"
    "            if seen[i] == seen[j]:\n                return True\n    return False\n"
)


@pytest.mark.parametrize("param", ["a", "seen"])  # control first: no clash
def test_regression_parameter_named_like_a_replacement_local(tmp_path, param):
    out = tmp_path / "out.py"
    (tmp_path / "prog.py").write_text(PAIRWISE_DUPLICATE.replace("seen", param))
    report = _rewrite(tmp_path / "prog.py", out)
    assert [(r["spec"], r["applied"]) for r in report["rewrites"]] == [("duplicate", True)]

    fn = acl.load(out.read_text(), "f")
    assert [fn(xs) for xs in ([], [0], [0, 0], [1, 2], [1, True])] == [
        False,
        False,
        True,
        False,
        True,
    ]


def test_helper_of_another_function_does_not_block(tmp_path):
    """Falsification: only the function's own helper marks it as rewritten."""
    (tmp_path / "prog.py").write_text(f"def _quadfix_other(a):\n    return a\n\n\n{BUBBLE}")
    report = _rewrite(tmp_path / "prog.py", tmp_path / "out.py")
    assert [r["function"] for r in report["rewrites"]] == ["bubble"]
