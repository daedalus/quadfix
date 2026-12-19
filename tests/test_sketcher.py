"""tools/sketcher.py: derive a CEGIS Sketch from a library impl's tree.

Operators and small literals become holes; skeleton positions (subscript
indices, range arguments, strings) stay fixed. The original filling must
rebuild the impl exactly, or the sketch is not that impl's abstraction.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))
import sketcher  # noqa: E402

import quadfix.acl as acl  # noqa: E402

NGE = "nge_stack"


def source_of(name: str) -> str:
    return next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)


# -- control: the original filling rebuilds every library impl -----------------


def test_original_filling_rebuilds_every_impl():
    # control first (Rule 19): if this fails the template splice is broken
    for name, _spec, _decoy, src in acl.LIBRARY_SOURCES:
        s = sketcher.Sketcher(src)
        assert s.fill(s.originals()) == s.renamed(), name


def test_renamed_source_keeps_everything_but_the_name():
    s = sketcher.Sketcher(source_of(NGE))
    assert s.renamed() == source_of(NGE).replace(f"def {NGE}(", "def synth(", 1)


# -- holes: operators and small literals, never skeleton positions -------------


def test_nge_stack_holes_are_the_compare_and_the_default():
    s = sketcher.Sketcher(source_of(NGE))
    assert s.originals() == {"lit0": "-1", "cmp0": "<="}
    assert s.candidates() == len(sketcher.LITERAL_POOL) * len(sketcher.ORDER)


def test_adversarial_skeleton_positions_are_not_holes():
    src = (
        "def f(a):\n"
        "    s = '<' f'{a[0] < 1}'\n"
        "    for i in range(len(a) - 1, -1, -1):\n"
        "        s = s + a[-1]\n"
        "    return s is None\n"
    )
    s = sketcher.Sketcher(src)
    # only the `s + a[-1]` addition: strings, f-strings, range args, the
    # subscript index and the `is None` operand stay fixed
    assert s.originals() == {"arith0": "+"}


def test_no_operator_function_has_one_candidate():
    s = sketcher.Sketcher("def f(a):\n    return a\n")
    assert s.originals() == {}
    assert s.candidates() == 1


def test_true_is_not_a_literal_hole():
    # 1 == True: the pool holds ints and None, a bool literal must stay put
    s = sketcher.Sketcher("def f(a):\n    return True if a else 1\n")
    assert s.originals() == {"lit0": "1"}


def test_minmax_and_equality_families():
    s = sketcher.Sketcher("def f(a, b):\n    return max(a, b) if a != b else min(a, b)\n")
    assert s.originals() == {"minmax0": "max", "eq0": "!=", "minmax1": "min"}
    assert s.sketch("x").holes["eq0"] == list(sketcher.EQUALITY)


# -- emitted code: the pasteable template matches the closure ------------------


def test_emitted_template_matches_the_closure():
    s = sketcher.Sketcher(source_of(NGE))
    ns: dict = {}
    exec(s.emit("nge"), ns)  # noqa: S102 - generated from our own library
    emitted = ns["nge_template"]
    sketch = s.sketch("nge")
    assert list(sketch.space())
    for holes in sketch.space():
        assert emitted(holes) == sketch.template(holes)


# -- falsification: the derived sketch solves its own spec, not others ---------


def test_nge_sketch_solves_its_spec_with_the_original_filling():
    s = sketcher.Sketcher(source_of(NGE))
    found = sketcher.solve(s.sketch("nge"), ["next_greater_element", "prefix_max"])
    assert set(found) == {"next_greater_element"}
    assert s.originals() in found["next_greater_element"]


def test_main_rejects_a_space_over_the_cap(capsys):
    assert sketcher.main([NGE, "--cap", "1", "--specs", "next_greater_element"]) == 1
    assert "cap" in capsys.readouterr().err


def test_holes_flag_fixes_the_rest_at_their_originals():
    s = sketcher.Sketcher(source_of(NGE), keep=["cmp0"])
    assert s.candidates() == len(sketcher.ORDER)
    assert "out = [-1]" in s.sketch("x").template({"cmp0": "<"})


def test_main_reports_solved_specs(capsys):
    assert sketcher.main([NGE, "--specs", "next_greater_element,prefix_max"]) == 0
    out = capsys.readouterr().out
    assert "next_greater_element" in out
    assert "prefix_max" not in out
