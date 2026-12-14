"""`# quadfix false positive: REASON` comments mark a finding as a known false positive."""

from __future__ import annotations

import json

from quadfix.analysis import run_analyze

TAG = "quadfix false positive:"
REASON = "the inner loop is capped"
BODY = "    out = []\n    for x in xs:\n        if x in out:\n            continue\n        out.append(x)\n    return out\n"


def _src(comment_lines=(), name="f"):
    comments = "".join(f"    # {line}\n" for line in comment_lines)
    return f"def {name}(xs):\n{comments}{BODY}"


def _report(tmp_path, src, capsys):
    prog = tmp_path / "prog.py"
    prog.write_text(src, encoding="utf-8")
    run_analyze([str(prog), "--json"])
    return {f["name"]: f for f in json.loads(capsys.readouterr().out)["functions"]}


def _sarif(tmp_path, src):
    prog = tmp_path / "prog.py"
    prog.write_text(src, encoding="utf-8")
    out = tmp_path / "out.sarif"
    run_analyze([str(prog), "--sarif", str(out)])
    return json.loads(out.read_text(encoding="utf-8"))["runs"][0]["results"]


def _quadratic(results):
    return [r for r in results if r["ruleId"] == "quadfix.quadratic"]


def test_annotation_skips_all_processing(tmp_path, capsys):
    """An annotated function is not analyzed at all: no bound, no hidden
    costs, only the suppression entry in the report."""
    fns = _report(tmp_path, _src([f"{TAG} {REASON}"]), capsys)
    assert fns["f"]["suppression"] == REASON
    assert fns["f"]["estimated_bound"] == "suppressed"
    assert fns["f"]["nested_loop_bound"] == "suppressed"
    assert fns["f"]["loops"] == 0
    assert fns["f"]["hidden_costs"] == []
    assert fns["f"]["dynamic"] is None


def test_suppressed_function_emits_no_sarif_results(tmp_path):
    """Nothing was analyzed, so there is no finding to suppress in SARIF."""
    assert _sarif(tmp_path, _src([f"{TAG} {REASON}"])) == []


def test_reason_continues_on_following_comment_lines(tmp_path, capsys):
    fns = _report(tmp_path, _src([f"{TAG} the inner loop", "is capped"]), capsys)
    assert fns["f"]["suppression"] == "the inner loop is capped"


def test_empty_reason_still_suppresses(tmp_path, capsys):
    fns = _report(tmp_path, _src([TAG]), capsys)
    assert fns["f"]["suppression"] == ""
    assert fns["f"]["estimated_bound"] == "suppressed"


def test_text_report_shows_the_suppression(tmp_path, capsys):
    prog = tmp_path / "prog.py"
    prog.write_text(_src([f"{TAG} {REASON}"]), encoding="utf-8")
    run_analyze([str(prog)])
    out = capsys.readouterr().out
    assert f"suppressed: {REASON}" in out
    assert "loops:" not in out  # not analyzed: no bounds line


def test_unannotated_function_is_not_suppressed(tmp_path, capsys):
    """Falsification: without the tag nothing is suppressed."""
    fns = _report(tmp_path, _src(["a plain comment about the loop"]), capsys)
    assert fns["f"]["suppression"] is None
    (result,) = _quadratic(_sarif(tmp_path, _src()))
    assert "suppressions" not in result


def test_annotation_does_not_leak_to_other_functions(tmp_path, capsys):
    """Adversarial: the tag in `g` must not suppress `f`, nor the reverse."""
    src = _src(name="f") + "\n\n" + _src([f"{TAG} {REASON}"], name="g")
    fns = _report(tmp_path, src, capsys)
    assert fns["f"]["suppression"] is None
    assert fns["g"]["suppression"] == REASON


def test_annotation_in_nested_function_does_not_suppress_the_outer(tmp_path, capsys):
    """Adversarial: a nested def owns its own comments."""
    src = (
        "def outer(xs):\n"
        "    def inner(ys):\n"
        f"        # {TAG} {REASON}\n"
        "        return ys\n"
        "    out = []\n"
        "    for x in xs:\n"
        "        if x in out:\n"
        "            continue\n"
        "        out.append(x)\n"
        "    return out\n"
    )
    fns = _report(tmp_path, src, capsys)
    assert fns["outer"]["suppression"] is None
    assert fns["outer.inner"]["suppression"] == REASON


def test_tag_inside_a_string_is_not_an_annotation(tmp_path, capsys):
    """Adversarial: only a comment counts, never a string that spells the tag."""
    src = _src().replace("    out = []\n", f'    note = "# {TAG} {REASON}"\n    out = []\n')
    fns = _report(tmp_path, src, capsys)
    assert fns["f"]["suppression"] is None


def test_annotation_above_the_def_is_not_inside_the_function(tmp_path, capsys):
    """The tag must sit inside the function body; a leading comment is ignored."""
    src = f"# {TAG} {REASON}\n" + _src()
    fns = _report(tmp_path, src, capsys)
    assert fns["f"]["suppression"] is None


def test_module_level_annotation_suppresses_module_loops(tmp_path, capsys):
    src = (
        f"# {TAG} {REASON}\nrows = [(a, b) for a in range(3) for b in range(3) for c in range(3)]\n"
    )
    fns = _report(tmp_path, src, capsys)
    assert fns["<module>"]["suppression"] == REASON
    assert fns["<module>"]["estimated_bound"] == "suppressed"


def _report_run(tmp_path, src, capsys, *extra):
    prog = tmp_path / "prog.py"
    prog.write_text(src, encoding="utf-8")
    run_analyze([str(prog), "--run", "--json", *extra])
    return json.loads(capsys.readouterr().out)


def test_suppression_skips_all_processing(tmp_path, capsys):
    """Neither static nor `--run` processing touches a suppressed function.
    The unannotated twin is the control for both: it shows static analysis
    and `--run` really do process functions in this file."""
    src = _src([f"{TAG} {REASON}"], name="f") + "\n\n" + _src(name="g")
    fns = {f["name"]: f for f in _report_run(tmp_path, src, capsys)["functions"]}
    assert fns["f"]["suppression"] == REASON
    assert fns["f"]["estimated_bound"] == "suppressed"
    assert fns["f"]["hidden_costs"] == []
    assert fns["f"]["dynamic"] is None
    assert fns["g"]["estimated_bound"] == "O(n^2)"
    assert fns["g"]["hidden_costs"] != []
    assert "growth" in fns["g"]["dynamic"]


def test_suppression_skips_rewrite(tmp_path, capsys):
    """Adversarial: the annotation must not leak -- `g` is rewritten, the
    suppressed `f` keeps its original body."""
    src = _src([f"{TAG} {REASON}"], name="f") + "\n\n" + _src(name="g")
    out = tmp_path / "out.py"
    report = _report_run(tmp_path, src, capsys, "--rewrite", str(out))
    assert len([r for r in report["rewrites"] if r["applied"]]) == 1
    text = out.read_text(encoding="utf-8")
    assert text.count("if x in out:") == 1  # f untouched
    assert text.count("seen = set()") == 1  # g rewritten
