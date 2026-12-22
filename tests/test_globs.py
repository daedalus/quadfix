"""Glob and directory expansion for every mode that ingests files."""

from __future__ import annotations

import io
import json
import os
import shutil
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path

import pytest

import quadfix.acl as acl
from quadfix.cli import main
from quadfix.paths import expand_paths

ROOT = Path(__file__).resolve().parents[1]
SAMPLE = ROOT / "samples" / "sample.py"

QUADRATIC = (
    "def pairs(a):\n"
    "    out = 0\n"
    "    for i in range(len(a)):\n"
    "        for j in range(i + 1, len(a)):\n"
    "            out += a[i] * a[j]\n"
    "    return out\n"
)
SUM_BUILTIN = "def total(a):\n    return sum(a)\n"
SUM_LOOP = "def total_loop(a):\n    t = 0\n    for x in a:\n        t += x\n    return t\n"


def _run(fn, *args):
    out = io.StringIO()
    with redirect_stdout(out), redirect_stderr(out):
        rc = fn(*args)
    return rc, out.getvalue()


@pytest.fixture
def tree(tmp_path):
    """pkg/a.py, pkg/b.py, pkg/sub/c.py, pkg/notes.txt, pkg/.hidden/d.py, pkg/__pycache__/e.py"""
    pkg = tmp_path / "pkg"
    for rel in ("a.py", "b.py", "sub/c.py", ".hidden/d.py", "__pycache__/e.py"):
        target = pkg / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(QUADRATIC)
    (pkg / "notes.txt").write_text("not python\n")
    return pkg


def _names(paths, base):
    return [str(Path(p).relative_to(base)) for p in paths]


# ---------------------------------------------------------------- expand_paths


def test_literal_path_passes_through_unchanged(tree):
    result = expand_paths([str(tree / "a.py")])
    assert result.paths == [str(tree / "a.py")]
    assert result.unmatched == []


def test_missing_literal_path_is_kept_for_the_reader_to_report():
    assert expand_paths(["/nonexistent/xyz.py"]).paths == ["/nonexistent/xyz.py"]


def test_star_glob_is_sorted_and_python_only(tree):
    result = expand_paths([str(tree / "*")])
    assert _names(result.paths, tree) == ["a.py", "b.py"]


def test_recursive_glob_reaches_subdirectories(tree):
    result = expand_paths([str(tree / "**" / "*.py")])
    assert "sub/c.py" in _names(result.paths, tree)
    assert "a.py" in _names(result.paths, tree)


def test_directory_recurses_and_skips_hidden_and_cache_dirs(tree):
    result = expand_paths([str(tree)])
    assert _names(result.paths, tree) == ["a.py", "b.py", "sub/c.py"]


@pytest.mark.skipif(not hasattr(os, "symlink"), reason="needs symlinks")
def test_regression_recursive_glob_skips_symlinked_dirs(tree):
    # `**` followed pkg/sub/loop -> pkg round after round (dozens of copies of
    # every file); the directory walk never enters a symlinked directory
    (tree / "sub" / "loop").symlink_to(tree, target_is_directory=True)
    by_glob = expand_paths([str(tree / "**" / "*.py")]).paths
    by_dir = expand_paths([str(tree)]).paths
    assert _names(by_glob, tree) == ["a.py", "b.py", "sub/c.py"]
    assert sorted(by_glob) == sorted(by_dir)


@pytest.mark.skipif(not hasattr(os, "symlink"), reason="needs symlinks")
def test_symlinked_root_is_still_expanded(tree, tmp_path):
    # falsification: a link the user names (the literal part) is followed, as
    # the directory walk follows its root
    link = tmp_path / "link"
    link.symlink_to(tree, target_is_directory=True)
    assert _names(expand_paths([str(link / "**" / "*.py")]).paths, link) == [
        "a.py",
        "b.py",
        "sub/c.py",
    ]


@pytest.mark.skipif(not hasattr(os, "symlink"), reason="needs symlinks")
def test_regression_recursive_glob_two_link_cycles_terminates(tree):
    # glob.glob walked every path through two cycles (exponential: minutes) and
    # quadfix filtered afterwards; the walk now never enters a symlinked dir
    (tree / "sub" / "up").symlink_to(tree, target_is_directory=True)
    (tree / "self").symlink_to(tree, target_is_directory=True)
    by_glob = expand_paths([str(tree / "**" / "*.py")]).paths
    assert _names(by_glob, tree) == ["a.py", "b.py", "sub/c.py"]
    assert sorted(by_glob) == sorted(expand_paths([str(tree)]).paths)


RECURSIVE_PATTERNS = (
    "**/*.py",
    "**",
    "**/sub/*.py",
    "sub/**/*.py",
    "*/**/*.py",
    "**/[ab].py",
    "**/.hidden/*.py",
    "**/?.py",
    "**/**/*.py",
)


@pytest.mark.parametrize("pattern", RECURSIVE_PATTERNS)
def test_recursive_glob_matches_stdlib_without_links(tree, pattern, monkeypatch):
    # Control: with no symlinks, the walk agrees with glob.glob, absolute and relative.
    import glob

    from quadfix.paths import _is_python_file

    (tree / "sub" / "deep" / "x").mkdir(parents=True)
    (tree / "sub" / "deep" / "x" / "a.py").write_text("x = 1\n")
    want = sorted({m for m in glob.glob(str(tree / pattern), recursive=True) if _is_python_file(m)})
    assert expand_paths([str(tree / pattern)]).paths == want
    monkeypatch.chdir(tree)
    rel = sorted({m for m in glob.glob(pattern, recursive=True) if _is_python_file(m)})
    assert expand_paths([pattern]).paths == rel


def test_overlapping_patterns_deduplicate_keeping_first_position(tree):
    result = expand_paths([str(tree / "b.py"), str(tree / "*.py"), str(tree / "a.py")])
    assert _names(result.paths, tree) == ["b.py", "a.py"]


def test_unmatched_glob_is_reported_not_passed_through(tree):
    result = expand_paths([str(tree / "*.rs"), str(tree / "a.py")])
    assert result.unmatched == [str(tree / "*.rs")]
    assert _names(result.paths, tree) == ["a.py"]


def test_glob_matching_only_non_python_files_is_unmatched(tree):
    assert expand_paths([str(tree / "*.txt")]).unmatched == [str(tree / "*.txt")]


def test_bracket_glob(tree):
    result = expand_paths([str(tree / "[ab].py")])
    assert _names(result.paths, tree) == ["a.py", "b.py"]


def test_stdin_marker_is_preserved():
    assert expand_paths(["-"]).paths == ["-"]


def test_empty_directory_is_unmatched(tmp_path):
    (tmp_path / "empty").mkdir()
    assert expand_paths([str(tmp_path / "empty")]).unmatched == [str(tmp_path / "empty")]


# ---------------------------------------------------------------- analyze


def test_single_file_json_is_still_one_object(tree):
    """Control: the pre-glob contract for one file is unchanged."""
    rc, out = _run(acl.run_analyze, [str(tree / "a.py"), "--json"])
    assert rc == 0
    assert isinstance(json.loads(out), dict)


def test_glob_json_is_one_report_per_file(tree):
    rc, out = _run(acl.run_analyze, [str(tree / "*.py"), "--json"])
    reports = json.loads(out)
    assert rc == 0
    assert [Path(r["file"]).name for r in reports] == ["a.py", "b.py"]


def test_glob_with_one_match_is_still_a_list(tree):
    rc, out = _run(acl.run_analyze, [str(tree / "a*.py"), "--json"])
    assert rc == 0
    assert isinstance(json.loads(out), list)


def test_glob_text_report_covers_every_file(tree):
    rc, out = _run(acl.run_analyze, [str(tree / "**" / "*.py")])
    assert rc == 0
    assert out.count("quadfix analysis of") == 3


def test_multiple_arguments_mix_literals_and_globs(tree):
    rc, out = _run(acl.run_analyze, [str(tree / "a.py"), str(tree / "sub" / "*.py"), "--json"])
    assert [Path(r["file"]).name for r in json.loads(out)] == ["a.py", "c.py"]


def test_unmatched_glob_exits_2(tree):
    rc, out = _run(acl.run_analyze, [str(tree / "*.rs")])
    assert rc == 2
    assert "no files match" in out


def test_unreadable_file_does_not_stop_the_others(tree):
    rc, out = _run(acl.run_analyze, [str(tree / "gone.py"), str(tree / "a.py")])
    assert rc == 2
    assert "cannot read" in out
    assert "quadfix analysis of" in out


FOREIGN_SNIPPETS = {
    "dedupe.java": "class D { static boolean has(int[] a) { return a.length > 0; } }\n",
    "dedupe.js": "function has(a) { for (const x of a) {} return a.length > 0; }\n",
    "dedupe.rs": "fn has(a: &[i32]) -> bool { for x in a {} !a.is_empty() }\n",
    "dedupe.c": "int has(const int *a, int n) { return n > 0; }\n",
    "dedupe.php": "<?php function has($a) { return count($a) > 0; }\n",
}


@pytest.mark.parametrize("name", sorted(FOREIGN_SNIPPETS))
def test_regression_non_python_file_exits_2(tmp_path, name):
    """A Java/JS/Rust/C/PHP file parsed as Python reported nothing (or a bogus
    loop) and exited 0."""
    src = tmp_path / name
    src.write_text(FOREIGN_SNIPPETS[name])
    rc, out = _run(acl.run_analyze, [str(src)])
    assert rc == 2
    assert "not a Python file" in out
    assert "quadfix analysis of" not in out


def test_non_python_file_does_not_stop_the_others(tree, tmp_path):
    foreign = tmp_path / "x.js"
    foreign.write_text(FOREIGN_SNIPPETS["dedupe.js"])
    rc, out = _run(acl.run_analyze, [str(foreign), str(tree / "a.py")])
    assert rc == 2
    assert "not a Python file" in out
    assert "quadfix analysis of" in out


@pytest.mark.parametrize("name", ["tool", "a.py", "a.pyw", "a.pyi"])
def test_python_names_still_analyze(tmp_path, name):
    """Control: .py, .pyw, .pyi and extensionless (shebang) scripts are read."""
    src = tmp_path / name
    src.write_text(QUADRATIC)
    rc, out = _run(acl.run_analyze, [str(src)])
    assert rc == 0, out
    assert "not a Python file" not in out


def test_stdin_cannot_be_combined_with_files(tree):
    rc, out = _run(acl.run_analyze, ["-", str(tree / "a.py")])
    assert rc == 2
    assert "stdin" in out


def test_function_filter_applies_to_every_file(tree):
    rc, out = _run(acl.run_analyze, [str(tree / "*.py"), "-f", "pairs", "--json"])
    assert all({f["name"] for f in r["functions"]} == {"pairs"} for r in json.loads(out))


def test_sarif_combines_every_file_in_one_run(tree, tmp_path):
    sarif = tmp_path / "out.sarif"
    rc, _ = _run(acl.run_analyze, [str(tree / "*.py"), "--sarif", str(sarif)])
    log = json.loads(sarif.read_text())
    uris = {
        r["locations"][0]["physicalLocation"]["artifactLocation"]["uri"]
        for r in log["runs"][0]["results"]
    }
    assert rc == 0
    assert len(log["runs"]) == 1
    assert {Path(u).name for u in uris} == {"a.py", "b.py"}


def test_single_file_sarif_is_unchanged(tree, tmp_path):
    sarif = tmp_path / "one.sarif"
    _run(acl.run_analyze, [str(tree / "a.py"), "--sarif", str(sarif)])
    log = json.loads(sarif.read_text())
    assert log["runs"][0]["results"]


@pytest.mark.timeout(120)
def test_rewrite_into_a_directory_mirrors_relative_paths(tmp_path):
    src = tmp_path / "src"
    (src / "sub").mkdir(parents=True)
    shutil.copy(SAMPLE, src / "one.py")
    shutil.copy(SAMPLE, src / "sub" / "two.py")
    out = tmp_path / "fast"
    rc, text = _run(
        acl.run_analyze,
        [str(src / "**" / "*.py"), "--rewrite", str(out), "--sizes", "30,60"],
    )
    assert rc == 0, text
    assert (out / "one.py").is_file()
    assert (out / "sub" / "two.py").is_file()
    assert (src / "one.py").read_text() == SAMPLE.read_text()


def test_rewrite_of_many_files_into_a_regular_file_is_a_usage_error(tree, tmp_path):
    target = tmp_path / "plain.txt"
    target.write_text("x")
    rc, out = _run(acl.run_analyze, [str(tree / "*.py"), "--rewrite", str(target)])
    assert rc == 2
    assert "directory" in out
    assert target.read_text() == "x"


def test_rewrite_of_one_file_still_takes_a_file_path(tmp_path):
    """Control: the single-file --rewrite OUT contract is a file, not a directory."""
    src = tmp_path / "one.py"
    shutil.copy(SAMPLE, src)
    out = tmp_path / "fast.py"
    rc, text = _run(acl.run_analyze, [str(src), "--rewrite", str(out), "--sizes", "30,60"])
    assert rc == 0, text
    assert out.is_file()


# ---------------------------------------------------------------- shorthand


def test_shorthand_expands_globs(tree):
    rc, out = _run(main, [str(tree / "*.py"), "--json"])
    assert rc == 0
    assert len(json.loads(out)) == 2


def test_shorthand_expands_a_directory(tree):
    rc, out = _run(main, [str(tree), "--json"])
    assert len(json.loads(out)) == 3


# ---------------------------------------------------------------- prove


@pytest.fixture
def prove_tree(tmp_path):
    pytest.importorskip("z3")
    (tmp_path / "both1.py").write_text(SUM_BUILTIN + SUM_LOOP)
    (tmp_path / "both2.py").write_text(SUM_BUILTIN + SUM_LOOP)
    (tmp_path / "other.py").write_text(QUADRATIC)
    return tmp_path


def test_prove_single_file_is_unchanged(prove_tree):
    rc, out = _run(acl.run_prove, [str(prove_tree / "both1.py"), "total", "total_loop", "-n", "3"])
    assert rc == 0
    assert out.startswith("total vs total_loop:")


@pytest.mark.timeout(120)
def test_prove_glob_skips_files_without_both_functions(prove_tree):
    rc, out = _run(acl.run_prove, [str(prove_tree / "*.py"), "total", "total_loop", "-n", "3"])
    assert rc == 0
    assert out.count("total vs total_loop:") == 2
    assert "other.py" in out and "skipped" in out


def test_prove_glob_where_no_file_has_the_functions_exits_2(prove_tree):
    rc, out = _run(acl.run_prove, [str(prove_tree / "other.py"), "total", "total_loop"])
    assert rc == 2


def test_prove_glob_with_no_match_exits_2(prove_tree):
    rc, out = _run(acl.run_prove, [str(prove_tree / "*.rs"), "total", "total_loop"])
    assert rc == 2
    assert "no files match" in out


@pytest.mark.timeout(120)
def test_prove_glob_json_is_a_list_keyed_by_file(prove_tree):
    rc, out = _run(
        acl.run_prove, [str(prove_tree / "both*.py"), "total", "total_loop", "-n", "3", "--json"]
    )
    reports = json.loads(out)
    assert rc == 0
    assert [Path(r["file"]).name for r in reports] == ["both1.py", "both2.py"]


@pytest.mark.timeout(120)
def test_prove_counterexample_in_any_file_wins_over_proved(prove_tree):
    (prove_tree / "bad.py").write_text(SUM_BUILTIN + "def total_loop(a):\n    return len(a)\n")
    rc, out = _run(acl.run_prove, [str(prove_tree / "*.py"), "total", "total_loop", "-n", "3"])
    assert rc == 1


@pytest.mark.timeout(120)
def test_regression_prove_json_stdout_stays_parseable_when_files_are_skipped(prove_tree):
    out = io.StringIO()
    with redirect_stdout(out), redirect_stderr(io.StringIO()):
        rc = acl.run_prove([str(prove_tree / "*.py"), "total", "total_loop", "-n", "3", "--json"])
    reports = json.loads(out.getvalue())
    assert rc == 0
    assert [Path(r["file"]).name for r in reports] == ["both1.py", "both2.py"]
