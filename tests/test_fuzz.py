"""tools/fuzz.py and tools/fuzzkit: the robustness fuzzer ported from impactguard.

Every regression mutator passes on this quadfix (control) and fails once the
behaviour it guards is broken (falsification), at a fixed case seed."""

from __future__ import annotations

import argparse
import ast
import json
import os
import sys
from dataclasses import replace
from pathlib import Path
from types import SimpleNamespace

import pytest

import quadfix.acl as acl

TOOLS = Path(__file__).resolve().parents[1] / "tools"
CONTROL_SEEDS = range(40)
RUN_SEEDS = range(4)  # for the mutators that run --rewrite: seconds per case
EXTRA_SEEDS = range(8)  # each extra of rewritten_extras is drawn
MUTATOR_NAMES = (  # each needs a control here; test_every_regression_mutator_has_a_control
    "counting_while",
    "queue_list",
    "list_membership",
    "growing_membership",
    "prefix_sums",
    "window_sums",
    "slice_bounds",
    "amortized_refill",
    "helper_cost",
    "concat_copies",
    "while_scan",
    "spaced_aggregate",
    "deep_nesting",
    "glob_symlink",
    "scan_except_scope",
    "scan_head_shadow",
    "ratchet_crash",
    "foreign_suffix",
    "nested_defs",
    "carried_set",
    "mapped_self",
    "mapped_helper",
    "item_function",
    "rewritten_clash",
    "rewritten_container",
    "rewritten_in_place",
    "rewritten_extras",
    "rewritten_scalar_order",
    "rewritten_twice",
)
FALSIFY_SEEDS = range(6)
LINK_DEPTH = 3


@pytest.fixture
def fuzzkit(monkeypatch):
    monkeypatch.syspath_prepend(str(TOOLS))
    import fuzzkit.regress

    return fuzzkit


@pytest.fixture
def fuzz(monkeypatch):
    monkeypatch.syspath_prepend(str(TOOLS))
    import fuzz as module

    return module


def _rewrite_text(monkeypatch, old, new):
    # Break the mechanical rewrites: every edit's text has `old` swapped for `new`.
    import quadfix.mechanical as mechanical

    real = mechanical.mechanical_edits
    broken = lambda fn: [replace(e, text=e.text.replace(old, new)) for e in real(fn)]
    monkeypatch.setattr(mechanical, "mechanical_edits", broken)


@pytest.mark.parametrize("name", MUTATOR_NAMES)
def test_control_regression_mutators_pass(fuzzkit, name):
    from fuzzkit.regress import run_regression

    seeds = RUN_SEEDS if name in fuzzkit.regress.SLOW_MUTATORS else CONTROL_SEEDS
    assert [s for s in seeds if run_regression(name, s)] == []


def test_every_regression_mutator_has_a_control(fuzzkit):
    from fuzzkit.regress import REGRESSION_MUTATORS

    assert set(REGRESSION_MUTATORS) <= set(MUTATOR_NAMES)


def test_falsification_counting_while_off_by_one(fuzzkit, monkeypatch):
    from fuzzkit.regress import run_regression

    _rewrite_text(monkeypatch, "range(", "range(1 + ")
    assert run_regression("counting_while", 0).startswith("counting_while rewrite changed")


def test_falsification_carried_set_unseen(fuzzkit, monkeypatch):
    from fuzzkit.regress import run_regression

    import quadfix.air as air

    monkeypatch.setattr(air, "_carries", lambda arg, param: False)
    assert any(run_regression("carried_set", s) for s in CONTROL_SEEDS)


@pytest.mark.parametrize("name", ["mapped_self", "mapped_helper", "item_function"])
def test_falsification_mappers_unseen(fuzzkit, monkeypatch, name):
    from fuzzkit.regress import run_regression

    import quadfix.air as air

    monkeypatch.setattr(air, "MAPPERS", ())
    assert any(run_regression(name, s) for s in CONTROL_SEEDS)


@pytest.mark.parametrize(
    "name, guard, off",
    [
        ("rewritten_clash", "_fresh_locals", {}),
        ("rewritten_container", "container_differences", {}),
        ("rewritten_in_place", "argument_differences", []),
        ("rewritten_scalar_order", "_broken_orders", []),
        ("rewritten_twice", "_is_rewritten", False),
    ],
)
def test_falsification_rewrite_guard_removed(fuzzkit, monkeypatch, name, guard, off):
    from fuzzkit.regress import run_regression

    import quadfix.analysis as analysis

    monkeypatch.setattr(analysis, guard, lambda *_a: off)
    assert any(run_regression(name, s) for s in RUN_SEEDS)


@pytest.mark.parametrize(
    "guard, off",
    [
        ("_refuse_outside_effect", None),
        ("_optional_conditions", []),
        ("_refuse_own_constants", None),
    ],
)
def test_falsification_extras_unseen(fuzzkit, monkeypatch, guard, off):
    from fuzzkit.regress import run_regression

    import quadfix.analysis as analysis

    monkeypatch.setattr(analysis, guard, lambda *_a: off)
    assert any(run_regression("rewritten_extras", s) for s in EXTRA_SEEDS)


def test_falsification_nested_defs_collapsed(fuzzkit, monkeypatch):
    # The bug test_regression_mutate_keeps_nested_defs_distinct fixed, put back:
    # every def takes the function's new name.
    from fuzzkit.regress import run_regression

    import quadfix.air as air

    real = air.render

    def collapsed(src, node, rename, flip):
        defs = air._function_def_names(SimpleNamespace(root_node=node))
        return real(src, node, {**rename, **dict.fromkeys(defs, rename[None])}, flip)

    monkeypatch.setattr(air, "render", collapsed)
    assert run_regression("nested_defs", 0).startswith("mutation changed")


def test_falsification_foreign_suffix_analyzed(fuzzkit, monkeypatch):
    # The bug test_regression_non_python_file_exits_2 fixed, inverted: case.Go is read.
    from fuzzkit.regress import run_regression

    import quadfix.analysis as analysis

    monkeypatch.setattr(analysis, "is_python_name", lambda path: True)
    assert run_regression("foreign_suffix", 0) == "case.Go: rc=0, expected refusal"


def test_falsification_python_name_refused(fuzzkit, monkeypatch):
    # Over-correction: an extensionless script refused.
    from fuzzkit.regress import run_regression

    import quadfix.analysis as analysis

    monkeypatch.setattr(analysis, "is_python_name", lambda path: False)
    assert run_regression("foreign_suffix", 1) == "case: rc=2, expected analysis"


def test_falsification_queue_back_pop(fuzzkit, monkeypatch):
    # The bug test_regression_queue_back_pop_is_not_a_front_op fixed, inverted.
    from fuzzkit.regress import run_regression

    _rewrite_text(monkeypatch, "popleft()", "pop()")
    assert run_regression("queue_list", 1).startswith("queue_list rewrite changed")


def test_falsification_membership_guard_dropped(fuzzkit, monkeypatch):
    # an unguarded set raises on unhashable items
    from fuzzkit.regress import run_regression

    _rewrite_text(monkeypatch, " if type(", " if True or type(")
    problems = [run_regression("list_membership", s) for s in CONTROL_SEEDS]
    assert any(p and p.startswith("list_membership rewrite changed") for p in problems)


def test_falsification_membership_facts_dropped(fuzzkit, monkeypatch):
    # the bug found while writing the rewrite: the mutation check took `n = b`
    # for an int without the guard checking b, so f(l, l) grew l unseen
    from fuzzkit.regress import run_regression

    import quadfix.mechanical as mechanical

    real = mechanical._MembershipScan
    monkeypatch.setattr(real, "_require_int", lambda self, node: self.int_facts(node) is not None)
    problems = [run_regression("list_membership", s) for s in range(400)]
    assert any(p and p.startswith("list_membership rewrite changed") for p in problems)


def test_falsification_prefix_sums_guard_dropped(fuzzkit, monkeypatch):
    # running float sums round differently
    from fuzzkit.regress import run_regression

    _rewrite_text(monkeypatch, " if type(", " if True or type(")
    problems = [run_regression("prefix_sums", s) for s in CONTROL_SEEDS]
    assert any(p and p.startswith("prefix_sums rewrite changed") for p in problems)


def test_falsification_prefix_sums_bounds_dropped(fuzzkit, monkeypatch):
    # every bound taken as inside the list: `a[: i - 1]` at i = 0 is `a[:-1]`
    from fuzzkit.regress import run_regression

    import quadfix.mechanical as mechanical

    monkeypatch.setattr(mechanical._MembershipScan, "_range_of", lambda *_args: ((0, 0), (0, 0)))
    problems = [run_regression("prefix_sums", s) for s in CONTROL_SEEDS]
    assert any(p and p.startswith("prefix_sums rewrite changed") for p in problems)


def test_falsification_window_width_unchecked(fuzzkit, monkeypatch):
    # k below the guard's least: `a[i - k + 1 : i + 1]` at k = -1 is empty, not a difference
    from fuzzkit.regress import run_regression

    import quadfix.mechanical as mechanical

    monkeypatch.setattr(mechanical, "_width_check", lambda *_args: "True")
    problems = [run_regression("window_sums", s) for s in CONTROL_SEEDS]
    assert any(p and p.startswith("prefix_sums rewrite changed") for p in problems)


def test_falsification_window_stale_index(fuzzkit, monkeypatch):
    # an index read after its loop taken as the current one
    from fuzzkit.regress import run_regression

    import quadfix.mechanical as mechanical

    scan = mechanical._MembershipScan
    monkeypatch.setattr(scan, "_loops_over", lambda self, n: acl.ts_text(n) in self.bindings)
    problems = [run_regression("window_sums", s) for s in range(1000)]
    assert any(p and p.startswith("prefix_sums rewrite changed") for p in problems)


def test_falsification_slice_always_constant(fuzzkit, monkeypatch):
    from fuzzkit.regress import run_regression

    import quadfix.air as air

    monkeypatch.setattr(air, "slice_is_constant", lambda node: True)
    assert "reported fixed-size" in run_regression("slice_bounds", 0)


def test_falsification_refill_amortized(fuzzkit, monkeypatch):
    from fuzzkit.regress import run_regression

    import quadfix.air as air

    monkeypatch.setattr(air, "extract_air", lambda src: argparse.Namespace(bound="O(n)"))
    assert run_regression("amortized_refill", 1).startswith("refilled container amortized")


def test_falsification_helper_cost_dropped(fuzzkit, monkeypatch):
    from fuzzkit.regress import run_regression

    import quadfix.air as air

    monkeypatch.setattr(air, "extract_air", lambda src: argparse.Namespace(bound="O(n)"))
    failures = [run_regression("helper_cost", s) for s in CONTROL_SEEDS]
    assert any(f and f.startswith("nested helper cost wrong") for f in failures)


def test_falsification_concat_copies_dropped(fuzzkit, monkeypatch):
    from fuzzkit.regress import run_regression

    import quadfix.air as air

    monkeypatch.setattr(air, "extract_air", lambda src: argparse.Namespace(bound="O(n)"))
    failures = [run_regression("concat_copies", s) for s in CONTROL_SEEDS]
    assert any(f and f.startswith("concatenation cost wrong") for f in failures)


def test_falsification_while_scan_dropped(fuzzkit, monkeypatch):
    from fuzzkit.regress import run_regression

    import quadfix.air as air

    monkeypatch.setattr(air, "extract_air", lambda src: argparse.Namespace(bound="O(n)"))
    failures = [run_regression("while_scan", s) for s in CONTROL_SEEDS]
    assert any(f and f.startswith("while condition cost wrong") for f in failures)


def test_falsification_spacing_drops_advice(fuzzkit, monkeypatch):
    from fuzzkit.regress import run_regression

    import quadfix.analysis as analysis

    real = analysis.analyze_program

    def spacing_blind(path, src, opts):
        # advice vanishes when the call is spelled with a gap
        report = real(path, src, opts)
        if any(gap in src for gap in (" (", "\t(", "( ", ",)")):
            for fn in report["functions"]:
                fn["hints"] = []
        return report

    monkeypatch.setattr(analysis, "analyze_program", spacing_blind)
    assert "advice" in run_regression("spaced_aggregate", 0)


@pytest.mark.skipif(sys.platform == "win32", reason="symlinks need privileges on Windows")
def test_falsification_glob_follows_links(fuzzkit, monkeypatch):
    # The bug test_regression_recursive_glob_skips_symlinked_dirs fixed, inverted.
    from fuzzkit.regress import run_regression

    import quadfix.paths as paths

    real = paths._entries

    class Followed:
        # a symlinked directory reads as a directory, as glob.glob sees it
        def __init__(self, entry):
            self.name, self.path, self._entry = entry.name, entry.path, entry

        def is_dir(self, follow_symlinks=True):
            return self._entry.is_dir()

    def following(base):
        if base.count(f"{os.sep}link") >= LINK_DEPTH:  # cap the cycles
            return real(base)
        return [Followed(e) for e in real(base)]

    monkeypatch.setattr(paths, "_entries", following)
    problems = [run_regression("glob_symlink", s) for s in FALSIFY_SEEDS]
    assert all(p and "glob" in p for p in problems), problems


def test_falsification_silent_scanner(fuzzkit, monkeypatch):
    from fuzzkit import regress

    monkeypatch.setattr(
        regress, "_load_scanner", lambda: argparse.Namespace(scan_file=lambda p: [])
    )
    problems = [regress.run_regression("scan_except_scope", s) for s in FALSIFY_SEEDS]
    assert any(p and p.startswith("scanner:") for p in problems), problems


def test_falsification_scanner_credits_body_targets(fuzzkit, monkeypatch):
    # The old bug: comprehension targets credited from the whole statement, body included.
    from fuzzkit import regress

    scanner = regress._load_scanner()
    whole = lambda stmts: {  # comprehension targets anywhere in the block, bodies included
        n.id
        for st in stmts
        for c in ast.walk(st)
        if isinstance(c, ast.comprehension)
        for n in ast.walk(c.target)
        if isinstance(n, ast.Name)
    }
    real_walk = scanner._walk_exec

    def walk_crediting_body(stmts, defined, path, findings):
        monkeypatch.setattr(scanner, "_local_targets", lambda units: whole(stmts))
        real_walk(stmts, defined, path, findings)

    monkeypatch.setattr(scanner, "_walk_exec", walk_crediting_body)
    problems = [regress.run_regression("scan_head_shadow", s) for s in FALSIFY_SEEDS]
    assert any(p and p.startswith("scanner:") for p in problems), problems


def test_adversarial_ratchet_passing_crash(fuzzkit, monkeypatch, tmp_path):
    # The pre-fix ratchet read a crash as "no findings" and exited 0.
    from fuzzkit import regress

    fake = tmp_path / "always_ok.sh"
    fake.write_text("exit 0\n", encoding="utf-8")
    monkeypatch.setattr(regress, "RATCHET", fake)
    problem = regress.run_regression("ratchet_crash", 0)
    assert problem is not None and "crash" in problem


def test_mutate_reproducible_from_seed(fuzz, tmp_path, capsys):
    args = ["mutate", "--iterations", "60", "--seed", "7", "--crash-dir", str(tmp_path)]
    assert fuzz.main(args) == 0
    first = capsys.readouterr().out.splitlines()[:2]
    assert fuzz.main(args) == 0
    assert capsys.readouterr().out.splitlines()[:2] == first
    assert "seed=7" in first[0]


def test_replay_regress_case(fuzz, tmp_path, capsys):
    case = tmp_path / "regress-queue_list__0123456789ab.json"
    case.write_text(json.dumps({"mutator": "queue_list", "case_seed": 1}), encoding="utf-8")
    assert fuzz.main(["--replay", str(case)]) == 0
    assert "no failure reproduced" in capsys.readouterr().out


def test_replay_reports_an_oracle_violation(fuzz, tmp_path, monkeypatch, capsys):
    _rewrite_text(monkeypatch, "popleft()", "pop()")
    case = tmp_path / "regress-queue_list__0123456789ab.json"
    case.write_text(json.dumps({"mutator": "queue_list", "case_seed": 1}), encoding="utf-8")
    assert fuzz.main(["--replay", str(case)]) == 1
    assert "oracle violation" in capsys.readouterr().out


def test_adversarial_unknown_replay_target(fuzz, tmp_path):
    case = tmp_path / "nonsense__0123456789ab.bin"
    case.write_bytes(b"")
    assert fuzz.main(["--replay", str(case)]) == 2


@pytest.mark.parametrize("argv", [["nosuch"], ["mutate", "--kinds", "analyze,nope"]])
def test_adversarial_unknown_suite_or_kind(fuzz, argv):
    with pytest.raises(SystemExit) as exc:
        fuzz.main(argv)
    assert exc.value.code == 2


@pytest.mark.parametrize(
    "argv",
    [
        ["mutate", "--kinds", ""],  # IndexError
        ["mutate", "--iterations", "-5"],  # 0 cases, exit 0
        ["mutate", "--time-budget", "-1"],  # 0 cases, exit 0
        ["mutate", "--time-budget", "nan"],  # no limit
    ],
)
def test_regression_empty_campaign_is_a_usage_error(fuzz, argv):
    with pytest.raises(SystemExit) as exc:
        fuzz.main(argv)
    assert exc.value.code == 2


def test_regression_repeated_suite_runs_once(fuzz, capsys, monkeypatch):
    # The second one's mkdir raised FileExistsError.
    monkeypatch.setitem(fuzz.SUITES, "paths", lambda _workdir, _args: [])
    assert fuzz.main(["paths", "paths"]) == 0
    assert capsys.readouterr().out.count("[paths]") == 1


@pytest.mark.parametrize(
    ("name", "text"),
    [
        ("regress-queue_list__0.json", "x"),
        ("regress-queue_list__0.json", "[]"),
        ("regress-nosuch__0.json", '{"mutator": "nosuch", "case_seed": 1}'),
        ("analyze__0.py", None),  # no such file
    ],
)
def test_regression_unreadable_replay_file(fuzz, tmp_path, name, text):
    case = tmp_path / name
    if text is not None:
        case.write_text(text, encoding="utf-8")
    assert fuzz.main(["--replay", str(case)]) == 2


def test_regression_replay_reports_a_slow_case(fuzz, tmp_path, monkeypatch, capsys):
    # A case saved as slow replayed as "no failure reproduced", exit 0.
    import fuzzkit.campaign as campaign

    case = tmp_path / "analyze__0.py"
    case.write_text("x = 1\n", encoding="utf-8")
    assert fuzz.main(["--replay", str(case)]) == 0  # control
    monkeypatch.setattr(campaign, "SLOW_SECONDS", -1.0)
    assert fuzz.main(["--replay", str(case)]) == 1
    assert "slow" in capsys.readouterr().out


def _wrong_field(monkeypatch, field, value):
    # Break every report: `field` of each function entry is `value`.
    import quadfix.analysis as analysis

    real = analysis.analyze_program

    def broken(*args, **kwargs):
        report = real(*args, **kwargs)
        for fn in report["functions"]:
            fn[field] = value
        return report

    monkeypatch.setattr(analysis, "analyze_program", broken)


def test_regression_one_defect_is_one_finding(fuzz, tmp_path, monkeypatch):
    # Keyed by function name: one finding per function, 132 of them in 250 cases.
    from fuzzkit.campaign import fuzz_mutate

    _wrong_field(monkeypatch, "line", 0)
    opts = argparse.Namespace(
        seed=3, kinds="analyze", iterations=30, time_budget=0, crash_dir=str(tmp_path / "crashes")
    )
    assert len(fuzz_mutate(tmp_path, opts)) == 1


def test_regression_two_defects_have_two_keys(fuzzkit):
    # Same function name, same key: the second defect was dropped.
    from fuzzkit.campaign import problem_key
    from fuzzkit.mutators import _check_function

    entry = {"name": "f", "line": 1, "estimated_bound": "O(n)", "nested_loop_bound": "O(n)"}
    assert _check_function(entry, 2) is None  # control
    bad_line = _check_function({**entry, "line": 9}, 2)
    bad_bound = _check_function({**entry, "estimated_bound": "?"}, 2)
    assert problem_key(bad_line) != problem_key(bad_bound)
    assert problem_key(bad_line) == problem_key(_check_function({**entry, "line": 7}, 2))


def test_regression_mechanical_cases_have_edits(fuzzkit, tmp_path, monkeypatch):
    # Library sources have next to none: 2 of 1500 cases reached the compile oracle.
    import random

    import fuzzkit.campaign as campaign
    import fuzzkit.mutators as mutators

    applied = []
    real = mutators.apply_edits
    monkeypatch.setattr(mutators, "apply_edits", lambda *a: applied.append(a) or real(*a))
    built = campaign._Campaign(random.Random(1), tmp_path)
    for _ in range(100):
        assert built.build(campaign.MECHANICAL).run() is None
    assert len(applied) >= 3


@pytest.mark.parametrize("error", [MemoryError, RecursionError])
def test_regression_parser_overflow_is_not_a_finding(fuzzkit, monkeypatch, error):
    # CPython's compile() gives up on deep nesting: a limit of the oracle, not of quadfix.
    import fuzzkit.mutators as mutators

    def overflow(*_args):
        raise error

    assert mutators._compiles("x = 1\n")  # control
    monkeypatch.setattr(mutators, "compile", overflow, raising=False)
    assert not mutators._compiles("x = 1\n")


def test_default_crash_dir_outside_repo(fuzz):
    # AGENTS.md rule 14: no artifacts in the source dir.
    assert not fuzz.DEFAULT_CRASH_DIR.resolve().is_relative_to(TOOLS.parent)


def test_analyze_oracle_rejects_out_of_range_line(fuzzkit):
    from fuzzkit.mutators import check_report

    report = {"file": "p.py", "functions": [{"name": "f", "line": 99}]}
    assert "outside" in check_report(report, "def f():\n    pass\n")


def test_analyze_suite_clean(fuzzkit, tmp_path):
    from fuzzkit.fixed import fuzz_analyze

    assert fuzz_analyze(tmp_path, argparse.Namespace(deep=50_000)) == []


@pytest.mark.skipif(sys.platform == "win32", reason="symlinks need privileges on Windows")
def test_paths_suite_clean(fuzzkit, tmp_path):
    from fuzzkit.fixed import fuzz_paths

    assert fuzz_paths(tmp_path, argparse.Namespace()) == []


# -- apply_edits: one join, not a buffer copy per edit -------------------------

EDIT_SEEDS = range(30)
EDIT_TEXTS = ("", "x", "é", "abc")


def _edit(start, end, text):
    from types import SimpleNamespace

    return SimpleNamespace(start=start, end=end, text=text, pattern="t")


def _apply_back_to_front(src, edits):
    # Reference: splice each edit into the whole buffer, last start first; an insert
    # goes in after the replacement that starts there.
    data = src.encode("utf-8", errors="surrogatepass")
    for e in sorted(edits, key=lambda e: (e.start, e.end), reverse=True):
        data = data[: e.start] + e.text.encode() + data[e.end :]
    return data.decode("utf-8", errors="surrogatepass")


def _random_edits(rng, size):
    # Non-overlapping ranges, zero-width inserts included, shuffled; ties at one offset allowed.
    cuts = sorted(rng.randrange(size + 1) for _ in range(rng.randrange(8)))
    spans = [
        (cuts[i], cuts[i] if rng.random() < 0.4 else cuts[i + 1]) for i in range(len(cuts) - 1)
    ]
    edits = [_edit(a, b, rng.choice(EDIT_TEXTS)) for a, b in spans]
    rng.shuffle(edits)
    return edits


@pytest.mark.parametrize("seed", EDIT_SEEDS)
def test_apply_edits_matches_back_to_front(fuzzkit, seed):
    import random

    from fuzzkit.mutators import apply_edits

    rng = random.Random(seed)
    src = "".join(rng.choice("ab\n") for _ in range(rng.randrange(20)))
    edits = _random_edits(rng, len(src))
    # control: the reference agrees with itself
    assert _apply_back_to_front(src, edits) == _apply_back_to_front(src, list(edits))
    assert apply_edits(src, edits) == _apply_back_to_front(src, edits)


def test_apply_edits_tied_inserts_keep_order(fuzzkit):
    # Adversarial: two inserts at one offset; the later edit lands first.
    from fuzzkit.mutators import apply_edits

    assert apply_edits("ab", [_edit(1, 1, "X"), _edit(1, 1, "Y")]) == "aYXb"
    assert apply_edits("", []) == ""


@pytest.mark.parametrize("pad", [0, 3])  # below and above FEW_EDITS
def test_regression_apply_edits_keeps_insert_before_replace(fuzzkit, pad):
    # The replacement overwrote the text inserted at its start: "aRb..." without the I.
    from fuzzkit.mutators import _check_edit_ranges, apply_edits

    insert, replaced = _edit(1, 1, "I"), _edit(1, 2, "R")
    padding = [_edit(5 + i, 5 + i, "_") for i in range(pad)]
    want = "aIRcde" + "".join("_" + ch for ch in "fgh"[:pad]) + "fgh"[pad:]
    for pair in ([insert, replaced], [replaced, insert]):
        assert _check_edit_ranges(pair + padding, len("abcdefgh")) is None
        assert apply_edits("abcdefgh", pair + padding) == want


def test_falsification_edit_ranges_still_overlap(fuzzkit):
    from fuzzkit.mutators import _check_edit_ranges

    assert "overlaps" in _check_edit_ranges([_edit(1, 3, "a"), _edit(2, 2, "b")], 5)


def test_regression_apply_edits_linear_in_edits(fuzzkit):
    # The per-edit buffer copy took 39 s here, over the test timeout.
    from fuzzkit.mutators import apply_edits

    n = 400_000
    src = "ab" * n
    edits = [_edit(2 * i, 2 * i + 1, "c") for i in range(n)]
    assert apply_edits(src, edits) == "cb" * n
