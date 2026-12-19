"""Tests for the filter_notin problem: a list filtered by membership in another list."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "filter_notin"
NAN = acl.NAN
SOURCE = "def keep_new(items, seen):\n    return [x for x in items if x not in seen]\n"


def lib(name):
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)
    return acl.load(src, f"test:{name}")


def impls(decoy):
    return [n for n, s, d, _src in acl.LIBRARY_SOURCES if s == SPEC and d == decoy]


def opts(**kw):
    base = dict(
        function=None,
        run=True,
        rewrite=None,
        input_gen=None,
        sizes=[50, 100, 200],
        time_sizes=[500, 1000, 2000, 4000],
        budget=3_000_000,
    )
    base.update(kw)
    return argparse.Namespace(**base)


# -- control first: the oracle against itself must pass (Rule 19) -----------
def test_oracle_passes_its_own_spec():
    cex, checked = acl.SPECS[SPEC].verify(acl.SPECS[SPEC].oracle)
    assert cex is None and checked >= 1


def test_library_passes_and_decoys_fail():
    assert impls(False) and impls(True)
    for name in impls(False):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is None, name
    for name in impls(True):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is not None, name


# -- oracle by hand, from the definition -------------------------------------
def test_oracle_values_by_hand():
    assert acl.oracle_filter_notin([3, 1, 3, 2], [1]) == [3, 3, 2]  # order and repeats kept
    assert acl.oracle_filter_notin([1, 2], []) == [1, 2]
    assert acl.oracle_filter_notin([], [1]) == []
    assert acl.oracle_filter_notin([True, 2], [1]) == [2]  # 1 == True


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "args",
    [
        ([], []),
        ([1], [1]),
        ([5, 5, 5], [5]),
        ([5, 5, 5], [6]),
        ([True, 1.0, 2], [1]),
        ([NAN, NAN, float("nan")], [NAN]),  # shared NaN object matches by identity only
        ([[0], 1, [0]], [[0]]),  # unhashable items in both lists
        ([[0], 1], [2]),  # unhashable only in a
        ([1, 2], [[0], 1]),  # unhashable only in b
        ([-1, -2], [-2]),
    ],
)
def test_edge_cases_match_oracle(args):
    expected = acl.oracle_filter_notin(*acl.copy_args(args))
    for name in impls(False):
        assert acl.run_safe(lib(name), args) == ("ok", expected), name


def test_regression_filter_notin_keeps_generator_input():
    # the unhashable fallback rereads a: a one-shot iterator must be listed first
    def gen():
        yield 1
        yield [2]
        yield 3

    for name in impls(False):
        assert lib(name)(gen(), [[2]]) == [1, 3], name
    assert lib("filter_notin_guarded")(gen(), iter([[2]])) == [1, 3]  # b listed too


# -- falsification: each decoy is kept for a minimal counterexample ------------
def test_decoys_fail_on_their_counterexample():
    assert acl.run_safe(lib("filter_notin_hash_decoy"), ([], [[0]])) == ("raise", "TypeError")
    # set difference drops order and repeats
    assert lib("filter_notin_diff_decoy")([3, 1, 3], [2]) != acl.oracle_filter_notin([3, 1, 3], [2])


# -- wiring: --run identifies it, times it, rewrites it -------------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "synthesized by CEGIS"  # the set_filter sketch
    assert "set(" in out.read_text()


def test_regression_rewrite_survives_parameter_named_like_a_local(tmp_path):
    # the replacement binds a local set: a parameter called `seen` or `members` must not clash
    src = SOURCE.replace("seen", "_members")
    out = tmp_path / "fast.py"
    acl.analyze_program("t.py", src, opts(rewrite=str(out)))
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["keep_new"]([[0], 1, 2], [2]) == [[0], 1]
    assert ns["keep_new"]([1, 2, 3], [2]) == [1, 3]


def test_replacement_is_the_guarded_set_version():
    acl._REPLACEMENTS.pop(SPEC, None)
    assert acl.replacement_for(SPEC)[1] == "synthesized by CEGIS"  # the set_filter sketch


# -- --prove: a second symbolic list ---------------------------------------------
def test_prove_covers_the_second_list():
    pytest.importorskip("z3")
    domain = acl.SPECS[SPEC].proof_domain
    scan = lib("filter_notin_scan")
    assert acl.prove_equivalent(scan, scan, domain, 3).status == "proved"  # control

    wrong = acl.load(
        "def wrong(xs, ys):\n    return [x for x in xs if x not in ys[:-1]]\n", "test:wrong"
    )
    proof = acl.prove_equivalent(scan, wrong, domain, 3)
    assert proof.status == "counterexample"
    xs, ys = proof.counterexample
    assert acl.run_safe(scan, (list(xs), list(ys))) != acl.run_safe(wrong, (list(xs), list(ys)))


def test_prove_reports_hashing_unsupported_not_proved():
    pytest.importorskip("z3")
    domain = acl.SPECS[SPEC].proof_domain
    proof = acl.prove_equivalent(lib("filter_notin_scan"), lib("filter_notin_guarded"), domain, 3)
    assert proof.status == "unsupported" and "hashing" in proof.reason
