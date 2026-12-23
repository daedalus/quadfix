"""Tests for the unique_intersection problem: distinct items of a that are also in b, in order."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "unique_intersection"
NAN = acl.NAN
# the nested loops as a user writes them: `==` alone never matches a shared NaN object
SOURCE_NESTED_EQ = (
    "def group_intersection(A, B):\n"
    "    D = []\n"
    "    for a in A:\n"
    "        for b in B:\n"
    "            if a == b:\n"
    "                if a not in D:\n"
    "                    D.append(a)\n"
    "    return D\n"
)
SOURCE_NESTED = SOURCE_NESTED_EQ.replace("if a == b:", "if a is b or a == b:")
SOURCE_MEMBERSHIP = (
    "def group_intersection(A, B):\n"
    "    D = []\n"
    "    for a in A:\n"
    "        if a in B and a not in D:\n"
    "            D.append(a)\n"
    "    return D\n"
)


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


# -- oracle by hand, from the definition (Rule 27) ---------------------------
def test_oracle_values_by_hand():
    oracle = acl.oracle_unique_intersection
    assert oracle([3, 1, 3, 2], [2, 3]) == [3, 2]  # first appearance in a, no repeats
    assert oracle([1, 0], [0, 1]) == [1, 0]  # order of a, not of b
    assert oracle([1, 2], []) == []
    assert oracle([], [1]) == []
    assert oracle([True, 1, 2], [1]) == [True]  # 1 == True: one item, first spelling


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
        ([-1, -2, -1], [-1, -1]),
    ],
)
def test_edge_cases_match_oracle(args):
    expected = acl.oracle_unique_intersection(*acl.copy_args(args))
    for name in impls(False):
        assert acl.run_safe(lib(name), args) == ("ok", expected), name


def test_regression_unique_intersection_keeps_generator_input():
    # the unhashable fallback rereads a: a one-shot iterator must be listed first
    def gen():
        yield 1
        yield [2]
        yield 1
        yield 3

    guarded = lib("unique_intersection_guarded")
    assert guarded(gen(), [[2], 1]) == [1, [2]]
    assert guarded(gen(), iter([[2], 1])) == [1, [2]]  # b listed too


# -- falsification: each decoy is kept for a minimal counterexample ------------
def test_decoys_fail_on_their_counterexample():
    oracle = acl.oracle_unique_intersection
    # hashing only: an unhashable item in b raises
    assert acl.run_safe(lib("unique_intersection_hash_decoy"), ([], [[0]])) == (
        "raise",
        "TypeError",
    )
    # set intersection keeps no order: a = [1, 0] comes back as [0, 1]
    assert lib("unique_intersection_inter_decoy")([1, 0], [0, 1]) != oracle([1, 0], [0, 1])
    # filtering without removing repeats: [0, 0] against [0]
    assert lib("unique_intersection_repeats_decoy")([0, 0], [0]) != oracle([0, 0], [0])


# -- wiring: --run identifies it, times it, rewrites it -------------------------
@pytest.mark.parametrize("source", [SOURCE_NESTED, SOURCE_MEMBERSHIP], ids=["nested", "membership"])
def test_run_identifies_and_rewrites(tmp_path, source):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", source, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "synthesized by CEGIS"  # the set_filter sketch
    assert "set(" in out.read_text()


def test_regression_rewrite_survives_parameter_named_like_a_local(tmp_path):
    # the replacement binds locals: parameters called `_members` or `_seen` must not clash
    src = SOURCE_MEMBERSHIP.replace("A", "_seen").replace("B", "_members")
    out = tmp_path / "fast.py"
    acl.analyze_program("t.py", src, opts(rewrite=str(out)))
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["group_intersection"]([3, [0], 3, 1], [[0], 3]) == [3, [0]]
    assert ns["group_intersection"]([1, 2, 1], [1, 3]) == [1]


def test_replacement_is_the_guarded_set_version():
    acl._REPLACEMENTS.pop(SPEC, None)
    assert acl.replacement_for(SPEC)[1] == "synthesized by CEGIS"  # the set_filter sketch


def test_nested_equality_spelling_is_not_rewritten(tmp_path):
    # adversarial: `a == b` alone ignores identity, so a shared NaN is dropped; the set
    # version would keep it. A rewrite that changes behaviour is withheld, not applied.
    assert SOURCE_NESTED_EQ.count("is b") == 0
    ns: dict = {}
    exec(compile(SOURCE_NESTED_EQ, "<src>", "exec"), ns)  # noqa: S102
    assert ns["group_intersection"]([NAN], [NAN]) == []
    assert lib("unique_intersection_guarded")([NAN], [NAN]) == [NAN]
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE_NESTED_EQ, opts(rewrite=str(out)))
    assert report["functions"][0]["dynamic"]["identified_as"] != SPEC
    assert not out.exists()


# -- --prove: a second symbolic list ---------------------------------------------
def test_prove_covers_the_second_list():
    pytest.importorskip("z3")
    domain = acl.SPECS[SPEC].proof_domain
    scan = lib("unique_intersection_nested")
    assert acl.prove_equivalent(scan, scan, domain, 3).status == "proved"  # control

    wrong = acl.load(
        "def wrong(xs, ys):\n"
        "    out = []\n"
        "    for x in xs:\n"
        "        if x in ys[:-1] and x not in out:\n"
        "            out.append(x)\n"
        "    return out\n",
        "test:wrong",
    )
    proof = acl.prove_equivalent(scan, wrong, domain, 3)
    assert proof.status == "counterexample"
    xs, ys = proof.counterexample
    assert acl.run_safe(scan, (list(xs), list(ys))) != acl.run_safe(wrong, (list(xs), list(ys)))


def test_prove_reports_hashing_unsupported_not_proved():
    pytest.importorskip("z3")
    domain = acl.SPECS[SPEC].proof_domain
    scan = lib("unique_intersection_nested")
    proof = acl.prove_equivalent(scan, lib("unique_intersection_guarded"), domain, 3)
    assert proof.status == "unsupported" and "hashing" in proof.reason
