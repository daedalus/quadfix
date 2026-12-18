"""Tests for the partition_labels problem: sizes of the most pieces with no character in two pieces."""

from __future__ import annotations

import argparse
import sys
import time

import pytest

import quadfix.acl as acl

TIME_REPEATS = 5

SPEC = "partition_labels"
NAN = acl.NAN
SOURCE = (
    "def pieces(text):\n"
    "    sizes = []\n"
    "    start = end = 0\n"
    "    for i in range(len(text)):\n"
    "        end = max(end, text.rindex(text[i]))\n"
    "        if i == end:\n"
    "            sizes.append(end - start + 1)\n"
    "            start = i + 1\n"
    "    return sizes\n"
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


def fresh(args):
    return [list(a) if isinstance(a, list) else a for a in args]


def oracle(*args):
    return acl.oracle_partition_labels(*fresh(args))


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
    assert oracle("ababcbacadefegdehijhklij") == [9, 7, 8]
    assert oracle("abac") == [3, 1]
    assert oracle("") == []
    assert oracle("a") == [1]
    assert oracle("abc") == [1, 1, 1]
    assert oracle("abba") == [4]


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "args",
    [
        ("",),
        ("a",),
        ("aa",),
        ("ab",),
        ("aba",),
        ("abcabc",),
        ("\u00e9e",),
        ("a b a",),
    ],
)
def test_edge_cases_match_oracle(args):
    expected = oracle(*args)
    assert oracle(*args) == expected  # control
    for name in impls(False):
        got = acl.run_safe(lib(name), fresh(args))
        assert got == ("ok", expected), (name, args)


def test_replacements_do_not_mutate_the_input():
    for name in impls(False):
        args = ("abac",)
        before = fresh(args)
        lib(name)(*fresh(args))
        assert list(args) == before, name


# -- falsification: each decoy is kept for a minimal counterexample ----------
@pytest.mark.parametrize(
    "decoy, args",
    [
        ("partition_labels_first_decoy", ("aa",)),
    ],
)
def test_decoys_fail_on_their_counterexample(decoy, args):
    assert acl.run_safe(lib(decoy), fresh(args)) != ("ok", oracle(*args))


# -- adversarial: shapes where the tricky step decides -----------------------
@pytest.mark.parametrize("n", [2, 3, 10, 65])
def test_adversarial_shapes(n):
    for args in [
        ("ab" * n,),
        ("".join(chr(0x4E00 + i) for i in range(n)),),
        ("a" + "b" * n + "a",),
        ("".join(c + c for c in "abcdefghij"[: n % 10 + 1]),),
    ]:
        expected = oracle(*args)
        for name in impls(False):
            assert acl.run_safe(lib(name), fresh(args)) == ("ok", expected), (name, n, args)


@pytest.mark.parametrize("n", [acl.PARTITION_CUTOFF, acl.PARTITION_CUTOFF + 700])
def test_long_strings_past_the_cutoff(n):
    # the table path runs from the cutoff: few distinct characters, then many
    for args in [
        ("ab" * (n // 2),),
        ("".join(chr(0x4E00 + i % 300) for i in range(n)),),
        ("".join(chr(0x4E00 + i) for i in range(n)),),
        ("a" + "b" * n + "a",),
    ]:
        assert acl.run_safe(lib("partition_labels_last"), args) == ("ok", oracle(*args))


# -- wiring: --run identifies it, measures it, rewrites it --------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program(
        "t.py", SOURCE, opts(rewrite=str(out), time_sizes=[250, 500, 1000])
    )
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library partition_labels_last"
    assert out.exists()
    ns = {}
    exec(compile(out.read_text(), "fast.py", "exec"), ns)
    for args in [
        ("abac",),
        ("",),
        ("ababcbacadefegdehijhklij",),
    ]:
        assert ns["pieces"](*fresh(args)) == oracle(*args)


def test_replacement_is_faster_on_a_long_input():
    if sys.gettrace() is not None:
        pytest.skip("timing under a tracer (coverage) is meaningless")
    args = ("".join(chr(0x4E00 + i) for i in range(20000)),)
    slow, fast = lib("partition_labels_rindex"), lib("partition_labels_last")
    assert fast(*fresh(args)) == slow(*fresh(args))
    # interleaved min of TIME_REPEATS: one sample each lost to a runner hiccup on CI 3.13
    t_slow = t_fast = float("inf")
    for _ in range(TIME_REPEATS):
        t0 = time.perf_counter()
        slow(*fresh(args))
        t_slow = min(t_slow, time.perf_counter() - t0)
        t0 = time.perf_counter()
        fast(*fresh(args))
        t_fast = min(t_fast, time.perf_counter() - t0)
    assert t_fast < t_slow
