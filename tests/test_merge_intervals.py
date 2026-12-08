"""Tests for the merge_intervals problem: closed intervals fused where they share a point."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "merge_intervals"
NAN = acl.NAN
SOURCE = (
    "def merge(iv):\n"
    "    out = [[x[0], x[1]] for x in iv]\n"
    "    fused = True\n"
    "    while fused:\n"
    "        fused = False\n"
    "        for i in range(len(out)):\n"
    "            for j in range(i + 1, len(out)):\n"
    "                if out[i][0] <= out[j][1] and out[j][0] <= out[i][1]:\n"
    "                    out[i] = [min(out[i][0], out[j][0]), max(out[i][1], out[j][1])]\n"
    "                    del out[j]\n"
    "                    fused = True\n"
    "                    break\n"
    "            if fused:\n"
    "                break\n"
    "    return sorted(out)\n"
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


def oracle(*args):
    return acl.oracle_merge_intervals(*[list(a) if isinstance(a, list) else a for a in args])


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
    assert oracle([[1, 3], [2, 6], [8, 10], [15, 18]]) == [[1, 6], [8, 10], [15, 18]]
    assert oracle([[1, 4], [4, 5]]) == [[1, 5]]  # touching fuses
    assert oracle([]) == []
    assert oracle([[1, 5], [2, 3]]) == [[1, 5]]  # contained
    assert oracle([[5, 6], [1, 2], [2, 5]]) == [[1, 6]]  # unsorted, a chain


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "args",
    [
        ([],),
        ([[1, 1]],),
        ([[1, 1], [1, 1]],),
        ([[1, 2], [2, 3]],),
        ([[3, 4], [1, 2]],),
        ([[1, 5], [2, 3]],),
        ([[2, 3], [1, 5]],),
        ([[-3, -1], [-2, 2]],),
        ([[0, 2**70], [2**70, 2**71]],),
    ],
)
def test_edge_cases_match_oracle(args):
    expected = oracle(*args)
    assert oracle(*args) == expected  # control
    for name in impls(False):
        got = acl.run_safe(lib(name), args)
        assert got == ("ok", expected), (name, args)


def test_replacements_do_not_mutate_the_input():
    for name in impls(False):
        args = ([[3, 4], [1, 3]],)
        before = [list(a) if isinstance(a, list) else a for a in args]
        lib(name)(*args)
        assert list(args) == before, name


# -- falsification: each decoy is kept for a minimal counterexample ----------
@pytest.mark.parametrize(
    "decoy, args",
    [
        ("intervals_open_decoy", ([[1, 2], [2, 3]],)),
        ("intervals_last_end_decoy", ([[1, 5], [2, 3]],)),
    ],
)
def test_decoys_fail_on_their_counterexample(decoy, args):
    assert acl.run_safe(lib(decoy), args) != ("ok", oracle(*args))


# -- adversarial: shapes where the tricky step decides -----------------------
@pytest.mark.parametrize("n", [2, 3, 10, 65])
def test_adversarial_shapes(n):
    for args in [
        ([[2 * i, 2 * i + 1] for i in range(n)],),
        ([[2 * i, 2 * i + 1] for i in range(n, 0, -1)],),
        ([[i, i + 1] for i in range(n)],),
        ([[0, n]] + [[i, i] for i in range(n)],),
    ]:
        expected = oracle(*args)
        for name in impls(False):
            assert acl.run_safe(lib(name), args) == ("ok", expected), (name, n)


# -- wiring: --run identifies it, measures it, rewrites it --------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"].startswith("library ")
    assert out.exists()
    ns = {}
    exec(compile(out.read_text(), "fast.py", "exec"), ns)
    for args in [([[1, 3], [2, 6], [8, 10]],), ([],), ([[1, 4], [4, 5]],)]:
        assert ns["merge"](*[list(a) if isinstance(a, list) else a for a in args]) == oracle(*args)


def test_replacement_is_faster_on_a_long_input():
    args = ([[2 * i, 2 * i + 1] for i in range(300, 0, -1)],)
    slow, fast = lib("intervals_pairwise"), lib("intervals_sort_scan")
    t0 = time.perf_counter()
    expected = slow(*[list(a) if isinstance(a, list) else a for a in args])
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*[list(a) if isinstance(a, list) else a for a in args])
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
