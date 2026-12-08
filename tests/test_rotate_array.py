"""Tests for the rotate_array problem: the list rotated right by k places."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "rotate_array"
NAN = acl.NAN
SOURCE = (
    "def rotate(a, k):\n"
    "    n = len(a)\n"
    "    if not n:\n"
    "        return []\n"
    "    out = list(a)\n"
    "    for _ in range(k % n):\n"
    "        last = out[n - 1]\n"
    "        for i in range(n - 1, 0, -1):\n"
    "            out[i] = out[i - 1]\n"
    "        out[0] = last\n"
    "    return out\n"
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
    return acl.oracle_rotate_array(*[list(a) if isinstance(a, list) else a for a in args])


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
    assert oracle([1, 2, 3, 4, 5, 6, 7], 3) == [5, 6, 7, 1, 2, 3, 4]
    assert oracle([1, 2, 3], -1) == [2, 3, 1]  # negative k rotates left
    assert oracle([1, 2], 3) == [2, 1]  # k wraps
    assert oracle([], 5) == []
    assert oracle([1, 2, 3], 0) == [1, 2, 3]


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "args",
    [
        ([], 3),
        ([1], 5),
        ([1, 2], 0),
        ([1, 2], 2),
        ([1, 2], 3),
        ([1, 2, 3], -4),
        ([1, 1, 2], 1),
        (["a", None, 2.5], 1),
        ([1, 2, 3], True),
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
        args = ([1, 2, 3], 1)
        before = [list(a) if isinstance(a, list) else a for a in args]
        lib(name)(*args)
        assert list(args) == before, name


# -- falsification: each decoy is kept for a minimal counterexample ----------
@pytest.mark.parametrize(
    "decoy, args",
    [
        ("rotate_reverse_order_decoy", ([1, 2, 3], 1)),
        ("rotate_no_modulo_decoy", ([1, 2], 3)),
    ],
)
def test_decoys_fail_on_their_counterexample(decoy, args):
    assert acl.run_safe(lib(decoy), args) != ("ok", oracle(*args))


# -- adversarial: shapes where the tricky step decides -----------------------
@pytest.mark.parametrize("n", [2, 3, 10, 65])
def test_adversarial_shapes(n):
    for args in [
        (s, k)
        for s in ([0] * n, list(range(n)), list(range(n, 0, -1)))
        for k in (0, 1, n - 1, n, n + 1, -1)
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
    for args in [([1, 2, 3, 4, 5, 6, 7], 3), ([1, 2], 3), ([], 1)]:
        assert ns["rotate"](*[list(a) if isinstance(a, list) else a for a in args]) == oracle(*args)


def test_replacement_is_faster_on_a_long_input():
    args = (list(range(1500)), 750)
    slow, fast = lib("rotate_shift_loop"), lib("rotate_three_reverses")
    t0 = time.perf_counter()
    expected = slow(*[list(a) if isinstance(a, list) else a for a in args])
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*[list(a) if isinstance(a, list) else a for a in args])
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
