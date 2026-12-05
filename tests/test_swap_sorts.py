"""Tests for XOR-swap matching and the swap-based sorts in the counting_sort library."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "counting_sort"
SORTS = [
    "csort_quadratic",
    "csort_bubble_xor",
    "csort_bubble_temp",
    "csort_selection_xor",
    "csort_insertion_swap",
]

BUBBLE_XOR = """
def bubble(a):
    for i in range(len(a)):
        for j in range(len(a) - 1 - i):
            if a[j] > a[j + 1]:
                a[j] ^= a[j + 1]
                a[j + 1] ^= a[j]
                a[j] ^= a[j + 1]
    return a
"""
# no `m != i` guard: a[i] ^= a[i] zeroes the element
SELECTION_ALIAS = """
def selection(a):
    a = list(a)
    for i in range(len(a)):
        m = i
        for j in range(i + 1, len(a)):
            if a[j] < a[m]:
                m = j
        a[i] ^= a[m]
        a[m] ^= a[i]
        a[i] ^= a[m]
    return a
"""
TRANSPOSE = """
def transpose(m):
    for i in range(len(m)):
        for j in range(i):
            m[i][j], m[j][i] = m[j][i], m[i][j]
    return m
"""
REVERSE = """
def reverse(a):
    i, j = 0, len(a) - 1
    while i < j:
        a[i], a[j] = a[j], a[i]
        i += 1
        j -= 1
    return a
"""
HEAP_SIFT = """
def sift(a, n):
    heap = []
    for i in range(n):
        j = i
        while j and a[j] < a[(j - 1) // 2]:
            a[j], a[(j - 1) // 2] = a[(j - 1) // 2], a[j]
            j = (j - 1) // 2
        heap.append(a[j])
    return heap
"""
XOR_ONLY = "def f(x, y):\n    x ^= y\n    y ^= x\n    x ^= y\n    return x, y\n"
TEMP_SWAP = """
def insertion(a):
    for i in range(1, len(a)):
        j = i
        while j > 0 and a[j - 1] > a[j]:
            t = a[j]
            a[j] = a[j - 1]
            a[j - 1] = t
            j -= 1
    return a
"""
NOT_A_SWAP = "def f(x, y):\n    x ^= y\n    y ^= y\n    x ^= y\n    return x, y\n"


def lib(name):
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)
    return acl.load(src, f"test:{name}")


def hints(src):
    return acl.extract_air(src).hints


def sort_hints(src):
    return [h for h in hints(src) if "comparison sort" in h]


def xor_hints(src):
    return [h for h in hints(src) if "XOR swap" in h]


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


@pytest.mark.parametrize("name", SORTS)
def test_swap_sorts_pass_the_spec(name):
    assert acl.SPECS[SPEC].verify(lib(name))[0] is None


@pytest.mark.parametrize("name", SORTS[1:])
def test_swap_sorts_are_quadratic(name):
    assert acl.extract_air(next(s for n, _p, _d, s in acl.LIBRARY_SOURCES if n == name)).bound == (
        "O(n^2)"
    )


# -- matching: XOR swap and the three swap forms ------------------------------
def test_xor_swap_is_matched_with_its_operands():
    found = xor_hints(XOR_ONLY)
    assert len(found) == 1 and "`x, y = y, x`" in found[0] and found[0].startswith("line 2:")


def test_xor_swap_matches_on_array_elements():
    assert "`a[j], a[j+1] = a[j+1], a[j]`" in xor_hints(BUBBLE_XOR)[0]


@pytest.mark.parametrize("src", [BUBBLE_XOR, TEMP_SWAP])
def test_sort_hint_for_swap_forms(src):
    found = sort_hints(src)
    assert len(found) == 1 and "`sorted(a)`" in found[0]


def test_sort_hint_for_tuple_swap_in_library():
    src = next(s for n, _p, _d, s in acl.LIBRARY_SOURCES if n == "csort_insertion_swap")
    assert len(sort_hints(src)) == 1


# -- falsification: look-alikes are not sorts or swaps ------------------------
def test_xor_chain_that_is_not_a_swap_is_ignored():
    assert xor_hints(NOT_A_SWAP) == []


@pytest.mark.parametrize("src", [TRANSPOSE, REVERSE, HEAP_SIFT, XOR_ONLY])
def test_swaps_that_are_not_sorts_get_no_sort_hint(src):
    assert sort_hints(src) == []


def test_a_single_loop_swap_is_not_a_quadratic_sort():
    single = "def f(a):\n    for i in range(len(a) - 1):\n        if a[i] > a[i + 1]:\n            a[i], a[i + 1] = a[i + 1], a[i]\n    return a\n"
    assert sort_hints(single) == []


# -- adversarial: the unguarded XOR swap is not a sort, and --run says so ------
def test_regression_xor_alias_selection_sort_is_not_rewritten(tmp_path):
    cex = acl.SPECS[SPEC].verify(acl.load(SELECTION_ALIAS, "test:alias"))[0]
    assert cex is not None and 0 in cex.actual[1]  # an element was zeroed
    report = acl.analyze_program("alias.py", SELECTION_ALIAS, opts(rewrite=str(tmp_path / "o.py")))
    fn = next(f for f in report["functions"] if f["name"] == "selection")
    assert fn["dynamic"]["identified_as"] is None
    assert report["rewrites"] == []


def test_run_identifies_xor_bubble_sort_and_rewrites_it(tmp_path):
    report = acl.analyze_program("bubble.py", BUBBLE_XOR, opts(rewrite=str(tmp_path / "o.py")))
    fn = next(f for f in report["functions"] if f["name"] == "bubble")
    assert fn["dynamic"]["identified_as"] == SPEC
    assert any(r["spec"] == SPEC for r in report["rewrites"])


def test_xor_swap_on_non_ints_is_not_a_sort():
    fn = acl.load(BUBBLE_XOR, "test:bubble")
    assert acl.SPECS[SPEC].verify(fn)[0] is None  # ints: a sort
    assert acl.run_safe(fn, ([1.5, 0.5],)) == ("raise", "TypeError")


# -- temporary-variable swap ----------------------------------------------------
def temp_hints(src):
    return [h for h in hints(src) if "through a temporary" in h]


def test_temp_swap_is_matched_with_its_operands():
    found = temp_hints("def f(x, y):\n    t = x\n    x = y\n    y = t\n    return x, y\n")
    assert len(found) == 1 and "`x, y = y, x`" in found[0] and found[0].startswith("line 2:")


def test_temp_swap_matches_on_array_elements():
    assert "`a[j], a[j-1] = a[j-1], a[j]`" in temp_hints(TEMP_SWAP)[0]


def test_regression_temp_swap_lookalikes_are_ignored():
    # t = x; x = y; y = x is a copy, not a swap; t = x; y = x; x = t reads the wrong names
    assert temp_hints("def f(x, y):\n    t = x\n    x = y\n    y = x\n    return x, y\n") == []
    assert temp_hints("def f(x, y):\n    t = x\n    y = x\n    x = t\n    return x, y\n") == []
    assert temp_hints(NOT_A_SWAP) == []
