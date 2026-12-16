"""Tests for weighted_window_sum: sum((j + 1) * a[i + j]) for every window of size k."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "weighted_window_sum"
SURFACE = (
    "def wma(a, k):\n"
    "    out = []\n"
    "    for i in range(len(a) - k + 1):\n"
    "        out.append(sum((j + 1) * a[i + j] for j in range(k)))\n"
    "    return out\n"
)


def reference(a, k):
    """Weight by weight over zipped slices, independent of the oracle (Rule 27)."""
    return [sum(w * x for w, x in enumerate(a[i : i + k], 1)) for i in range(len(a) - k + 1)]


def lib(name):
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)
    return acl.load(src, f"test:{name}")


def impls(decoy):
    return [n for n, s, d, _src in acl.LIBRARY_SOURCES if s == SPEC and d == decoy]


# -- control first: the oracle against itself must pass (Rule 19) -----------
def test_control_the_oracle_passes_its_own_spec():
    cex, checked = acl.SPECS[SPEC].verify(acl.SPECS[SPEC].oracle)
    assert cex is None and checked >= 1


def test_library_passes_and_decoys_fail():
    assert impls(False) and impls(True)
    for name in impls(False):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is None, name
    for name in impls(True):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is not None, name


HAND = [
    ([], 1, []),
    ([5], 1, [5]),
    ([5], 2, []),
    ([1, 2, 3], 2, [5, 8]),
    ([1, 2, 3, 4], 3, [14, 20]),
    ([-1, 0, 1], 3, [2]),
    ([True, True], 2, [3]),
]


@pytest.mark.parametrize("a, k, want", HAND)
def test_values_by_hand(a, k, want):
    assert acl.SPECS[SPEC].oracle(a, k) == want
    assert lib("wwsum_running")(a, k) == want


# -- falsification: minimal counterexample ----------------------------------
def test_decoy_fails_on_its_counterexample():
    assert lib("wwsum_stale_decoy")([1, 0], 1) == [1, 1]
    assert reference([1, 0], 1) == [1, 0]


# -- adversarial: floats keep the oracle's rounding; k = 0; long input ------
@pytest.mark.parametrize(
    "a, k",
    [([1e16, 0.1, -1e16, 0.7, 3], 2), ([1, 2], 0), (list(range(-100, 100)), 50)],
)
def test_adversarial_inputs(a, k):
    assert lib("wwsum_running")(a, k) == reference(a, k)


def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    opts = argparse.Namespace(
        function=None,
        run=True,
        rewrite=str(out),
        input_gen=None,
        sizes=[50, 100, 200],
        time_sizes=[250, 500, 1000],
        budget=3_000_000,
    )
    report = acl.analyze_program("t.py", SURFACE, opts)
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library wwsum_running"
    ns = {}
    exec(out.read_text(), ns)
    assert ns["wma"]([1, 2, 3], 2) == [5, 8]
