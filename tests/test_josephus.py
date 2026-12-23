"""Tests for josephus: last survivor when every k-th person is eliminated."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl
from quadfix.growth import growth_label, measure_growth

SPEC = "josephus"
SOURCE_POP = (
    "def winner(n, k):\n"
    "    circle = list(range(1, n + 1))\n"
    "    i = 0\n"
    "    while len(circle) > 1:\n"
    "        i = (i + k - 1) % len(circle)\n"
    "        circle.pop(i)\n"
    "    return circle[0]\n"
)
SOURCE_RECUR = (
    "def winner(n, k):\n"
    "    j = 1\n"
    "    for m in range(2, n + 1):\n"
    "        j = (j + k - 1) % m + 1\n"
    "    return j\n"
)
SOURCE_RECURSIVE = (
    "def winner(n, k):\n"
    "    if n == 1:\n"
    "        return 1\n"
    "    return (winner(n - 1, k) + k - 1) % n + 1\n"
)
SURFACE = {"pop": SOURCE_POP, "recur": SOURCE_RECUR, "recursive": SOURCE_RECURSIVE}


def lib(name):
    src = next(s for n, _s, _d, s in acl.LIBRARY_SOURCES if n == name)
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
        time_sizes=[2000, 4000, 8000, 16000],
        budget=3_000_000,
    )
    base.update(kw)
    return argparse.Namespace(**base)


def namespace_of(source):
    namespace = {}
    exec(compile(source, "t.py", "exec"), namespace)  # noqa: S102
    return namespace


def test_oracle_passes_its_own_spec():
    cex, checked = acl.SPECS[SPEC].verify(acl.SPECS[SPEC].oracle)
    assert cex is None and checked >= 1


def test_library_passes_and_decoys_fail():
    assert impls(False) and impls(True)
    for name in impls(False):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is None, name
    for name in impls(True):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is not None, name


@pytest.mark.parametrize(
    "n, k, expected",
    [
        (1, 1, 1),
        (2, 1, 2),
        (2, 2, 1),
        (5, 2, 3),
        (7, 3, 4),
        (10, 2, 5),
        (3, 5, 1),  # k wraps around the circle
        (4, 3, 1),
        (6, 1, 6),
        (8, 4, 6),
    ],
)
def test_oracle_values_by_hand(n, k, expected):
    assert acl.oracle_josephus(n, k) == expected


@pytest.mark.parametrize(
    "n, k, expected",
    [
        (1, 7, 1),
        (2, 1, 2),
        (3, 1, 3),
        (3, 100, 2),
    ],
)
def test_edge_cases(n, k, expected):
    for name in impls(False):
        assert acl.run_safe(lib(name), (n, k)) == ("ok", expected), (name, n, k)


def test_decoy_fails_on_its_counterexample():
    # off-by-one: (J + k) % m instead of (J + k - 1) % m; (2, 1) gives 1, not 2
    assert lib("josephus_off_by_one_decoy")(2, 1) == 1
    assert acl.oracle_josephus(2, 1) == 2


@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    fn = next(f for f in report["functions"] if f["name"] == "winner")
    assert fn["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_pop_simulation_to_the_recurrence(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE_POP, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library josephus_recurrence"
    namespace = namespace_of(out.read_text())
    assert namespace["winner"](7, 3) == 4
    assert namespace["winner"](5, 2) == 3
    assert namespace["winner"](1, 9) == 1


def test_growth_slow_quadratic_fast_linear():
    spec = acl.SPECS[SPEC]
    # pop's memmove outweighs its fixed cost only from a few thousand items on
    timed = acl.time_growth(lib("josephus_pop"), spec.worst, [4000, 8000, 16000, 32000])
    assert growth_label(timed["slope"]) == "~n^2"
    fast = measure_growth(lib("josephus_recurrence"), spec, [50, 100, 200, 400])
    assert fast.label == "~n"


def test_regression_preferred_impl_wins_a_measured_tie():
    # Both measure ~n at ranking sizes (pop's memmove hides in C); pop can edge ahead.
    from quadfix.analysis import _pick_ranked

    pop = (0.98, 0, "josephus_pop", SOURCE_POP)
    rec = (1.0, 0, "josephus_recurrence", SOURCE_RECUR)
    assert _pick_ranked([pop, pop]) == pop  # control: no preference, plain minimum
    assert _pick_ranked([pop, rec]) == rec


def test_regression_preference_never_beats_a_clear_slope():
    # Falsification: a preferred impl clearly steeper than the best does not win.
    from quadfix.analysis import SLOPE_MARGIN, _pick_ranked

    rec = (1.0 + SLOPE_MARGIN, 0, "josephus_recurrence", SOURCE_RECUR)
    pop = (1.0, 0, "josephus_pop", SOURCE_POP)
    assert _pick_ranked([pop, rec]) == pop


def test_regression_only_real_impls_are_preferred():
    # Adversarial: a decoy or unknown name marked `prefer` would be ranked as a fix.
    from quadfix.library import PREFERRED_IMPLS

    real = {n for n, _s, decoy, _src in acl.LIBRARY_SOURCES if not decoy}
    assert "josephus_recurrence" in PREFERRED_IMPLS
    assert PREFERRED_IMPLS.issubset(real)
