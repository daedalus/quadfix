"""Tests for remove_occurrences: multiset difference, not set difference."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "remove_occurrences"
NAN = acl.NAN
SOURCE = (
    "def resolve(available, consumed):\n"
    "    left = list(available)\n"
    "    for x in consumed:\n"
    "        for i, y in enumerate(left):\n"
    "            if y is x or y == x:\n"
    "                left.pop(i)\n"
    "                break\n"
    "    return left\n"
)


def reference(a, b):
    """One occurrence removed per consumed item, by list membership."""
    out = list(a)
    for x in b:
        for i, y in enumerate(out):
            if y is x or y == x:
                out.pop(i)
                break
    return out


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
    return acl.SPECS[SPEC].oracle(*fresh(args))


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
    ([], [], []),
    ([], [1], []),
    ([1], [], [1]),
    ([1, 2, 3], [2], [1, 3]),
    ([1, 1, 2], [1], [1, 2]),  # one occurrence, not all
    ([1, 2, 1], [1, 1], [2]),  # the second 1 too
    ([1, 2], [1, 1], [2]),  # surplus request ignored
    ([1, 2], [3], [1, 2]),  # absent request ignored
    ([1, 2, 3], [3, 1], [2]),  # requests matched in b's order
    ([1, True, 2], [1], [True, 2]),  # 1 == True: the first match goes
    ([0, 0.0, False], [0, 0], [False]),
    ([NAN, NAN, 1], [NAN], [NAN, 1]),  # shared NaN object matched by identity
    ([[0], 1, [0]], [[0]], [1, [0]]),  # unhashable
    (["a", "b", "a"], ["a"], ["b", "a"]),
]


@pytest.mark.parametrize("a, b, want", HAND)
def test_values_by_hand(a, b, want):
    assert acl.SPECS[SPEC].oracle(list(a), list(b)) == want
    assert reference(a, b) == want
    for name in impls(False):
        assert lib(name)(list(a), list(b)) == want, name


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "args",
    [
        ([], []),
        ([5], [5]),
        ([5, 5, 5], [5]),
        ([5, 5, 5], [5, 5, 5]),
        ([5, 5, 5], [6]),
        ([True, 1.0, 2], [1]),
        ([NAN, NAN, float("nan")], [NAN]),
        ([[0], 1, [0]], [[0]]),
        ([[0], 1], [[0], [0]]),
        ([[0], 1], [2]),
        ([1, 2], [[0], 1]),
        ([-1, -2], [-2]),
    ],
)
def test_edge_cases_match_oracle(args):
    expected = oracle(*args)
    for name in impls(False):
        assert acl.run_safe(lib(name), fresh(args)) == ("ok", expected), name


def test_regression_remove_occurrences_keeps_generator_input():
    # the unhashable fallback rereads a and b: one-shot iterators must be listed
    def gen_a():
        yield 1
        yield [2]
        yield 3

    def gen_b():
        yield 2
        yield [2]

    for name in impls(False):
        assert lib(name)(gen_a(), gen_b()) == [1, 3], name


def test_replacements_do_not_mutate_the_input():
    for name in impls(False):
        a, b = [1, 2, 1], [1]
        lib(name)(a, b)
        assert a == [1, 2, 1] and b == [1], name


# -- falsification: each decoy is kept for a minimal counterexample ----------
@pytest.mark.parametrize(
    "decoy, args",
    [
        ("remove_occurrences_set_decoy", ([1, 1, 2], [1])),
        ("remove_occurrences_once_decoy", ([1, 1, 2], [1, 1])),
    ],
)
def test_decoys_fail_on_their_counterexample(decoy, args):
    assert acl.run_safe(lib(decoy), fresh(args)) != ("ok", oracle(*args))


# -- adversarial: shapes where multiplicity and order decide -----------------
@pytest.mark.parametrize("n", [2, 3, 10, 65])
def test_adversarial_shapes(n):
    for a, b in [
        ([0] * n, [0] * n),
        (list(range(n)), list(range(n - 1, -1, -1))),
        ([i % 3 for i in range(n)], [0] * n),
        (list(range(n)), [n] * n),
    ]:
        expected = oracle(a, b)
        for name in impls(False):
            assert acl.run_safe(lib(name), fresh((a, b))) == ("ok", expected), name


# -- growth: the scan is quadratic, the count pass is linear -----------------
def test_growth_slow_quadratic_fast_linear():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("remove_occurrences_scan"), spec, [50, 100, 200])
    fast = acl.measure_growth(lib("remove_occurrences_count"), spec, [50, 100, 200])
    assert slow.slope > 1.5, slow
    assert fast.slope < 1.5, fast


# -- wiring: --run identifies it, measures it, rewrites it --------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library remove_occurrences_count"
    assert out.exists()
    ns: dict = {}
    exec(compile(out.read_text(), "fast.py", "exec"), ns)  # noqa: S102
    for a, b, want in HAND:
        if all(isinstance(x, (int, str)) for x in (*a, *b)):
            assert ns["resolve"](list(a), list(b)) == want


# -- --prove: a second symbolic list -----------------------------------------
def test_prove_covers_the_second_list():
    pytest.importorskip("z3")
    domain = acl.SPECS[SPEC].proof_domain
    slow = lib("remove_occurrences_scan")
    assert acl.prove_equivalent(slow, slow, domain, 3).status == "proved"  # control

    wrong = acl.load("def wrong(a, b):\n    return [x for x in a if x not in b]\n", "test:wrong")
    proof = acl.prove_equivalent(slow, wrong, domain, 3)
    assert proof.status == "counterexample"
    a, b = proof.counterexample
    assert acl.run_safe(slow, (list(a), list(b))) != acl.run_safe(wrong, (list(a), list(b)))


def test_prove_reports_hashing_unsupported_not_proved():
    pytest.importorskip("z3")
    domain = acl.SPECS[SPEC].proof_domain
    proof = acl.prove_equivalent(
        lib("remove_occurrences_scan"), lib("remove_occurrences_count"), domain, 3
    )
    assert proof.status == "unsupported" and "hashing" in proof.reason
