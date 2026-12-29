"""Tests for duplicate on unhashable items: flat list rows are hashed as tuples."""

from __future__ import annotations

import argparse
import random

import pytest

import quadfix.acl as acl

SPEC = "duplicate"
FAST = "dup_guarded"
NAN = acl.NAN
LONG = 40  # past the length up to which the replacement keeps the pairwise scan


class Rows(list):
    """A list subclass that can be hashed, though it equals an unhashable list."""

    def __hash__(self):
        return 7


class Anything:
    """Equal to everything, and hashable."""

    def __eq__(self, other):
        return True

    def __hash__(self):
        return 7


class Never(list):
    """A list equal to nothing."""

    __hash__ = None

    def __eq__(self, other):
        return False

    def __ne__(self, other):
        return True


class Meter:
    """A cell that counts the comparisons made with it."""

    calls = 0

    def __init__(self, v):
        self.v = v

    def __eq__(self, other):
        Meter.calls += 1
        return self.v == other.v

    def __hash__(self):
        return hash(self.v)


def reference(a):
    """Compare every pair by hand with ==."""
    for j, y in enumerate(a):
        for x in a[:j]:
            if x == y:
                return True
    return False


def lib(name):
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)
    return acl.load(src, f"test:{name}")


def impls(decoy):
    return [n for n, s, d, _src in acl.LIBRARY_SOURCES if s == SPEC and d == decoy]


def padding(n):
    return [[i, "pad"] for i in range(n)]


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
    ([], False),
    ([[1, 2]], False),
    ([[1, 2], [3, 4], [1, 2]], True),
    ([[], []], True),
    ([[-1], [1]], False),
    ([[1], [1, 1]], False),
    ([[1, 2], (1, 2)], False),  # a list never equals a tuple
    ([(1, 2), [3], (1, 2)], True),
    ([[(1, 2)], [[1, 2]]], False),  # nor does it inside a row
    ([[1], [True]], True),  # 1 == True
    ([[0.0], [-0.0]], True),
    ([[NAN], [NAN]], True),  # list == finds the one NaN object by identity
    ([[float("nan")], [float("nan")]], False),  # two NaN objects
    ([NAN, [1], NAN], False),  # but NaN itself equals nothing
    ([[[1]], [[1]]], True),  # nested lists
    ([[[1]], [[2]]], False),
    ([1, [1], "1", None], False),  # mixed hashable and unhashable
    ([1, [1], True], True),
    ([{1}, [1], frozenset({1})], True),  # a set equals a frozenset
    ([[1], Rows([1])], True),  # a hashable item equal to an unhashable one
    ([Rows([1]), [1]], True),
    ([[1], Anything()], True),
    ([Never([1]), Never([1])], False),
    ([[Rows([1])], [[1]]], True),  # the same, inside a row
]


@pytest.mark.parametrize("a, want", HAND)
@pytest.mark.parametrize("pad", [0, LONG])
def test_values_by_hand(a, want, pad):
    items = padding(pad) + a  # padded: the hashed path
    assert reference(items) is want
    assert acl.SPECS[SPEC].oracle(items) is want
    for name in impls(False):
        assert lib(name)(items) is want, name


# -- falsification: minimal counterexample -----------------------------------
def test_the_row_decoy_fails_on_its_counterexample():
    assert reference([[0], (0,)]) is False
    assert lib("dup_rows_tuple_decoy")([[0], (0,)]) is True


def test_the_spec_reaches_the_row_path():
    # short lists keep the pairwise scan, so a bug past the cutoff needs long cases
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == FAST)
    for good, bad in (("tuple(x), row_keys", "tuple(x), seen"), ("tuple(x), row", "len(x), row")):
        assert good in src
        broken = acl.load(src.replace(good, bad), "broken")
        assert acl.SPECS[SPEC].verify(broken)[0] is not None, bad


# -- adversarial: where hashing a row and == on lists could part --------------
def test_adversarial_mixtures():
    rng = random.Random(11)
    nan = float("nan")
    cells = [0, 1, True, 0.0, -0.0, NAN, nan, "1", None, (1,), (NAN,), [1], Rows([1]), {1}]
    fast, slow = lib(FAST), lib("dup_pairs")
    found = {True: 0, False: 0}
    for _ in range(1500):
        items = padding(rng.randint(0, LONG))
        for _ in range(rng.randint(0, 4)):
            row = [rng.choice(cells) for _ in range(rng.randint(0, 2))]
            x = rng.choice([row, tuple(row), Rows(row), rng.choice(cells)])
            items.insert(rng.randint(0, len(items)), x)
        want = reference(items)
        assert slow(items) is want  # control
        assert fast(items) is want, items
        found[want] += 1
    assert min(found.values()) >= 100, found


def test_input_is_not_changed():
    a = padding(LONG) + [[1, 2], (1, 2)]
    before = [type(x)(x) for x in a]
    assert lib(FAST)(a) is False
    assert a == before and [type(x) for x in a] == [type(x) for x in before]


def test_one_shot_iterator_of_rows_still_raises():
    # the first pass eats the iterator: a second one must not answer from the rest
    with pytest.raises(TypeError):
        lib("dup_pairs")(iter([[1], [1]]))  # control
    with pytest.raises(TypeError):
        lib(FAST)(iter([[1], [1]]))


# -- wiring: a pairwise scan is rewritten to the row path ----------------------
@pytest.mark.parametrize("param", ["rows", "key", "group", "plain"])
def test_identified_and_rewritten(tmp_path, param):
    # a parameter named like a local of the replacement would be overwritten
    src = (
        "def f(rows):\n    for i in range(len(rows)):\n        for j in range(i + 1, len(rows)):\n"
        "            if rows[i] == rows[j]:\n                return True\n    return False\n"
    ).replace("rows", param)
    path, out = tmp_path / "t.py", tmp_path / "fast.py"
    path.write_text(src)
    opts = argparse.Namespace(
        function=None,
        run=True,
        rewrite=str(out),
        input_gen=None,
        sizes=[50, 100, 200],
        time_sizes=[250, 500, 1000],
        budget=3_000_000,
    )
    report = acl.analyze_program(str(path), src, opts)
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == f"library {FAST}"
    assert report["rewrites"][0]["applied"]
    ns = {}
    exec(out.read_text(), ns)  # noqa: S102
    for a, want in HAND:
        assert ns["f"](padding(LONG) + a) is want


# -- growth ------------------------------------------------------------------
def test_rows_are_compared_a_linear_number_of_times():
    n = 400
    rows = [[Meter(i), 0] for i in range(n)]
    calls = {}
    for name in ("dup_pairs", FAST):
        Meter.calls = 0
        assert lib(name)(rows) is False
        calls[name] = Meter.calls
    assert calls["dup_pairs"] >= n * (n - 1) // 2  # control: every pair
    assert calls[FAST] <= n


def test_wide_rows_keep_the_pairwise_scan():
    # hashing reads every cell; == on two rows usually stops at the first
    hashed = []

    class Cell(Meter):
        def __hash__(self):
            hashed.append(self.v)
            return super().__hash__()

    wide = [[Cell(i)] + [0] * 5 * LONG for i in range(LONG)]
    assert lib(FAST)(wide) is False
    assert hashed == []
