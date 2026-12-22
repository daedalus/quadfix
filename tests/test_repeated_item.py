"""Tests for repeated_item: a hash set replaces the `x in seen` list."""

from __future__ import annotations

import argparse
import random

import pytest

import quadfix.acl as acl

SPEC = "repeated_item"
NAN = acl.NAN
LONG = 40  # past the length up to which the replacement scans a list
SURFACES = {
    "seen": (
        "def f(rows):\n    seen = []\n    for r in rows:\n        if r in seen:\n"
        "            return True\n        seen.append(r)\n    return False\n"
    ),
    "prefix": (
        "def f(rows):\n    for i in range(len(rows)):\n        if rows[i] in rows[:i]:\n"
        "            return True\n    return False\n"
    ),
    "count": "def f(rows):\n    return any(rows.count(r) > 1 for r in rows)\n",
}


def reference(a):
    """Compare every pair by hand: the same object, or equal."""
    items = list(a)
    for j, y in enumerate(items):
        for x in items[:j]:
            if x is y or x == y:
                return True
    return False


def lib(name):
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)
    return acl.load(src, f"test:{name}")


def impls(decoy):
    return [n for n, s, d, _src in acl.LIBRARY_SOURCES if s == SPEC and d == decoy]


def analyzed(tmp_path, src, *flags):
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
    ns = {}
    exec(out.read_text(), ns)  # noqa: S102
    return report, ns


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
    ([1], False),
    ([1, 2, 1], True),
    ([3, 3, 3], True),  # all equal
    ([-1, 1], False),
    ([1, True], True),  # 1 == True
    ([NAN, NAN], True),  # one NaN object: `in` finds it by identity
    ([float("nan"), float("nan")], False),  # two NaN objects are never equal
    ([[0], [1]], False),  # unhashable
    ([[0], 1, [0]], True),
    ([{1}, frozenset({1})], True),  # a set equals a frozenset
    ("abca", True),
]


@pytest.mark.parametrize("a, want", HAND)
@pytest.mark.parametrize("pad", [0, LONG])
def test_values_by_hand(a, want, pad):
    items = [f"pad{i}" for i in range(pad)] + list(a)  # padded: the hashed path
    assert reference(items) is want
    assert acl.SPECS[SPEC].oracle(items) is want
    for name in impls(False):
        assert lib(name)(items) is want, name


# -- falsification: minimal counterexamples ----------------------------------
def test_decoys_fail_on_their_counterexamples():
    assert reference([NAN, NAN]) is True
    assert lib("repeated_item_nan_decoy")([NAN, NAN]) is False
    assert reference([[0]]) is False
    with pytest.raises(TypeError):
        lib("repeated_item_set_decoy")([[0]])


def test_the_spec_reaches_the_hashed_path():
    # the replacement scans short lists, so a bug past the cutoff needs long cases
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == "repeated_item_hashed")
    for good, bad in (("add(x)", "add(repr(x))"), ("list(seen)", "[]")):
        assert good in src
        broken = acl.load(src.replace(good, bad), "broken")
        assert acl.SPECS[SPEC].verify(broken)[0] is not None, bad


# -- adversarial: where hashing and list membership could part ----------------
def test_adversarial_mixtures():
    rng = random.Random(7)
    pool = [NAN, float("nan"), 0, 0.0, -0.0, True, 1, "1", (1,), [1], {1}, frozenset({1}), None]
    fast, slow = lib("repeated_item_hashed"), lib("repeated_item_seen")
    found = set()
    for _ in range(400):
        items = [("pad", i) for i in range(rng.randint(0, LONG))]
        for x in rng.sample(pool, rng.randint(0, 4)):
            items.insert(rng.randint(0, len(items)), x)
        want = reference(items)
        assert slow(items) is want  # control
        assert fast(items) is want, items
        assert fast(iter(items)) is want, items  # an iterator is read only once
        found.add(want)
    assert found == {True, False}


def test_class_with_eq_and_no_hash():
    class Row:
        def __init__(self, v):
            self.v = v

        def __eq__(self, other):
            return self.v == other.v

    rows = [Row(i) for i in range(LONG)]
    assert lib("repeated_item_hashed")(rows) is False
    assert lib("repeated_item_hashed")([*rows, Row(3)]) is True


# -- growth: the list scan hides in C, so on the clock -------------------------
def test_growth_slow_quadratic_fast_linear():
    spec = acl.SPECS[SPEC]
    slow = acl.time_growth(lib("repeated_item_seen"), spec.worst, [500, 1000, 2000])
    fast = acl.time_growth(lib("repeated_item_hashed"), spec.worst, [500, 1000, 2000])
    assert slow["slope"] > 1.5, slow
    assert fast["slope"] < 1.5, fast


# -- wiring: the surface forms are identified and rewritten --------------------
@pytest.mark.parametrize("src", SURFACES.values(), ids=SURFACES)
def test_identified_and_rewritten(tmp_path, src):
    report, ns = analyzed(tmp_path, src)
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library repeated_item_hashed"
    (row,) = report["rewrites"]
    assert row["applied"], row
    for a, want in HAND:
        if isinstance(a, list):
            assert ns["f"](a) is want
            assert ns["f"](list(range(100, 100 + LONG)) + a) is want


def test_all_distinct_is_the_negated_match(tmp_path):
    src = SURFACES["seen"].replace("True", "0").replace("False", "True").replace("0", "False")
    report, ns = analyzed(tmp_path, src)
    assert report["functions"][0]["dynamic"]["identified_as"] == f"{SPEC}[negated]"
    assert report["rewrites"][0]["applied"]
    assert ns["f"]([1, 2]) is True and ns["f"]([NAN, NAN]) is False


def test_pairwise_scan_is_still_duplicate(tmp_path):
    # == only: a shared NaN object is no repeat there
    src = (
        "def f(a):\n    for i in range(len(a)):\n        for j in range(i):\n"
        "            if a[i] == a[j]:\n                return True\n    return False\n"
    )
    report, ns = analyzed(tmp_path, src)
    assert report["functions"][0]["dynamic"]["identified_as"] == "duplicate"
    assert ns["f"]([NAN, NAN]) is False


def test_repeated_attribute(tmp_path):
    src = SURFACES["seen"].replace("r in seen", "r.id in seen").replace("(r)", "(r.id)")
    report, ns = analyzed(tmp_path, src)
    assert report["functions"][0]["dynamic"]["columns"] == {"rows": "id"}
    assert report["rewrites"][0]["applied"]
    for ids in ([1, 2, 3], [1, 2, 1], [NAN, NAN], list(range(LONG)), [*range(LONG), 5]):
        assert ns["f"]([argparse.Namespace(id=i) for i in ids]) is reference(ids)
