"""Tests for order_rows: stable multi-key ordering of dict rows, NULLs last."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "order_rows"
SOURCE = (
    "def order(rows, keys):\n"
    "    out = list(rows)\n"
    "    n = len(out)\n"
    "    for i in range(n):\n"
    "        for j in range(n - 1 - i):\n"
    "            a, b = out[j], out[j + 1]\n"
    "            swap = False\n"
    "            for column, descending in keys:\n"
    "                va, vb = a.get(column), b.get(column)\n"
    "                if va is None and vb is None:\n"
    "                    continue\n"
    "                if va is None:\n"
    "                    swap = True\n"
    "                    break\n"
    "                if vb is None:\n"
    "                    swap = False\n"
    "                    break\n"
    "                if isinstance(va, bool):\n"
    "                    va = int(va)\n"
    "                if isinstance(vb, bool):\n"
    "                    vb = int(vb)\n"
    "                if va != vb:\n"
    "                    swap = (va > vb) if not descending else (va < vb)\n"
    "                    break\n"
    "            if swap:\n"
    "                out[j], out[j + 1] = out[j + 1], out[j]\n"
    "    return out\n"
)


def reference(rows, keys):
    """Insertion sort over the key order, independent of the library's
    sorted-based form."""

    def before(a, b):
        for column, descending in keys:
            va, vb = a.get(column), b.get(column)
            if va is None and vb is None:
                continue
            if va is None:
                return False
            if vb is None:
                return True
            if isinstance(va, bool):
                va = int(va)
            if isinstance(vb, bool):
                vb = int(vb)
            if va == vb:
                continue
            return va > vb if descending else va < vb
        return False

    out = []
    for row in rows:
        i = len(out)
        while i > 0 and before(row, out[i - 1]):
            i -= 1
        out.insert(i, row)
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
        time_sizes=[500, 1000, 2000],
        budget=3_000_000,
    )
    base.update(kw)
    return argparse.Namespace(**base)


def rows(*pairs):
    return [{"a": a, "b": b} for a, b in pairs]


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
    (rows((1, 0), (0, 1)), [("a", False)], rows((0, 1), (1, 0))),
    (rows((1, 0), (0, 1)), [("a", True)], rows((1, 0), (0, 1))),
    (rows((1, 1), (0, 1), (2, 1)), [("a", False)], rows((0, 1), (1, 1), (2, 1))),
    (
        rows((1, 0), (1, 1), (1, 2)),
        [("a", False), ("b", True)],
        rows((1, 2), (1, 1), (1, 0)),
    ),  # tie on a: b descending
    # least significant key first, stable within equal full keys
    (
        [
            {"a": 1, "b": 1, "id": 0},
            {"a": 0, "b": 1, "id": 1},
            {"a": 1, "b": 2, "id": 2},
            {"a": 0, "b": 2, "id": 3},
        ],
        [("a", False), ("b", True)],
        [
            {"a": 0, "b": 2, "id": 3},
            {"a": 0, "b": 1, "id": 1},
            {"a": 1, "b": 2, "id": 2},
            {"a": 1, "b": 1, "id": 0},
        ],
    ),
    # NULLs last in both directions
    (
        [{"a": None, "id": 0}, {"a": 2, "id": 1}, {"a": 1, "id": 2}],
        [("a", False)],
        [{"a": 1, "id": 2}, {"a": 2, "id": 1}, {"a": None, "id": 0}],
    ),
    (
        [{"a": None, "id": 0}, {"a": 2, "id": 1}, {"a": 1, "id": 2}],
        [("a", True)],
        [{"a": 2, "id": 1}, {"a": 1, "id": 2}, {"a": None, "id": 0}],
    ),
    # missing column behaves like None
    (
        [{"a": 1, "id": 0}, {"id": 1}, {"a": 0, "id": 2}],
        [("a", False)],
        [{"a": 0, "id": 2}, {"a": 1, "id": 0}, {"id": 1}],
    ),
    # True == 1: a tie keeps input order
    (
        [{"a": True, "id": 0}, {"a": 1, "id": 1}, {"a": 0, "id": 2}],
        [("a", False)],
        [{"a": 0, "id": 2}, {"a": True, "id": 0}, {"a": 1, "id": 1}],
    ),
    (rows((1, 0), (0, 1)), [], rows((1, 0), (0, 1))),  # no keys: unchanged
    (rows(("b", 0), ("", 1), ("a", 2)), [("a", False)], rows(("", 1), ("a", 2), ("b", 0))),
    (rows((0.5, 0), (-1, 1), (True, 2)), [("a", False)], rows((-1, 1), (0.5, 0), (True, 2))),
]


@pytest.mark.parametrize("rs, keys, want", HAND)
def test_values_by_hand(rs, keys, want):
    assert acl.SPECS[SPEC].oracle(rs, keys) == want
    assert reference(rs, keys) == want
    for name in impls(False):
        assert lib(name)(rs, keys) == want, name


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "rs, keys",
    [
        ([], []),
        ([], [("a", False)]),
        ([{"a": 1}], [("a", False)]),
        ([{"a": 1}, {"a": 1}, {"a": 1}], [("a", False)]),  # all equal
        ([{"a": None}, {"a": None}], [("a", True)]),  # all NULL
        ([{"a": 1, "b": None}, {"a": None, "b": 1}], [("a", False), ("b", True)]),
        ([{"a": "b"}, {"a": ""}, {"a": "a"}], [("a", False)]),
        ([{"a": -0.0}, {"a": 0.0}], [("a", True)]),
    ],
)
def test_edge_cases_match_oracle(rs, keys):
    expected = acl.SPECS[SPEC].oracle(rs, keys)
    assert reference(rs, keys) == expected
    for name in impls(False):
        assert acl.run_safe(lib(name), (rs, keys)) == ("ok", expected), name


def test_library_does_not_mutate_its_input():
    rs = rows((3, 0), (1, 1), (2, 2))
    for name in impls(False):
        lib(name)(rs, [("a", False)])
        assert rs == rows((3, 0), (1, 1), (2, 2)), name


# -- falsification: each decoy is kept for a minimal counterexample ----------
@pytest.mark.parametrize(
    "decoy, rs, keys",
    [
        ("order_rows_none_first_decoy", [{"a": None}, {"a": 1}], [("a", True)]),
        ("order_rows_ignore_direction_decoy", rows((1, 0), (0, 1)), [("a", True)]),
    ],
)
def test_decoys_fail_on_their_counterexample(decoy, rs, keys):
    assert lib(decoy)(rs, keys) != acl.SPECS[SPEC].oracle(rs, keys)


# -- adversarial: seeded random rows, ties and NULLs -------------------------
def test_adversarial_random_rows():
    import random

    rng = random.Random(7)
    for _ in range(300):
        n = rng.randint(0, 20)
        rs = [
            {"a": rng.choice((None, 0, 1, 2, -1)), "b": rng.choice((None, 0, 1, 2)), "id": i}
            for i in range(n)
        ]
        keys = [rng.choice(("a", "b")) for _ in range(rng.randint(1, 2))]
        keys = [(column, rng.random() < 0.5) for column in keys]
        expected = reference(rs, keys)
        for name in impls(False):
            assert lib(name)(rs, keys) == expected, (name, rs, keys)


# -- growth: the bubble sort is quadratic, Timsort is not --------------------
def test_growth_slow_quadratic_fast_subquadratic():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("order_rows_bubble"), spec, [50, 100, 200])
    fast = acl.measure_growth(lib("order_rows_sorted"), spec, [50, 100, 200])
    assert slow.slope > 1.5, slow
    assert fast.slope < 1.5, fast


# -- wiring: --run identifies it, measures it, rewrites it --------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library order_rows_sorted"
    assert out.exists()
    ns: dict = {}
    exec(compile(out.read_text(), "fast.py", "exec"), ns)  # noqa: S102
    rs = rows((2, 1), (1, 1), (2, 0), (1, 0))
    assert ns["order"](rs, [("a", False), ("b", True)]) == [
        {"a": 1, "b": 1},
        {"a": 1, "b": 0},
        {"a": 2, "b": 1},
        {"a": 2, "b": 0},
    ]
    assert ns["order"](rs, []) == rs


# -- --prove: dict rows are outside the integer prover -----------------------
def test_prove_reports_unsupported_not_vacuous():
    pytest.importorskip("z3")
    domain = acl.SPECS[SPEC].proof_domain
    slow = lib("order_rows_bubble")
    assert acl.prove_equivalent(slow, lib("order_rows_sorted"), domain, 3).status == "unsupported"
