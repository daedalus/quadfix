"""Tests for the matrix_multiply problem: C = A * B for square integer matrices."""

from __future__ import annotations

import argparse
import random
import sys

import pytest
from timing import race

import quadfix.acl as acl
from quadfix import analysis

SPEC = "matrix_multiply"
SOURCE_LOOP = (
    "def matrix_multiply(A, B):\n"
    "    n = len(A)\n"
    "    C = [[0] * n for _ in range(n)]\n"
    "\n"
    "    for i in range(n):\n"
    "        for j in range(n):\n"
    "            for k in range(n):\n"
    "                C[i][j] += A[i][k] * B[k][j]\n"
    "\n"
    "    return C\n"
)
SOURCE_SUM = (
    "def matmul(A, B):\n"
    "    n = len(A)\n"
    "    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]\n"
)
SURFACE = {"loop": SOURCE_LOOP, "sum": SOURCE_SUM}
BIG = 12  # above the zip cutoff
STRASSEN_MIN = 256  # the Strassen form recurses from this many rows
KRON = "matmul_kronecker"
KRON_MIN = 16  # the Kronecker form packs from this many rows
KRON_MAX_SLOT = 256  # and only while a cell fits a signed slot of this many bits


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


def matrix(n, rng, lo=-9, hi=9):
    return [[rng.randint(lo, hi) for _ in range(n)] for _ in range(n)]


def identity(n):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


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
    assert acl.oracle_matrix_multiply([], []) == []
    assert acl.oracle_matrix_multiply([[3]], [[4]]) == [[12]]
    assert acl.oracle_matrix_multiply([[1, 2], [3, 4]], [[5, 6], [7, 8]]) == [[19, 22], [43, 50]]
    assert acl.oracle_matrix_multiply([[0, 1], [1, 0]], [[1, 2], [3, 4]]) == [
        [3, 4],
        [1, 2],
    ]  # swaps rows


# -- edge cases (Rule 29): empty, 1 x 1, zero, identity, negatives, big ints ---
@pytest.mark.parametrize("n", [0, 1, 2, 5, 6, 7, BIG])
def test_edge_cases_match_the_oracle(n):
    rng = random.Random(n)
    a = matrix(n, rng)
    cases = [
        (a, identity(n)),
        (identity(n), a),
        (a, [[0] * n for _ in range(n)]),
        (matrix(n, rng), matrix(n, rng)),
        (matrix(n, rng, -(10**30), 10**30), matrix(n, rng, -(10**30), 10**30)),  # exact big ints
    ]
    for x, y in cases:
        for name in impls(False):
            assert acl.run_safe(lib(name), (x, y)) == ("ok", acl.oracle_matrix_multiply(x, y)), name


def test_identity_and_associativity_hold():
    # independent of the oracle: A * I = A, and (A * B) * C = A * (B * C)
    rng = random.Random(4)
    a, b, c = (matrix(BIG, rng) for _ in range(3))
    for name in impls(False):
        mul = lib(name)
        assert mul(a, identity(BIG)) == a, name
        assert mul(mul(a, b), c) == mul(a, mul(b, c)), name


def test_inputs_are_not_modified():
    rng = random.Random(6)
    a, b = matrix(BIG, rng), matrix(BIG, rng)
    before = ([r[:] for r in a], [r[:] for r in b])
    for name in impls(False):
        lib(name)(a, b)
        assert (a, b) == before, name


def naive_matmul(a, b):
    """The textbook triple loop, written here: an independent control for the
    library forms (rule 27). An explicit running total, not sum(): since 3.12
    sum() compensates float rounding, which is exactly what the zip form
    under test does differently."""
    out = []
    for row in a:
        out_row = []
        for col in zip(*b, strict=True):
            total = 0.0
            for x, y in zip(row, col, strict=True):
                total += x * y
            out_row.append(total)
        out.append(out_row)
    return out


# -- float sums round differently under sum(): the zip form keeps the loop ----------
def test_float_matrices_match_the_loop_exactly():
    rng = random.Random(2)
    a = [[rng.random() for _ in range(BIG)] for _ in range(BIG)]
    b = [[rng.random() for _ in range(BIG)] for _ in range(BIG)]
    control = naive_matmul(a, b)
    assert lib("matmul_loop")(a, b) == control  # the reference passes first
    assert lib("matmul_zip")(a, b) == control


def test_bool_and_mixed_entries_match_the_loop():
    a = [[bool((i + j) % 2) for j in range(BIG)] for i in range(BIG)]
    b = [[1.5 if (i * j) % 3 == 0 else 2 for j in range(BIG)] for i in range(BIG)]
    for x, y in ((a, a), (a, b)):
        control = naive_matmul(x, y)
        assert lib("matmul_loop")(x, y) == control
        assert lib("matmul_zip")(x, y) == control


# -- falsification: each decoy is kept for a minimal counterexample ------------
def test_decoys_fail_on_their_counterexample():
    a, b = [[0, 0], [0, 1]], [[0, 0], [1, 0]]
    # rows of B used as columns: A * B^T is all zeros, A * B is [[0, 0], [1, 0]]
    assert lib("matmul_no_transpose_decoy")(a, b) != acl.oracle_matrix_multiply(a, b)
    # inner sum one term short: [[1]] * [[1]] is [[1]]
    assert lib("matmul_short_inner_decoy")([[1]], [[1]]) != acl.oracle_matrix_multiply([[1]], [[1]])
    # Strassen with m6 = (A21 + A11)(B11 + B12): the lone A11 * B11 = 1 also lands in C22
    e11 = [[1, 0], [0, 0]]
    assert acl.oracle_matrix_multiply(e11, e11) == e11
    assert lib("matmul_strassen_sign_decoy")(e11, e11) == [[1, 0], [0, 2]]
    # Kronecker slot one bit short: 1 fills the slot's sign bit and reads back as -1
    assert lib("matmul_kronecker_slot_decoy")([[1]], [[1]]) == [[-1]]


# -- Kronecker: rows of B packed into one int each, from KRON_MIN rows -------------
@pytest.mark.parametrize(
    "n, lo, hi",
    [
        (KRON_MIN, 0, 1),
        (KRON_MIN + 1, -9, 9),  # odd size
        (KRON_MIN, -(10**12), 10**12),  # big ints, still narrow slots
        (64, -9, 9),
        (KRON_MIN, -(10**50), 10**50),  # slots above KRON_MAX_SLOT: the zip form
    ],
)
def test_kronecker_matches_the_oracle(n, lo, hi):
    rng = random.Random(n + hi)
    a, b = matrix(n, rng, lo, hi), matrix(n, rng, lo, hi)
    fast = lib(KRON)
    assert fast(a, identity(n)) == a  # independent of every form
    assert fast(a, b) == acl.oracle_matrix_multiply(a, b)


def test_kronecker_matches_the_zip_form_at_512_rows():
    # the zip form passes the oracle above; the oracle itself is too slow here
    rng = random.Random(512)
    a, b = matrix(512, rng), matrix(512, rng)
    zipped = lib("matmul_zip")
    assert zipped(a, b) == zipped(a, b)  # control (Rule 19)
    assert lib(KRON)(a, b) == zipped(a, b)


@pytest.mark.parametrize("sign", [1, -1])
def test_kronecker_cells_at_the_slot_bound(sign):
    # adversarial: every cell is exactly +-max|A| * max|B| * n, the bound the slot is sized for
    n, m = KRON_MIN, 10**9
    a = [[sign * m] * n for _ in range(n)]
    b = [[m] * n for _ in range(n)]
    assert lib(KRON)(a, b) == [[sign * m * m * n] * n for _ in range(n)]


def test_kronecker_zero_rows_and_columns():
    # adversarial: zero rows of A (empty sum) and zero columns of B (empty slots)
    rng = random.Random(3)
    n = KRON_MIN
    a, b = matrix(n, rng), matrix(n, rng)
    a[0] = [0] * n
    for row in b:
        row[-1] = 0
    out = lib(KRON)(a, b)
    assert out == acl.oracle_matrix_multiply(a, b)
    assert out[0] == [0] * n and all(r[-1] == 0 for r in out)
    assert lib(KRON)([[0] * n] * n, [[0] * n] * n) == [[0] * n for _ in range(n)]


def test_kronecker_slot_bound_switches_at_its_width():
    # just under and over KRON_MAX_SLOT bits: both sides of the gate stay exact
    n = KRON_MIN
    for bits in (KRON_MAX_SLOT - 8, KRON_MAX_SLOT + 8):
        m = 1 << ((bits - n.bit_length()) // 2)
        a = [[m if (i + j) % 2 else -m for j in range(n)] for i in range(n)]
        assert lib(KRON)(a, a) == acl.oracle_matrix_multiply(a, a)

    # adversarial: narrow first rows, one wide entry in the last row: only the full scan sees it
    rng = random.Random(4)
    a, b = matrix(n, rng), matrix(n, rng)
    a[-1][-1] = 1 << KRON_MAX_SLOT
    assert lib(KRON)(a, b) == acl.oracle_matrix_multiply(a, b)


def test_kronecker_keeps_float_and_bool_semantics():
    # adversarial: packing is int-only; float or bool input keeps the loop
    rng = random.Random(8)
    n = KRON_MIN
    a = [[rng.random() for _ in range(n)] for _ in range(n)]
    b = [[rng.randint(-9, 9) for _ in range(n)] for _ in range(n)]
    b[0][0] = True
    assert lib(KRON)(a, b) == lib("matmul_loop")(a, b)
    assert lib(KRON)(b, b) == lib("matmul_loop")(b, b)


# -- Strassen: the recursion runs only from STRASSEN_MIN rows -----------------------
@pytest.mark.parametrize(
    "n, lo, hi",
    [
        (STRASSEN_MIN, 0, 1),  # one level, 0/1 entries
        (STRASSEN_MIN + 2, -9, 9),  # one level, then an odd 129-row leaf
        (STRASSEN_MIN, -(10**12), 10**12),  # one level, big ints
    ],
)
def test_strassen_recursion_matches_the_zip_form(n, lo, hi):
    # the zip form is not the code under test, and it passes the oracle above
    rng = random.Random(n)
    a, b = matrix(n, rng, lo, hi), matrix(n, rng, lo, hi)
    fast = lib("matmul_strassen")
    assert fast(a, identity(n)) == a  # independent of both forms
    assert fast(a, b) == lib("matmul_zip")(a, b)


def test_strassen_two_levels_keep_the_identity():
    # 512 rows recurse twice; one call against the identity keeps the test fast
    rng = random.Random(11)
    n = 2 * STRASSEN_MIN
    a = matrix(n, rng)
    assert lib("matmul_strassen")(a, identity(n)) == a


def test_strassen_keeps_float_and_bool_semantics_above_the_cutoff():
    # adversarial: the recursion reassociates sums, so non-int input keeps the loop
    rng = random.Random(9)
    n = STRASSEN_MIN
    a = [[rng.random() for _ in range(n)] for _ in range(n)]
    b = [[rng.random() for _ in range(n)] for _ in range(n)]
    b[0][0] = True
    assert lib("matmul_strassen")(a, b) == lib("matmul_loop")(a, b)


def test_strassen_inputs_are_not_modified():
    rng = random.Random(10)
    a, b = matrix(STRASSEN_MIN, rng), matrix(STRASSEN_MIN, rng)
    before = ([r[:] for r in a], [r[:] for r in b])
    lib("matmul_strassen")(a, b)
    assert (a, b) == before


# -- adversarial: mismatched shapes keep the loop's behaviour ------------------------
@pytest.mark.parametrize(
    "args",
    [
        ([[1, 2], [3, 4]], [[1, 2, 3], [4, 5, 6]]),  # B wider
        ([[1, 2], [3, 4]], [[1, 2]]),  # B shorter
        ([[1, 2, 3], [4, 5, 6]], [[1, 2], [3, 4]]),  # A wider
        ([[1, 2], [3]], [[1, 2], [3, 4]]),  # ragged A
    ],
)
def test_mismatched_shapes_match_the_reference_form(args):
    slow = acl.run_safe(lib("matmul_loop"), args)
    for name in impls(False):
        assert acl.run_safe(lib(name), args) == slow, name


def test_big_mismatched_shape_keeps_the_loop_behaviour():
    rng = random.Random(1)
    a, b = matrix(BIG, rng), matrix(BIG, rng)
    b[3] = b[3][:-1]
    slow = acl.run_safe(lib("matmul_loop"), (a, b))
    assert slow[0] == "raise"
    assert acl.run_safe(lib("matmul_zip"), (a, b)) == slow


# -- wiring: --run identifies every user form -------------------------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_names_a_library_replacement_and_keeps_behaviour(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE_LOOP, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"].startswith("library matmul_")
    namespace = {}
    exec(compile(out.read_text(), "t.py", "exec"), namespace)  # noqa: S102
    rng = random.Random(7)
    a, b = matrix(BIG, rng), matrix(BIG, rng)
    assert namespace["matrix_multiply"](a, b) == acl.oracle_matrix_multiply(a, b)


def test_run_picks_the_kronecker_form(monkeypatch):
    # wiring: below its cutoff it is the zip form, so `prefer` settles the tie
    monkeypatch.setattr(analysis, "_REPLACEMENTS", {})
    assert acl.replacement_for(SPEC)[1] == f"library {KRON}"


# -- never slower (Rule 33): interleaved min-of-N -----------------------------------
@pytest.mark.parametrize("n", [1, 2, 4, 5, 6, 8, 16, 32])
def test_zip_form_is_not_slower(n):
    if sys.gettrace() is not None:
        pytest.skip("timing under a tracer (coverage) is meaningless")
    rng = random.Random(n)
    a, b = matrix(n, rng), matrix(n, rng)
    slow, fast = lib("matmul_loop"), lib("matmul_zip")
    _, _, best_slow, best_fast = race(lambda: slow(a, b), lambda: fast(a, b), repeats=60)
    assert best_fast < best_slow * 1.25  # a gap inside timer noise


@pytest.mark.parametrize("n", [STRASSEN_MIN // 4, STRASSEN_MIN - 1, STRASSEN_MIN])
def test_strassen_form_is_not_slower(n):
    if sys.gettrace() is not None:
        pytest.skip("timing under a tracer (coverage) is meaningless")
    # 0/1 entries: cheap multiplies, Strassen's worst case against the zip form
    rng = random.Random(n)
    a, b = matrix(n, rng, 0, 1), matrix(n, rng, 0, 1)
    slow, fast = lib("matmul_zip"), lib("matmul_strassen")
    _, _, best_slow, best_fast = race(lambda: slow(a, b), lambda: fast(a, b), repeats=5)
    assert best_fast < best_slow * 1.1  # a gap inside timer noise


@pytest.mark.parametrize("n", [6, KRON_MIN - 1, KRON_MIN, 64, STRASSEN_MIN])
def test_kronecker_form_is_not_slower(n):
    if sys.gettrace() is not None:
        pytest.skip("timing under a tracer (coverage) is meaningless")
    # 0/1 entries: the narrowest slots, the fewest products packing saves the most on
    # and the cheapest multiplies for the Strassen form it replaces as the pick
    rng = random.Random(n)
    a, b = matrix(n, rng, 0, 1), matrix(n, rng, 0, 1)
    slow, fast = lib("matmul_strassen"), lib(KRON)
    _, _, best_slow, best_fast = race(lambda: slow(a, b), lambda: fast(a, b), repeats=5)
    assert best_fast < best_slow * 1.1  # a gap inside timer noise
