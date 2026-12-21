"""Tests for tensor.py: bilinear maps as 3-tensors, their low-rank decompositions
(Brent equations) and Z3 synthesis of them."""

from __future__ import annotations

import builtins
import itertools
import random

import pytest

import quadfix.acl as acl
from quadfix.tensor import (
    Decomposition,
    Status,
    flattening_rank,
    holds,
    impl_decomposition,
    matmul_tensor,
    poly_tensor,
    reconstruct,
    synthesize,
    with_decomposition,
)

STRASSEN_IMPL = "matmul_strassen"
SIGN_DECOY = "matmul_strassen_sign_decoy"


def lib_src(name):
    return next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)


def naive(tensor):
    """The rank-(nonzero entries) decomposition: one product per nonzero T[a][b][c]."""
    da, db, dc = len(tensor), len(tensor[0]), len(tensor[0][0])
    u, v, w = [], [], []
    for a, b, c in itertools.product(range(da), range(db), range(dc)):
        if tensor[a][b][c]:
            u.append(tuple(int(i == a) for i in range(da)))
            v.append(tuple(int(i == b) for i in range(db)))
            w.append(tuple(tensor[a][b][c] * int(i == c) for i in range(dc)))
    return Decomposition(tuple(u), tuple(v), tuple(w))


def bilinear(d, x, y):
    """z[c] = sum_r W[r][c] * (U[r] . x) * (V[r] . y): the algorithm the decomposition encodes."""
    prods = [
        sum(p * q for p, q in zip(ur, x, strict=True))
        * sum(p * q for p, q in zip(vr, y, strict=True))
        for ur, vr in zip(d.u, d.v, strict=True)
    ]
    return [sum(wr[c] * m for wr, m in zip(d.w, prods, strict=True)) for c in range(len(d.w[0]))]


# -- tensors from their definitions (Rule 27) ----------------------------------
def test_matmul_tensor_by_hand():
    # 1 x 1 times 1 x 1: one entry; 2 x 2: A12 * B21 lands in C11
    assert matmul_tensor(1, 1, 1) == [[[1]]]
    t = matmul_tensor(2, 2, 2)
    assert t[1][2][0] == 1  # A[0][1] * B[1][0] -> C[0][0]
    assert t[1][0][0] == 0  # A[0][1] * B[0][0] is no term of any cell
    assert sum(map(sum, itertools.chain(*t))) == 8  # n^3 multiply-adds for n = 2


def test_matmul_tensor_computes_the_product():
    # z = T(x, y) for the row-major flattening is the matrix product, rectangular too
    rng = random.Random(3)
    for m, n, p in [(1, 1, 1), (2, 2, 2), (2, 3, 1), (3, 2, 4)]:
        a = [[rng.randint(-5, 5) for _ in range(n)] for _ in range(m)]
        b = [[rng.randint(-5, 5) for _ in range(p)] for _ in range(n)]
        z = bilinear(naive(matmul_tensor(m, n, p)), sum(a, []), sum(b, []))
        assert z == [sum(a[i][k] * b[k][j] for k in range(n)) for i in range(m) for j in range(p)]


def test_poly_tensor_by_hand():
    # (x0 + x1 t)(y0 + y1 t) = x0 y0 + (x0 y1 + x1 y0) t + x1 y1 t^2
    assert poly_tensor(2) == [[[1, 0, 0], [0, 1, 0]], [[0, 1, 0], [0, 0, 1]]]
    assert poly_tensor(1) == [[[1]]]


# -- the Brent check: control first (Rule 19) ------------------------------------
@pytest.mark.parametrize(
    "tensor",
    [matmul_tensor(1, 1, 1), matmul_tensor(2, 2, 2), matmul_tensor(2, 3, 2), poly_tensor(3)],
)
def test_control_naive_decomposition_holds(tensor):
    d = naive(tensor)
    assert reconstruct(d) == tensor
    assert holds(tensor, d)


def test_holds_rejects_a_changed_entry():
    t = matmul_tensor(2, 2, 2)
    d = naive(t)
    bad = Decomposition(d.u, d.v, ((0,) * 4,) + d.w[1:])  # one product dropped
    assert not holds(t, bad)


@pytest.mark.parametrize(
    "d",
    [
        Decomposition((), (), ()),  # rank 0 of a nonzero tensor
        Decomposition(((1, 0),), ((1, 0, 0, 0),), ((1, 0, 0, 0),)),  # short U row
        Decomposition(((1, 0, 0, 0),), ((1, 0, 0, 0),), ((1, 0, 0),)),  # short W row
    ],
)
def test_holds_is_false_on_a_shape_mismatch(d):
    # adversarial: a malformed table is "does not hold", never a crash
    assert not holds(matmul_tensor(2, 2, 2), d)


# -- the library's Strassen table ------------------------------------------------
def test_library_strassen_table_satisfies_brent():
    d = impl_decomposition(lib_src(STRASSEN_IMPL))
    assert d is not None and d.rank == 7
    assert holds(matmul_tensor(2, 2, 2), d)


def test_sign_decoy_table_fails_brent():
    # falsification: the decoy's flipped sign is caught by the equations, not only by the oracle
    d = impl_decomposition(lib_src(SIGN_DECOY))
    assert d is not None
    assert not holds(matmul_tensor(2, 2, 2), d)


def test_impl_decomposition_is_none_without_a_table():
    assert impl_decomposition(lib_src("matmul_loop")) is None
    assert impl_decomposition("def f(A, B):\n    U = 1\n    return U\n") is None


# -- flattening rank: a lower bound on the tensor rank ---------------------------
def rank_q(rows):
    """Matrix rank over Q by Fraction Gaussian elimination: independent of flattening_rank (Rule 27)."""
    from fractions import Fraction

    m = [[Fraction(x) for x in r] for r in rows]
    rank = 0
    for col in range(len(m[0]) if m else 0):
        piv = next((i for i in range(rank, len(m)) if m[i][col]), None)
        if piv is None:
            continue
        m[rank], m[piv] = m[piv], m[rank]
        for i in range(len(m)):
            if i != rank and m[i][col]:
                f = m[i][col] / m[rank][col]
                m[i] = [x - f * y for x, y in zip(m[i], m[rank], strict=True)]
        rank += 1
    return rank


def unfold_ranks(t):
    da, db, dc = len(t), len(t[0]), len(t[0][0])
    cells = list(itertools.product(range(da), range(db), range(dc)))
    return tuple(
        rank_q([[t[a][b][c] for a, b, c in cells if (a, b, c)[mode] == i] for i in range(dim)])
        for mode, dim in enumerate((da, db, dc))
    )


def random_decomposition(rng, shape, rank):
    return Decomposition(
        *(
            tuple(tuple(rng.randint(-3, 3) for _ in range(dim)) for _ in range(rank))
            for dim in shape
        )
    )


def test_control_rank_q_against_itself():
    # Rule 19: the reference agrees with itself and with hand-known ranks
    assert rank_q([[1, 2], [2, 4]]) == rank_q([[1, 2], [2, 4]]) == 1
    assert rank_q([[0, 0], [0, 0]]) == 0
    assert rank_q([[1, 0], [0, 1]]) == 2


@pytest.mark.parametrize(
    ("tensor", "bound"),
    [
        (matmul_tensor(1, 1, 1), 1),
        (matmul_tensor(2, 2, 2), 4),  # Strassen's 7 is above it: the bound does not prove 7
        (matmul_tensor(3, 3, 3), 9),
        (poly_tensor(2), 3),  # Karatsuba is optimal
        (poly_tensor(3), 5),  # Toom-3 is optimal
        ([[[0]]], 0),
    ],
)
def test_flattening_rank_by_hand(tensor, bound):
    assert flattening_rank(tensor) == bound == max(unfold_ranks(tensor))


def test_flattening_rank_never_exceeds_a_decomposition():
    # falsification: a bound above the rank of a known decomposition would refute a real scheme
    assert (
        flattening_rank(matmul_tensor(2, 2, 2)) <= impl_decomposition(lib_src(STRASSEN_IMPL)).rank
    )
    rng = random.Random(11)
    for shape, rank in [((2, 3, 4), 1), ((3, 3, 3), 2), ((4, 4, 4), 3), ((2, 5, 3), 6)]:
        d = random_decomposition(rng, shape, rank)
        t = reconstruct(d)
        assert flattening_rank(t) == max(unfold_ranks(t)) <= rank


def test_flattening_rank_of_lopsided_and_large_entries():
    # adversarial: one rank-1 unfolding beside full-rank ones, negative and huge entries
    t = [[[1, 0], [0, 1]], [[1, 0], [0, 1]]]  # x0 and x1 act alike: mode-1 rank 1
    assert unfold_ranks(t) == (1, 2, 2) and flattening_rank(t) == 2
    big = [[[10**30, -(10**30)], [3, -3]], [[2 * 10**30, -2 * 10**30], [7, 5]]]
    assert flattening_rank(big) == max(unfold_ranks(big))


def test_synthesis_below_the_bound_needs_no_z3(monkeypatch):
    # rank 6 < 9 for 3 x 3: refuted over Q before Z3 is imported
    real_import = builtins.__import__

    def no_z3(name, *args, **kwargs):
        if name == "z3":
            raise ImportError("no z3")
        return real_import(name, *args, **kwargs)

    monkeypatch.setattr(builtins, "__import__", no_z3)
    result = synthesize(matmul_tensor(3, 3, 3), 6)
    assert result.status is Status.BELOW_BOUND and result.decomposition is None
    assert synthesize(poly_tensor(2), 3).status is Status.UNSUPPORTED  # at the bound: Z3's call


# -- Z3 synthesis -----------------------------------------------------------------
def test_synthesis_without_z3_is_unsupported(monkeypatch):
    real_import = builtins.__import__

    def no_z3(name, *args, **kwargs):
        if name == "z3":
            raise ImportError("no z3")
        return real_import(name, *args, **kwargs)

    monkeypatch.setattr(builtins, "__import__", no_z3)
    result = synthesize(poly_tensor(2), 3)
    assert result.status is Status.UNSUPPORTED and result.decomposition is None


def test_synthesis_finds_karatsuba():
    pytest.importorskip("z3")
    # two-term polynomials in 3 multiplications, not 4
    result = synthesize(poly_tensor(2), 3)
    assert result.status is Status.SAT
    assert holds(poly_tensor(2), result.decomposition)


def test_synthesis_finds_a_rank_7_strassen_scheme():
    pytest.importorskip("z3")
    t = matmul_tensor(2, 2, 2)
    result = synthesize(t, 7)
    assert result.status is Status.SAT and result.decomposition.rank == 7
    assert holds(t, result.decomposition)
    # the found scheme multiplies matrices: checked against the definition on a random pair
    rng = random.Random(5)
    x, y = [rng.randint(-9, 9) for _ in range(4)], [rng.randint(-9, 9) for _ in range(4)]
    assert bilinear(result.decomposition, x, y) == bilinear(naive(t), x, y)


def test_synthesis_proves_no_ternary_rank_5_toom():
    pytest.importorskip("z3")
    # three-term polynomials need rank 5 only with coefficients outside {-1, 0, 1} (Toom-3)
    assert synthesize(poly_tensor(3), 5).status is Status.UNSAT


def test_synthesis_timeout_is_unknown_never_found():
    pytest.importorskip("z3")
    # rank 6 for 2 x 2 does not exist (Winograd); a 1 ms budget cannot decide it
    result = synthesize(matmul_tensor(2, 2, 2), 6, timeout_ms=1)
    assert result.status is Status.UNKNOWN and result.decomposition is None


def test_synthesis_is_deterministic_for_a_seed():
    pytest.importorskip("z3")
    t = poly_tensor(2)
    assert synthesize(t, 3, seed=1) == synthesize(t, 3, seed=1)


def test_synthesized_table_runs_in_the_library_form():
    pytest.importorskip("z3")
    # wiring: a found scheme spliced into the Strassen impl multiplies a 256-row matrix
    found = synthesize(matmul_tensor(2, 2, 2), 7).decomposition
    src = with_decomposition(lib_src(STRASSEN_IMPL), found)
    assert impl_decomposition(src) == found
    fn = acl.load(src, "test:synth_strassen")
    rng = random.Random(8)
    n = 256
    a = [[rng.randint(0, 1) for _ in range(n)] for _ in range(n)]
    eye = [[int(i == j) for j in range(n)] for i in range(n)]
    assert fn(a, eye) == a and fn(eye, a) == a


# -- demo wiring ------------------------------------------------------------------
def table_impls(decoy_override=None):
    from quadfix.library import Impl

    return [
        Impl(n, s, d if decoy_override is None else decoy_override, src)
        for n, s, d, src in acl.LIBRARY_SOURCES
        if impl_decomposition(src)
    ]


def test_demo_checks_every_library_table(capsys, monkeypatch):
    from quadfix import demo

    monkeypatch.setattr(demo, "FAILURES", [])
    monkeypatch.setattr("quadfix.common.FAILURES", demo.FAILURES)
    demo.tensor_report(table_impls())
    assert demo.FAILURES == []
    out = capsys.readouterr().out
    assert f"{STRASSEN_IMPL}: rank 7, holds" in out
    assert "flattening lower bound 4: gap 3" in out
    assert f"{SIGN_DECOY}: rank 7, FAILS" in out


def test_demo_flags_a_decoy_table_taken_as_correct(monkeypatch):
    # falsification: the sign decoy presented as a replacement trips a self-check
    from quadfix import demo

    monkeypatch.setattr(demo, "FAILURES", [])
    monkeypatch.setattr("quadfix.common.FAILURES", demo.FAILURES)
    demo.tensor_report([i for i in table_impls(decoy_override=False) if i.name == SIGN_DECOY])
    assert any(SIGN_DECOY in f for f in demo.FAILURES)


def test_with_decomposition_refuses_a_source_without_tables():
    # adversarial: nothing to replace is an error, not a silent no-op
    d = impl_decomposition(lib_src(STRASSEN_IMPL))
    with pytest.raises(ValueError, match="U table"):
        with_decomposition(lib_src("matmul_loop"), d)
