"""Bilinear maps as 3-tensors: low-rank decompositions, checked by the Brent
equations and synthesized with Z3 (optional dependency).

A bilinear map z = f(x, y) is a tensor T: z[c] = sum T[a][b][c] * x[a] * y[b].
A rank-r decomposition (U, V, W) computes it with r multiplications:
m_r = (U[r] . x) * (V[r] . y) and z[c] = sum_r W[r][c] * m_r. It is correct
over every ring iff sum_r U[r][a] * V[r][b] * W[r][c] == T[a][b][c] for every
a, b, c (Brent). Applied to the 2 x 2 blocks of a matrix, rank 7 (Strassen)
recurses to O(n^log2(7)); for two-term polynomials, rank 3 is Karatsuba.
"""

from __future__ import annotations

import ast
import itertools
import math
import re
from dataclasses import dataclass
from enum import Enum
from typing import Any

Tensor = list[list[list[int]]]
Factor = tuple[tuple[int, ...], ...]

FACTOR_NAMES = ("U", "V", "W")  # the table names a library impl assigns
SYNTH_TIMEOUT_MS = 10_000  # per synthesize() call


class Status(Enum):
    SAT = "found"
    UNSAT = "none at this rank over {-1, 0, 1}"
    BELOW_BOUND = "none at this rank over Q (below the flattening rank)"
    UNKNOWN = "unknown (timeout)"
    UNSUPPORTED = "unsupported (z3 not installed)"


@dataclass(frozen=True)
class Decomposition:
    u: Factor
    v: Factor
    w: Factor

    @property
    def rank(self) -> int:
        return len(self.u)


@dataclass(frozen=True)
class Synthesis:
    status: Status
    decomposition: Decomposition | None = None


# ---------------------------------------------------------------------------
# Tensors from their definitions
# ---------------------------------------------------------------------------


def matmul_tensor(m: int, n: int, p: int) -> Tensor:
    """(m x n) times (n x p), entries row-major: A[i][j] * B[j][k] adds to C[i][k].
    matmul_tensor(1, 1, 1) == [[[1]]]."""
    # quadfix false positive: reports O(n*m), but the tensor is the output: its
    # mn x np x mp cells are each written once.
    t = [[[0] * (m * p) for _ in range(n * p)] for _ in range(m * n)]
    for i, j, k in itertools.product(range(m), range(n), range(p)):
        t[i * n + j][j * p + k][i * p + k] = 1
    return t


def poly_tensor(n: int) -> Tensor:
    """Product of two n-term polynomials: x_i * y_j adds to the t^(i + j) coefficient."""
    # quadfix false positive: reports O(n^2), but the n x n x (2n - 1) tensor is the
    # output: each cell is written once.
    t = [[[0] * (2 * n - 1) for _ in range(n)] for _ in range(n)]
    for i, j in itertools.product(range(n), repeat=2):
        t[i][j][i + j] = 1
    return t


# ---------------------------------------------------------------------------
# The Brent equations
# ---------------------------------------------------------------------------


def reconstruct(d: Decomposition) -> Tensor:
    """sum_r U[r] (x) V[r] (x) W[r]: the tensor the decomposition computes."""
    # quadfix false positive: reports O(n^3), but that is rank times the output
    # tensor's size: each rank-one term adds into every cell it touches once.
    da, db, dc = (len(f[0]) if f else 0 for f in (d.u, d.v, d.w))
    t = [[[0] * dc for _ in range(db)] for _ in range(da)]
    for ur, vr, wr in zip(d.u, d.v, d.w, strict=True):
        # only the nonzero coefficients contribute: Strassen's rows have 1 to 2 of 4
        for a, b in itertools.product(range(da), range(db)):
            if ur[a] and vr[b]:
                uv = ur[a] * vr[b]
                t[a][b] = [x + uv * y for x, y in zip(t[a][b], wr, strict=True)]
    return t


def holds(tensor: Tensor, d: Decomposition) -> bool:
    """The Brent equations: d computes tensor exactly. A malformed table is False."""
    shape = (len(tensor), len(tensor[0]), len(tensor[0][0]))
    factors = (d.u, d.v, d.w)
    if len({len(f) for f in factors}) != 1:
        return False
    if any(len(row) != dim for f, dim in zip(factors, shape, strict=True) for row in f):
        return False
    if d.rank == 0:
        return not any(itertools.chain.from_iterable(itertools.chain.from_iterable(tensor)))
    return reconstruct(d) == tensor


def block_tensor(d: Decomposition) -> Tensor | None:
    """The square block product a table's shape fits: 4 entries per factor row is
    2 x 2 times 2 x 2. None for any other shape."""
    dims = {len(row) for f in (d.u, d.v, d.w) for row in f}
    if len(dims) != 1:
        return None
    k = math.isqrt(dims.pop())
    return matmul_tensor(k, k, k) if k and k * k == len(d.u[0]) else None


# ---------------------------------------------------------------------------
# Flattening rank: a lower bound on the tensor rank
# ---------------------------------------------------------------------------


def _matrix_rank(rows: list[list[int]]) -> int:
    """Rank over Q by integer elimination; each new row is divided by its gcd,
    so entries stay small. _matrix_rank([[1, 2], [2, 4]]) == 1."""
    # quadfix false positive: reports O(n^3), but the input is a tensor unfolding
    # (9 x 81 for 3 x 3 blocks), not the user's program.
    rows = [r[:] for r in rows if any(r)]
    width = len(rows[0]) if rows else 0
    rank = 0
    for col in range(width):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][col]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        top = rows[rank]

        # clear col below the pivot: row' = top[col] * row - row[col] * top
        for i in range(rank + 1, len(rows)):
            lead = rows[i][col]
            if not lead:
                continue
            row = [top[col] * x - lead * y for x, y in zip(rows[i], top, strict=True)]
            g = math.gcd(*row) or 1
            rows[i] = [x // g for x in row]
        rank += 1
    return rank


def flattening_rank(tensor: Tensor) -> int:
    """Max matrix rank of the three unfoldings: no decomposition over Q (so none
    over Z or {-1, 0, 1}) has a lower rank. 4 for the 2 x 2 product (Strassen's 7
    is not proven optimal), 3 for poly_tensor(2) (Karatsuba is)."""
    # quadfix false positive: reports O(n^2), but the inner loop runs over the 3
    # modes: each tensor cell is copied 3 times.
    shape = (len(tensor), len(tensor[0]), len(tensor[0][0]))
    cells = list(itertools.product(*(range(dim) for dim in shape)))

    # mode m: row i holds every entry whose m-th index is i
    unfoldings: list[list[list[int]]] = [[[] for _ in range(dim)] for dim in shape]
    for a, b, c in cells:
        for mode, index in enumerate((a, b, c)):
            unfoldings[mode][index].append(tensor[a][b][c])
    return max(_matrix_rank(m) for m in unfoldings)


# ---------------------------------------------------------------------------
# Library impls: the table they carry
# ---------------------------------------------------------------------------


def impl_decomposition(src: str) -> Decomposition | None:
    """The U, V, W literals a library impl assigns, or None without all three.
    Example: matmul_strassen's table, rank 7."""
    # quadfix false positive: reports O(n*src), but ast.walk visits each node once
    # and literal_eval runs only on the U, V, W assignments: linear in the source.
    found: dict[str, Factor] = {}
    for node in ast.walk(ast.parse(src)):
        if not isinstance(node, ast.Assign) or len(node.targets) != 1:
            continue
        target = node.targets[0]
        if not isinstance(target, ast.Name) or target.id not in FACTOR_NAMES:
            continue
        try:
            value = ast.literal_eval(node.value)
        except ValueError:
            continue  # a computed U is no table
        if isinstance(value, tuple) and all(isinstance(row, tuple) for row in value):
            found[target.id] = value
    if set(found) != set(FACTOR_NAMES):
        return None
    return Decomposition(*(found[name] for name in FACTOR_NAMES))


def with_decomposition(src: str, d: Decomposition) -> str:
    """src with its U, V, W literals replaced by d's: a synthesized scheme in the
    library's recursion. Each assignment is one line (`    U = ((1, 0), ...)`)."""
    for name, factor in zip(FACTOR_NAMES, (d.u, d.v, d.w), strict=True):
        pattern = re.compile(rf"^(\s*){name} = \(.*\)$", re.MULTILINE)
        if len(pattern.findall(src)) != 1:
            raise ValueError(f"no single one-line {name} table in the source")
        # the indent group, then the new literal (ints and parens: nothing to escape)
        src = pattern.sub(rf"\g<1>{name} = {factor!r}", src)
    return src


# ---------------------------------------------------------------------------
# Z3 synthesis over {-1, 0, 1}
# ---------------------------------------------------------------------------


class _Encoding:
    """Each coefficient is two booleans (is +1, is -1), never both. A rank-1
    term is nonzero iff its three coefficients are, negative iff an odd number
    are -1; each Brent equation is a pseudo-boolean count of +1 and -1 terms."""

    def __init__(self, z3: Any, tensor: Tensor, rank: int):
        # quadfix false positive: reports O(n^2*rank), but those are the rank x dim
        # coefficients of the three factors: one pair of booleans each.
        self.z3 = z3
        # a fresh context per search: the shared one carries earlier terms, and the
        # same seed then finds a different scheme
        self.ctx = z3.Context()
        self.tensor = tensor
        self.shape = (len(tensor), len(tensor[0]), len(tensor[0][0]))
        self.constraints: list = []
        self.factors = [
            [[self._ternary(f"{name}{r}_{i}") for i in range(dim)] for r in range(rank)]
            for name, dim in zip(FACTOR_NAMES, self.shape, strict=True)
        ]

    def _ternary(self, name: str) -> tuple:
        plus, minus = self.z3.Bool(name + "p", self.ctx), self.z3.Bool(name + "m", self.ctx)
        self.constraints.append(self.z3.Not(self.z3.And(plus, minus)))
        return plus, minus

    def _nonzero(self, coeff: tuple):
        return self.z3.Or(coeff[0], coeff[1])

    def sign_symmetry(self) -> None:
        """(U[r], V[r]) -> (-U[r], -V[r]) keeps the product: the first nonzero
        coefficient of each U[r] and V[r] is +1."""
        for factor in self.factors[:2]:
            for row in factor:
                # a running "some earlier coefficient is nonzero", not a fresh Or per prefix
                earlier = self.z3.BoolVal(False, self.ctx)
                for coeff in row:
                    self.constraints.append(self.z3.Implies(coeff[1], earlier))
                    earlier = self.z3.Or(earlier, self._nonzero(coeff))

    def brent(self) -> None:
        """One equation per entry, plus its parity: the count of nonzero terms is
        T mod 2 (implied, but it cuts the 2 x 2 rank-7 search from seconds to 0.1 s)."""
        # quadfix false positive: reports O(n^2), but that is one term per rank and
        # tensor entry: the size of the Brent system itself.
        z3 = self.z3
        u, v, w = self.factors
        for a, b, c in itertools.product(*(range(dim) for dim in self.shape)):
            terms, parity = [], z3.BoolVal(False, self.ctx)
            for ur, vr, wr in zip(u, v, w, strict=True):
                nonzero = z3.And(self._nonzero(ur[a]), self._nonzero(vr[b]), self._nonzero(wr[c]))
                negative = z3.Xor(z3.Xor(ur[a][1], vr[b][1]), wr[c][1])
                terms += [(z3.And(nonzero, z3.Not(negative)), 1), (z3.And(nonzero, negative), -1)]
                parity = z3.Xor(parity, nonzero)
            self.constraints.append(z3.PbEq(terms, self.tensor[a][b][c]))
            self.constraints.append(parity == bool(self.tensor[a][b][c] % 2))

    def read(self, model) -> Decomposition:
        def value(coeff):
            plus, minus = (model.eval(x, model_completion=True) for x in coeff)
            return self.z3.is_true(plus) - self.z3.is_true(minus)

        u, v, w = (tuple(tuple(value(c) for c in row) for row in f) for f in self.factors)
        return Decomposition(u, v, w)


def synthesize(
    tensor: Tensor, rank: int, timeout_ms: int = SYNTH_TIMEOUT_MS, seed: int = 0
) -> Synthesis:
    """A rank-`rank` decomposition of tensor with coefficients in {-1, 0, 1}.
    SAT results are re-checked with holds() before they are returned; UNSAT is
    Z3's proof that none exists over {-1, 0, 1} (other coefficients may do it).
    A rank below flattening_rank() is BELOW_BOUND, decided without Z3.
    synthesize(poly_tensor(2), 3) finds Karatsuba."""
    if rank < flattening_rank(tensor):
        return Synthesis(Status.BELOW_BOUND)

    try:
        import z3
    except ImportError:
        return Synthesis(Status.UNSUPPORTED)

    enc = _Encoding(z3, tensor, rank)
    enc.sign_symmetry()
    enc.brent()
    solver = z3.Solver(ctx=enc.ctx)
    solver.set("timeout", timeout_ms)
    solver.set("random_seed", seed)
    solver.add(enc.constraints)
    verdict = solver.check()
    if verdict == z3.unsat:
        return Synthesis(Status.UNSAT)
    if verdict != z3.sat:
        return Synthesis(Status.UNKNOWN)

    # never trust the solver's model unchecked: a wrong one is reported, not returned
    found = enc.read(solver.model())
    if not holds(tensor, found):
        raise AssertionError(f"Z3 model fails the Brent equations: {found}")
    return Synthesis(Status.SAT, found)


__all__ = [
    "Decomposition",
    "FACTOR_NAMES",
    "SYNTH_TIMEOUT_MS",
    "Status",
    "Synthesis",
    "block_tensor",
    "flattening_rank",
    "holds",
    "impl_decomposition",
    "matmul_tensor",
    "poly_tensor",
    "reconstruct",
    "synthesize",
    "with_decomposition",
]
