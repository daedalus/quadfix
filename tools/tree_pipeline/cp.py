"""Tensor decompositions for tensor.py: nonnegative CP (HALS) and Tucker (HOOI) of 3-way arrays.

  ncp_hals    X ~ sum_r a_r o b_r o c_r with every factor >= 0
  corcondia   Bro's core consistency of a CP fit: 100 = trilinear, < 50 = overfactored
  congruence  mean Tucker congruence of two CP fits, components matched greedily
  tucker_fit  fit of the HOOI Tucker model at given mode ranks

Fits are 1 - ||X - X_hat|| / ||X||; an all-zero X fits 1.
"""

import numpy as np

FLOOR = 1e-12  # HALS keeps factors strictly positive: a zero column never comes back
HOOI_ITERS = 30


def unfold(x, mode):
    """Mode-`mode` matricization, e.g. (I, J, K) -> (J, I*K) for mode 1."""
    return np.moveaxis(x, mode, 0).reshape(x.shape[mode], -1)


def khatri_rao(a, b):
    """Column-wise Kronecker product: (I, R), (J, R) -> (I*J, R)."""
    return (a[:, None, :] * b[None, :, :]).reshape(-1, a.shape[1])


def reconstruct(factors):
    return np.einsum("ir,jr,kr->ijk", *factors)


def _fit(x, residual):
    norm = np.linalg.norm(x)
    return 1.0 - residual / norm if norm else 1.0


def _hals_mode(x_mode, others, a):
    """One HALS sweep over the columns of a, the factors of the other modes fixed."""
    # quadfix false positive: reports O(n^2), but the loop runs over the rank (<= 8) columns.
    m = x_mode @ khatri_rao(*others)
    g = (others[0].T @ others[0]) * (others[1].T @ others[1])
    for r in range(a.shape[1]):
        a[:, r] = np.maximum(FLOOR, a[:, r] + (m[:, r] - a @ g[:, r]) / max(g[r, r], FLOOR))


def ncp_hals(x, rank, seed, iters):
    """Nonnegative CP: (factors, fit). Modes 1 and 2 unit columns, scale in mode 0."""
    # quadfix false positive: reports O(n^2*iters), but the inner loop runs over the 3 modes.
    rng = np.random.default_rng(seed)
    factors = [rng.random((s, rank)) for s in x.shape]
    unfolded = [unfold(x, m) for m in range(3)]

    # block coordinate descent: each mode's columns in turn, the other two fixed
    for _ in range(iters):
        for m in range(3):
            others = [factors[k] for k in range(3) if k != m]
            _hals_mode(unfolded[m], others, factors[m])

    # e.g. a column [2, 0] in mode 1 becomes [1, 0], its 2 moves to mode 0
    for m in (1, 2):
        norm = np.linalg.norm(factors[m], axis=0)
        factors[m] /= norm
        factors[0] *= norm
    return factors, _fit(x, np.linalg.norm(x - reconstruct(factors)))


def corcondia(x, factors):
    """Core consistency: the least-squares Tucker core on the CP factors vs the identity."""
    rank = factors[0].shape[1]
    proj = [np.linalg.pinv(f) for f in factors]
    core = np.einsum("ai,bj,ck,ijk->abc", *proj, x)
    ident = np.zeros((rank,) * 3)
    ident[np.arange(rank), np.arange(rank), np.arange(rank)] = 1
    return float(100 * (1 - ((core - ident) ** 2).sum() / rank))


def _unit_columns(a):
    norm = np.linalg.norm(a, axis=0)
    return np.divide(a, norm, out=np.zeros_like(a), where=norm > 0)


def congruence(f, g):
    """Mean over components of prod_modes cos(f_r, g_s), best s per r taken greedily."""
    # quadfix false positive: reports O(n^2), but both loops run over the rank (<= 8) components.
    cong = np.ones((f[0].shape[1], g[0].shape[1]))
    for a, b in zip(f, g, strict=True):
        cong *= _unit_columns(a).T @ _unit_columns(b)

    # strongest component first, each partner used once
    used, total = set(), 0.0
    for r in np.argsort(-cong.max(1)):
        s = max((j for j in range(cong.shape[1]) if j not in used), key=lambda j: cong[r, j])
        used.add(s)
        total += cong[r, s]
    return float(total / len(cong))


def _project(x, bases, skip):
    """x multiplied by bases[k].T on every mode k except skip."""
    for k, u in enumerate(bases):
        if k != skip:
            x = np.moveaxis(np.tensordot(u.T, np.moveaxis(x, k, 0), 1), 0, k)
    return x


def tucker_fit(x, ranks):
    """HOOI from the HOSVD start; fit from the core norm (orthonormal bases)."""
    # quadfix false positive: reports O(n^3), but the loops run HOOI_ITERS x 3 modes x 3 modes.
    bases = [
        np.linalg.svd(unfold(x, m), full_matrices=False)[0][:, :r] for m, r in enumerate(ranks)
    ]
    for _ in range(HOOI_ITERS):
        for m in range(3):
            y = _project(x, bases, m)
            bases[m] = np.linalg.svd(unfold(y, m), full_matrices=False)[0][:, : ranks[m]]
    core = _project(x, bases, None)
    residual = np.sqrt(max(np.linalg.norm(x) ** 2 - np.linalg.norm(core) ** 2, 0.0))
    return float(_fit(x, residual))
