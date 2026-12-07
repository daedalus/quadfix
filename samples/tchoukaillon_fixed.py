"""OEIS A382454 - Tchoukaillon game solutions, O(n^2) prefix-sum rewrite.

This is `tchoukaillon_prefix` in `library.toml`: a behaviour-equivalent rewrite of
`samples/tchoukaillon.py` (the OEIS A382454 Python code) that lowers the static bound
from O(n^3) to O(n^2). Same sequence: a(0)=1, a(1)=2, a(2)=9, a(3)=49,
a(4)=285, a(5)=1717, ...

What changed vs `samples/tchoukaillon.py`:
  * The O(j) inner loop over `l` is replaced by a prefix-sum (cumulative)
    array `pre`, built once per outer iteration.
  * Each element of the new `p` is computed by a single O(1) prefix-sum
    difference inside one list comprehension, so the per-iteration cost is
    O(len(p) + j) instead of O(len(p) * j).
  * The hidden `np[:n+1]` slice copy each iteration is gone: the
    comprehension already caps the new `p` to length `m <= n+1`.

quadfix analysis (`python -m quadfix samples/tchoukaillon_fixed.py --run
--input-gen "lambda n, rng: [(n,)]" --sizes 10,20,30`):
  * loops: 3 (0 amortized), nested-loop bound: O(n^2)
  * no hidden cost line
  * measured growth: ~n^1.84 (slope 1.84; lines 977 3437 7433 at n=[10,20,30])

Equivalence to the original is checked by `quadfix` (exhaustive n=0..20 plus
random tests, see `tests/test_tchoukaillon.py`). A Z3 bounded-equivalence proof is
blocked by `range(1, 2*n+2)` needing a concrete `n`, the same constraint that
bites `factorial` and `primes_upto`; the `n << 1` bitshift is no longer a
blocker thanks to concrete-shift support in `proof.py`.
"""


def a(n: int) -> int:
    if n == 0:
        return 1
    p = [1]
    for j in range(1, (n << 1) + 2):
        m = min(len(p) + j - 1, n + 1)
        pre = [0]
        for x in p:  # prefix sum build
            pre.append(pre[-1] + x)
        L = len(p)
        p = [
            pre[min(i, L - 1) + 1] - pre[max(0, i - j + 1)] for i in range(m)
        ]  # single comprehension
    return p[n]


if __name__ == "__main__":
    print([a(n) for n in range(8)])
