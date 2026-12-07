"""OEIS A382454 - Tchoukaillon game solutions with n seeds and 2n pits.

This is the original Python code from the OEIS A382454 entry
(https://oeis.org/A382454), analyzed by quadfix as `tchoukaillon_loop` in
`library.toml`. It computes the sequence via a triple-nested loop with a
hidden O(n) slice copy `np[:n+1]` inside the outer iteration.

Sequence: a(0)=1, a(1)=2, a(2)=9, a(3)=49, a(4)=285, a(5)=1717, ...

quadfix analysis (run with `python -m quadfix samples/tchoukaillon.py --run
--input-gen "lambda n, rng: [(n,)]" --sizes 10,20,30`):
  * loops: 3 (0 amortized), nested-loop bound: O(n^3)
  * hidden cost: `np[:n + 1]` slice copies its elements every iteration
  * measured growth: ~n^2.83 (slope 2.83; lines 6423 44778 144135 at n=[10,20,30])

The fixed version `samples/tchoukaillon_fixed.py` (library impl
`tchoukaillon_prefix`) replaces the O(j) inner loop with a single prefix-sum
difference per element, dropping the static bound to O(n^2) and the measured
slope to ~1.84.
"""


def a(n: int) -> int:
    if n == 0:
        return 1
    p = [1]
    for j in range(1, (n << 1) + 2):
        np = [0] * (len(p) + j - 1)  # allocate growing array
        for k in range(len(p)):  # outer loop
            for l in range(j):  # inner loop
                if (kl := k + l) <= n:
                    np[kl] += p[k]
        p = np[: n + 1]  # slice copy each iteration
    return p[n]


if __name__ == "__main__":
    print([a(n) for n in range(8)])
