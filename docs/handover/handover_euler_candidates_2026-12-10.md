# Handover: library candidates from `project_euler_dirty` (2026-12-10)

Source: `daedalus/project_euler_dirty` (`lib/math.py`, `utils/`, every file under `problems/*/`, and its `quadfix_report.md`). Baseline: 142 specs in `SPECS`. None of the specs proposed below exist yet (checked against `SPECS`, 2026-12-10). The Euler files are source material only: they import `gmpy2`/`sympy`, use globals and helper functions, and several do not parse (`p26`, `p35`, `p54`, `p98a`, `p122b`, `p39_probabilistic`; `p346` is partly Maple). Oracles come from the definition, and impls are written fresh per `docs/LIBRARY_ANATOMY.md` (one function, bare namespace, no new runtime dependencies).

Rules for every item: the same as in `handover_library_candidates_2026-12-05.md` § "Rules for every item".

Verification status: the slow ≡ fast claims marked ✓ were checked on small inputs on 2026-12-10 (throwaway script, not committed): `streak_count`, `eulercoin_sum`, `reciprocal_pair_count`, `max_square_remainder`, `coprime_pair_count`, `right_triangle_count`, `prime_pair_connection`, and the p760 identity. Everything else, including the decoy counterexamples not marked ✓, is untested.

Reconcile with the 2026-12-05 handover: its "divisor batch (`number_of_divisors`, `sum_of_divisors`, `euler_phi`, `totients_upto`)" is the same family as Tier E2 below. Build one set, not both. Its line "`project_euler/`: fixed answers" refers to `the_algorithms_python`, not this repo.

## Already covered (no new spec: add as `identify()` surface forms or extra impls)

| Euler code | existing spec |
|---|---|
| `lib/math.py: fib`, `p2`, `p25` | `fibonacci` |
| `nCr`, `p15`, `p53.combinatorial` | `ncr` |
| `mulmod` | `mulmod` |
| `is_prime`, trial division | `is_prime` |
| `A000041`, `partitions`, `p76.P` | `partition_count` |
| `find_period_of_integer_seq`, `p64_large.find_period2` | `integer_period` |
| `find_coeffs_for_euler_quadratic` (p27) | `euler_quadratic_primes` |
| `group_intersection` (p60) | `unique_intersection` |
| `is_pandigital` | `subset_check` |
| `list_to_dict_compact` | `count_each` |
| `utils/sudoku.py`, `p96` | `sudoku` |
| `is_subset_sum` (broken as written: calls a missing `isSubsetSum`) | `subset_sum` |
| `p149.max_subarray` | `max_subarray` / `max_subarray_ninf` |
| `p10_slow.sieve`, `p10` | `primes_upto` |
| `padic2` (p231b) | `legendre` |
| `p5` (`lcm` fold) | none needed: already linear |
| list membership in loops (`p42`, `p60`, `p74`, `p88`, `p95`, `p125`) | `filter_in` / `unique` |

Extra impl for an existing spec:

- `partition_count`: the pentagonal-number recurrence (`p78.A000041`), O(n^1.5), against today's O(n²) coin-change DP. Re-measure the ranking (LIBRARY_ANATOMY: "the ranking winner must be decisive").

## Tier E1: the repo has both the slow and the fast version (cheapest; do first)

| spec | slow (file) | fast (file) | decoy (minimal failure) |
|---|---|---|---|
| `multiples_sum` (n) | `p1.p1` generator sum, O(n) | `p1.p1_fast` inclusion–exclusion, O(1) | forget to subtract multiples of 15: n=16 → 75 ≠ 60 |
| `figurate_intersection` (i) | `p45.p45_slow` triple loop | `p45.p45` inverse of the pentagonal formula | hexagonal index without the `+1` rounding |
| `streak_count` (s, N) ✓ | `p601.P`: streak of every n < N | `p601.P2`: `(N-2)//lcm(1..s) - (N-2)//lcm(1..s+1)`, O(s) | the first term only (drops the `s+1` correction) |
| `eulercoin_sum` (inc, mod), `gcd(inc, mod) == 1` ✓ | `p700.downwards`: walks `k*inc % mod`, O(mod) | `p700.p700_fast`: lo/hi subtraction walk, about O(log mod) steps | stop at the first non-decreasing step |
| `prime_pair_connection` (p1, p2) ✓ | `p134.p134`: tries x = 0, 1, … until `int(str(x)+str(p1)) % p2 == 0` | `p134b`: `invert(10^d, p2)`, O(log p2) | uses `10^(d-1)`: wrong digit count |
| `totient` (n) | `p69/p70.calc_phi`: count of gcds, O(n) | `calc_phi_2`: trial factorisation, O(√n) | `calc_phi_2` as written: `int(n / p)` float division is wrong above 2^53 |
| `binom_prime_factor_sum` (n, r) | `p231.p231`: factors the huge C(n, r) | `p231.p231b`: Legendre over primes ≤ n (reuses `legendre`) | count each prime once (no multiplicity) |
| `totient_chain_lengths` (L) | `p214.p214`: walks each chain | `p214.p214b`: `PHI[i] = PHI[PHI[i]] + 1` memo, O(L) after the sieve | off-by-one at `PHI[1]` |
| `reciprocal_pair_count` (n) ✓ | `p108g`: loop over x ≤ y, O(n²) per n; `p110.nsols` O(n) | `xA018892`: `(τ(n²) + 1) // 2`, O(√n) | `τ(n²) // 2`: misses x = y = 2n |
| `divisor_power_summatory` (n, k, M) | `p401.solve`: O(√n) terms plus the O(n) definition `Σ (n//j)·j^k` | `p401b`: blocks of equal `n//l`, O(√n) | block bound `n//(n//l)` off by one |
| `floor_div_sum` (n) | `p108b_.A006218`: `Σ len(divisors(k))`, O(n√n) | the same block loop, O(√n) | the hyperbola formula without the `- isqrt(n)^2` term |
| `prefix_recurrence` (n) | `p114a.compute`: `sum(ways[:n-3])` inside the loop, O(n²) | running prefix sum, O(n) | prefix one index too long |

## Tier E2: number-theory tables (one sieve instead of per-n work)

Shared shape: arity 1 (`n`), returns the list for `0..n`. The slow form calls a per-n function in a loop, O(n√n) or O(n²). The fast form is a sieve, O(n log n) or O(n log log n). The worst model is n itself, so the slope is decisive.

| spec | slow (Euler call sites) | fast | decoy |
|---|---|---|---|
| `aliquot_sums_upto` | `aliquot_sum`/`prop_div` per n (p21, p23, p95) | add d to every multiple of d | include n itself (σ instead of s) |
| `divisor_counts_upto` | `tau`, `cfac` per n (p12, p179, `A000005`, `A048691`) | +1 for every multiple | `p12.cfac`: adds 2 at i = √n, 36 → 10 ≠ 9 ✓; `_tau`: `while i < num // i` starting at 1, 4 → 1 ≠ 3 ✓ |
| `divisor_square_sums_upto` | `sigma(n, 2)` (p211), `p211b`'s O(n²) divisor lists | add d² to every multiple | skip d = n |
| `totients_upto` | `calc_phi` per n (p69, p70, p342, p512, `A002088`) | totient sieve | multiply by (p-1)/p once per prime power instead of once per prime |
| `mobius_upto` | `Moebius` (p193, flagged O(n²) by the report), `mu` per n (p464) | linear sieve, O(n) | never zero the multiples of p² |
| `smallest_factor_upto` | `factor_range`: trial division by every p < n, O(n²); `p521.smpf` | spf sieve | largest factor instead of smallest |
| `radicals_upto` | `p124`: all primes per n, O(n·π(n)); `radical` per n | product sieve (`p124b` already does it) | multiply p for every prime power (p^e instead of p) |
| `first_n_primes` | `prime_sieve(l)`, `p7`: each candidate against every earlier prime | sieve with the bound `n(ln n + ln ln n)` | bound too small for n < 6 |
| `smallest_prime_factor_sum` | `p521.S` | spf sieve, then sum | include 1 |
| `squarefree_count` | per-n `is_squarefree` | `Σ μ(d)·(n // d²)` over d ≤ √n | `p193` and `p193b` as written: `int((n±1)/d²)` and their range bounds are both wrong (p193 fails at n=1, p193b at n=2) ✓ |
| `semiprime_count` | `p187`: nested `next_prime` loops | `Σ_{p ≤ √L} (π(L//p) - π(p) + 1)` over a prime table | drop the `+1` (p² terms) |
| `smooth_count` (L, B) | `is_hamming_number` per n | DFS over the primes ≤ B, O(answer) | strict `< L` vs `≤ L` |
| `cube_full_divisor_count` | `p694.s` per n | `Σ ⌊N/c⌋` over cube-full c | cubes of primes only |
| `eight_divisor_count` | `p501.test7`: divisor list per n | the p⁷, p³q and pqr cases with prime counting (`p501d`) | count p³q with p = q |

## Tier E3: quadratic or cubic loops with a near-linear fix

| spec | slow (file) | fast | decoy |
|---|---|---|---|
| `gcd_pair_sum` (N) | `p625.G`: Σ gcd(i, j), i ≤ j ≤ N, O(N² log N) | `Σ d·Φ(N//d)` with a totient sieve (the file has the Pillai idea in `sum_gcd`) | the pairs i < j only (drops the diagonal) |
| `coprime_pair_count` (n) ✓ | `p355.Co`: gcd over `combinations(1..n, 2)`, O(n²) | `Σ_{j=2..n} φ(j)` | include j = 1, giving an extra pair |
| `range_lcm_sum` (N) | `p858.G`: `reduce(lcm, range(s1, s2+1))` for every pair, O(N³) | running lcm for each s1, O(N²) | running product instead of lcm |
| `balanced_mobius_ranges` (n) | `p464.C`: `PN(a, b)` rescans the range inside a double loop, O(n³) | prefix counts of μ = ±1, O(n²) | prefix one index short |
| `max_window_product` (s, k) | `p8`, `p11`: `reduce(mul, window)` for each window, O(nk) | running product that resets at zeros, O(n) | divide out the leaving digit without zero handling |
| `longest_prime_run_sum` (primes, L) | `p50`: `sum(primes[a:a+b])` in a double loop, O(n³) | prefix sums plus an early break, O(n²) | keep the first run, not the longest |
| `range_sums_of_squares` | `p125`: `sum(SQ[i:j+1])` in a double loop | running sum for each i | — (part of the same `prefix_sums` family) |
| `sum_two_squares` (N) | `p273a.F`/`F2`: double loop over a ≤ b with a² + b² = N, O(N²) | `b = isqrt(N - a²)` for a ≤ isqrt(N//2), O(√N) | `p273a.F3`: adds `gcd(a, b) == 1` and a ≥ 1, so it computes a different spec (primitive representations only) |
| `right_triangle_count` (p) ✓ | `p39.search`, O(p³) plus `(a,b,c) not in sols` | `b = p(p - 2a) / (2(p - a))`, O(p) | allow a > b (double count) |
| `triple_with_sum` (n) | `p9`: O(n²) | the same formula, O(n) | return the first (a, b) without checking a < b |
| `median_pairwise_product` (seq) | `p793.M`: all n² products, then sort | binary search on the value plus two pointers, O(n log n · log V) | lower median for even counts |
| `hybrid_integer_count` (B, L) | `p800`: double loop with `is_prime` on both | prime list plus two pointers on `q·log p + p·log q`, O(π) | float log without an exactness guard |
| `power_of_two_with_prefix` (L, n) | `p686`: `str(1 << j)` each step, O(j) per step, O(n²) total | fractional part of `j·log10 2` against the prefix bounds, O(1) per step | float drift: the spec must bound j (fits the `timed` precedent) |
| `abundant_sum_free` (l) | `p23`: double loop over the abundant numbers | bitset shift-OR (as `subset_sum`) | count sums > l |
| `max_square_remainder` (a) ✓ | `p120`: max over n of `((a-1)^n + (a+1)^n) mod a²`, O(a²) | `2a·((a-1)//2)`, O(1) | `2a·(a//2)` |

## Tier E4: DP, combinatorics, digit DP

| spec | slow (file) | fast | decoy |
|---|---|---|---|
| `triangle_max_path` (rows) | `p18.p18`: recursion on slices, exponential | bottom-up row fold, O(cells) | greedy best child (`falling_path_sum`/`minimum_cost_path` do not cover the triangle shape) |
| `coin_change_ways` (coins, amount) | `p31`: one nested loop per coin | `ways[a] += ways[a - c]`, coin loop outermost | amount loop outermost: counts orderings |
| `prime_partition_count` (n) | `p77`, `p77_o`: Euler transform with a factorisation per k | coin-change DP over the primes ≤ n | include 1 as a "prime" |
| `assignment_max` (matrix) | `p345b`: permutations, O(n!); `p345`: combinations of cells | bitmask DP, O(2ⁿ·n) | `p345d` greedy by row: `[[3,2],[3,1]]` → 4 ≠ 5 ✓; `p345c` corner heuristic |
| `collatz_longest` (ub) | `p14`: each chain from scratch | memo table | cap the memo below the chain's peak values |
| `digit_chain_terminal` (L) | `p92` (square digits), `p74` (digit factorials with a list `tmp not in tmps`) | memo, or dedupe by digit multiset | stop at the first repeat (p74 semantics) |
| `restricted_strings_count` (R) | `p191`: enumerates `product("OAL", repeat=R)`, O(3^R) | state DP over (late used, trailing absences), O(R) | `p191.count_prize_string`: its early `break` stops the scan too soon |
| `subset_sum_counts` (arr) | `p249`: `combinations` plus `sum`, exponential; `p201` | count DP over sums, O(n·S) | the 0/1 boolean (that is `subset_sum`) |
| `nth_permutation` (items, n) | `p24`: `list(permutations(items))[n]`, O(k!) | factorial number system, O(k²) | 1-based n |
| `count_larger_perms` (n) | `p862.T`: enumerates the permutations of the digits | multiset permutation counting, O(k²·10) | count equal permutations as larger |
| `digit_count_upto` (n, d) | `p156.count`: string per number, O(n log n) | digit DP, O(log n) | wrong for d = 0 (leading zeros) |
| `digit_sum_constrained_count` | `p164`, `p290`, `p217`, `p171`, `p845` | digit DP | pick one spec shape for the family; do not add five |
| `next_poly_term` (ys) | `p101.lagrange_interpolation` per prefix, O(n³) in total | finite differences, O(n²) in total | Lagrange with float division (`/`) |

## Tier E5: cycles, orders, continued fractions, modular

| spec | slow (file) | fast | decoy |
|---|---|---|---|
| `multiplicative_order` (a, n) | `cycleLength` (p26), `MultiplicativeOrder_simple`, `p129.A`/`period`: O(n) steps | `MultiplicativeOrder_fast`: test the divisors of φ(n) | `MultiplicativeOrder_simple` as written starts at k = 2: (a=1, n=5) → 2 ≠ 1 ✓ |
| `sqrt_cf_period` (n) | `p64`: 4500-bit float expansion, then `find_period` | exact integer `(m, d, a)` recurrence until `a == 2·a0`, O(period) | float `contFrac` (`p64_large`): precision loss on long periods |
| `pell_min_x` (D) | `p66`: brute search over x, y | convergents of the √D continued fraction | return the first even-period convergent without checking |
| `farey_count_between` (L) | `p73`: double loop with gcd, O(L²) | Stern–Brocot recursion, or a Möbius count | count the endpoints 1/3 and 1/2 |
| `tetration_mod` (a, k, m) | `p188`/`p282b` `ak` | `p282.modtetration`: φ tower | `ak` as written reduces the exponent mod m: (2, 3, 3) → 2 ≠ 1 ✓ |
| `chinese_remainder` (residues, moduli) | brute search over 0..∏m | `p271.chinese_remainder` / `utils/crt.py` | moduli not coprime unchecked |
| `cube_roots_of_unity_count` (n) | `p272.C`: `pow(x, 3, n) == 1` for every x, O(n) | 3^(primes ≡ 1 mod 3), ×3 when 9 divides n | forget the 9 case |
| `largest_idempotent` (n) | `p407.M`: `pow(a, 2, n) == a` downward, O(n) | CRT over splits of the prime powers | ignore the trivial a = 1 |
| `pisano_period` (n) | `p853.fibmodp` over composite n | lcm over prime powers (`A001175`) | p^(k-1)·π(p) for p = 2, 5 |

## Algebraic identities (analyzer hints or constant-factor impls, not new specs)

- `p760`: `(m ^ n) + (m & n) + (m | n) == 2 * (m | n)` ✓.
- `p6`: `(Σ k)² − Σ k²` has a closed form (as `tri_pairs`).
- `p28`: the diagonal sum of an n×n spiral is a cubic in n, so filling the O(n²) grid is unnecessary.
- `p85`: rectangles in an m×n grid = `m(m+1)n(n+1)/4`.
- `p19`: day-of-week counting needs no day-by-day `timedelta` walk.

## Skip

- Output-sized or already linear: `p62`, `p98*` (anagram hashing), `p29`, `p87`, `p32`/`p38`/`p43` (pandigital permutations).
- Domain-specific with no clean oracle: `p54` (poker), `p59` (xor key search), `p89`/`p610` (Roman numerals), `p17` (number names).
- Research-grade or expensive to model: `p273` family (Brahmagupta convolution), `p433` (Euclid step sums), `p127` (abc-hits), `p135`, `p141`, `p142`, `p248`, `p266`, `p429`, `p801`, `p840`.

## Pending

Historical: this list is from the dates above and later work closed much of it
(check `SPECS` before acting on an item).

- Tier E1: done, one commit per problem. `prefix_recurrence` is `block_fill_count`; `totient`'s decoy drops the leftover prime (the float one fails only above 2^53); `eulercoin_sum` batches the lo/hi walk (unbatched it is O(m) at `inc = m - 1`).
- Tier E2: done 2026-12-10, one commit per problem, and it is the divisor batch: `number_of_divisors` → `divisor_counts_upto`, `sum_of_divisors` → `aliquot_sums_upto` (σ = s + k), `euler_phi` → the existing `totient`, `totients_upto` as is. Departures from the table: the references are the O(n²) per-k scans (`k // i` for every `i <= k`, as Euler 21's `prop_div`), not the O(n√n) √k trial forms, whose slope gap to an O(n log n) sieve is under the 0.3 `SLOPE_MARGIN` at the test sizes (the √k forms are identified as surface forms); `divisor_counts_upto` keeps `cfac` as a second decoy and adds a sieve-to-`n // 2` decoy for the TLA+ model; `divisor_square_sums_upto`'s decoy starts the multiples at `2d`; `mobius_upto`'s oracle is the defining sum `Σ_{d | k} μ(d) = [k = 1]`; `squarefree_count`'s decoy is p193b's `(n - 1) // d²` (fails at 1 for `k <= n`; p193's `int((n + 1) / d²)` fails at 1 too); `semiprime_count` and `eight_divisor_count` use Lucy's prime counting, O(n^(3/4)); `smooth_count` grows with `B = L // 4`; `first_n_primes` and `smooth_count` take `ProofDomain(nested=True)` (`--prove` unsupported: an unbounded `while` / two ints); Euler 694's `S(10^4)` is 13344.
- Tier E3, first seven: done 2026-12-10, one commit per problem: `gcd_pair_sum`, `coprime_pair_count`, `range_lcm_sum`, `sum_two_squares`, `right_triangle_count`, `max_window_product`, `power_of_two_with_prefix`. Departures from the table: `coprime_pair_count`'s decoy counts `φ(1)` (1 gives 1); `sum_two_squares` counts the pairs `0 <= a <= b` (F2 with `N` itself included, so 0 counts `0² + 0²`), with `F3` as the decoy; `range_lcm_sum` and `right_triangle_count` measure at `N // 2` (their cubic references would pass the line budget at the test sizes); `max_window_product` takes items `>= 0` (Euler 8's `max` starts at 0) and keeps `ProofDomain(with_k=True)`: the reference against the decoy reports `unsupported` (`//` on a symbolic item), checked in its own test, not in `EULER_UNSUPPORTED`; `power_of_two_with_prefix` takes a third argument, `limit` (the `n`-th `j < limit`, -1 if fewer). The table's float-drift note was right: unbounded, the reference never stops on other specs' inputs (`str` accepts anything), so each identification ran about 1 s per two-argument spec until `str` hit its 4300-digit limit. Its replacement trusts the float only more than `1e-6` from a bound while `j <= 10^9`, redoes the step in 60-digit decimals nearer, and decides on `1 << j` within `1e-30`. Euler 686's full answer (`j` about 1.9·10⁸) is out of test range.
- Next: the rest of Tier E3 (`balanced_mobius_ranges`, `longest_prime_run_sum`, `triple_with_sum`, `median_pairwise_product`, `hybrid_integer_count`, `abundant_sum_free`, `max_square_remainder`; `range_sums_of_squares` joins `prefix_sums`), `assignment_max`, then E4/E5.
- Tier E4 combinatorics: `nth_permutation` done 2026-12-18 (positional `itertools.permutations` order, `None` outside `[0, k!)`); `count_larger_perms` done 2026-12-18 (distinct integers, `n >= 0`); `restricted_strings_count` done 2026-12-19 (spec cases `days <= 8`: identify's budget is a tenth of the line budget); `subset_sum_counts` done 2026-12-19 (ints >= 0, a count per sum `0..sum(items)`); `prime_partition_count` done 2026-12-19 (the reference is the unmemoised include/skip recursion; the Euler-transform form is not a library impl). The rest of E4 is not combinatorics and stays pending.
- Tier E4, the rest: done 2026-12-19, one commit per problem: `triangle_max_path`, `collatz_longest`, `square_digit_chain_count`, `digit_count_upto`, `next_poly_terms`. Departures from the table: `digit_chain_terminal` is `square_digit_chain_count` (Euler 92's count below `limit`); a memo cuts only each chain's constant, so the fast side is a digit DP per digit-square sum, and the p74 first-repeat loop is its decoy. `collatz_longest`'s memo table is a log factor (slope 1.49 against 0.72 at 50–200), not a slope class. `next_poly_term` is `next_poly_terms`: one term per prefix, as the O(n³) total implies; the fast side is one difference table. `digit_sum_constrained_count` stays pending: no spec shape picked.
- Tier E5: `cube_roots_of_unity_count` and `farey_count_between` done 2026-12-19, one commit each (`farey_count_between`'s scan, with C `gcd`, wins below 40: exact ints there read a table). `largest_idempotent` dropped: the downward scan stops at the first idempotent, which for most composite n lies a few steps below n, so any replacement pays factoring where the scan is nearly free (a hybrid that scans the top 8√n first still lost on 175 of 448 sampled n, by up to 1.34×): no never-slower form (Rule 33). The rest done 2026-12-21, one commit per problem: `chinese_remainder` (egcd merge against the 0..∏m scan, residues read as (x − r) % m == 0 so unreduced residues are the same congruence), `sqrt_cf_period` (the exact (m, d, a) recurrence against a decimal expansion whose precision and length grow together; the float64 and half-window-block decoys are p64_large's shapes), `pell_min_x` (convergents of √D against the y-scan; squares stay out of the cases: no solution exists with y ≥ 1, so the scan never ends), `tetration_mod` (the φ tower against the exact big-int tower, timed: the work hides in the C pow). `pisano_period` dropped, the `largest_idempotent` pattern confirmed by measurement (2026-12-21, throwaway script, not committed): the factor form (π(p) by order tests over the divisors of p ∓ 1, π(p^k) = p^(k−1)·π(p), lcm) is slower than the fibmodp scan on 15/17 Fibonacci numbers up to F(19) (up to 2.98× at n = 4181) and on 32/300 random n below 5000 (up to 1.45×); every hybrid cutoff (scan 24/40/64/96 steps first, then factor) still loses up to 7.3× on ~500 of the 2998 n below 3000, exactly where π(n) sits just past the cutoff: no never-slower form (Rule 33).
- Formal models per item (TLC pass + decoy violation, Rule 20).
