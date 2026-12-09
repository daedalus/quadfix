# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

### Added
- `fibonacci` problem: `F(n)` for integers `n >= 0` (`F(0) = 0`, `F(1) = 1`). Reference: `fibonacci_recompute`, every prefix recomputed from scratch, O(n^2) (the naive recursion is a surface form: unbounded at the ranking sizes). Replacement: `fibonacci_loop`, the running pair, O(n). One decoy (`fibonacci_seeds_decoy`, seeds `(1, 1)`; `f(0)` gives 1, not 0). `--prove` reports `unsupported` (`range(n)` needs a concrete `n`). TLA+ model `Fibonacci` with a decoy cfg
- `min_coins` problem: fewest coins (unlimited supply) summing to `amount`, `-1` if impossible (denominations `>= 1`, `amount >= 0`). Reference: `min_coins_rec`, try every coin as the next one with no sharing between sub-amounts (exponential on dense coin sets; the growth shape `coins = [1, n//2]` keeps it quadratic and measurable). Replacement: `min_coins_dp`, best count per amount built upward, O(amount · coins); non-positive denominations are skipped on both forms. One decoy (`min_coins_greedy_decoy`, greedy largest-first; `[1, 3, 4]` for 6 gives 3, not 2). `--prove` reports `unsupported` (the `(coins, amount)` shape has no prover domain). TLA+ model `MinCoins` with a decoy cfg
- Six interview-classic problems, each a quadratic reference with a linear replacement: `daily_temperatures` (backward monotonic stack), `valid_parentheses` (stack), `first_missing_positive` (hash set), `move_zeroes` (write-pointer swap), `min_subarray_len` (sliding window) and `first_unique` (`Counter`). Fast paths take exact ints (or `str` for `first_unique`) and keep the reference loop otherwise: `move_zeroes` also for mixed zero spellings, `min_subarray_len` for negative items and `t < 1`. Two decoys each. `--prove` finds the decoy counterexamples on the integer-list problems and reports `unsupported` on `valid_parentheses` (string) and the `first_missing_positive` count decoy (membership loop). TLA+ models `DailyTemperatures`, `ValidParentheses`, `FirstMissingPositive`, `MoveZeroes`, `MinSubarrayLen`, `FirstUnique`, each with a decoy cfg
- `mulmod` problem: `a * b mod m` for an integer `a`, `b >= 0` and `m >= 1`. Reference: `mulmod_loop`, one addition per unit of `b`, reduced every step, O(b). Replacement: `mulmod_builtin`, `a * b % m` on exact ints (anything else keeps the loop). `mulmod_double_add` (double-and-add over the bits of `b`, O(log b)) is a verified alternative; the recursive form `mulmod((a << 1) % m, b >> 1, m)` is identified as a surface form. Two decoys (`mulmod_unreduced_sum_decoy`, the sum never reduced; `mulmod(2, 3, 3)` gives 3, not 0; `mulmod_shift_first_decoy`, `b` shifted before its low bit is read; `mulmod(1, 1, 5)` gives 0, not 1). `--prove` finds the decoy counterexample. TLA+ model `Mulmod` with a decoy cfg
- `euler_quadratic_primes` problem: for `a, b` in `[-l, l)`, the pair whose `n^2 + a*n + b` is prime for `n = 0..k-1` with `k` largest, first pair on ties, `(0, 0, 0)` when none (`find_coeffs_for_euler_quadratic`, Project Euler 27 shape). Reference: `euler_quadratic_primes_walk` (the double loop updating the best at every step of a run) and `euler_quadratic_primes_trial`, trial division per value, O(l^2 · run · sqrt). Replacement: `euler_quadratic_primes_guarded`, prime `b` only (`n = 0` gives `b`) and a sieve below `6 l^2 + 2 l + 2` (a run is shorter than `2b`); a non-int `l` takes the plain loops. `l = 1000` in 0.05 s, `(71, -61, 971)` from `l = 972`. Three decoys (`euler_quadratic_primes_inclusive_decoy`, `_last_tie_decoy`, `_one_decoy`). No TLA+ model
- Rewrite-mechanism metadata (`src/quadfix/mechanisms.py`): which fix family resolves each rewritten library spec (running scalar/state sweep, indexed set/dict pass, monotonic stack/deque, sort + linear sweep, algebraic identity, output-bound result) and which static patterns point at which family, measured over the library corpus. Hints carry the evidence where the corpus decides a direction (`library corpus: 2/2 rewrites resolved by an indexed set/dict pass`) and stay silent where it would be a coin flip (the generic pairwise scan, 33%). The classification is machine-readable as `AIR.tags`
- Mechanism-routed identification: `identify()` probes plausible specs first, ordered by the static patterns' affinity to each spec's measured mechanism. Only the probe order changes — specs are pairwise distinct, so the result cannot; the worst case equals the plain registry scan
- Fast-form certificate (`air.fast_form_certificate`): amortized pop-guarded state over an auxiliary container with no hidden-cost pattern never appeared on the slow side of the corpus (0 of 98 rewritten slow impls, 9 of 107 fast ones). `--run` skips identification and growth for certified functions with a visible `run: skipped` reason; it never suppresses a static finding by itself
- CEGIS sketch families `running` (prefix/suffix aggregates), `best` (fold with best-so-far) and `index` (seen set/dict) in `cegis.py`. `suffix_max` is now synthesized by the `running` sketch (TLA+ `SuffixMax` updated for the synthesized form and re-checked; its decoy cfg still reports a violation). `max_profit`, `max_subarray_ninf` and `pair_count_diff` are solved too but keep their guarded library forms: `Spec.guarded` marks the 17 specs whose linear forms assume exact int/bool arithmetic, and `replacement_for` never lets an unguarded synthesized form take over a guarded spec. `tools/cegis_bench.py` benchmarks synthesis coverage per spec, sketch and mechanism (10 of 97 specs synthesized as of this change)
- Mechanical pattern rewrites (`src/quadfix/mechanical.py`): with `--rewrite`, a function that matches no spec can still get its counting `while` (literal step) rewritten to the hinted `for`-`range` form, and its list-as-queue (`append`, `pop(0)`, `insert(0, x)` and nothing else — no subscripts, no comparisons, not returned, not passed on) switched to `collections.deque`. Each pattern's edits are one group, verified against the original on the input model like a fragment; a failed group is withheld whole
- `tools/tree_pipeline/` mechanisms stage: joins `SPEC_MECHANISM` with the slow impls' AIR tags into the pattern-to-mechanism matrix (`analysis.json` `mechanisms`, report §9, selfcheck-validated: table specs must exist in the library). `extract_features.py` rows carry `air_tags`
- `power_swap_pairs` and `power_swap_ordered` problems: the number of pairs `1 <= x < y <= n` (ordered pairs `1 <= x, y <= n`, diagonal included) with `x ** y` congruent to `y ** x` modulo `n`. Reference: the double loop with two three-argument `pow` calls, O(n^2 log n). Replacement: `power_swap_pairs_rolling` and `power_swap_ordered_rolling`, a list of `y ** x` for the `y` above `x` advanced one exponent per `x` while the row `x ** y` is walked by one multiplication (the ordered count is `n` plus twice the pair count): still O(n^2) steps, a constant factor (3-4x for pairs, 3-6x for ordered) with O(n) memory, so `--run` rewrites only when the measured growth differs, which it usually does not; `n < 32`, non-`int` and `int`-subclass arguments keep the double loop. Two decoys each (`power_swap_pairs_stale_decoy`, `power_swap_pairs_diagonal_decoy`, `power_swap_ordered_no_diagonal_decoy`, `power_swap_ordered_once_decoy`). `--prove` reports `unsupported` (`range(1, n + 1)` needs a concrete `n`). TLA+ model `PowerSwap` with three decoy cfgs
- `falling_path_sum` problem: the smallest sum of a falling path through a grid — one cell per row, neighbouring rows in the same or an adjacent column. Reference: the recursive `min_cost(i, j)` over the three cells above each cell (with a memo, so it stays linear in cells). Replacements (`falling_rows`, `falling_rolling`, `falling_deque`): two rows, one row reused in place, or a monotonic deque over the last three columns — all O(rows) work per row. One decoy (`falling_deque_decoy`, the deque thresholds one step too tight; `[[0, 2], [2, 0]]` gives 2, not 0). `--prove` reports `unsupported` (a matrix is a list of lists). TLA+ model `FallingPathSum` with a decoy cfg
- `z_array` problem: for each position of a text, the length of the longest prefix of the text matching there (0 at position 0). Reference: compare the prefix with the text at every start, O(n^2). Replacement: the Z-function, whose mirrored seeds are capped by the box end, O(n). One decoy (`z_nocap_decoy`, the seed copied without the cap; `"aaa"` gives `[0, 2, 2]`, not `[0, 2, 1]`). `--prove` reports `unsupported` (a string is a nested input). TLA+ model `ZArray` with a decoy cfg
- `prefix_function` problem: for each prefix of a text, the length of its longest proper border (equal proper prefix and suffix; `pi[0] = 0`). Reference: every border candidate of every prefix, O(n^3) slice compares in C. Replacement: the KMP border automaton, following border links on a mismatch, O(n). One decoy (`pi_onejump_decoy`, a single fallback step where the link chain must be followed to 0; `"aaab"` gives `[0, 1, 2, 1]`, not `[0, 1, 2, 0]`). `--prove` reports `unsupported` (a string is a nested input). TLA+ model `PrefixFunction` with a decoy cfg
- `palindrome_radii` problem: for each centre of a text, how many odd palindromes are centred there (d1) and how many even palindromes end there (d2). Reference: expand around every centre, O(n^2). Replacement: Manacher's two passes, radii seeded from the mirror centre inside the rightmost palindrome, O(n). One decoy (`radii_odd_only_decoy`, even palindromes dropped; `"aa"` gives even `[0, 0]`, not `[0, 1]`). `--prove` reports `unsupported` (a string is a nested input). TLA+ model `PalindromeRadii` with a decoy cfg
- `lcs_length` problem: the length of the longest common subsequence of two texts (matches need not be contiguous). Reference: the two-row DP table, O(n·m). Replacement: bit-parallel LCS (Crochemore et al.), one big-int step per character of the second text with character masks of the first, popcount at the end; unhashable elements fall back to the DP. Two decoys (`lcs_substring_decoy`, longest common substring instead; `"abc"`, `"ac"` gives 1, not 2; and `lcs_bitset_noshift_decoy`, the bitset shift without the `| 1`; `"a"`, `"a"` gives 0, not 1). `--prove` reports `unsupported` (two strings are nested inputs). TLA+ model `LcsLength` with a decoy cfg
- `distinct_substrings` problem: the number of distinct non-empty substrings of a text. Reference: enumerate every substring into a set, O(n^2) memory. Replacement: a suffix automaton, summing `length[v] - length[link[v]]` over states, O(n). Two decoys (`distinct_suffixes_decoy`, counting suffixes without subtracting shared prefixes; `"aa"` gives 3, not 2; and `distinct_sam_nolink_decoy`, the automaton lengths summed without the suffix-link subtraction; `"aa"` gives 3, not 2). `--prove` reports `unsupported` (a string is a nested input). TLA+ model `DistinctSubstrings` with a decoy cfg
- `minimax` problem: the value of a game tree under optimal play (the root maximises, levels alternate min/max, leaves hold scores). Reference: plain minimax, visiting every node. Replacement: alpha-beta pruning, cutting subtrees once a bound is reached; O(n) worst case but far fewer nodes on ordered trees. Two decoys (`minimax_alwaysmax_decoy`, every node treated as max; `[[-1, 0]]` gives 0, not -1; and `minimax_badprune_decoy`, pruning on the first improvement instead of on a cutoff; `[-1, 0]` gives -1, not 0). `--prove` reports `unsupported` (a tree is a nested input). TLA+ model `Minimax` with a decoy cfg
- `alpha_beta` problem: fail-hard alpha-beta over a game tree with window [alpha, beta], returning the game-tree value clamped to the window. Reference: plain fail-hard alpha-beta in the given child order. Replacement: the same search with children tried best-first (scored by their first leaf), so cutoffs fire early on ordered trees. One decoy (`alphabeta_badbound_decoy`, fail-soft returns and no root clamp, so values escape the window; leaf `-1` with window `[0, 0]` gives -1, not 0). `--prove` reports `unsupported` (a tree is a nested input). TLA+ model `Alphabeta` with a decoy cfg
- Principal Variation Search implementations under `alpha_beta` (https://en.wikipedia.org/wiki/Principal_variation_search): the first child is searched with the full window, later children with null windows (`(alpha, alpha+1)` at a max node, `(beta-1, beta)` at a min node), and a child scoring strictly inside the window is re-searched with the full window. Reference: `pvs_plain`, PVS in the given child order. Replacement: `pvs_search`, the same search with children tried best-first (scored by their first leaf), so cutoffs fire early on ordered trees. One decoy (`pvs_no_research_decoy`, no re-search pass: a null-window score taken at face value under-scores the child; `[0, [5]]` with window `[0, 10]` gives 1, not 5). `--prove` reports `unsupported` (a tree is a nested input). TLA+ model `PrincipalVariationSearch` with a decoy cfg
- `unique_intersection` problem: the distinct items of `a` that are also in `b`, in order of first appearance in `a` (`group_intersection`: nested loops over both lists with `if x not in out`), under list membership (`is` or ==). Reference: `unique_intersection_nested` and `unique_intersection_membership`, a list scan of `b` and of the output per item, O(n·m + n²). Replacement: `unique_intersection_guarded`, a hash set of `b` and a seen set, O(n + m); an unhashable item on either side, or a one-shot iterator, falls back to the list scans. Three decoys (`unique_intersection_hash_decoy`, no fallback, raises on `[[0]]`; `unique_intersection_inter_decoy`, `list(set(a) & set(b))`, `[1, 0]` in `[0, 1]` loses the order; `unique_intersection_repeats_decoy`, no repeat filter, `[0, 0]` in `[0]` keeps both). The nested spelling with `a == b` alone is not rewritten: it drops a shared NaN that list membership keeps. `--prove` reports `unsupported` (hashing). TLA+ model `UniqueIntersection` with a decoy cfg
- `expectiminimax` problem (https://en.wikipedia.org/wiki/Expectiminimax): the value of a game tree with chance nodes under optimal play (the root maximises, adversarial levels alternate, chance nodes take the probability-weighted average of their children; integer weights are normalised by their sum, leaves hold scores). Reference: plain expectiminimax in exact `Fraction` arithmetic, visiting every node. Replacement: *-minimax bound pruning (Ballard): unsearched chance children are bounded by the global leaf range [-3, 3], so a chance node is decided as soon as a child makes the window unreachable. Two decoys (`expectiminimax_chancemax_decoy`, chance nodes treated as max; `[((1, 0), (1, 2))]` gives 2, not 1; and `expectiminimax_unnormalized_decoy`, weights never normalised; `((1, 3), (1, 3))` gives 6, not 3). `--prove` reports `unsupported` (a tree is a nested input). TLA+ model `Expectiminimax` with a decoy cfg
- Branch-and-bound search under `knapsack` (https://en.wikipedia.org/wiki/Branch_and_bound): items sorted by value/weight, depth-first include-first, pruned when the fractional-knapsack bound (remaining capacity filled greedily by ratio, splitting the last item) cannot beat the best value found (`knap_branch_bound`); items with value <= 0 are never taken, zero-weight positive items always are, and anything outside exact non-negative int weights / int values keeps the table. One decoy (`knap_branch_bound_decoy`, the bound stops at the first item that does not fit instead of the fractional fill, so it is not an upper bound; weights `[1, 2]`, values `[1, 3]`, capacity 1 gives 0, not 1). No TLA+ model
- Glob and directory expansion for file arguments in `analyze`, the `quadfix FILE` shorthand and `prove` (`src/quadfix/paths.py`): quoted patterns such as `"src/**/*.py"` work without shell globbing, a directory is searched recursively (hidden and `__pycache__` directories skipped), results are sorted and deduplicated. Several files give a list under `--json`, one SARIF run (`to_sarif_many`) and one report each; the exit status is the worst of the files. `--rewrite OUT` takes a directory for more than one file and mirrors the relative paths. `prove` skips files that lack either function. A single file keeps its previous output and exit codes
- Ten interview-classic problems, each a quadratic reference with a linear replacement: `trapping_rain_water` (two pointers), `min_window` (sliding window), `product_except_self` (prefix/suffix products), `candy` (two passes), `gas_station` (one-pass greedy), `rotate_array` (three reverses), `merge_intervals` (sort and scan), `jump_game` (farthest reach), `longest_unique` (sliding window) and `container_water` (two pointers). Fast paths take exact ints (or `str`) and keep the reference loop otherwise. Two decoys each. `--prove` finds the decoy counterexamples on the integer-list problems and reports `unsupported` on the string, interval, pair-of-lists, `range()`-bound and `k` problems. TLA+ models `TrappingRain`, `MinWindow`, `ProductExceptSelf`, `Candy`, `GasStation`, `RotateArray`, `MergeIntervals`, `JumpGame`, `LongestUnique`, `ContainerWater`, each with a decoy cfg (two for `MergeIntervals` and `ContainerWater`)
- `mult`: a verified quarter-square implementation (`mult_quarter_square`), `x * y = floor((x + y)^2 / 4) - floor((x - y)^2 / 4)`, exact on ints. It is a library alternative, not the ranked replacement: two squarings and a division cost more than the builtin `x * y`. It keeps the repeated-addition loop for non-`int` arguments and `y <= 0`. Tests cover wide-int exactness, the float-division counterexample and constant line growth.
- `tchoukaillon` problem: OEIS A382454, the number of solutions winning the Tchoukaillon game with `n` seeds and `2n` pits (equivalently the Mahonian number `M(2n+1, n)`, permutations of `{1..2n+1}` with `n` inversions). Reference: the OEIS Python code verbatim (`tchoukaillon_loop`), a triple-nested loop with a hidden `np[:n+1]` slice copy every iteration, O(n^3). Replacement: `tchoukaillon_prefix`, prefix sums replace the `O(j)` inner loop and the slice copy, O(n^2), timed. One decoy (`tchoukaillon_off_by_one_decoy`, drops the `+1` on the first prefix index; `a(1)` returns 0, not 2). `samples/tchoukaillon.py` and `samples/tchoukaillon_fixed.py` are the two forms as user-facing programs. `--prove` reports `unsupported` (the `n << 1` bitshift is now walkable, but `range(1, 2*n+2)` needs a concrete `n`).
- `--prove` supports `<<` and `>>` by a *concrete* non-negative shift amount: they lower to Z3 Int multiplication by `2**k` and floor division by `2**k` (Z3's `/` on Int is SMT-LIB floor division, matching Python's `//`). Symbolic and negative shift amounts stay `unsupported` (`2 ** k` is nonlinear; `n << -1` raises `ValueError` in Python). Reflected shifts (`1 << n`) stay `unsupported`. Closes the lshift blocker that previously stopped the prover on any code using `n << 1` inside a loop.
- `tools/tree_pipeline/`: static analysis of the `[[impl]]` parse trees (census, spec strata, slow→fast playbook, decoy near-miss diffs, clone groups, predictability). `tools/tree_pipeline/run.sh`; output written outside the repo
- `gcd`, `mult`, `powmod`, `sub_mod`, `sub_divmod`, `legendre`, `prime_factors`, `pow10` problems, from the loops in daedalus/math. Reference: subtraction gcd,
  repeated addition, one multiply per exponent unit, subtract-until-smaller (mod and divmod), scan of `x^2 mod q`, trial division by every `i < n`, shift-and-add by ten.
  Replacement: Euclid's remainder step, `x * y`, three-argument `pow`, `%` and `divmod`, Euler's criterion (after trial division proves `q` prime, else the scan),
  trial division to `sqrt(n)`, `x * 10 ** (p - 1)`. Each keeps the loop for non-`int` and out-of-domain arguments. Two decoys each. `--prove` reports `unsupported`.
  TLA+ models for all eight: `Gcd`, `PrimeFactors`, `Legendre` (the replacement loops) and `Mult`, `Powmod`, `SubMod`, `SubDivmod`, `Pow10` (the reference loops — their
  replacements are single arithmetic builtins), each with a decoy cfg
- `binom_sum_incl`, `binom_sum_excl`, `binom_sum_pos` problems: double sums of `C(i, j)` over a triangle, `j = 0..n`, `0..n-1`, `1..n` with `i = j..n` (`n - 1`, `n`).
  Reference: nested loops with `math.comb` (`binom_*_loop`). Replacement: the closed forms `2^(n+1) - 1`, `2^n - 1`, `2^(n+1) - n - 2` (`binom_*_pow2`), which take the
  loops' bounds from `len(range(...))`. Two decoys each (wrong loop bounds, last `-1` dropped). `--prove` reports `unsupported`. TLA+ model `BinomSum` with three
  cfgs (`BinomSumIncl`, `BinomSumExcl`, `BinomSumPos`), each with a decoy cfg
- Eleven problems from a quadratic-code survey: `max_subarray_ninf` and `closest_pair` (the `-inf` / `inf` forms of `max_subarray` and `min_pair_diff`),
  `max_product`, `longest_palindrome_str`, `congruent_pairs`, `goldbach_pairs`, `convex_hull`, and the output-bound `pascal_table`, `coprime_pairs`,
  `distance_matrix`, `knapsack`. Algorithmic gains (Kadane variants, sort, Manacher, residue buckets, sieve, monotone chain) are rewritten; the output-bound
  ones are identified and their rewrite withheld, with constant-factor library impls behind size cutoffs so they are never slower. `convex_hull` is specified
  for points in general position: gift wrapping hangs or drops points on collinear hull edges, and the chain returns the strict hull there. Two to three decoys
  each. `--prove` reports `unsupported` where the domain is an integer or modulus. TLA+ models `MaxSubarrayNinf`, `MaxProduct`, `ClosestPair`,
  `LongestPalindromeStr`, `PascalTable`, `CoprimeSieve`, `CongruentBuckets`, `GoldbachSieve`, `ConvexHullMonotone`, `DistSymmetric`, `KnapRow`, each with a decoy cfg
- `primes_upto` problem: every prime `p <= n`. Reference: trial division by every smaller number (`primes_trial`) or up to the root (`primes_trial_root`, never chosen).
  Replacement: `primes_eratosthenes`, a `bytearray` sieve striking from `p * p`, trial division below 16. Two decoys (marking stops before the root, striking from `p`).
  `--prove` reports `unsupported`. TLA+ model `PrimesUpto` with a decoy cfg
- `transitive_closure` problem: closure of a 0/1 matrix by paths of >= 1 edges. Reference: Warshall's triple loop (`closure_loop`, also the `or` form). Replacement:
  `closure_bitset`, rows as big ints so one OR updates a whole row (O(n^3 / word size)); the loop runs below 8 nodes and on ragged input. Two decoys (swapped loop
  order, reflexive start). `--prove` reports `unsupported`. TLA+ model `TransitiveClosure` with a decoy cfg
- `floyd_warshall` problem: all-pairs shortest paths for a zero-diagonal matrix without negative weights. Reference: the in-place triple loop. Replacement: `floyd_rows`, the
  same recurrence a row at a time (about 2x faster at 8-32 nodes), still O(n^3): `--run` identifies it and reports the replacement, the rewrite is withheld because only the
  constant factor gains. Two decoys (k innermost, `break` on a missing edge). No TLA+ model: the replacement is the same loop; checked in Python
- `matrix_multiply` problem: `A * B` for square integer matrices. Reference: the triple loop. Replacement: `matmul_zip`, columns of `B` once and `sum(map(mul, ...))` per cell, only
  for int matrices of 6 or more rows (float sums round differently under `sum()`). Two decoys (no transpose, inner sum one term short). No TLA+ model: same recurrence, checked in Python
- `factorial` problem: `n!` for `n >= 0`. Reference: running product (`factorial_loop`, and the table form
  `factorial_dp`, never chosen). Replacement: `factorial_tree`, binary splitting as a pairwise product list,
  the running product below 512 factors. Two decoys (odd tail dropped, range one short). Recursive
  `product(a, b)` helper forms, cached or not, are identified. `--prove` reports `unsupported`. TLA+ model `Factorial` with a decoy cfg
- `ncr` problem: `C(n, r)` for `0 <= r <= n`. Reference: three factorials. Replacement: `math.comb` on exact ints
  inside the domain, factorials otherwise (same exceptions); the gcd loop `ncr_gcd` is a never-chosen reference. Two decoys (early division, extra numerator
  term). Both forms are `O(n^2)` bit work: `--run` identifies it, a rewrite is withheld unless the loop form
  is measured. `--prove` reports `unsupported`. No TLA+ model: the replacement is one builtin call
  (exempt: pure function)
- `convolution` and `convolution_delta` problems: the windowed sum `f(n - m) * g(m)` over `-M <= m <= M`
  and its difference in `n`. Every shape is `O(M)` (2M + 1 calls of `f` and `g`): no asymptotic
  rewrite. The fold that pairs `m` with `-m` is a decoy without an `M < 0` guard (adds `f(n) * g(0)` to an
  empty window); the guarded fold ties the sum and is a test surface form. The fused delta loop is about
  1.3x faster than two convolutions subtracted. Ints only (a fold reorders float sums). First arity-4
  specs: `PROBES[4]`, `--prove` reports `unsupported`. No TLA+ model yet
- Tier-3 problems from the library handover, O(n log n) or better but not always linear: `lis_length`
  (patience + `bisect_left`), `count_inversions` (bottom-up merge sort), `min_pair_diff` (sort, then
  neighbours), `substring_all` (Z-function) and `longest_palindrome` (Manacher). Each has its quadratic
  reference, a guarded replacement (NaN, mixed types and int subclasses keep the exact scan; non-`str`
  input keeps the slice scan) and two decoys, plus a TLA+ model with a decoy cfg. `substring_all` is
  `Spec(timed=True)` and `ProofDomain(nested=True)`; `--run` identifies it but withholds the rewrite
  at its measured sizes, as the C slice compare beats the Python Z-function there
- Tier-2 problems from the library handover: `max_profit` (running minimum), `max_subarray` (Kadane),
  `subarray_sum_k` (prefix-sum dict), `pair_count_diff` (counter), `longest_consecutive` (hash set, walk
  from run starts) and `prepend_build` (`acc = c + acc` / `insert(0, c)` -> append, reverse, join). Each has
  its pair-scan or prepend slow reference, an ints-only guarded replacement (floats, NaN and int subclasses
  keep the exact scan) and two decoys, plus a TLA+ model with a decoy cfg. `prepend_build` is
  `Spec(timed=True)` (the copy hides in C). `--prove` on a list of strings now reports `unsupported`
  like a list of lists
- `single_sum` problem: the staircase double sum `sum of f(k, j) over 0 <= k < n, k <= j < g(k)` as
  one flattened loop, from the five loop shapes of the pattern family (flat enumeration, prefix +
  binary search, prefix + two-pointer, recomputed prefix sums, `find_k` helper form). The library
  holds the scan, the bisect inversion and the rescan (the prefix sums recomputed inside the loop:
  quadratic, the work hidden in C-level `sum(slice)`), plus two decoys (diagonal dropped, `max(0, .)`
  missing); `Spec(timed=True)` times the rescan's hidden quadratic cost, and the first arity-3 spec
  needs `ProofDomain(with_int=True, with_funcs=True)` (the `(g, f)` callables are filled in after the
  symbolic integer; `--prove` still reports `range(n)` unsupported) and `PROBES[3]` for behavioural
  signatures. The pointer and helper shapes tie or beat the scan only by measurement noise or an
  unsound `O(n)` bound (`g` can return `k * k`), so they are test surface forms, not library impls.
  TLA+ model `formal/tla/SingleSum.tla` (every `n`, `g` and `f` up to the bounds) with a decoy cfg
- Power-of-two modulo matching (`air.py`): `x % (1 << y)`, `x % (2 ** y)` and the `%=` forms (parentheses optional)
  are reported with the fix `x & ((1 << y) - 1)`, identical for ints, negatives included; string formatting
  (`"%d" % (1 << y)`) and non-power-of-two moduli (`3 << y`, `2 ** y + 1`) are ignored. Hint only: no library
  spec, so `--run` does not rewrite it
- tier-1 problems: `prefix_sums`, `suffix_max`, `prefix_min`, `filter_in`, `subset_check`, `count_each`,
  `normalized`, `min_shifted`, `max_scaled`, each with slow, fast and decoy implementations and a TLA+ model
  with a decoy cfg (`formal/tla`); `hoist_invariant` of the handover is three specs, one per hoisted
  aggregate. The frontier sketch also solves `prefix_min`, so the demo's CEGIS check lists it
- `concat_reversed` problem: chunks joined last to first, the quadratic left-nested append
  (`foldr (flip (++)) []`, Python `acc = c + acc`), with the prepend scan, the `reversed` + `extend`
  replacement and three decoys (forward order, flat reverse, dropped first chunk); `Spec(timed=True)`
  because the copy hides in C and line counts cannot see it
- XOR-swap and temporary-variable swap matching, and swap-based sort hints (`air.py`): `x ^= y; y ^= x; x ^= y` is reported
  with its tuple-swap fix (as is `t = x; x = y; y = t`) (and why XOR is unsafe: aliased operands zero the value, non-ints
  raise); a XOR, tuple or temporary swap of two elements of one list that is compared with
  `<`/`>` inside a loop nest is reported as a comparison sort (`sorted`, counting sort).
  `counting_sort` gains the slow references `csort_bubble_xor`, `csort_bubble_temp`, `csort_selection_xor` and
  `csort_insertion_swap`; `--run` already matched such sorts and rewrites them to `csort_counting`
- Counting `while` (`i = a; while i <= n: ...; i += 1`) is recognized as `for i in range(a, n + 1)`
  (`<`/`<=`, flipped operands, literal or loop-invariant variable step) when `i` is dead afterwards; it gets its own
  hint and feeds the pairwise `i < j` hint. `is_store` moved from `fragments` to `air`
- `ascii_valid` problem: strict US-ASCII validation of a byte buffer, with the byte scan, the
  `bytes.isascii()` replacement (a constant-factor win; the scan is already linear) and two
  decoys (`<= 0x80` off-by-one, XOR fold that cancels paired high bytes)
- `filter_notin` problem: `[x for x in a if x not in b]` against a list parameter, with the
  scan, a guarded hash-set replacement, two decoys (hash-only, set difference) and a TLA+
  model (`formal/tla/FilterNotin.tla`); `--prove` takes a second symbolic list
  (`ProofDomain.with_list`) and `Spec(timed=True)` times the worst case even when the static
  pass cannot type the container (a parameter), so the speedup is measured, not assumed
- `quadfix analyze --sarif OUT`: SARIF 2.1.0 export (`src/quadfix/sarif.py`)
- `tri_pairs` / `tri_pairs_incl` problems: the four triangular summation identities
  (e.g. `sum_{k=0}^{n} sum_{j=k}^{n} 1 = (n+1)(n+2)/2`) as specs, with the four
  loop-shape scans, the closed-form replacements and the off-by-one and
  diagonal decoys; `ProofDomain.with_int` lets `--prove` check them over one
  symbolic integer instead of vacuously over lists

### Fixed
- a call stopped over budget is `("unknown", "BudgetExceeded")`, no longer `("raise", "BudgetExceeded")`: `same_behaviour` never matches it (before, two stopped runs compared equal and a rewrite was "verified"), `identify` reports it as inconclusive, `fragment_difference` withholds the rewrite, and `BudgetExceeded` is a `BaseException` so a target's `except Exception` cannot swallow it (`tests/test_budget.py`)
- `trace_run` and `time_growth` stop a runaway that the line tracer cannot see (a helper module, a loop after the tracer switched itself off) with a 20 s wall-clock backstop (`targets.wall_clock`: SIGALRM, main thread, the caller's own alarm is kept); a stopped timing run is `over time limit`, not a flat slope. A single call into C is still not interrupted before it returns (README, "What is and isn't proven")
- `copy_args` copies the rows of a list of lists too: an in-place matrix routine (Floyd-Warshall) no longer corrupts the shared spec cases (`test_regression_copy_args_nested_rows`)
- `--run` no longer crashes when an analyzed function returns a numpy array; it is reported as unidentified (`common.same_behaviour`)
- an O(1) replacement (measured slope 0.0) is no longer "not measurably faster": the slope was read as missing and the rewrite skipped (`analysis.analyze_program`)

## [0.1.0] - 2026-12-04

### Added
- Initial release of quadfix
- Static analysis of loop structure and complexity bounds
- Optional Z3-backed equivalence proofs
- CEGIS-based linear replacement synthesis
- Built-in demo laboratory
- Full pytest suite
- CI/CD workflows (test, lint, build, publish)

[0.1.0]: https://github.com/daedalus/quadfix/releases/tag/v0.1.0
