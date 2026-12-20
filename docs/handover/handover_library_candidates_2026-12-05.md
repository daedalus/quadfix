# Handover: library candidates (2026-12-05, updated 2026-12-08, 2026-12-09)

Baseline: 117 specs in `SPECS`; `python -m quadfix demo` ends with "All self-checks passed." Gaps come from the README "Built-in problems" table. Tiers 1–3 below are now implemented, plus the first Tier-4 batch (`z_array`, `prefix_function`, `palindrome_radii`, `lcs_length`, `distinct_substrings`) and the game-tree pair (`minimax`, `alpha_beta`); the remaining string tables are the candidates. Slow/fast/decoy behaviour for the remaining Tier-4 items is untested. Tier 5 (2026-12-09) surveys `~/code/the_algorithms_python/` for further candidates; none of its specs exist yet (verified against `SPECS`).

## Rules for every item (AGENTS.md)

- Register in `SPECS` (`specs.py`) with descriptive names for the problem: oracle from the definition, bounded-exhaustive inputs, random inputs, adversarial inputs for growth.
- `[[impl]]` slow, fast and decoy in `library.toml` (loaded into `LIBRARY_SOURCES`); the decoy must fail with a minimal counterexample.
- Sketch in `SKETCHES` only if CEGIS can find it.
- `formal/tla` model + `_decoy.cfg` (Rule 20); README row; `demo` must pass.
- Tests first; one falsification and one adversarial test per feature (Rules 22, 23). Control: reference against itself (Rule 19). Run only affected tests, not the full suite (Rule 55).
- Edge cases (Rule 29): empty, length 1, all equal, NaN, `1 == True`, unhashable, negatives.
- Float sums drift from `sum()`: running-sum fast paths are ints-only (as `window_sum`).

## Tier 1: cheap, reuse existing specs and guards — done

| spec | slow | fast | decoy |
|---|---|---|---|
| `prefix_sums` | `sum(a[:i+1])` per `i` | running total, ints only | off-by-one on inclusive bound |
| `suffix_max`, `prefix_min` | `max(a[i:])`, `min(a[:i+1])` | running value (CEGIS sketch, sibling of `prefix_max`) | strict vs non-strict compare |
| `filter_in` | `[x for x in a if x in b]` | guarded hash set of `b` (as `filter_notin`) | `set(a) & set(b)`: loses order and duplicates |
| `subset_check` | `all(x in b for x in a)` | guarded `issubset` | hash-only: raises on unhashable |
| `count_each` | `[a.count(x) for x in a]` | `Counter`, guarded for NaN/unhashable (as `unique`) | `Counter` without guard |
| `hoist_invariant` | `x / sum(a)`, `x - min(a)`, `x / max(a)` per element | invariant hoisted (`centered`, `normalized`, `max_scaled`, `min_shifted`) | stale cached value |

## Tier 2: classic, verifiable — done

| spec | slow | fast | decoy |
|---|---|---|---|
| `max_profit` | max `a[j] - a[i]`, `i < j` | running minimum | global max - min, ignores order |
| `max_subarray` | all-pairs sums | Kadane | empty subarray allowed; reset to 0 on all-negative |
| `subarray_sum_k` | count subarrays summing to `k` | prefix-sum dict | positive-only sliding window (fails on negatives) |
| `pair_count_diff` | pairs `a[j] - a[i] == k` | `Counter` | double count at `k == 0` |
| `longest_consecutive` | scan `x+1, x+2...` per `x` | set, run starts only | duplicates mishandled |
| `prepend_build` | `acc = c + acc` (str), `insert(0, x)` | append, then reverse | append without reverse |

## Tier 3: O(n log n), not linear (precedent: `pareto_front`, `overlap_count`) — done

| spec | slow | fast | decoy |
|---|---|---|---|
| `lis_length` | O(n^2) DP | patience + bisect | strict vs non-strict (`bisect_left`/`bisect_right`) |
| `count_inversions` | all pairs | merge-sort count | adjacent swaps only |
| `min_pair_diff` | all pairs | sort, adjacent | adjacent in original order |
| `substring_all` | naive, overlapping matches | Z-function | non-overlapping (`str.count`) |
| `longest_palindrome` | expand around center | Manacher | odd length only |

## Tier 4: string algorithms — missing (117 specs)

Already covered: `levenshtein`, `levenshtein_coarse`, `levenshtein_similarity`, `hamming_distance`, `longest_palindrome`, `longest_palindrome_str`, `longest_unique`, `min_window`, `substring_all`, `prepend_build`, `concat_reversed`, `ascii_valid`.

### Search / matching

| spec | slow | fast | decoy |
|---|---|---|---|
| `z_array` — done | O(n²) prefix compare per position | Z-function O(n) | off-by-one at sentinel, cap > remaining length |
| `prefix_function` — done | O(n²) per prefix | KMP automaton O(n) | wrong fallback `pi[k-1]` vs `pi[i-1]` |
| `multi_pattern_search` | O(Σ n·m) per pattern | Aho-Corasick O(n + Σm + hits) | non-overlapping resumption |
| `rabin_karp` | O(nm) compare slices | rolling hash O(n+m) expected | hash collision treated as match without verify |

### Suffix structure

| spec | slow | fast | decoy |
|---|---|---|---|
| `suffix_array` | sort suffixes O(n² log n) compare | SA construction O(n log n) | lexicographic tie-break wrong |
| `lcp_array` | per-adjacent expand O(n²) | Kasai O(n) | using SA index as LCP position |
| `distinct_substrings` — done | set of all substrings O(n²) memory | suffix automaton / SA+LCP O(n) | counting suffixes, missing `- lcp` |
| `longest_repeating_substring` | all substrings × count O(n³) | suffix automaton / SA+LCP max O(n) | requiring non-overlapping (wrong) |
| `longest_common_substring` | O(n·m) DP | suffix automaton of one string O(n+m) | subsequence instead of substring |

### Palindromes (beyond max length / one string)

| spec | slow | fast | decoy |
|---|---|---|---|
| `palindrome_radii` — done | expand around every centre O(n²) | Manacher radii array O(n) | odd-only, off-by-one radius |
| `count_palindromes` | expand + count O(n²) | Manacher sum of radii O(n) | distinct vs occurrent count |
| `shortest_palindrome` | try all prefixes O(n²) | KMP on `s + '#' + reverse(s)` O(n) | wrong sentinel, append vs prepend |

### Alignment / two-string DP

| spec | slow | fast | decoy |
|---|---|---|---|
| `lcs_length` — done | O(n·m) DP table | bitset LCS O((n/64)·m) | substring instead of subsequence |
| `levenshtein_align` | DP + traceback O(n·m) | Myers O(ND) + backtrack | greedy snake unwind truncates D>1 scripts |
| `wildcard_match` | O(n·m) DP with `*`/`?` | greedy two-pointer backtrack | `*` matching empty incorrectly |
| `regex_match` (`.`/`*`) | recursion + memo O(n·m) | DP O(n·m) space-optimised | wrong empty-repeat handling |

### Rotation / transform

| spec | slow | fast | decoy |
|---|---|---|---|
| `min_rotation` | compare all n rotations O(n²) | Booth O(n) | wrong failure link in Booth |
| `burrows_wheeler_transform` | sort rotations O(n² log n) | suffix array O(n log n) | rotations instead of suffixes (no sentinel) |

## Tier 5: survey of `~/code/the_algorithms_python/` (2026-12-09)

Source only: oracles from the definition, impls written fresh per `docs/LIBRARY_ANATOMY.md`. `longest_common_substring`, `wildcard_match`, `suffix_array` and `burrows_wheeler_transform` below are already Tier-4 pending items — reconcile there, do not duplicate.

Already covered (TAP versions are at most extra impls or `identify()` surface forms, no new spec): sorts → `counting_sort`; naive/KMP/Boyer-Moore/Rabin-Karp search → `substring_all` (KMP remaining as an impl candidate); Manacher → `longest_palindrome_str`; Graham/monotone-chain/Jarvis → `convex_hull`; sieves → `primes_upto`; Strassen → `matrix_multiply` (surface form only: small-n overhead makes the ranking winner non-decisive); Karatsuba → `digit_multiply` (surface form).

### Tier 5a: next, in this order (decisive slope, one-function impls, cheap TLA+)

| spec | TAP source | slow → fast | decoy (minimal failure) |
|---|---|---|---|
| `fibonacci` (1, `with_int`) | `dynamic_programming/fibonacci.py` | naive recursion → iterative DP pair | seeds (1,1): `f(0)` = 1 ≠ 0 |
| `min_coins` (2, `nested`) | `dynamic_programming/minimum_coin_change.py` | recursive try-all → DP over amounts | greedy largest-first: `[1,3,4]`, 6 → 3 ≠ 2 |
| `activity_selection` (1, `nested`) | `greedy_methods/activity_selection.py` | subset enumeration → sort by finish + scan | earliest-start greedy: `[(0,10),(1,2),(3,4)]` → 1 ≠ 2 |
| `missing_number` (1, `timed`) | `bit_manipulation/missing_number.py` | `x in a` per x → xor/sum fold | max = `len(a)-1` in sum formula: `[0,2]` → -1 ≠ 1 |
| `binary_search` first index (2, `nested`) | `searches/binary_search.py` | linear scan → binary search | last-occurrence variant: `[1,1]`, t=1 → 1 ≠ 0 |
| `max_non_adjacent_sum` (1) | `dynamic_programming/max_non_adjacent_sum.py` | branching recursion → two-variable DP | largest-first greedy: `[5,9,6]` → 9 ≠ 11 (corrected 2026-12-09: on `[2,7,9,3,1]` the greedy still finds 12) |
| `word_break` (2, `nested`) | `dynamic_programming/word_break.py` | recursive prefix tries → reachable-set DP | longest-word-first: `"aaaa"`, `[aaa, aa]` → False ≠ True |

`binary_search`: sortedness is a precondition the `ProofDomain`s cannot express, hence `nested=True` (unsupported proof, as `knapsack`). `missing_number` is `timed=True`: the `in` scan hides work in C.

### Tier 5b: good, heavier TLA+/proof/input-shape work

- `dijkstra` — `graphs/dijkstra.py`. Edge list `(n, edges, src)` (arity 3; `PROBES[3]` exists) over matrix input: with a matrix the heap version still scans rows. Repeated relaxation → heap; decoy settle-on-push. TLA+: dist array + settled set.
- `equal_partition` — `dynamic_programming/minimum_partition.py`. Subset enumeration → bitset DP; decoy assign-to-lighter-bin. Distinct from `knapsack` (arity 1, decision).
- `weighted_interval_scheduling` — `scheduling/weighted_interval_scheduling.py`. Sort + DP with `p(j)` (bisect); decoy earliest-finish greedy ignoring profit. Same family as `job_sequencing_with_deadline` — add at most one of the two.
- `is_isomorphic` — `strings/is_isomorphic.py`. Backtracking bijection search → two dicts; decoy one-way dict: `"ab"`/`"aa"` → True ≠ False.
- `search_sorted_matrix` — `matrix/searching_in_sorted_matrix.py`. Full scan → staircase; decoy binary search over the flattened matrix: `[[1,3],[2,4]]`, t=2 missed. (`count_negative_numbers_in_sorted_matrix` same family — pick one.)
- `h_index` — `other/h_index.py`. Candidate-h × scan → sort + scan (`timed=True`); decoy strict `>` count: `[1,1]` → 1 ≠ 2.
- `optimal_merge_cost` — `greedy_methods/optimal_merge_pattern.py` (scalar Huffman cost; avoids code-tree tie ambiguity). Two-min scan → `heapq`; decoy merge in given order: `[1,2,3,4]` → 20 ≠ 19.
- `is_prime` — `maths/prime_check.py`. Trial division to n−1 → to √n (not Miller–Rabin: TLA+ disproportionate); decoy test only 2,3,5: 49 wrongly prime.
- `josephus` — `maths/josephus_problem.py`. List-pop simulation (`timed=True`) → index recurrence; decoy off-by-one start index.
- `sudoku` — `backtracking/sudoku.py`. Row-major backtracking with per-candidate row/col/box scans (growth travels in emptied cells: first `81n//200` cells of the canonical 9x9) → bitmask + most-constrained-cell search; decoy ignores the box: the empty 4x4 completes to a Latin square. Oracle returns the lexicographically first completion (any valid completion passes tests; only the decoy must fail).
- `remove_digit` — `maths/remove_digit.py` (done 2026-12-09). Try-all deletions + `int()` joins (`timed=True`) → first-descent deletion; decoy delete-last: 152 → 15 ≠ 52.
- `largest_divisible_chain_length` — `dynamic_programming/largest_divisible_subset.py` (done 2026-12-09). Chain enumeration (growth shape `1..n`, line slope ~2.7) → sorted DP O(n²); decoy greedy-from-max: `[2,3,4,8,9]` → 2 ≠ 3. Positive ints only.
- `minimum_cost_path` — `dynamic_programming/minimum_cost_path.py` (done 2026-12-09). Path enumeration (growth shape `n x 2`, ~n²; square shapes unmeasurable) → copy + cell-relax DP; decoy step-greedy: `[[1,1,1],[2,2,3],[1,1,1]]` → 7 ≠ 6 (the table's `[[2,1,4],[2,1,3],[3,2,1]]` → 9 ≠ 7 does not reproduce under min-neighbour greedy; it finds 7).
- `osa_distance` — `strings/damerau_levenshtein_distance.py` (done 2026-12-09). Unmemoized prefix recursion (growth shape `("a"*n, "ab")`, ~n² calls; random case lengths capped at 7 to stay inside the identify line budget) → prefix DP with transposition term; decoy plain Levenshtein: `("ab","ba")` → 2 ≠ 1. Verified TAP ≡ textbook OSA on all {a,b,c} strings of length ≤ 5 (0 divergences).
- `min_palindrome_cuts` — `dynamic_programming/palindrome_partitioning.py` (done 2026-12-09). Naive partition DP rescanning each candidate piece from both ends (deterministic cubic on growth shape `"a"*n`, line slope ~2.9; the exponential try-all recursion returns at once there since the whole string is a palindrome, so it is a surface form only) → palindrome table + cut DP (TAP form); decoy cut-between-unequal-neighbours: `"abba"` → 2 ≠ 0. Empty string: 0 cuts (TAP raises).
- `partition_count` — `dynamic_programming/integer_partition.py` (done 2026-12-09). Unmemoized largest-part recursion (growth shape bends size to `n//8`, line slope ~4.2 vs DP ~1.8) → coin-change DP O(n²); decoy parts ≥ 2 only: 5 → 2 ≠ 7 (the Tier-5b table's "excluding 1s: 5 → 6" was wrong; ≥2 parts of 5 are `[5]`, `[3,2]`). `p(0) = 1` (TAP raises for `m ≤ 0`).
- `longest_palindromic_subsequence_length` — `dynamic_programming/longest_palindromic_subsequence.py` (done 2026-12-09). Unmemoized interval recursion (growth shape all-distinct characters capped at length 14 — alternating characters do not work: matching ends collapse the recursion to ~linear) → interval DP by increasing length; TAP's LCS-vs-reversed form kept as a surface form `identify()` recognizes. Decoy longest palindromic substring: `"bbbab"` → 3 ≠ 4.
- `closest_pair_points` (2D) — `divide_and_conquer/closest_pair_of_points.py`. Distinct from 1D `closest_pair`; decoy forgets cross-midline pairs. Check nested-helper tolerance in AIR/`ts_function` first, else plane sweep in one function.

### Tier 5 additions: quadfix run over the repo itself (2026-12-09)

Commands: `PYTHONPATH=src python3 -m quadfix analyze ~/code/the_algorithms_python --json` (static, whole repo, ~3 s: 4,738 functions; 278 pure top-level superlinear in the kept dirs). Static bounds overestimate where slices/loops are fixed-size (FWHT already O(n log n), md5/conversions chunk slices) — the `--run` identification pass over 754 files in 22 categories (per-file JSON in `/tmp/opencode/qf-survey/run/`, 45 s/file, 6-way) filters those. Final aggregate (2026-12-09): 750/754 files, 2,147 functions mined, 78 `identified_as` hits, 18 unidentified measured slopes ≥ 1.5, 145 static-superlinear rows with "no input model". Failures: `searches/tabu_search.py` (exit 120); `sorts/odd_even_transposition_parallel.py`, `dynamic_programming/matrix_chain_multiplication.py`, `hashes/enigma_machine.py` (45 s timeouts, `--run` enumeration explosion, not parse failures). Ready-made slow-impl shapes for existing specs found statically: `convex_hull_bf` (`divide_and_conquer/convex_hull.py`, O(n^3)) for `convex_hull`, `count_inversions_bf` for `count_inversions`.

| spec | TAP source | slow → fast | decoy (minimal failure) |
|---|---|---|---|
| `mode` (1) | `maths/average_mode.py` | `a.count(x)` per x (`timed`) → `Counter`, max-count values sorted | median: `[1,1,2,3]` → `[2]` ≠ `[1]` |
| `three_sum` (1) | `maths/three_sum.py` | triple loop O(n^3) → sort + two-pointer (TAP impl) | no dedup: `[0,0,0,0]` → duplicate triplets ≠ `[[0,0,0]]` |
| `minimum_cost_path` (1, `nested`) | `dynamic_programming/minimum_cost_path.py` | path enumeration → DP (copy input; TAP impl mutates) | greedy min-next-step: `[[2,1,4],[2,1,3],[3,2,1]]` → 9 ≠ 7 |
| `largest_divisible_chain_length` (1) | `dynamic_programming/largest_divisible_subset.py` | subset enumeration → sorted DP (scalar: no chain tie-break) | greedy chain from max: `[2,3,4,8,9]` → 2 ≠ 3 |
| `remove_digit` (1=int, `timed`) | `maths/remove_digit.py` | try all deletions + `int()` joins → first-descent deletion | delete last digit: 152 → 15 ≠ 52 |
| `stable_matching` (2, `nested`) | `graphs/gale_shapley_bigraph.py` | permutations + stability check → Gale–Shapley with rank dicts (TAP impl's `.index()` scans are the flagged hidden cost) | first-fit greedy, no displacement: donor `[[0,1],[0,1]]`, recip `[[1,0],[0,1]]` → `[0,1]` ≠ `[1,0]` |
| `longest_dag_path` (edges, `nested`) | `graphs/kahns_algorithm_long.py` (TAP prints, returns None; spec returns int) | all-paths DFS → topo DP | BFS levels: `0→1→2`, `0→2` → 1 ≠ 2 |
| `is_bipartite` (edges, `nested`) | `graphs/check_bipatrite.py` | colouring backtracking → BFS 2-colouring | 2-colour greedy without backtrack: 6-vertex crown (K3,3 minus matching) wrongly rejected |

Notes: `mode` oracle returns sorted distinct values with maximal count; keep mixed-type lists (oracle `sorted` raises) and unhashable elements (oracle `set`) out of the case sets. `largest_divisible_chain_length`: positive ints only (0/negatives out). `remove_digit`: `abs(n) >= 10` (single digit raises in TAP). `three_sum` contradicts the "Out of scope: 3-sum, no linear fix" note below — the fix is O(n^2), Tier-3 precedent (`lis_length` et al.) argues in; decision needed before building. Graph specs (`dijkstra`, `stable_matching`, `longest_dag_path`, `is_bipartite`): settle one edge-list input shape `(n, edges, ...)` before building any of them. `move_to_front` encode/decode (`data_compression/move_to_front.py`, flagged `index`/`insert(pop)` O(n²)) stays deferred: fast decode needs an order-statistic structure in one function.

### Run-derived findings (final aggregate above)

Identified TAP impls for existing specs (impl/surface candidates only, no new spec; identification ran on probe cases, so Rule 19 control still applies before adding as `[[impl]]`): `counting_sort` ← ~35 sort impls (each file's top sort) + `bead_sort` (measured ~n², slope 2.00 — bead form is a ready slow impl); `substring_all` ← `naive_string_search` (measured ~n², slope 1.94) and `boyer_moore_horspool_search_all`; `min_window` ← `min_window_substring.min_window` (measured ~n: TAP impl already sliding-window, static O(n²) a false positive); `prefix_function`, `z_array` ← TAP `prefix_function`/`z_function` (measured ~n); `levenshtein` ← `levenshtein_distance`, `levenshtein_distance_optimized`, `min_distance_up_bottom`; `hamming_distance`, `max_subarray` ← `max_subarray_sum`, `trapping_rain_water` ← `trapped_rainwater`, `ncr` ← `binomial_coefficient` (measured ~n², slope 1.98: Pascal form, a possible slow impl) and `combinations`, `factorial` ← both `factorial` forms, `mult` ← `binary_multiply` and `karatsuba` (surface form), `mulmod` ← `binary_mod_multiply`, `gcd` ← `modular_division.greatest_common_divisor`, `prime_factors` ← `basic_maths.prime_factors` and `prime_factors.py`, `primes_upto` ← `sieve_of_atkin`, `merge_two_sorted_lists` ← `tim_sort.merge` and `mergesort.merge`, `count_inversions` ← `count_inversions_bf`, `max_profit` ← `best_time_to_buy_and_sell_stock.max_profit`, `longest_unique` ← `sliding_window.sliding_window`, `matrix_multiply` ← the recursive forms, `valid_parentheses` ← `nested_brackets.is_balanced`.

Measured confirmations: `largest_divisible_subset` ~n² (1.98), `three_sum` and `triplet_sum1/2` (`maths/triplet_sum.py`, target variant) ~n² (≈2.0 — TAP impls already sort+two-pointer, i.e. the fast form; slow is an authored triple loop), `minimum_coin_change.dp_count` ~n² (1.97; Tier 5a `min_coins` slow is the recursive form), `longest_increasing_subsequence` variants ~n² (already `lis_length`). `mode` measured ~n by line count (0.98): `.count()` hides in C — confirms `timed=True`, and that line slopes alone miss C-speed scans. `minimum_cost_path` unmeasured: matrix argument fits no current probe ("no input model").

New candidates from measured / no-input-model rows (all Tier 5b unless mergeable into 5a):

| spec | TAP source | slow → fast | decoy (minimal failure) |
|---|---|---|---|
| `longest_palindromic_subsequence_length` (1=str) | `dynamic_programming/longest_palindromic_subsequence.py` (measured ~n², 1.98) | subsequence enumeration → DP (TAP: LCS vs reversed string) | longest palindromic *substring* length: `"bbbab"` → 3 ≠ 4 |
| `subset_sum` (2, `nested`+target) | `dynamic_programming/sum_of_subset.py` (measured ~n², 1.97) | subset enumeration → bitset DP (TAP DP is the fast form) | greedy largest-first fit: `[6,5,5]`, 10 → False ≠ True |
| `rod_cutting` (`n`, prices) | `dynamic_programming/rod_cutting.py` (`bottom_up_cut_rod` no input model) | TAP file already holds both: `naive_cut_rod_recursive` exponential → O(n²) bottom-up DP | never cut (`prices[n-1]`): `[1,5,8,9]`, n=4 → 9 ≠ 10 |
| `osa_distance` (2=str) | `strings/damerau_levenshtein_distance.py` (no input model) | naive recursion → DP | plain `levenshtein`: `("ab","ba")` → 2 ≠ 1 |
| `min_palindrome_cuts` (1=str) | `dynamic_programming/palindrome_partitioning.py` (measured ~n², 1.98) | try-all partitions / substring checks → cut DP (TAP form; fast is still O(n²), hence 5b) | cut between unequal neighbours: `"abba"` → 2 ≠ 0 |
| `partition_count` (1=int, `with_int`) | `dynamic_programming/integer_partition.py` (no input model; TAP memo DP O(m²) is the fast form, raises for m ≤ 0) | naive recursion → DP | partitions excluding 1s: 5 → 6 ≠ 7 |

Notes: `subset_sum` subsumes Tier 5b `equal_partition` (target = total/2) — build one; `subset_sum` is the general shape, `equal_partition` the arity-1 convenience. `osa_distance`: TAP implements optimal-string-alignment, not true Damerau — name and oracle must pin the OSA recurrence (true-DL differs, e.g. `"CA"`→`"ABC"`: OSA 3, DL 2). `rod_cutting` input shape (int + price list) fits no current `ProofDomain` combo (`with_int` + `with_list` together) — decide with `min_coins` shape work. Divisor batch, low priority (`with_int`, growth in the numeric value like `factorial`/`primes_upto`): `number_of_divisors`, `sum_of_divisors`, `euler_phi` (`maths/basic_maths.py`, scan 1..n → factorisation), `totients_upto` (`maths/eulers_totient.py` `totient` returns the list 1..n per-number → sieve).

False positives measured ~linear despite static superlinear bounds (do not spec from static alone): `radix_sort` (static O(n³), measured 1.12), `msd_radix_sort` (1.12), `all_construct` (0.97, output-sized), `split` (0.98), `create_ngram` (0.97, fixed-size slices). `reversort_cost` measured ~n² (1.95) but stays skipped: no one-function subquadratic form (needs implicit-treap simulation). `round_robin.calculate_waiting_times` measured ~n² (1.97) skipped: quantum hardcoded, no closed-form one-function fast form.

Analyzer fallout: 145 static-superlinear rows had no input model under `--run` probes — mostly two-string DP (`longest_common_subsequence`, `longest_common_substring`, `longest_repeating_subsequence`, `abbr`, `wildcard_matching.is_match`, `regex_match.dp_match`, `damerau_levenshtein_distance`), int args (`totient`, divisor functions, `josephus_iterative`, `kth_permutation`, persistence), and matrices (`minimum_cost_path`, `cholesky_decomposition`). Two-string/int input models would let `--run` measure these instead of only flagging them statically — analyzer work, not specs; the string-pair items reconcile with Tier 4 (`wildcard_match`, `regex_match`, `longest_common_substring`). Run hints mostly duplicate existing `air.py` hints; one new shape seen: list `.remove(el)`/`.pop(i)` in a loop → keep a position dict (`kth_lexicographic_permutation`, `ear_clipping_polygon_triangulation`, `josephus_problem`).

### Tier 5c: defer (modelling/impl cost disproportionate)

`tsp` Held–Karp (`graphs/travelling_salesman_problem.py`; greedy decoy excellent, subset-DP TLA+ expensive), `scc` Kosaraju/Tarjan, lexicographically-smallest `topo_sort`, scalar `mst_weight` Kruskal, `kth_smallest` median-of-medians (long one-function impl), `articulation_points`/`bridges` (Tarjan lowlink faithfulness).

### Skip from the_algorithms_python

- Duplicates: `climbing_stairs` (≈ `fibonacci`), `combination_sum_iv` (keep `min_coins` only), `max_difference_pair` (≈ `max_profit`), LIS/LCS/edit-distance/knapsack/sieve/sort variants already specced.
- Class/helper APIs violating one-function-per-impl: most of `data_structures/`, `blockchain/`, plus numpy/stochastic areas (`machine_learning/`, `neural_network/`, `quantum/`, `computer_vision/`, `digital_image_processing/`).
- No clean oracle or already O(n): `hashes/`, `conversions/`, `ciphers/` (except primality above), `boolean_algebra/`.
- Output-sized generation (no superlinear slow/fast gap): `backtracking/all_permutations.py`, `all_subsequences.py`, `generate_parentheses*.py`, `tower_of_hanoi`.
- `project_euler/`: fixed answers, not reusable functions.

## Analyzer hints (`air.py`), not specs

- `acc = acc + [x]` in a loop -> `append`.
- `s = s + piece`, `s = piece + s` on strings -> list + `join`.
- `while x in a: a.remove(x)` -> filter. Specs compare return values, not mutations, so hint only.

## Out of scope

- 3-sum, k-sum: no linear fix.
- Float variants of running-sum problems: not exact; ints-only with guards.

## Added 2026-12-02 / 2026-12-07 (for reference in tables above)

- 2026-12-02: `sliding_window_min`, `merge_two_sorted_lists`, `prefix_max`, `majority_vote`, `cycle_detection`, `counting_sort`, `next_greater_element`.
- 2026-12-07: `levenshtein_dp`, `levenshtein_myers`, `levenshtein_numpy`, `levenshtein_coarse`, `hamming_distance`, `levenshtein_similarity` (consolidated as `levenshtein` / `levenshtein_coarse` / `levenshtein_similarity` in current `SPECS`).
- 2026-12-08: `minimax` (alpha-beta pruning of a game tree; `minimax_pruned`, decoys `minimax_alwaysmax_decoy` / `minimax_badprune_decoy`, TLA+ `Minimax`) and `alpha_beta` (fail-hard alpha-beta value clamped to `[alpha, beta]`; `alphabeta_ordered` with best-first ordering, decoy `alphabeta_badbound_decoy`, TLA+ `Alphabeta`). Both are nested-input specs, so `--prove` reports `unsupported`. The mutator (`air.mutate`) was also fixed to alpha-rename nested function definitions consistently, which these recursive impls exposed.

## Pending

Historical: this list is from the dates above and later work closed much of it
(check `SPECS` before acting on an item).

- Tier 4 string items remaining (first batch done 2026-12-08: `z_array`, `prefix_function`, `palindrome_radii`, `lcs_length`, `distinct_substrings`): `multi_pattern_search`, `rabin_karp`, `suffix_array`, `lcp_array`, `longest_repeating_substring`, `longest_common_substring`, `count_palindromes`, `shortest_palindrome`, `levenshtein_align`, `wildcard_match`, `regex_match`, `min_rotation`, `burrows_wheeler_transform`.
- Tier 5 items from the `the_algorithms_python` survey (2026-12-09): Tier 5a complete (`fibonacci`, `min_coins`, `activity_selection`, `missing_number`, `binary_search`, `max_non_adjacent_sum`, `word_break` all done 2026-12-09); Tier 5b underway (`subset_sum` done 2026-12-09, subsuming `equal_partition` — do not build it separately). Next in 5b order: the decision-free batch is complete (`mode`, `search_sorted_matrix`, `josephus`, `sudoku`, `remove_digit`, `largest_divisible_chain_length`, `minimum_cost_path`, `osa_distance`, `min_palindrome_cuts`, `partition_count`, `longest_palindromic_subsequence_length` done 2026-12-09); the rest of Tier 5b waits on the deferred decisions (`three_sum`, `rod_cutting`, `weighted_interval_scheduling`; divisor batch done as Euler Tier E2). Resolved 2026-12-21: `closest_pair_points` built as a one-function divide and conquer (the nested-helper question answered by the library's one-function rule: the TAP helpers stay tests), the graph shape settled as adjacency lists like `topological_order`/`dijkstra`, and `stable_matching`, `longest_dag_path`, `is_bipartite` built on it; `weighted_interval_scheduling` deferred (at most one of it/`job_sequencing_with_deadline` — decision needed); graph specs (`dijkstra`, `stable_matching`, `longest_dag_path`, `is_bipartite`) need the shared `(n, edges, ...)` shape settled first. The cheap several (`subset_sum`, `is_isomorphic`, `h_index`, `optimal_merge_cost`, `is_prime`) are all done 2026-12-09. Tier 5c deferred.
- Tier 5 additions from the static pass over the repo (2026-12-09): `three_sum` (decision needed: contradicts "no linear fix" scope note), `minimum_cost_path`, `largest_divisible_chain_length`, `remove_digit`, `stable_matching`, `longest_dag_path`, `is_bipartite` (`mode` done 2026-12-09).
- Run-derived candidates (final `--run` aggregate: 750/754 files, 78 identifications): `longest_palindromic_subsequence_length`, `subset_sum` (reconcile with `equal_partition` — build one), `rod_cutting`, `osa_distance`, `min_palindrome_cuts`, `partition_count`; divisor batch (`number_of_divisors`, `sum_of_divisors`, `euler_phi`, `totients_upto`) done 2026-12-10 as Euler Tier E2. Identified TAP impls for existing specs listed under "Run-derived findings" — impl candidates only, Rule 19 control before use.
- Candidates from `project_euler_dirty` (2026-12-10): see `handover_euler_candidates_2026-12-10.md`; its Tier E2 (done 2026-12-10) is the divisor batch above: `divisor_counts_upto`, `aliquot_sums_upto`, `totients_upto`, plus the existing `totient`; do not build the divisor batch separately. `digit_sum_constrained_count` done 2026-12-21: Euler 164's shape picked as the family's representative (how many d-digit numbers have every 3 consecutive digits summing <= s).
- Build test-first, one commit per problem; run only affected tests.
- Formal models per item (TLC pass + decoy violation).
