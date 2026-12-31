# Formal models

`quadfix` (`analysis.py` / `demo.py`) checks each linear replacement against
its specification on a bounded-exhaustive input set plus random inputs. This directory goes further in
two ways:

- **`tla/`, TLA+ models for TLC.** Each replacement is written as a state
  machine, one step per loop iteration. TLC checks it on every input up to a
  size bound and checks the loop invariants, the amortized cost bound and
  termination, not only the final output. The decoys from the library are
  included, and each one should fail with a short counterexample.
- **`lean/`, Lean 4 proofs.** These cover all *integer* inputs (`Int`, of any
  length), not Python's floats, NaN or other objects. They close part of what
  the main README lists under "Not established": `nearest_stack` and
  `dup_guarded`, `nge_stack`, `pmax_running` and `majority_boyer` are proved
  equal to their specifications for every integer input (`ngeStack` is stated
  in index form, the position of the next greater element; the Python
  function returns its value, `a[j]`), the amortized bounds of
  `nearest_stack` and `nge_stack` are proved, and the CEGIS loop is proved
  to return exactly the correct candidates.

> **Status: machine-checked.** TLC finds no error in the 309 model cfgs (from 2
> distinct states in the smallest to 2.35M in the largest, temporal properties
> included), and reports a violation for each of the 361 decoy cfgs. `lake build`
> with Lean 4.15.0 checks every proof without `sorry`; the main theorems use
> only the standard axioms `propext` and `Quot.sound`. The `RootsOfUnity`
> module checks its three finite instances with `decide +kernel`, which uses no
> axioms; they mirror the TLA+ models' P = 5 / GF(9) cases. The four Cook–Mertz models
> (`CleanProductRoots`, `RegisterTreeEval`, `CleanInterpSubfield`, `CatalyticBP`)
> were TLC-checked on 2026-12-15 (625, 8000, 729 and 8 initial states,
> 3750, 168k, 24k and 40 distinct states).

## TLA+ (`tla/`)

| module | models | checked |
|---|---|---|
| `NearestStack` | `nearest_stack`, `nearest_guarded` (int path) / `nearest_leq_decoy` | output = oracle, monotonic stack, top of stack = answer after the pops, pops + stack = pushes ≤ n, termination |
| `WindowDeque` | `window_deque` / `window_noexpiry_decoy` | output = oracle for every k, indices increasing and values strictly decreasing, front = window max, pops ≤ n, termination |
| `HistogramStack` | `hist_stack` / `hist_width_decoy` | best ≤ oracle at every step, best = oracle at the end, heights non-decreasing on the stack, pops ≤ n + 1, termination |
| `TwoSum` | `two_sum_guarded` (int path) / `two_sum_onepass_decoy` | output = oracle, `last` = last index after pass 1, no pair starts before the scan, termination |
| `Unique` | `unique` replacement, CEGIS-synthesized by the `set_filter` sketch (the algorithm of `unique_guarded`) / `unique_fromkeys_decoy` | output = oracle on every prefix, set = range of output, unhashable `U` takes the list fallback, termination |
| `FilterNotin` | `filter_notin` replacement, CEGIS-synthesized by the `set_filter` sketch (the algorithm of `filter_notin_guarded`) / `filter_notin_hash_decoy` | output = oracle on every prefix, set = range of `b`, unhashable `U` in either list takes the list fallback, termination |
| `Drain` | `drain_iter` / `drain_pop_decoy` | total = front-to-back fold of the consumed prefix, queue empty at the end, termination; `+` is modelled by the order-sensitive `2 * acc + x` (float rounding) |
| `WindowSum` | `wsum_running` (int path) / `wsum_offbyone_decoy` | output = oracle for every k, running total = current window, termination |
| `DifferenceArray` | `ranges_prefix` / `ranges_end_sign_decoy` (`DifferenceArray_decoy.cfg`) | during the applies diff is the difference sequence of the array built so far, the prefix pass so far is that array, output = oracle, termination; n <= 3, updates <= 2 |
| `KWayMerge` | `kway_heap` / the dropped remainder (`KWayMerge_decoy.cfg`) | the output so far is exactly the sorted consumed prefix, output = oracle, termination; <= 2 sorted rows of length <= 2 |
| `SumOverSubsets` | `sos_dp` / `sos_superset_decoy` (`SumOverSubsets_decoy.cfg`) and `sos_original_decoy` (`SumOverSubsets_original_decoy.cfg`) | the per-bit invariant (after bits 1..b-1 each mask sums exactly its compatible submasks), output = oracle; 3 bits |
| `MaxPointsOnLine` | the anchor scan / an equal pair counted as a line through every point (`MaxPointsOnLine_decoy.cfg`) | the running best never exceeds the answer, output = oracle, termination; <= 4 points of a 2 x 2 grid |
| `CoinChangeWays` | `coinways_dp` / the in-place overwrite (`CoinChangeWays_decoy.cfg`) and the missing seed (`CoinChangeWays_noseed_decoy.cfg`) | mid-pass each amount uses the coins processed so far exactly as the multiset oracle says, output = oracle, termination; <= 2 coins, amounts <= 3 |
| `StockKTransactions` | `stock_rolling` / the reused column (`StockKTransactions_decoy.cfg`) | every finished cell equals the table definition, output = oracle, termination; <= 3 days, k <= 2 |
| `MinJumps` | `jumps_greedy` / the last reach kept (`MinJumps_decoy.cfg`) | at every level boundary the end is the BFS frontier, output = oracle, termination; jumps <= 4 |
| `TopologicalOrder` | `topo_heap` / a LIFO pick (`TopologicalOrder_decoy.cfg`) and a partial order kept for a cyclic graph (`TopologicalOrder_nocycle_decoy.cfg`) | the emitted prefix is a valid order, output = oracle (the smallest order, `<<>>` when cyclic), termination; every graph on 3 nodes |
| `MedianTwoSorted` | `median_partition` / the short left half (`MedianTwoSorted_decoy.cfg`) | output = the lower median of the merged lists, termination; every pair of sorted lists of length <= 2 |
| `SpiralDiagonalSum` | `spiral_ring_sum` / the short ring (`SpiralDiagonalSum_short_decoy.cfg`) and the always-removed centre (`SpiralDiagonalSum_center_decoy.cfg`) | during the rings the total is the oracle of `n` minus the oracle of the remaining side, output = oracle, termination; n <= 6 |
| `ProperDivisors` | `divisors_pairs` / the strict square bound (`ProperDivisors_decoy.cfg`) | every scanned candidate and its cofactor are collected, output = oracle, termination; n <= 12 |
| `MultiplicativeOrder` | `order_reduce` / the scan starting at k = 2 (`MultiplicativeOrder_decoy.cfg`) | while searching `x = a^k` and no smaller exponent hit 1, output = oracle, termination; a, n <= 6 |
| `CountSmallerAfter` | `csa_fenwick` / the query from the item's own rank (`CountSmallerAfter_decoy.cfg`) | between items every Fenwick prefix query counts the items seen so far, output = oracle, termination; length <= 4 over 0..2 |
| `RunningMedian` | `median_heaps` (heaps as bags) / the upper middle item on even prefixes (`RunningMedian_decoy.cfg`) | the halves split the prefix, lower below upper, sizes balanced, output = oracle (doubled medians), termination; length <= 5 over 0..3 |
| `RangeSumQueries` | `rsq_prefix` (table branch) / raw bounds into the table (`RangeSumQueries_decoy.cfg`) | every table entry is its prefix sum, answers so far = oracle under slice rules, termination; length <= 3, <= 2 queries, bounds -4..4 |
| `MaximalRectangle` | `rect_histogram` / no height reset on a zero (`MaximalRectangle_decoy.cfg`) | heights = runs of ones, stack monotone, best never above the oracle and exact after each row, termination; every 3 x 3 grid |
| `SubarrayXorK` | `sxk_prefix` (also what the `prefix_dict` sketch synthesizes) / no `{0: 1}` seed (`SubarrayXorK_decoy.cfg`) | the dict counts every prefix XOR, the count is the runs so far, output = oracle, termination; length <= 4 over 0..3 |
| `LongestValidParentheses` | `lvp_stack` / other characters skipped instead of rebasing (`LongestValidParentheses_decoy.cfg`) | unmatched opens above the base with balanced gaps, best = the oracle of the prefix, termination; length <= 7 over `(`, `)`, `x` |
| `Celebrity` | `celeb_eliminate` / the survivor unverified (`Celebrity_decoy.cfg`) | nobody eliminated can be the celebrity, output = oracle, termination; every matrix up to 4 x 4 |
| `FourSumCount` | `foursum_pairs` / a set of pair sums (`FourSumCount_decoy.cfg`) | the table counts the visited pairs per sum, the count is the zero quadruples visited, output = oracle, termination; four lists of length <= 2 over -1..1 |
| `MaxXorSubset` | `maxxor_basis` / the unreduced basis (`MaxXorSubset_decoy.cfg`) | the basis spans exactly the vectors inserted so far, it is triangular, output = oracle, termination; <= 2 vectors over 2 bits |
| `WeightedWindowSum` | `wwsum_running` (int path) / `wwsum_stale_decoy` (`WeightedWindowSum_decoy.cfg`) | output = oracle, window sum and weighted total match the current window, termination |
| `Interleave` | `interleave_stack` (Bader–Moret–Yan) / `interleave_ownend_decoy` | output = interleaving components (Theorem 1), no empty-stack access, parents point left, stack begins increasing, pops + stack ≤ n, termination |
| `WindowMinDeque` | `swmin_deque` / `swmin_noexpiry_decoy` | output = oracle for every k, indices increasing and values strictly increasing, front = window min, pops ≤ n, termination |
| `NextGreater` | `next_greater_element` replacement, CEGIS-synthesized by the `frontier_rtl` sketch (the algorithm of `nge_stack`) / `nge_left_decoy` | output = oracle on every visited index, stack decreasing, top of stack = answer after the pops, pops + stack = pushes ≤ n, termination |
| `PrefixMax` | `pmax_running` / `pmax_identity_decoy` | output = oracle, best = max of the prefix, termination |
| `AffinePrefix` | `ap_anchor` / `ap_skipx_decoy` (`AffinePrefix_decoy.cfg`) | output = oracle after every point, final output = oracle, type bounds, termination; every input of length <= 3 over {0, 1, 2} x {0, 1, 2} (3,178 distinct states) |
| `Merge` | `merge_two` / `merge_b_tail_decoy` | output sorted and a permutation of `a ++ b`, emitted prefix ≤ everything left, one element per main-loop step (the tails are appended in one `Tails` step), termination |
| `Majority` | `majority_boyer` / `majority_first_decoy` | output = oracle, the vote invariant (pairs of distinct values + `count` copies of the candidate), a majority is the candidate after pass 1, termination |
| `Cycle` | `cycle_visited`, `cycle_floyd` (`Cycle_floyd.cfg`) / `cycle_meeting_decoy` | output = oracle (first repeated node of the walk, values in −1..n), seen = walk prefix, Floyd: slow = node t and fast = node 2t, ≤ 3n steps, termination |
| `CountingSort` | `csort_counting` / `csort_nooffset_decoy` | output sorted with the input's counts, counts = prefix counts, emitted = sorted values below `lo + c`, O(n + range), counters ≤ 2n + 1 (wide ranges take `sorted`), termination |
| `ComparisonSort` | `cmpsort_merge` / `cmpsort_merge_tail_decoy` | output sorted with the input's counts, runs of `width` sorted between passes, merged prefix sorted and ≤ the items left, termination |
| `SortByKey` | `sbk_merge` / `sbk_merge_tie_decoy` | rows `<<key, tag>>`: output a permutation sorted by key with tags increasing on ties (stable), runs of `width` stably sorted between passes, merged prefix stably sorted and ≤ the keys left, termination |
| `Myers` | `lev_myers_bitparallel`, `sim_myers_normalised` / `lev_myers_wrong_sign_decoy` (`Myers_decoy.cfg`), the divide-by-shorter bug of `sim_leftright_swap_decoy` (`Myers_sim_decoy.cfg`) | distance = DP, similarity = 1 − DP / max length (as fractions), Myers' invariant (score = last DP row, `pv`/`mv` bits = vertical deltas), one step per symbol, termination; bit operations on unbounded naturals as in Python |
| `Coarse` | `lev_coarse_blockdiff` / `lev_coarse_nooffset_decoy` | output = differing blocks, counted position by position, one step per block, termination; block size 2 instead of 64 |
| `PaintSpans` | `paint_skiplist` / `paint_firstbyte_decoy` | output = oracle after every span, pointers only move right and skip claimed bytes only (so a find never passes a free byte), path compression rewrites the chain as in the Python, termination |
| `OverlapCount` | `overlap_bisect` / `overlap_touching_decoy` | output = oracle, a window that ended by my start also started before my end (the subtraction is sound), termination; bisect on a sorted list is modelled as the count it returns |
| `Centered` | `centered` replacement, CEGIS-synthesized by the `hoist` sketch (the algorithm of `center_hoisted`) / `center_running_decoy` | output = oracle as exact fractions, the hoisted total never changes, termination; integers only (float `sum()` is checked in Python) |
| `TreeDist` | `tdist_reroot` / `tdist_subtree_decoy` | output = oracle, after the bottom-up pass size and down describe each folded subtree, the top-down pass is final on every visited node, termination |
| `EdgeComponents` | `ecomp_unionfind` / `ecomp_onepass_decoy` | output = oracle, parents point left (roots are minimal), every tree lies inside one component at every step, termination |
| `Pareto` | `pareto_sweep` / `pareto_strict_decoy` | output = oracle for every order `sorted()` may return, each point is decided when scanned, best_y / best_x track the maxima, termination |
| `InverseBurrowsWheeler` | `ibwt_lf` / `ibwt_last_row_decoy` (`InverseBurrowsWheeler_decoy.cfg`) | the LF mapping is a bijection, every emitted character is the next one of the oracle read backwards, output = oracle, termination; every binary string of length <= 4 as the original (the input is its real BWT: for an arbitrary `t` the walk and the table rebuild disagree, so only images have an inverse) |
| `RunLength` | `rle_onepass` / `rle_drop_last_decoy` (`RunLength_decoy.cfg`) | the flushed runs plus the open one are exactly the runs of the prefix read so far, output = oracle, termination; lists over 0..2 of length <= 4 |
| `SubtreeShapes` | `shapes_intern` / `shapes_unordered_decoy` | output = oracle, interned nodes have equal ids exactly when their (ordered, labelled) shapes are equal, ids ≤ nodes, termination |
| `RevDist` | `revdist_stack` / `revdist_nohurdle_decoy` | output = breadth-first reversal distance on every signed permutation with n ≤ 4, stack components = the pairwise overlap components of `revdist_overlap`, each walk step marks a new black edge, pops + stack ≤ 2n + 2, termination; the closing hurdle passes are definitions, and no fortress occurs at these sizes |
| `TriPairs` | `tri_pairs_closed` / `tri_pairs_shift_decoy` | count = the pair-set cardinality (oracle) and the closed form n(n+1)/2 at the end (the identity), count = the pairs visited so far at every step, one pair per step so trips ≤ n², termination |
| `TriPairsIncl` | `tri_pairs_incl_closed` / `tri_pairs_incl_shift_decoy` | count = the pair-set cardinality and (n+1)(n+2)/2 at the end, count = the pairs visited so far at every step, trips ≤ (n+1)², termination |
| `PrefixSums` | `psum_running` (int path) / `psum_offbyone_decoy` | output = oracle, total = sum of the prefix scanned so far, termination; integers only (float `sum()` is checked in Python) |
| `SuffixMax` | `suffix_max` replacement, CEGIS-synthesized by the `running` sketch (the algorithm of `smax_running`) / `smax_forward_decoy` | output = oracle after the final reverse, best = maximum of the suffix scanned so far, termination |
| `PrefixMin` | `pmin_running` / `pmin_zero_decoy` | output = oracle, best = minimum of the prefix scanned so far, termination |
| `FilterIn` | `filter_in` replacement, CEGIS-synthesized by the `set_filter` sketch (the algorithm of `filter_in_guarded`) / `filter_in_hash_decoy` | output = oracle on every prefix, set = range of `b`, unhashable `U` in either list takes the list fallback, termination |
| `SubsetCheck` | `subset_guarded`, the algorithm CEGIS synthesizes with the `set_all` sketch / `subset_hash_decoy` | output = oracle (a missing item ends the scan with False), every item before `i` is in `b`, unhashable `U` takes the list fallback, termination |
| `CountEach` | `count_each_guarded` / `count_each_hash_decoy` | output = oracle on every prefix, counts = occurrences in the prefix after pass 1, unhashable `U` takes the `a.count` fallback, one step per item in each pass, termination |
| `Normalized` | `normalized` replacement, CEGIS-synthesized by the `hoist` sketch (the algorithm of `norm_hoisted`) / `norm_running_decoy` | output = oracle as exact fractions (inputs with a nonzero sum), the hoisted total never changes, termination; integers only |
| `MinShifted` | `min_shifted` replacement, CEGIS-synthesized by the `hoist` sketch (the algorithm of `minshift_hoisted`) / `minshift_running_decoy` | output = oracle, the hoisted minimum never changes, the empty list returns `[]`, termination; integers only |
| `MaxScaled` | `max_scaled` replacement, CEGIS-synthesized by the `hoist` sketch (the algorithm of `maxscale_hoisted`) / `maxscale_running_decoy` | output = oracle as exact fractions (inputs with a nonzero maximum), the hoisted maximum never changes, the empty list returns `[]`, termination; integers only |
| `SingleSum` | `single_sum_scan` / `single_sum_strict_decoy` | total = oracle, total = sum over the pairs visited so far, one pair per step so trips ≤ \|Pairs\|, termination; every n ≤ MaxN, every g in [0..MaxN−1 → 0..MaxG] and every f over the staircase pairs |
| `MaxProfit` | `profit_running` (int path) / `profit_nofloor_decoy` | best = oracle on every prefix, low = minimum of the prefix, termination |
| `MaxSubarray` | `subarray_kadane` (int path) / `subarray_empty_decoy` | best = oracle on every prefix, run = best run ending at the last element, termination |
| `SubarraySumK` | `subk_prefix` (int path; also what the `prefix_dict` sketch synthesizes) / `subk_noseed_decoy` | count = oracle on every prefix, seen = prefix-sum counts, termination; every k in −2..3 |
| `PairCountDiff` | `pairdiff_counter` (int path) / `pairdiff_self_decoy` | count = oracle on every prefix, seen = counts of scanned items, termination; every k in −2..2 |
| `LongestConsecutive` | `consec_set` (int path) / `consec_dupcount_decoy` | best = longest run among the starts taken, in every order a set may iterate, visits ≤ \|set\|, output = oracle, termination |
| `PrependBuild` | `prepend_append_reverse` / `prepend_forward_decoy` | parts = scanned pieces in order, result = last piece first, termination; pieces are strings of ≤ 2 characters |
| `LisLength` | `lis_patience` (numeric path) / `lis_nonstrict_decoy` | tails strictly increasing, tails[k] = smallest end of an increasing run of length k, length = oracle on every prefix, termination |
| `CountInversions` | `inversions_merge` (numeric path) / `inversions_ties_decoy` | at every level start the blocks are sorted with the input's counts and total = inversions inside one block, the merge in progress is non-decreasing, total = oracle at the end, termination |
| `MinPairDiff` | `closest_sorted` (int path) / `closest_original_decoy` | sorted = permutation of the input, best = closest pair of the sorted prefix, output = oracle, termination; fewer than two items return `None` before the loop |
| `SubstringAll` | `substr_zfunc` / the Z-function without a sentinel (`SubstringAll_decoy.cfg`) | every stored z = longest common prefix, matches found = the oracle's starts that end before i, successful comparisons ≤ n, output = oracle, termination; the empty pattern is the initial state |
| `LongestPalindrome` | `pal_manacher` / Manacher without the `right - i` cap (`LongestPalindrome_decoy.cfg`) | every radius = true palindrome radius, right = rightmost reach and centre reaches it, successful comparisons ≤ n, max radius = oracle, termination; the separator is also a character of the string |
| `Factorial` | `factorial_tree` / `factorial_drop_odd_decoy` (`Factorial_decoy.cfg`) | running product = product of the consumed factors, pairing keeps the list's product = n!, list never grows, output = oracle, termination; `Cutoff` stands for the 512-factor cutoff |
| `Fibonacci` | `fibonacci_loop` / `fibonacci_seeds_decoy` (`Fibonacci_decoy.cfg`) | pair (a, b) = (F(i), F(i+1)) after i steps, counter ≤ n, output = oracle, termination |
| `MinCoins` | `min_coins_dp` / `min_coins_greedy_decoy` (`MinCoins_decoy.cfg`) | filled dp entries = oracle per amount, counter ≤ amount, output = oracle, termination |
| `ActivitySelection` | `activity_selection_greedy` / `activity_selection_earliest_start_decoy` (`ActivitySelection_decoy.cfg`) | count = scan over passed activities, counter ≤ activities considered, output = oracle, termination |
| `MissingNumber` | `missing_number_xor` / `missing_number_wrong_max_decoy` (`MissingNumber_decoy.cfg`) | xor prefix = n ⊕ miss ⊕ suffix xors, counter ≤ n, output = oracle, termination |
| `BinarySearch` | `binary_search_log` / `binary_search_last_decoy` (`BinarySearch_decoy.cfg`) | bracket invariant (before lo < t, from hi on ≥ t), bracket inside array, output = oracle, termination |
| `MaxNonAdjacent` | `max_non_adjacent_sum_pair` / `max_non_adjacent_sum_greedy_decoy` (`MaxNonAdjacent_decoy.cfg`) | running pair = sweep over processed prefix, counter ≤ prefix considered, output = oracle, termination |
| `WordBreak` | `word_break_dp` / `word_break_longest_decoy` (`WordBreak_decoy.cfg`) | marked positions genuinely reachable, counter ≤ string length, output = oracle, termination |
| `SubsetSum` | `subset_sum_dp` / `subset_sum_greedy_decoy` (`SubsetSum_decoy.cfg`), `subset_sum_hugeshift_decoy` (`SubsetSum_hugeshift_decoy.cfg`) | marked sums are exactly the subset sums of elements seen up to the target, no shift past twice the target, counter ≤ array length, output = oracle, termination |
| `SubsetSumSparse` | `subset_sum_mitm` (H = 1), `subset_sum_sparse` (H = 3) / `subset_sum_mitm_nonempty_decoy` (`SubsetSumSparse_decoy.cfg`), `subset_sum_sparse_reuse_decoy` (`SubsetSumSparse_reuse_decoy.cfg`) | each side holds exactly the subset sums of its elements, counter ≤ array length, output = oracle, termination |
| `IsIsomorphic` | `is_isomorphic_dicts` / `is_isomorphic_one_way_decoy` (`IsIsomorphic_decoy.cfg`) | the two maps are inverses on recorded characters, counter ≤ string length, output = oracle, termination |
| `HIndex` | `h_index_sorted` / `h_index_strict_decoy` (`HIndex_decoy.cfg`) | counter ≤ array length, output = oracle (largest h with ≥ h entries ≥ h), termination |
| `OptimalMerge` | `optimal_merge_cost_heap` / `optimal_merge_cost_in_order_decoy` (`OptimalMerge_decoy.cfg`) | active sizes sorted, active count ≤ 3, output = oracle (min over first merges), termination |
| `IsPrime` | `is_prime_sqrt` / `is_prime_small_decoy` (`IsPrime_decoy.cfg`) | trial divisor ≤ N, output = oracle, termination |
| `Mode` | `mode_counter` / `mode_median_decoy` (`Mode_decoy.cfg`) | candidate counter ≤ 4, output mask = oracle, termination |
| `SearchSortedMatrix` | `search_sorted_matrix_staircase` / `search_sorted_matrix_flat_decoy` (`SearchSortedMatrix_decoy.cfg`) | staircase indices bounded, output position = oracle, termination |
| `Josephus` | `josephus_recurrence` / `josephus_off_by_one_decoy` (`Josephus_decoy.cfg`) | subgame counter ≤ N, output = oracle recurrence, termination |
| `Sudoku` | `sudoku_bitmask` / `sudoku_nobox_decoy` (`Sudoku_decoy.cfg`) | output = lexicographically smallest completion, puzzle has exactly one completion, termination |
| `RemoveDigit` | `remove_digit_descent` / `remove_digit_last_decoy` (`RemoveDigit_decoy.cfg`) | output = best one-digit deletion, termination |
| `LargestDivisibleChain` | `largest_divisible_dp` / `largest_divisible_greedy_decoy` (`LargestDivisibleChain_decoy.cfg`) | output = longest-chain length (DP recurrence = oracle subsets), termination |
| `MinimumCostPath` | `minimum_cost_path_dp` / `minimum_cost_path_greedy_decoy` (`MinimumCostPath_decoy.cfg`) | output = cheapest path cost (cell recurrence = forward path oracle), termination |
| `OsaDistance` | `osa_distance_dp` / `osa_distance_lev_decoy` (`OsaDistance_decoy.cfg`) | output = OSA distance (prefix recurrence = suffix oracle), termination |
| `MinPalindromeCuts` | `min_palindrome_cuts_dp` / `min_palindrome_cuts_split_decoy` (`MinPalindromeCuts_decoy.cfg`) | output = minimum palindrome cuts (prefix recurrence = substring oracle), termination |
| `PartitionCount` | `partition_count_dp` / `partition_count_no_ones_decoy` (`PartitionCount_decoy.cfg`) | output = partition count (coin recurrence = largest-part oracle), termination |
| `LongestPalindromicSubsequenceLength` | `longest_palindromic_subsequence_dp` / `longest_palindromic_subsequence_substring_decoy` (`LongestPalindromicSubsequenceLength_decoy.cfg`) | output = LPS length (interval recurrence = subsequence-subset oracle), termination |
| `DiscreteLog` | `discrete_log_bsgs` (unit `g`, reduced `h`) / `discrete_log_overwrite_decoy` (`DiscreteLog_decoy.cfg`) | value = g^j, each table entry the smallest exponent of its residue, gamma = h · g^(-i m) with no exponent below i · m hitting h, m · m > p − 1, output = oracle, termination; the scan fallback is the reference loop and is not modelled |
| `Cache` | `ResultCache` (`--cache`) / a get answered from the first entry without checking its key, a hash collision (`Cache_collide_decoy.cfg`), and a put that keeps the old entry (`Cache_noremove_decoy.cfg`) | no stale answer: every hit is the latest put of its key (a miss is always allowed), one answer per get, keys distinct, values are the latest puts, least recently used first, bounded by `MaxEntries`, termination; scripts of ≤ 3 get/put operations over 3 keys and 2 values |
| `CallGraph` | `CallGraph.resolve` and `_groups` (`air.py`), the callees-first walk over the call graph / resolved callees walked again (`CallGraph_again_decoy.cfg`), `low` not passed on to the caller (`CallGraph_nolow_decoy.cfg`), costs counted callers first (`CallGraph_early_decoy.cfg`) | each group is one call cycle, each cost is the most loops on a path of calls that leaves a cycle at every step (free callees cost nothing), the recursion caveat reaches exactly the functions that reach a cycle, callees resolved before callers, every function counted once and every call followed at most once, termination; every graph of 3 functions (no call, a call, a call in a loop; self-calls; at most one free function), targets and callees in any order. How a call is resolved by name and how arguments vary are not modelled |
| `Identify` | `identify` (which of several matching specs is reported) / the first match returned (`Identify_first_decoy.cfg`) and one step up from it (`Identify_once_decoy.cfg`) | the answer matches, no answer only when nothing matches, no matching spec contains the answer, termination; every probe order, 3 specs over 3 inputs with 2 outputs, containment without cycles |
| `RemoveAll` | `remove_all_filter` / `remove_all_once_decoy` (`RemoveAll_decoy.cfg`) | removing copies keeps the filtered list, while hopping nothing before `pos` is `x` and the sentinel is last, output = oracle, termination |
| `FirstPositions` | `first_positions_dict` (int/str path) / `first_positions_last_decoy` (`FirstPositions_decoy.cfg`) | table filled from the end = first position of every item in the walked suffix, output = oracle, termination; the scan fallback is the reference loop and is not modelled |
| `PartitionLabels` | `partition_labels_last` / `partition_labels_first_decoy` (`PartitionLabels_decoy.cfg`) | closed pieces end exactly at the allowed cuts before `start`, piece ends = cut oracle and sizes tile the string, termination |
| `PivotIndex` | `pivot_index_running` (int path) / `pivot_index_right_includes_decoy` (`PivotIndex_decoy.cfg`) | left = sum before i, no earlier pivot, output = oracle, termination |
| `SubarrayMinSum` | `subarray_min_sum_stack` (int path) / `subarray_min_sum_strict_decoy` (`SubarrayMinSum_decoy.cfg`) | stack values rise, left = previous strictly smaller position, weighted sum = sum of run minima, termination; the decoy's right end is the declarative next strictly smaller position |
| `MaxWidthRamp` | `max_width_ramp_stack` (int path) / `max_width_ramp_argmin_decoy` (`MaxWidthRamp_decoy.cfg`) | stacked starts fall, best never above the oracle, best = oracle, termination |
| `DistinctInWindows` | `distinct_in_windows_counts`, the algorithm CEGIS synthesizes with the `count_map` sketch / `distinct_in_windows_stale_decoy` (`DistinctInWindows_decoy.cfg`) | counts = the window ending before j, output = distinct counts per window, termination |
| `AnagramStarts` | `anagram_starts_sliding` (str path) / `anagram_starts_set_decoy` (`AnagramStarts_decoy.cfg`) | delta = window counts − pattern counts, off = number of nonzero deltas, starts = oracle, termination; the two set-up loops are folded into Init |
| `GroupAnagrams` | `group_anagrams_dict` (str path) / `group_anagrams_set_decoy` (`GroupAnagrams_decoy.cfg`) | groups of positions = letter-count classes of the prefix, ascending, ordered by first position, termination |
| `KthLargest` | `kth_largest_heap` (number path) / `kth_largest_distinct_decoy` (`KthLargest_decoy.cfg`) | heap size = min(k, items read), heap root = k-th largest of the prefix, output = oracle, termination; the heap is a bag with its least value as the root |
| `SubarraySumsTotal` | `subarray_sums_total_closed` (int path) / `subarray_sums_total_short_decoy` (`SubarraySumsTotal_decoy.cfg`) | running total = weighted items before i, total = sum of all run sums, termination |
| `OddSumSubarrays` | `odd_sum_subarrays_parity` (int path) / `odd_sum_subarrays_items_decoy` (`OddSumSubarrays_decoy.cfg`) | count = odd runs inside the prefix, parity counts cover prefixes 0..i−1, output = oracle, termination |
| `MultiplesSum` | `multiples_sum_closed` / `multiples_sum_no_overlap_decoy` (`MultiplesSum_decoy.cfg`) | scan total = oracle and = closed form of the prefix at every step, closed form = oracle, termination |
| `FigurateIntersection` | `figurate_intersection_inverse` / `figurate_intersection_no_square_decoy` (`FigurateIntersection_decoy.cfg`) | every hexagonal number is triangular, output = common values below the current hexagonal number and ascending, output = oracle, termination |
| `StreakCount` | `streak_count_lcm` / `streak_count_first_term_decoy` (`StreakCount_decoy.cfg`) | walked count = closed form for every prefix bound, output = walk (oracle), termination |
| `EulercoinSum` | `eulercoin_sum_euclid` / `eulercoin_sum_first_run_decoy` (`EulercoinSum_decoy.cfg`) | `lo` is a coin and the total = the coins down to it, `hi` is a term, output = oracle, termination; every `m <= 30` and coprime `inc` |
| `PrimePairConnection` | `prime_pair_connection_inverse` / `prime_pair_connection_short_power_decoy` (`PrimePairConnection_decoy.cfg`) | no smaller `x` works, walked result = closed form, termination; every `p1 <= 120`, `p2 <= 41` coprime to 10 |
| `Totient` | `totient_trial` / `totient_no_leftover_decoy` (`Totient_decoy.cfg`) | while running `rest` = `n` without the handled primes (its prime factors are ≥ `p`) and `phi` = the `k` in `1..n` divisible by none of them, output = oracle, termination |
| `BinomPrimeFactorSum` | `binom_prime_factor_sum_legendre` / `binom_prime_factor_sum_distinct_decoy` (`BinomPrimeFactorSum_decoy.cfg`) | Legendre's exponent = the exponent in `C(n, r)` for every prime, total = prime factors below `p` with multiplicity, output = oracle, termination; every `0 <= r <= n <= 12` |
| `TotientChainLengths` | `totient_chain_lengths_sieve` / `totient_chain_lengths_seed_decoy` (`TotientChainLengths_decoy.cfg`) | after the sieve every entry = φ(n) < n, lengths filled so far = chain lengths, output = oracle, termination; every `L <= 30` |
| `ReciprocalPairCount` | `reciprocal_pair_count_divisors` / `reciprocal_pair_count_half_decoy` (`ReciprocalPairCount_decoy.cfg`) | `tau · τ(rest²) = τ(n²)` and `rest` has no factor below `p`, `(τ(n²) + 1) // 2` = pair count, termination |
| `DivisorPowerSummatory` | `divisor_power_summatory_blocks` / `divisor_power_summatory_block_end_decoy` (`DivisorPowerSummatory_decoy.cfg`) | the blocks sum the scan's terms below `lo`, output = divisor-sum oracle mod `M`, termination; every `n <= 30`, `k <= 3`, `M ∈ {1, 7, 1000}` |
| `FloorDivSum` | `floor_div_sum_hyperbola` / `floor_div_sum_no_square_decoy` (`FloorDivSum_decoy.cfg`) | acc = lattice points in the columns below `j`, the full strip = D(n), `2 · acc − s²` = oracle, termination; every `n <= 80` |
| `BlockFillCount` | `block_fill_count_running` / `block_fill_count_long_prefix_decoy` (`BlockFillCount_decoy.cfg`) | carried prefix = the reference's slice sum, every entry = run-length automaton count, output = oracle, termination; every `n <= 24` |
| `AliquotSumsUpto` | `aliquot_sums_upto_sieve`, the algorithm CEGIS synthesizes with the `divisor_sieve` sketch / `aliquot_sums_upto_self_decoy` (`AliquotSumsUpto_decoy.cfg`) | after divisor `d` every entry = its proper divisors up to `d` summed, output = oracle, termination; every `n <= 30` |
| `DivisorCountsUpto` | `divisor_counts_upto_sieve`, the algorithm CEGIS synthesizes with the `divisor_sieve` sketch / `divisor_counts_upto_half_decoy` (`DivisorCountsUpto_decoy.cfg`) | after divisor `d` every entry = its divisors up to `d` counted, output = oracle, termination; every `n <= 30` |
| `DivisorSquareSumsUpto` | `divisor_square_sums_upto_sieve`, the algorithm CEGIS synthesizes with the `divisor_sieve` sketch / `divisor_square_sums_upto_skip_self_decoy` (`DivisorSquareSumsUpto_decoy.cfg`) | after divisor `d` every entry = the squares of its divisors up to `d` summed, output = oracle, termination; every `n <= 30` |
| `TotientsUpto` | `totients_upto_sieve` / `totients_upto_per_power_decoy` (`TotientsUpto_decoy.cfg`) | after the primes below `p` every entry = `k` times `(1 - 1/q)` over its prime factors `q < p`, output = the gcd count, termination; every `n <= 30` |
| `MobiusUpto` | `mobius_upto_linear` / `mobius_upto_no_square_decoy` (`MobiusUpto_decoy.cfg`) | an unstruck `i` is prime, entries below `i` are final and = the defining-sum μ, output = oracle, termination; every `n <= 30`, the inner prime loop one step per prime |
| `SmallestFactorUpto` | `smallest_factor_upto_sieve` / `smallest_factor_upto_largest_decoy` (`SmallestFactorUpto_decoy.cfg`) | a claimed entry is the smallest prime factor, unclaimed entries have no prime factor below `p`, output = oracle, termination; every `n <= 40` |
| `RadicalsUpto` | `radicals_upto_sieve` / `radicals_upto_per_power_decoy` (`RadicalsUpto_decoy.cfg`) | an entry still 1 at `p` is prime, after the primes below `p` every entry = the product of its prime factors below `p`, output = oracle, termination; every `n <= 30` |
| `FirstNPrimes` | `first_n_primes_sieve` / `first_n_primes_small_bound_decoy` (`FirstNPrimes_decoy.cfg`) | primes are never struck and struck numbers are composite, the bound leaves at least `n` primes, output = the first `n` primes, termination; every `n <= 25`, the float bound `int(n (ln n + ln ln n))` given as a table computed by the impl's own expression (TLA+ has no logarithm) |
| `SmallestPrimeFactorSum` | `smallest_prime_factor_sum_sieve` / `smallest_prime_factor_sum_with_one_decoy` (`SmallestPrimeFactorSum_decoy.cfg`) | the running total = the smallest factors of the struck numbers, unstruck numbers have no prime factor below `p`, output = oracle, termination; every `n <= 40` |
| `SquarefreeCount` | `squarefree_count_mobius` / `squarefree_count_below_decoy` (`SquarefreeCount_decoy.cfg`) | after the sieve μ = the factor-parity definition on `1..√n`, partial sums = inclusion–exclusion over the squares so far, output = the squarefree count, termination; every `n <= 150` |
| `SemiprimeCount` | `semiprime_count_lucy` / `semiprime_count_no_square_decoy` (`SemiprimeCount_decoy.cfg`) | after the primes below `p` every `pi[v]` = the `k` in `2..v` that are prime or have no prime factor below `p`, then π exactly, output = the prime-pair count, termination; every `n <= 80` |
| `SmoothCount` | `smooth_count_walk` / `smooth_count_strict_decoy` (`SmoothCount_decoy.cfg`) | the count plus the smooth numbers each stack entry still generates = the oracle, stack values distinct, output = oracle, termination; every `L <= 40`, `B <= 8`; the prime list is the set of primes `<= B` |
| `CubeFullDivisorCount` | `cube_full_divisor_count_walk` / `cube_full_divisor_count_cubes_decoy` (`CubeFullDivisorCount_decoy.cfg`) | the total plus `N // c` over the cube-full `c` each stack entry still makes = the oracle, stack values distinct, output = the divisor count, termination; every `N <= 220` (216 = 2³·3³ the first mixed value) |
| `EightDivisorCount` | `eight_divisor_count_lucy` / `eight_divisor_count_fourth_power_decoy` (`EightDivisorCount_decoy.cfg`) | Lucy's invariant while sieving, then π exactly, output = the count of `k` with eight divisors, termination; every `N <= 140` (`2⁷ = 128` the first `p⁷`); the three shape sums one step |
| `GcdPairSum` | `gcd_pair_sum_totient` / `gcd_pair_sum_off_diagonal_decoy` (`GcdPairSum_decoy.cfg`) | the prefix table = Φ, the running total = the pairs with gcd in `1..d` weighted by their gcd, output = oracle, termination; every `N <= 30` |
| `CoprimePairCount` | `coprime_pair_count_totient` / `coprime_pair_count_with_one_decoy` (`CoprimePairCount_decoy.cfg`) | the sieve invariant (each entry = `k` times `(1 - 1/p)` over the primes `p` sieved so far that divide it), the running sum = the coprime pairs with larger item below `k`, output = oracle, termination; every `n <= 30` |
| `RangeLcmSum` | `range_lcm_sum_running` / `range_lcm_sum_product_decoy` (`RangeLcmSum_decoy.cfg`) | the running value = `lcm(s1..s2)`, the total = every finished run plus the runs from `s1` so far, output = oracle, termination; every `N <= 14` |
| `SumTwoSquares` | `sum_two_squares_isqrt` / `sum_two_squares_primitive_decoy` (`SumTwoSquares_decoy.cfg`) | `b = isqrt(N - a²)` the only candidate for `a`, the running count = the pairs with first item below `a`, the bound `2a² <= N` loses no pair, output = oracle, termination; every `N <= 130` |
| `RightTriangleCount` | `right_triangle_count_formula` / `right_triangle_count_unordered_decoy` (`RightTriangleCount_decoy.cfg`) | the formula's `b` is the only side pairing with `a`, the running count = the triangles with shortest side below `a`, the bound `a <= p // 3` loses none, output = oracle, termination; every `p <= 130` |
| `MaxWindowProduct` | `max_window_product_running` / `max_window_product_sticky_zero_decoy` (`MaxWindowProduct_decoy.cfg`) | the running product = the window's nonzero items multiplied, the zero count = its zeros, the best = the largest finished window, output = oracle, termination; every list over `{0, 1, 2, 3}` of length `<= 6`, every `k <= 7` |
| `PowerOfTwoWithPrefix` | `power_of_two_with_prefix_log` / `power_of_two_with_prefix_from_one_decoy` (`PowerOfTwoWithPrefix_decoy.cfg`) | the float as any value within `Err` of the exact scaled mantissa: outside the `Eps` band around the bounds it decides as the exact test does (`Err < Eps`), the count = the matches below `j`, output = oracle (-1 past the limit), termination; every `L <= 12`, `n <= 3`, `limit` in `{0, 7, 31}` (2^30, TLC's int range) |
| `MaxSquareRemainder` | `max_square_remainder_formula` / `max_square_remainder_floor_decoy` (`MaxSquareRemainder_decoy.cfg`) | the closed form = the largest remainder over one period of `(a-1)^n + (a+1)^n` mod `a^2`, output = oracle, termination; every `a <= 130` |
| `TripleSum` | `triple_with_sum_formula` / `triple_with_sum_last_decoy` (`TripleSum_decoy.cfg`) | the formula's `b` is the only side pairing with `a`, the record is a triangle of `n` when the scan stops on it, output = oracle (`<<0, 0, 0>>` = none), termination; every `n <= 130` |
| `AbundantSumFree` | `abundant_sum_free_bitset` / `abundant_sum_free_covered_decoy` (`AbundantSumFree_decoy.cfg`) | after divisor `d - 1` every entry sums the divisors of `m` below `d`, the entries are the proper divisor sums, the mask = the abundant numbers, the covered set = their pairwise sums within `l`, output = oracle, termination; every `l <= 24` |
| `BalancedMobiusRanges` | `balanced_mobius_ranges_prefix` / `balanced_mobius_ranges_short_decoy` (`BalancedMobiusRanges_decoy.cfg`) | entries below the scan cursor are the exact `mu = +1` / `mu = -1` prefixes, the rest 0; the prefixes exact once it ends, output = oracle (the summed interval balances), termination; every `n <= 12` |
| `LongestPrimeRunSum` | `longest_prime_run_sum_running` / `longest_prime_run_sum_first_decoy` (`LongestPrimeRunSum_decoy.cfg`) | the record is the total of a qualifying run, output = the first longest run's total = oracle (`-1` = none), termination; every list over `0..3` of length `<= 4`, every `L <= 12` |
| `MatrixMultiplyStrassen` | `matmul_strassen`, one recursion level (`MatrixMultiplyStrassen.cfg`) / `matmul_strassen_sign_decoy` (`MatrixMultiplyStrassen_decoy.cfg`) | the table satisfies the 64 Brent equations, every product taken is its rank-one term, every C block written = its dot product, `C` = the oracle at the end, termination; every pair of 2 x 2 matrices over −1..1 with 1 x 1 blocks (78,732 distinct states; the 256-row gate, odd sizes and the 128-row leaf run the zip form, modelled in `MatrixMultiply`) |
| `MatrixMultiplyKronecker` | `matmul_kronecker`, the packed form (`MatrixMultiplyKronecker.cfg`) / `matmul_kronecker_slot_decoy` (`MatrixMultiplyKronecker_decoy.cfg`) | the width rule puts every cell inside its signed slot, the slots left in `acc` are the row's remaining cells, every cell peeled = its dot product, `C` = the oracle at the end, termination; every pair of `n x n` matrices over −1..2 for `n <= 2` (458,800 distinct states; the packed form is modelled below its 16-row gate too; the zip form and the wide-slot Strassen branch are `MatrixMultiply` and `MatrixMultiplyStrassen`) |
| `MatrixMultiply` | `matmul_loop` (`MatrixMultiply.cfg`), `matmul_zip` (`MatrixMultiply_zip.cfg`) / `matmul_no_transpose_decoy` (`MatrixMultiply_decoy.cfg`), `matmul_short_inner_decoy` (`MatrixMultiply_short_decoy.cfg`) | the running cell = the first `k - 1` terms of its dot product, every cell left behind = its full dot product, `C` = the oracle at the end (loop: one multiply-add per step; zip: one cell per step over the columns of `B` taken once), termination; every pair of `n x n` matrices over `{0, 1, 2}` for `n <= 2` (the zip form is modelled below its 6-row cutoff too) |
| `PrimesUpto` | `primes_eratosthenes` / striking from `p` (`PrimesUpto_decoy.cfg`) | a prime is never struck, struck numbers are composite, flags = the oracle's primes when the loop ends, termination; the trial-division branch below 16 is the reference loop and is not modelled |
| `TransitiveClosure` | `closure_bitset` / `closure_swapped_order_decoy` (`TransitiveClosure_decoy.cfg`) | rows at stage k + 1 above the cursor and stage k below it (the Warshall recurrence), final rows = the oracle's walks of >= 1 edges, termination; rows are sets of columns, the big-int OR is a union |
| `Mtf` | `mtf_index` / `mtf_after_decoy` (`Mtf_decoy.cfg`) | alpha = a permutation of the alphabet at every step, out = the oracle ranks of the consumed prefix, one rank per byte, termination; alphabet `1..3`, every input of length `<= 4` |
| `Unmtf` | `unmtf_pop` / `unmtf_keep_decoy` (`Unmtf_decoy.cfg`) | alpha = a permutation of the alphabet at every step, out = the oracle bytes of the consumed prefix, one byte per index, termination; alphabet `1..3`, every input of length `<= 4` |
| `MaxSubarrayNinf` | `subninf_kadane` (int path) / `subninf_zero_decoy` (`MaxSubarrayNinf_decoy.cfg`) | `-inf` until an element is scanned, best = oracle on every prefix, run = best run ending at the last element, termination |
| `MaxProduct` | `maxprod_extremes` (int path; also what the `best_minmax` sketch synthesizes) / `maxprod_maxonly_decoy` | `hi` and `lo` = the extreme products of runs ending at the last element, best = oracle on every prefix, termination |
| `ClosestPair` | `closest_inf_sorted` (int path) / `closest_inf_order_decoy` | as `MinPairDiff`, with `inf` for fewer than two items decided before the loop |
| `LongestPalindromeStr` | `palstr_manacher` / the last-widest tie rule (`LongestPalindromeStr_decoy.cfg`) | as `LongestPalindrome`, plus widest radius and its centre name the leftmost longest palindrome |
| `PascalTable` | `pascal_rows` (the `n >= 256` path) / `pascal_ragged_decoy` | every stored row = the oracle's row, one add per interior cell (`AddsAreTriangle`), termination |
| `CoprimeSieve` | `coprime_sieve` (the `n >= 128` path) / `coprime_self_decoy` | the crossed-out set keeps exactly the coprime `j`, pairs so far = oracle's pairs for `i' < i`, termination |
| `CongruentBuckets` | `congruent_buckets` (int path, length ≥ 2) / `congruent_order_decoy` | buckets = scanned indices per residue in order, `slot` = position in the bucket, pairs emitted = oracle's for indices `< e`, termination |
| `GoldbachSieve` | `goldbach_sieve` (`n >= 4`) / `goldbach_one_decoy` | primes never crossed out, composites with a smaller factor crossed out, sieve = primes once `p * p > n`, output = oracle, termination |
| `ConvexHullMonotone` | `hull_monotone` (int pairs) / `hull_lower_decoy` | every chain turns strictly left, output = the oracle's edge-defined hull, termination; point sets with no three collinear |
| `DistSymmetric` | `dist_symmetric` (the `n >= 16` path) / `dist_upper_decoy` | every cell passed and its mirror = oracle's distance, output = oracle, termination |
| `KnapRow` | `knap_row` (int path) / `knap_unbounded_decoy` | after k items every cell = the best subset value for that capacity, output = oracle, termination |
| `Milp` | `milp_bnb` / `milp_nofixed_decoy` | the incumbent is feasible, the frontier still holds every better feasible point, output = oracle, termination |
| `Pslq` | `relation_pslq` / the stale z (`Pslq_decoy.cfg`) | z = B x at every step, retired rows are relations, N - 1 of them at the end, termination; x = <<6, 10, 15>> with matrix entries bounded by 30 (11 distinct states) |
| `BinomSum` | `binom_incl_pow2`, `binom_excl_pow2`, `binom_pos_pow2` / the `*_no_minus_decoy` forms (`BinomSum{Incl,Excl,Pos}_decoy.cfg`) | each row is Pascal's row i, a row sums to 2^i, rows seen so far = the double sum (oracle), closed form = oracle at the end, termination; `First` and `Shift` pick the variant |
| `Gcd` | `gcd_euclid` / `gcd_early_stop_decoy` (`Gcd_decoy.cfg`) | common divisors of (a, b) = those of (a0, b0) at every step, the remainder is below the divisor after the first step, result = the oracle's largest common divisor, termination |
| `PrimeFactors` | `prime_factors_sqrt` / `prime_factors_strict_decoy` (`PrimeFactors_decoy.cfg`) | n * product of the factors found = n0, no divisor below i is left in n, i never passes isqrt(n0) + 1, factors = the oracle's ascending list at the end, termination; the scan below 4 is the reference loop and is not modelled |
| `Legendre` | `legendre_euler` / `legendre_unchecked_decoy` (`Legendre_decoy.cfg`) | the trial loop only passes numbers that do not divide q, Euler's criterion is reached only for a prime q, result = the oracle's 0 / 1 / -1 (scan branch included), termination; `pow` is the repeated product it denotes |
| `Mult` | `mult_repeat_add` / `mult_short_loop_decoy` (`Mult_decoy.cfg`) | z + x * y = x0 * y0 at every step (each step moves x to the z-side), z = x0 * y0 at the end, termination; the replacement is the builtin `x * y`, so the model checks the reference loop |
| `Powmod` | `powmod_loop` / `powmod_unreduced_one_decoy` (`Powmod_decoy.cfg`) | c = 1 % m at the start (the unreduced 1 without the mod-1 guard is the decoy), c = b^e mod m at every step, the remainder is below the modulus after the first step, result = oracle, termination; the replacement is three-argument `pow`, so the model checks the reference loop |
| `SubMod` | `sub_mod_loop` / `sub_mod_strict_decoy` (`SubMod_decoy.cfg`) | the residue of n mod a never changes, n only decreases and is below a at the end, result = oracle, termination; the replacement is the builtin `%`, so the model checks the reference loop |
| `SubDivmod` | `sub_divmod_loop` / `sub_divmod_strict_decoy` (`SubDivmod_decoy.cfg`) | n0 = n + d * r at every step (each step trades one d for one r), (r, n) = the divmod oracle at the end, termination; the replacement is the builtin `divmod`, so the model checks the reference loop |
| `Pow10` | `pow10_shift_loop` / `pow10_off_by_one_decoy` (`Pow10_decoy.cfg`) | x = x0 * 10^(i-1) at every step (a shift by 3 plus a shift by 1 is ×10), x = x0 * 10^(p-1) at the end (x for p ≤ 1), termination; the replacement is `x * 10 ** (p - 1)`, so the model checks the reference loop |
| `Tchoukaillon` | `tchoukaillon_prefix` / `tchoukaillon_off_by_one_decoy` (`Tchoukaillon_decoy.cfg`) | OEIS A382454 = Mahonian M(2n+1, n), output = oracle at the end, list length never exceeds n+1 (the comprehension's `m` cap), termination; n ≤ 7 (TLC integers are 32 bits, a(7) = 66013 is the largest value below 2^31) |
| `TrappingRain` | `rain_two_pointer` (int path) / `rain_wrong_side_decoy` | maxes = the bars already passed on each side, water of every passed bar is final (= the true water above it), output = oracle, termination |
| `MinWindow` | `window_sliding` / `window_noshrink_decoy` | need = what `t` still lacks of the window, missing = its positive part, a window left behind no longer covers `t`, the recorded window covers `t`, output = the shortest leftmost covering window, termination; non-empty `t` (the empty `t` returns before the loop) |
| `ProductExceptSelf` | `product_prefix_suffix` (int path) / `product_prefix_only_decoy` | run and out = prefix products after pass 1, entries right of the cursor final during pass 2, output = oracle, termination |
| `Candy` | `candy_two_pass` / `candy_one_pass_decoy` | `give` = 1 + rising run from the left after pass 1, entries right of the cursor = 1 + the longer run during pass 2, sum = oracle, termination |
| `GasStation` | `gas_greedy` (int path) / `gas_no_total_decoy` | tank = the stretch since the last reset and never negative, total = the lap so far, no earlier start is valid, output = first valid start or none, termination |
| `RotateArray` | `rotate_three_reverses` / `rotate_no_modulo_decoy` | after the whole reverse w = reversed a, output = `a[(i - k) % n]` for every k (negative included), termination |
| `MergeIntervals` | `intervals_sort_scan` / `intervals_open_decoy` (`MergeIntervals_decoy.cfg`), `intervals_last_end_decoy` (`MergeIntervals_lastend_decoy.cfg`) | after each interval the output is ordered, pairwise disjoint, covers every input and is covered point by point by the inputs (the unique merge), termination; `sorted` modelled as any (start, end) ordering |
| `JumpGame` | `jump_farthest` (int path) / `jump_no_stall_decoy` | far = best landing of the prefix, every index below the cursor reachable while running, a `False` is a dead end, output = reachability oracle, termination |
| `LongestUnique` | `unique_sliding` / `unique_left_back_decoy` | last = latest position of each character, the window has no repeat and its left edge is minimal, best = oracle on every prefix, termination |
| `ContainerWater` | `container_two_pointer` (int path) / `container_move_taller_decoy` (`ContainerWater_decoy.cfg`), `container_width_decoy` (`ContainerWater_width_decoy.cfg`) | every pair with an end outside `[l, r]` is no better than best, best is some pair's area, output = oracle, termination |
| `Cegis` | the `cegis` loop, abstracted | soundness, completeness (the cache never prunes a correct candidate), every counterexample refutes a tried candidate, verifier calls = solutions + counterexamples ≤ |correct| + |inputs|, termination |
| `Prover` | `proof.py`'s path exploration (`_PathContext.branch` / `_explore`), abstracted / unknown treated as infeasible (`Prover_prune_decoy.cfg`), unknown trusted at the final check (`Prover_final_decoy.cfg`) | a proof (`status = "proved"`) means no input differs, termination; the solver is honest (unsat only for an unreachable side, and at the final check only when no followed input differs), every other answer free |
| `StdioGuard` | `save_stdio` / `restore_stdio` (`targets.py`) around each user call / no guard (`StdioGuard_decoy.cfg`), copies at the lowest free fds (`StdioGuard_lowcopy_decoy.cfg`), copy never renewed (`StdioGuard_norenew_decoy.cfg`) | between calls every fd the harness set names its file and every stream object is the harness's, restore never `dup2`s from a closed copy, during a call each copy names the file saved for its fd, termination; the harness may move fds between calls (pytest capture), the call may close, repoint or rebind any of fds 0-2 |
| `FloorGuard` | the scalar floor guard (`specs.scalar_floors`, `analysis.guarded_edits`) on `window_sum` / no floor guard (`FloorGuard_decoy.cfg`) | the floor is the smallest verified k, the spliced function equals the original on every k (below the floor the original may raise or return anything), the replacement runs on every verified k |
| `TextGuard` | the string guard (`specs.widened_cases`, `analysis.queue_whole_edit`) on `suffix_array` / strings never widened (`TextGuard_decoy.cfg`) | the spliced function equals the original on every string and every list, whatever either side does on a list of each length, the replacement runs on every string; length <= 3 over 0..1 |
| `ListFacts` | the list guards (`specs.sorted_args`, `specs.item_floors`, `specs.distinct_args`, `specs.item_margins`, `analysis._list_facts`) on `merge_two_sorted_lists`, `trapping_rain_water` and `missing_number` / no sorted check (`ListFacts_decoy.cfg`), no item floor (`ListFacts_floor_decoy.cfg`), no check for repeats or items above the length (`ListFacts_repeat_decoy.cfg`) | the spliced merge equals the insertion merge on every list, sorted or not, the spliced water equals the per-bar scan on every list, negative items included, the spliced xor fold equals the membership scan on every list, the replacements run on every verified list |
| `CallOutcome` | how a user call's end becomes a behaviour (`trace_run`, `run_safe`, `_run_module`, `analyze_program`) / `except Exception` (`CallOutcome_decoy.cfg`), import not recording `SystemExit` (`CallOutcome_halfrun_decoy.cfg`), `except BaseException` (`CallOutcome_baseexception_decoy.cfg`) | no call ends quadfix but Ctrl-C, a module loads only if its top level returned, the k-th behaviour classifies the k-th call's end, Ctrl-C is never a behaviour, termination |
| `TraceGuard` | the tracer and stdio save and restore of `trace_run` (`line_cost`, `_fastest_call` the same shape), with an outer alarm handled at any check point / `settrace(tracer)` before the `try` (`TraceGuard_decoy.cfg`) and `restore_stdio` in a flat `finally` (`TraceGuard_flat_decoy.cfg`) | the caller's tracer and streams are back however the call ends, the harness tracer runs only around the call, termination |
| `PowerSwap` | `power_swap_pairs_rolling`, `power_swap_ordered_rolling` / `power_swap_pairs_stale_decoy` (`PowerSwap_decoy.cfg`), `power_swap_ordered_no_diagonal_decoy` (`PowerSwap_diagonal_decoy.cfg`), `power_swap_ordered_once_decoy` (`PowerSwap_once_decoy.cfg`) | the list holds `k ** x` for every `k` above `x` while a row is walked, the running product = `x ** y`, count = the swapping pairs visited so far, count = the pair oracle and `n + 2 * count` = the ordered oracle at the end, termination; one step per list advance, per row entry and per `x`; the diagonal decoy of `power_swap_pairs` (`y` from `x`) is a plain scan, checked in Python |
| `FallingPathSum` | `falling_deque` / `falling_deque_decoy` (`FallingPathSum_decoy.cfg`) | the deque holds earlier columns in increasing order with strictly increasing `dp` values, its front is the minimum of the last three columns above, `ndp` holds the best sums ending in the current row, output = oracle, termination |
| `ZArray` | `z_function` / `z_nocap_decoy` (`ZArray_decoy.cfg`) | every stored z = longest common prefix with the prefix, successful comparisons ≤ n, output = oracle, termination |
| `PrefixFunction` | `pi_kmp` / `pi_onejump_decoy` (`PrefixFunction_decoy.cfg`) | every stored pi = longest proper border of its prefix, link length ≤ prefix index, comparisons ≤ 3n, output = oracle, termination |
| `PalindromeRadii` | `radii_manacher` / `radii_odd_only_decoy` (`PalindromeRadii_decoy.cfg`) | every stored d1/d2 = true Manacher radii at its centre, successful comparisons ≤ 2n, output = oracle, termination |
| `LcsLength` | `lcs_bitset` / `lcs_bitset_noshift_decoy` (`LcsLength_decoy.cfg`) | popcount = LCS length against the b-prefix read so far, output = oracle, termination; the substring decoy (`lcs_substring_decoy`) is a plain scan, checked in Python |
| `DistinctSubstrings` | `distinct_sam` / `distinct_sam_nolink_decoy` (`DistinctSubstrings_decoy.cfg`) | running total = distinct-substring count of the prefix read so far, output = oracle, termination; the suffix-counting decoy (`distinct_suffixes_decoy`) is a plain scan, checked in Python |
| `Minimax` | `minimax_pruned` / `minimax_badprune_decoy` (`Minimax_decoy.cfg`) | pruned value = plain minimax value, termination; the always-max decoy (`minimax_alwaysmax_decoy`) is a plain scan, checked in Python |
| `Alphabeta` | `alphabeta_plain` / `alphabeta_badbound_decoy` (`Alphabeta_decoy.cfg`) | fail-hard result = clamped value, termination; `alphabeta_ordered` returns the same values (ordering only saves work), checked in Python |
| `PrincipalVariationSearch` | `pvs_plain` / `pvs_no_research_decoy` (`PrincipalVariationSearch_decoy.cfg`) | PVS result = clamped value, termination; `pvs_search` returns the same values (ordering only saves work), checked in Python |
| `Expectiminimax` | `expectiminimax_pruned` / `expectiminimax_chancemax_decoy` (`Expectiminimax_decoy.cfg`), `expectiminimax_fixedbounds_decoy` (`Expectiminimax_fixedbounds_decoy.cfg`) | alpha-beta result = plain expectiminimax value (doubled integers, leaves in -4..4), termination; `expectiminimax_unnormalized_decoy` is a plain scan, checked in Python |
| `Mulmod` | `mulmod_double_add` / `mulmod_unreduced_sum_decoy` (`Mulmod_decoy.cfg`) | product kept: (sum + a * remaining bits) = a * b mod m, sum below the modulus, result = oracle, termination; the ranked replacement is `a * b % m`, so the model checks the double-and-add form; the shift-first decoy (`mulmod_shift_first_decoy`) is checked in Python |
| `WeightedIntervalScheduling` | `weighted_interval_scheduling_dp` / `weighted_interval_scheduling_strict_decoy` (`WeightedIntervalScheduling_decoy.cfg`) | every filled entry = oracle over that prefix of the sorted jobs, result = oracle, termination; bounds: <= 4 jobs, times 0..3, profits 0..2 |
| `MinRotation` | `min_rotation_two_pointer` / `min_rotation_last_tie_decoy` (`MinRotation_decoy.cfg`) | no index below min(i, j) is the answer, result = oracle, termination; binary strings of length <= 8 |
| `SuffixArray` | `suffix_array_doubling` / `suffix_array_cyclic_decoy` (`SuffixArray_decoy.cfg`) | the rank orders the first k characters of every suffix (the -1 padding puts a prefix first), result = oracle, termination; binary strings of length <= 8 |
| `LcpArray` | `lcp_array_kasai` / `lcp_array_slot_decoy` (`LcpArray_decoy.cfg`) | every stored value is zero or the true adjacent LCP (Kasai's rank lemma: the walk from the carried h cannot overshoot or stop short), result = oracle, termination; binary strings of length <= 8 |
| `LongestRepeating` | `longest_repeating_sa_lcp` / `longest_repeating_lastmax_decoy` (`LongestRepeating_decoy.cfg`) | every stored value is zero or the true adjacent LCP, result = the definitional longest repeated substring, termination; binary strings of length <= 8; the non-overlap decoy (`longest_repeating_nonoverlap_decoy`) is a plain scan, checked in Python |
| `LongestCommonSubstring` | `lcs_substr_automaton` / `lcs_substr_nofallback_decoy` (`LongestCommonSubstring_decoy.cfg`) | the automaton built as in `DistinctSubstrings`, the feed's `l` is the longest suffix of the b prefix read so far that occurs in `a`, the running best = the definitional oracle of that prefix, result = oracle, termination; binary strings of length <= 4 each; the subsequence decoy (`lcs_substring_subseq_decoy`) is checked in Python |
| `WildcardMatch` | `wildcard_match_greedy` / the trailing-star skip dropped (`WildcardMatch_decoy.cfg`) | without a remembered star the consumed prefixes matched exactly (M(1,1) = M(i,j)), with one the answer survives in the current position plus every retry the star can still make, in the tail only stars may remain, verdict = the recursive definition M, termination; binary texts of length <= 4, patterns of length <= 3 over {literal, literal, ?, *}; the empty-star decoy (`wildcard_match_emptystar_decoy`) is checked in Python |
| `BurrowsWheeler` | `bwt_doubling` / `bwt_suffix_order_decoy` (`BurrowsWheeler_decoy.cfg`) | the rank orders the first k characters of every rotation (tied rotations keep equal ranks, the index tiebreak lives in the stable order), result = the rotation-sort oracle, termination; binary strings of length <= 8 |
| `MultiPatternSearch` | `multi_pattern_aho` / `multi_pattern_skip_decoy` (`MultiPatternSearch_decoy.cfg`) | node = the longest trie suffix of the text so far, every emitted pair a true occurrence, result = the every-occurrence oracle, termination; binary texts of length <= 4, pattern sets over binary words of length <= 2; the decoy branch models the per-pattern skip scan exactly (the resumption after the hit's end) |
| `MedianPairwiseProduct` | `median_pairwise_product_search` / `median_pairwise_product_lower_decoy` (`MedianPairwiseProduct_decoy.cfg`) | the bracket holds (count(hi) >= rank, count(lo-1) < rank), result = the rank-th smallest product = the sorted-products oracle, termination; sorted lists of length <= 5 over 0..3 (the sort is trivial, checked in Python); the two-pointer count is the closed cardinality |
| `HybridIntegerCount` | `hybrid_integer_count_sieve` / the boundary pair dropped (`HybridIntegerCount_decoy.cfg`) | everything above the pointer was excluded for the current head and every later one, total never exceeds the oracle, result = the every-prime-pair oracle, termination; every bound n in 2..1500; the model decoy compares strictly (the same boundary drop the library's float decoy commits by rounding - checked in Python); the guard's exact comparison is the machine's own Valid |
| `AssignmentMax` | `assignment_max_dp` / the greedy-by-row machine (`AssignmentMax_decoy.cfg`) | every filled entry is the best injection into its own column set and every skipped one stays unset, the greedy total never beats the oracle, result = the every-injection oracle, termination; every matrix of at most 3 rows and columns over 0..2 with rows <= columns |
| `TreeEval` | `tree_eval_bottom_up` / `tree_eval_swapped_decoy` (`TreeEval_swap_decoy.cfg`), `tree_eval_level_table_decoy` (`TreeEval_level_decoy.cfg`) | every computed node equals the oracle's recursion, root = oracle, termination |
| `CleanInterpolationSum` | `clean_interp_roots` / `clean_interp_nosign_decoy` (`CleanInterpolationSum_nosign_decoy.cfg`), `clean_interp_short_decoy` (`CleanInterpolationSum_short_decoy.cfg`) | running total = signed sum of the terms taken so far, result = p(x) for every tau, termination |
| `CleanProductRoots` | `clean_product_roots` / `clean_product_nosign_decoy` (`CleanProductRoots_nosign_decoy.cfg`), `clean_product_short_decoy` (`CleanProductRoots_short_decoy.cfg`) | running total = signed sum of the terms taken so far, result = prod(x) for every pair of taus, termination; Lemma 7 of the Cook–Mertz paper at P = 5 with two factors |
| `RegisterTreeEval` | the Lemma 9 register program of the Cook–Mertz paper (not a library replacement; a height-1 `tree_eval` node as the register machine) / `nosign` (`RegisterTreeEval_nosign_decoy.cfg`), `short` (`RegisterTreeEval_short_decoy.cfg`) | at every loop boundary the child registers hold their junk again and the output register the signed sum of the completed iterations, at the end R_v = gv + table[xL][xR] for every table, leaves and junk (16 tables, 4 leaf pairs, 125 junk assignments over GF(5)), termination |
| `CleanInterpSubfield` | the Lemma 10 rescaled register program of the Cook–Mertz paper over F = GF(3) inside K = GF(9) (not a library replacement) / `no_rescale` (`CleanInterpSubfield_no_rescale_decoy.cfg`), `short` (`CleanInterpSubfield_short_decoy.cfg`) | the register is w^(j-1)(tau - x) + x at every loop boundary, the running total the signed sum of the completed iterations, at the end the junk is restored and the total = p(x) for every degree-2 polynomial, x and tau (243 polys × 3 x × 9 taus), termination; the child program never runs its inverse — the point of the rescaling |
| `CatalyticBP` | an m-catalytic branching program (Definition 6 of the Cook–Mertz paper) at toy scale, built from a register program as in Proposition 12: f = x1 AND x2 cleanly computed into a register over GF(2) by the Ben-Or/Cleve four-instruction program, the two sources sharing all four internal layers / `nocancel` (`CatalyticBP_decoy.cfg`) | the junk register is restored at the end, every source under every input ends at the sink labeled (source, f(x)) (2 sources × 4 inputs), termination |
| `ThreeSum` | `three_sum_sorted` / `three_sum_dup_decoy` (`ThreeSum_decoy.cfg`) | emitted triples sum to the target and are sorted, the distinct output triples = the oracle's with no repeats (the decoy keeps them), the value-count guard holds, output = oracle, termination; every list of four values and every target |
| `RodCutting` | `rod_cutting_dp` / `rod_cutting_uncut_decoy` (`RodCutting_decoy.cfg`) | every filled entry = the composition oracle for its total length, output = oracle (the decoy sells the whole rod), termination; every total length over the price constants |
| `RabinKarp` | `substr_rolling` / `substr_hash_decoy` (`RabinKarp_decoy.cfg`) | the rolling hash = the true window hash after every roll, emitted starts = the oracle's (the decoy emits a hash collision), termination; the slice verify is folded into the emission condition |

| `DailyTemperatures` | `daily_temperatures` replacement, CEGIS-synthesized by the `frontier_rtl` sketch (the algorithm of `daily_stack`) / `daily_equal_decoy` (`DailyTemperatures_decoy.cfg`) | stack values strictly rise from the top down, every position right of `i` already answered, output = oracle, termination; the left-looking decoy is checked in Python |
| `ValidParentheses` | `paren_stack` / `paren_no_final_decoy` (`ValidParentheses_decoy.cfg`) | only openers on the stack, a `False` answer is a real mismatch, result = pair-deletion oracle, termination; the count decoy is checked in Python |
| `FirstMissingPositive` | `missing_set` / `missing_zero_decoy` (`FirstMissingPositive_decoy.cfg`) | set = items read so far, every value below `k` present, `k` = smallest missing, termination; the count decoy is checked in Python |
| `MoveZeroes` | `move_two_pointer` / `move_swap_end_decoy` (`MoveZeroes_decoy.cfg`) | prefix before the write pointer = non-zero items read so far in order, output = stable partition, termination; the skip decoy is checked in Python |
| `MinSubarrayLen` | `minlen_window` / `minlen_shrink_once_decoy` (`MinSubarrayLen_decoy.cfg`) | window sum = total, best = shortest qualifying run, termination; the exact-sum decoy is checked in Python |
| `FirstUnique` | `unique_first_counter` / `unique_first_later_decoy` (`FirstUnique_decoy.cfg`) | counter = occurrences read so far, result = first position occurring once, termination; the unguarded-hash decoy is Python-only |
| `UniqueIntersection` | `unique_intersection` replacement, CEGIS-synthesized by the `set_filter` sketch (the algorithm of `unique_intersection_guarded`) / `unique_intersection_hash_decoy` (`UniqueIntersection_decoy.cfg`) | output = oracle on every prefix, members = range of `b`, seen = range of the output, unhashable `U` in either list takes the list fallback (restarting with an empty output), one step per item of `a`, termination |
| `WeightedSums` | `weighted_sums_running` (int path) / `weighted_sums_exclusive_decoy` (`WeightedSums_decoy.cfg`) | output = oracle, running total = the last emitted weighted prefix, termination; pairs of lists of length ≤ 4 over {0..2}, the values list at least as long as the weights (float `sum()` is checked in Python) |
| `Auc` | `auc_rank` / the position rank without tie averaging (`Auc_decoy.cfg`) | at every tie-group boundary the doubled positive rank sum minus the positives' pairs = the pairwise oracle, output = oracle, termination; sorted score sequences of length ≤ 4 over 0..1, every label sequence |
| `DropColumns` | `drop_columns_mask` / the 1-based index read (`DropColumns_decoy.cfg`) | every flushed row equals its oracle, the open row is the kept prefix scanned so far, output = oracle, termination; ≤ 2 rows of length ≤ 2 over 0..1, column values ≤ 2 |
| `BenjaminiHochberg` | `bh_suffix_min` / the term kept without the minimum (`BenjaminiHochberg_decoy.cfg`) | every stored rank is the suffix minimum (by cross-multiplication), q non-decreasing in rank, output = oracle, termination; ascending p-value sequences of length ≤ 4 over 1..3 |
| `MaxBipartiteMatching` | `matching_kuhn` / the greedy first free right (`MaxBipartiteMatching_decoy.cfg`) | the matching is injective, uses only processed lefts, and is maximum for them after every augment, output = oracle, termination; ≤ 3 left and ≤ 3 right nodes, every graph |
| `MatrixTrace` | `trace_diagonal` / the row-length check dropped (`MatrixTrace_decoy.cfg`) | total = oracle of the rows scanned, no `IndexError`, output = oracle, termination; ≤ 3 rows of length ≤ 3 over −1..1, ragged rows included |
| `SetMatrixZeroes` | `zeroes_marks` / the in-place cascade (`SetMatrixZeroes_decoy.cfg`) | after pass 1 the marks are exactly the zero rows and columns, every built row = its oracle row, output = oracle, termination; ≤ 3 rows of length ≤ 3 over 0..1, ragged rows included |
| `SubmatrixSumK` | `submat_prefix_counts` (int path) / the unseeded prefix table (`SubmatrixSumK_decoy.cfg`) | the transpose keeps the count, sums = column sums of rows top..bottom, count = hits of every earlier row pair, output = oracle, termination; rows ≤ 3, cols ≤ 2 over −1..1, k in −1..2 |
| `MatrixPower` | `matpow_squaring` (int path) / the loop from `A` (`MatrixPower_decoy.cfg`) | R · P^k = A^k0, P = A^(2^e), output = oracle, termination; n ≤ 2 over −1..1, k ≤ 6 |
| `Determinant` | `det_bareiss` (int path; the `eliminate` sketch's Gauss-Jordan form has the same pivots: rows above a pivot never feed rows below) / the swap without the sign flip (`Determinant_decoy.cfg`) | sign · det(trailing block) = det A · prev^(size − 1), output = oracle (cofactor expansion), termination; n ≤ 3 over −1..1 |
| `LinearSolve` | `solve_gauss_jordan` (int path; also what the `eliminate` sketch synthesizes) / the zero pivot read as singular (`LinearSolve_decoy.cfg`) | finished rows hold the last pivot on the diagonal and zeros beside it, `None` only when det A = 0, `M[i][n+1] / M[i][i]` = Cramer's `det A_i / det A`, termination; n ≤ 3 over −1..1, b over −1..1 |
| `TridiagonalSolve` | `tri_thomas` (finite path; also what the `thomas` sketch synthesizes) / the textbook order (`TridiagonalSolve_decoy.cfg`) | floats as operation terms (equal terms round alike; x · 0 = 0, x − 0 = x, 0 / p = 0): forward pivots and right side = the dense ones, back-substituted rows = the dense solution, output = oracle, termination; n ≤ 4, every zero pattern of `a`, `c`, `d` |
| `NthPermutation` | `nthperm_factoradic` / `nthperm_onebased_decoy` (`NthPermutation_decoy.cfg`) and `nthperm_sorted_decoy` (`NthPermutation_sorted_decoy.cfg`) | None exactly outside [0, k!), the remainder below (j-1)!, the output so far a prefix of the oracle, output = oracle, termination; item sequences of length ≤ 4 over 0..2, every n in −1..k! |
| `CountLargerPerms` | `clp_multiset_rank` / the number itself counted (`CountLargerPerms_decoy.cfg`) and no division by repeated digits (`CountLargerPerms_nodivide_decoy.cfg`) | the counts hold the unplaced digits, the total counts exactly the larger rearrangements that first differ before position i, output = oracle, termination; digit sequences of length ≤ 4 over 0..2 |
| `RestrictedStringsCount` | `rs_state_dp` / AAA allowed (`RestrictedStringsCount_decoy.cfg`) and two lates allowed (`RestrictedStringsCount_twolate_decoy.cfg`) | every (lates, trailing absences) state counts exactly its records, the states add up to the oracle, output = oracle, termination; days ≤ 5 |
| `SubsetSumCounts` | `ssc_dp` / the sums ascending (`SubsetSumCounts_decoy.cfg`) and 0/1 reachability (`SubsetSumCounts_reach_decoy.cfg`) | mid-pass the sums above the cursor use the items so far and the rest one fewer, output = oracle, termination; item sequences of length ≤ 3 over 0..2 |
| `PrimePartitionCount` | `pp_coin_dp` / 1 admitted as a coin (`PrimePartitionCount_decoy.cfg`) | mid-pass the amounts below the cursor use the primes so far and the rest one fewer, output = oracle (multisets by the largest part), termination; n ≤ 12 |
| `PermutationRank` | `prank_fenwick` (the tree as the set it counts) / insert before the query (`PermutationRank_decoy.cfg`) and earlier items counted (`PermutationRank_anywhere_decoy.cfg`) | the digits right of the cursor are the Lehmer digits and the seen set is the items there, the fold is the Horner value of the prefix, output = oracle, termination; every permutation of 1..k, k ≤ 4 |
| `InversePermutation` | `invperm_scatter` / the permutation applied twice (`InversePermutation_decoy.cfg`) and returned as it is (`InversePermutation_copy_decoy.cfg`) | the positions written so far sit where the oracle puts them, a raise exactly for a non-permutation, output = oracle, termination; every sequence of length ≤ 4 over 0..4 |
| `IsPermutation` | `isperm_counter` / sets (`IsPermutation_decoy.cfg`) and membership (`IsPermutation_member_decoy.cfg`) | the count maps hold exactly the occurrences counted so far, output = oracle (a bijection of equal items), termination; every pair of sequences of length ≤ 3 over 0..2 |
| `PermutationParity` | `parity_cycles` / cycle-count sign (`PermutationParity_decoy.cfg`) and adjacent descents (`PermutationParity_descents_decoy.cfg`) | every start before i is seen, output = oracle (parity of the inversion count), termination; every permutation of 0..n-1, n ≤ 5 |
| `TriangleMaxPath` | `tri_rows` / greedy child (`TriangleMaxPath_decoy.cfg`) and row maxima (`TriangleMaxPath_rowmax_decoy.cfg`) | mid-fold `best[j]` = the best path sum from the folded row, output = oracle (the largest sum over every path of right steps), termination; every triangle of ≤ 3 rows over {0, 1, 3} |
| `CollatzLongest` | `collatz_table` / a value ≥ ub ends the walk (`CollatzLongest_decoy.cfg`) and ties keep the later start (`CollatzLongest_lasttie_decoy.cfg`) | every recorded start holds its true term count, best = the oracle so far, output = oracle, termination; every ub ≤ 28 (27 climbs to 9232) |
| `SquareDigitChainCount` | `sdc_digit_dp` / first repeated value tested (`SquareDigitChainCount_decoy.cfg`) and limit itself counted (`SquareDigitChainCount_inclusive_decoy.cfg`) | after each digit the counts are those of the numbers below limit's prefix followed by zeros, output = oracle, termination; every limit ≤ 130 |
| `DigitCountUpto` | `dcu_positions` / zero counted like any digit (`DigitCountUpto_decoy.cfg`) and 1..n − 1 (`DigitCountUpto_exclusive_decoy.cfg`) | after the positions below p the total counts d at those positions over 1..n, output = oracle, termination; every n ≤ 300 and d in 0..9 |
| `NextPolyTerms` | `npt_differences` / top difference dropped (`NextPolyTerms_decoy.cfg`); the float decoy is checked in Python | after i items the diagonal holds the differences ending at item i and every output matches Newton's forward formula, termination; every sequence of length ≤ 5 over {0, 1, 3} |
| `CubeRootsOfUnityCount` | `cru_factor` / 9 ∣ n adds nothing (`CubeRootsOfUnityCount_decoy.cfg`) and 3 ∣ n gives 3 roots (`CubeRootsOfUnityCount_three_decoy.cfg`) | during trial division count · Roots(m) = Roots(n) and m has no factor below p, output = oracle, termination; every n ≤ 400 |
| `FareyCountBetween` | `farey_mobius` / 1/3 and 1/2 counted (`FareyCountBetween_decoy.cfg`) and no Möbius correction (`FareyCountBetween_unreduced_decoy.cfg`) | the closed form equals the per-denominator count, the total is the partial Möbius sum, output = oracle, termination; every limit ≤ 120 |
| `LargestIdempotent` | `idem_crt` / 1 ignored (`LargestIdempotent_decoy.cfg`) and no CRT inverse (`LargestIdempotent_noinverse_decoy.cfg`) | the scan skips no answer (n − M(n) ≥ d), stripped powers · m = n with no factor of m below p, the CRT sums are 2^(i−1) idempotents, output = oracle, termination; every n ≤ 400 |
| `BandedSolve` | `band_elimination` (finite path; also what the `band_sweep` sketch synthesizes) / `band_lower_width_decoy` (`BandedSolve_decoy.cfg`) | floats as operation terms (equal terms round alike; x · 0 = 0, x − 0 = x, 0 / p = 0): the dense fill stays inside the band, at pivot i rows 1..i (band cells and right side) = the dense ones, back-substituted rows = the dense solution, output = oracle, termination; n ≤ 4, every zero pattern off the diagonal of `A` and in `d` |
| `ChineseRemainder` | `crt_merge` / the consistency check dropped (`ChineseRemainder_decoy.cfg`) and the residue unreduced in the scan (`ChineseRemainder_modcheck_decoy.cfg`) | the running x satisfies every merged congruence and stays below the running modulus, output = the definitional oracle (-1 for none), termination; up to 2 congruences, moduli 1..4, residues 0..3 |
| `SqrtCfPeriod` | `scf_recur` / the first half of the blocks only (`SqrtCfPeriod_decoy.cfg`) | the state is a legal complete-quotient state (d | n − m², m² < n), output = the first state return, termination; every non-square n ≤ 850; the float64 decoy has no integer model |
| `PellMinX` | `pell_convergents` / the index period − 1 taken unchecked (`PellMinX_decoy.cfg`) and index period, one term too far (`PellMinX_extra_decoy.cfg`) | consecutive convergents keep determinant ±1, output = the y-scan oracle, termination; every non-square D ≤ 26 |
| `TetrationMod` | `tm_phi` / the exponent reduced mod m (`TetrationMod_decoy.cfg`) and the +φ(m) forgotten (`TetrationMod_modphi_decoy.cfg`) | the stack frames hold the φ chain of the frames above them, output = the exact-tower oracle (via binary modpow), termination; a ≤ 4, k ≤ 5 bounded by the 32-bit exponent, m ≤ 32 |
| `DigitSumConstrained` | `dsc_dp` / 0 allowed as a first digit (`DigitSumConstrained_decoy.cfg`) and the final position's window unchecked (`DigitSumConstrained_lastwindow_decoy.cfg`) | the table holds one count per valid digit-pair prefix, output = the enumerating oracle, termination; digits ≤ 3, bounds 0..6 |
| `ClosestPairPoints` | `cpp_dc` / no strip frames (`ClosestPairPoints_decoy.cfg`) and strip entries adjacent in (y, x) order only (`ClosestPairPoints_adjacent_decoy.cfg`) | an explicit frame stack walks the recursion, the strip scan is answer-equal to the y-sorted early break, output = the all-pairs oracle, termination; 4–5 points of a 3 x 5 grid |
| `IsBipartite` | `bip_bfs` / first-fit colouring in vertex order (`IsBipartite_decoy.cfg`) and only vertex 1's component (`IsBipartite_firstcomponent_decoy.cfg`) | output = the 2^n-colouring oracle, termination; every undirected graph on ≤ 3 nodes plus the crown and the second-component triangle |
| `LongestDagPath` | `ldp_topo` / the BFS first-discovery depth (`LongestDagPath_decoy.cfg`) and vertices counted instead of edges (`LongestDagPath_nodes_decoy.cfg`) | output = the permutation-scan oracle, termination; every DAG on ≤ 3 nodes |
| `StableMatching` | `gs_rankdict` / no displacement (`StableMatching_decoy.cfg`) and the comparison flipped (`StableMatching_flipped_decoy.cfg`) | the output is the donor-lexicographically best stable permutation, termination; every profile pair on n ≤ 2 |
| `ContinuedFraction` | `cf_append` / the final quotient dropped (`ContinuedFraction_decoy.cfg`) | the quotients written so far followed by the rest of the expansion are exactly the expansion of the input, output = oracle, termination; x0 in 0..5, y0 in 1..5 (TLA's `\div` is the positive one; negatives are checked in Python) |
| `MinimumSpanningTree` | `mst_kruskal` / the component decoy without a disconnection check (`MinimumSpanningTree_decoy.cfg`) | roots are component minima and the chosen edges connect exactly the nodes sharing a root, total = the chosen weights, output = the every-tree oracle, termination; <= 3 nodes, <= 2 edges of weight 0..1 |
| `MaxFlow` | the residual reachable-set augmenting machine / no reverse residual capacity (`MaxFlow_decoy.cfg`) | residual pairs conserved and non-negative, flow conserved and equal to S's net outflow, flow <= every cut, the final residual cut is tight, output = the min cut, termination; <= 3 nodes, capacities 0..1 |
| `FromChunks` | `chunks_divide` / the high half's length as exponent (`FromChunks_decoy.cfg`) | every finished value is the oracle of some segment, output = oracle, work stack <= 2n + 1 tokens, value stack <= n + 1, steps <= 3n, termination; chunk lists of length <= 4 over 0..2 |
| `ColumnAgreement` | `agree_counts` / 1 per repeat (`ColumnAgreement_decoy.cfg`) | total = the agreeing pairs of the finished columns plus those among the rows read so far, output = oracle, termination; <= 4 rows, 2 columns, values 0..2 |
| `PairwiseGapSum` | `gap_sorted` / no sort (`PairwiseGapSum_decoy.cfg`) | total = the pair sum of the items swept, running sum exact, output = oracle, termination; lists of length <= 5 over −2..2 |
| `ShortestCover` | `cover_online` / the border's cover unchecked (`ShortestCover_decoy.cfg`) | every finished prefix has its shortest cover, reach is the longest prefix each cover covers, output = oracle, termination; strings of length <= 9 over 2 letters |
| `IntervalColoring` | `color_heap` / touching spans kept apart (`IntervalColoring_decoy.cfg`) | colors handed out are exactly the held plus the free ones, overlapping spans differ, output = oracle, termination; <= 4 spans with ends <= 4 (heaps as sets) |
| `VanEck` | `vaneck_last` / the first occurrence kept (`VanEck_decoy.cfg`) | `last` holds each value's latest index below the last term, the terms so far are the oracle's, output = oracle, termination; every n <= 8 |
| `SelfNumbers` | `self_sieve` / only the last digit added (`SelfNumbers_decoy.cfg`) | `marked` is exactly the generated numbers of the generators processed, output = oracle, termination; every n <= 12 |
| `ModularInverse` | `modinv_egcd` / the gcd check skipped (`ModularInverse_decoy.cfg`) | both rows keep their Bezout identity, the pairs keep the input's gcd, output = oracle, termination; a <= 5, m <= 6 (negative a checked in Python) |
| `PairwiseXorSum` | `xor_bits` / equal-bit pairs counted (`PairwiseXorSum_decoy.cfg`) | after b bits the total is those bits' pair contributions, output = oracle, termination; lists of length <= 4 over 0..3 (negatives checked in Python) |
| `MinSwaps` | `swaps_cycles` / the cycle count returned (`MinSwaps_decoy.cfg`) | `seen` is closed under p except for the edge into the open end, output = n − cycles, termination; every permutation of <= 4 items |
| `ConnectedComponents` | `components_unionfind` / raw roots as labels (`ConnectedComponents_decoy.cfg`) | every node's root is in its reachable component at every step, output = oracle (the smallest node of each component), termination; <= 2 edges between 3 nodes |
| `RepeatedItem` | `repeated_item_hashed` / `repeated_item_nan_decoy` (`RepeatedItem_decoy.cfg`), `repeated_item_set_decoy` (`RepeatedItem_set_decoy.cfg`) | while looping, seen = the items read and none repeats; a set never holds an unhashable item; output = oracle, with two NaN objects found by identity, `True` = 1 and an unhashable item; termination; length <= 5, list scan below 3 (24 in the code) |
| `WalshHadamard` | `wht_butterfly` / `wht_sign_decoy` (`WalshHadamard_decoy.cfg`) and `wht_no_pad_decoy` (`WalshHadamard_nopad_decoy.cfg`) | the per-bit invariant (after bits 1..k each index holds the Walsh sum over bits 1..k of the indices agreeing with it above k, zeros past `len`), output = oracle, termination; every `len <= 8`, values 0..2 |
| `RemoveOccurrences` | `remove_occurrences_scan` / `remove_occurrences_set_decoy` (`RemoveOccurrences_decoy.cfg`) | each step consumes one item of `b` with `out` = oracle on its prefix, `len(out) <= len(a)`, output = oracle, termination; lists of length ≤ 4 and ≤ 3 over 0..2 |
| `BfsDistances` | `bfs_distances_relax` / `bfs_distances_zero_decoy` (`BfsDistances_decoy.cfg`) | every positive distance is realised by a path of that many edges, output = oracle (−1 for unreachable), termination; every directed graph on 3 nodes with ≤ 2 successors each |
| `LikeMatch` | `like_match_greedy` / `like_match_case_decoy` (`LikeMatch_decoy.cfg`) | the matched prefixes (no `%` remembered), the surviving star retry, and the `%`-only tail, output = oracle, termination; text ≤ 4 over {a, A}, pattern ≤ 3 over {a, A, %, _} |
| `OrderRows` | `order_rows_sorted` / `order_rows_none_first_decoy` (`OrderRows_decoy.cfg`) | the current insertion pass is sorted under the comparator, output = oracle (nulls last, stable ties), termination; rows of length ≤ 3 over {1, 2} |
| `FirstTrue` | `first_true_bisect` / `first_true_exclusive_decoy` (`FirstTrue_decoy.cfg`) | bracket invariant (below `lo` false, from `hi` on true), output = oracle, termination; every threshold in `0..MaxN+1` |
| `GroupRows` | `group_rows_dict` / `group_rows_first_column_decoy` (`GroupRows_decoy.cfg`) | counts so far = the grouped prefix, output = oracle in first-appearance order, termination; rows of length ≤ 3 over {1, 2} |
| `TravellingSalesman` | `tsp_held_karp` / `tsp_nearest_decoy` (`TravellingSalesman_decoy.cfg`) and `tsp_open_path_decoy` (`TravellingSalesman_open_decoy.cfg`) | each layer cell is the cheapest path from 0 through its set to its last node, output = the every-order oracle, termination; every directed cost matrix over {0, 1} on ≤ 4 nodes |

`Cegis` picks the candidate/input pass table in its initial state, so one TLC run
covers every 3 × 3 candidate space, every candidate order and every choice of
failing input. Its decoy (`Cegis_decoy.cfg`) prunes a candidate on any known
counterexample without checking it refutes it, and violates `NoCorrectPruned`.

`FloorGuard` models the rewrite's guard, not a replacement: a replacement is
verified on its spec's cases only, so below a scalar's smallest verified value
(`window`'s k >= 1) the original body must run. Its decoy is the bug that shipped
(`rolling_peak` / `rolling_total` rewritten for every k); regression tests are in
`tests/test_floor_guard.py`.

`ListFacts` does the same for list arguments. The merge and water models started
from the specification's inputs, so they could not see an original that is also
called on unsorted lists or negative items; this one ranges over all lists.
Regression tests are in `tests/test_list_facts.py`.

`StdioGuard`, `CallOutcome` and `TraceGuard` model the `--run` harness, not a replacement: what
a call into user code may do to the process (close or repoint fds 0-2, rebind
`sys.stdout`, `sys.exit()`, Ctrl-C, an outer alarm) and what the harness must still hold after it.
Each decoy is a bug that shipped or a near miss; its regression tests are in
`tests/test_stdio_guard.py` and `tests/test_user_exit.py`. Not modelled:
`os._exit()`, signals, a call reaching the guard's own copies near the fd limit.

The block below is a representative list, not every cfg: any cfg can be run by
pairing it with the longest `.tla` module name that prefixes it (`X_decoy.cfg`
models `X.tla`). Model cfgs must pass; decoy cfgs must report the violation
their first comment names.

```bash
cd formal/tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config NearestStack.cfg NearestStack.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config WindowDeque.cfg WindowDeque.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config HistogramStack.cfg HistogramStack.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Cegis.cfg Cegis.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Prover.cfg Prover.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config InverseBurrowsWheeler.cfg InverseBurrowsWheeler.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config RunLength.cfg RunLength.tla
java -cp tla2tools.jar tlc2.TLC -config Cegis_decoy.cfg Cegis.tla # NoCorrectPruned, a correct candidate pruned by an unrelated counterexample
java -cp tla2tools.jar tlc2.TLC -config Prover_prune_decoy.cfg Prover.tla # Sound, an unknown branch dropped as infeasible
java -cp tla2tools.jar tlc2.TLC -config Prover_final_decoy.cfg Prover.tla # Sound, unknown at the final check taken as no difference
java -cp tla2tools.jar tlc2.TLC -config InverseBurrowsWheeler_decoy.cfg InverseBurrowsWheeler.tla # WalkPrefix, the walk from the last row on a periodic BWT
java -cp tla2tools.jar tlc2.TLC -config RunLength_decoy.cfg RunLength.tla # PrefixRuns, the final run dropped
java -cp tla2tools.jar tlc2.TLC -workers auto -config StdioGuard.cfg StdioGuard.tla
java -cp tla2tools.jar tlc2.TLC -config FloorGuard.cfg FloorGuard.tla
java -cp tla2tools.jar tlc2.TLC -config TextGuard.cfg TextGuard.tla
java -cp tla2tools.jar tlc2.TLC -config ListFacts.cfg ListFacts.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config CallOutcome.cfg CallOutcome.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config TwoSum.cfg TwoSum.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Unique.cfg Unique.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config FilterNotin.cfg FilterNotin.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Drain.cfg Drain.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config WindowSum.cfg WindowSum.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Interleave.cfg Interleave.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config WindowMinDeque.cfg WindowMinDeque.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config NextGreater.cfg NextGreater.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config PrefixMax.cfg PrefixMax.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config AffinePrefix.cfg AffinePrefix.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Merge.cfg Merge.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Majority.cfg Majority.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Cycle.cfg Cycle.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Cycle_floyd.cfg Cycle.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config CountingSort.cfg CountingSort.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config ComparisonSort.cfg ComparisonSort.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config SortByKey.cfg SortByKey.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config MatrixTrace.cfg MatrixTrace.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config SetMatrixZeroes.cfg SetMatrixZeroes.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config SubmatrixSumK.cfg SubmatrixSumK.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config MatrixPower.cfg MatrixPower.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Determinant.cfg Determinant.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config LinearSolve.cfg LinearSolve.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config TridiagonalSolve.cfg TridiagonalSolve.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config BandedSolve.cfg BandedSolve.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Myers.cfg Myers.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Coarse.cfg Coarse.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config PaintSpans.cfg PaintSpans.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config OverlapCount.cfg OverlapCount.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Centered.cfg Centered.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config TreeDist.cfg TreeDist.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config EdgeComponents.cfg EdgeComponents.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Pareto.cfg Pareto.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config SubtreeShapes.cfg SubtreeShapes.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config RevDist.cfg RevDist.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config TriPairs.cfg TriPairs.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config TriPairsIncl.cfg TriPairsIncl.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config PowerSwap.cfg PowerSwap.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config MatrixMultiply.cfg MatrixMultiply.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config MatrixMultiply_zip.cfg MatrixMultiply.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config MatrixMultiplyStrassen.cfg MatrixMultiplyStrassen.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config MatrixMultiplyKronecker.cfg MatrixMultiplyKronecker.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config FallingPathSum.cfg FallingPathSum.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config PrefixSums.cfg PrefixSums.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config SuffixMax.cfg SuffixMax.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config PrefixMin.cfg PrefixMin.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config FilterIn.cfg FilterIn.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config SubsetCheck.cfg SubsetCheck.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config CountEach.cfg CountEach.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Normalized.cfg Normalized.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config MinShifted.cfg MinShifted.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config MaxScaled.cfg MaxScaled.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config SingleSum.cfg SingleSum.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config MaxProfit.cfg MaxProfit.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config MaxSubarray.cfg MaxSubarray.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config SubarraySumK.cfg SubarraySumK.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config PairCountDiff.cfg PairCountDiff.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config LongestConsecutive.cfg LongestConsecutive.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config PrependBuild.cfg PrependBuild.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config LisLength.cfg LisLength.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config CountInversions.cfg CountInversions.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config MinPairDiff.cfg MinPairDiff.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config SubstringAll.cfg SubstringAll.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config LongestPalindrome.cfg LongestPalindrome.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Factorial.cfg Factorial.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config PrimesUpto.cfg PrimesUpto.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config TransitiveClosure.cfg TransitiveClosure.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config MaxSubarrayNinf.cfg MaxSubarrayNinf.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config MaxProduct.cfg MaxProduct.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config ClosestPair.cfg ClosestPair.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config LongestPalindromeStr.cfg LongestPalindromeStr.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config PascalTable.cfg PascalTable.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config CoprimeSieve.cfg CoprimeSieve.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config CongruentBuckets.cfg CongruentBuckets.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config GoldbachSieve.cfg GoldbachSieve.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config ConvexHullMonotone.cfg ConvexHullMonotone.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config DistSymmetric.cfg DistSymmetric.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config KnapRow.cfg KnapRow.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Milp.cfg Milp.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Pslq.cfg Pslq.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config BinomSumIncl.cfg BinomSum.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config BinomSumExcl.cfg BinomSum.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config BinomSumPos.cfg BinomSum.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Gcd.cfg Gcd.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config PrimeFactors.cfg PrimeFactors.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Legendre.cfg Legendre.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Mult.cfg Mult.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Powmod.cfg Powmod.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config SubMod.cfg SubMod.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config SubDivmod.cfg SubDivmod.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Pow10.cfg Pow10.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Tchoukaillon.cfg Tchoukaillon.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config TrappingRain.cfg TrappingRain.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config MinWindow.cfg MinWindow.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config ProductExceptSelf.cfg ProductExceptSelf.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Candy.cfg Candy.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config GasStation.cfg GasStation.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config RotateArray.cfg RotateArray.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config MergeIntervals.cfg MergeIntervals.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config JumpGame.cfg JumpGame.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config LongestUnique.cfg LongestUnique.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config ContainerWater.cfg ContainerWater.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config ZArray.cfg ZArray.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config PrefixFunction.cfg PrefixFunction.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config PalindromeRadii.cfg PalindromeRadii.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config LcsLength.cfg LcsLength.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config DistinctSubstrings.cfg DistinctSubstrings.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Minimax.cfg Minimax.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Alphabeta.cfg Alphabeta.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config PrincipalVariationSearch.cfg PrincipalVariationSearch.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Expectiminimax.cfg Expectiminimax.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config UniqueIntersection.cfg UniqueIntersection.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Mulmod.cfg Mulmod.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config DailyTemperatures.cfg DailyTemperatures.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config ValidParentheses.cfg ValidParentheses.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config FirstMissingPositive.cfg FirstMissingPositive.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config MoveZeroes.cfg MoveZeroes.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config MinSubarrayLen.cfg MinSubarrayLen.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config FirstUnique.cfg FirstUnique.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Mtf.cfg Mtf.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Unmtf.cfg Unmtf.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config WeightedSums.cfg WeightedSums.tla
# decoys: each reports an invariant violation (with -workers auto the
# counterexample found first can vary)
java -cp tla2tools.jar tlc2.TLC -config NearestStack_decoy.cfg NearestStack.tla    # e.g. a = <<1, 1>>
java -cp tla2tools.jar tlc2.TLC -config WindowDeque_decoy.cfg WindowDeque.tla      # e.g. a = <<1, 0>>, k = 1
java -cp tla2tools.jar tlc2.TLC -config HistogramStack_decoy.cfg HistogramStack.tla # e.g. h = <<1, 0>>
java -cp tla2tools.jar tlc2.TLC -config TwoSum_decoy.cfg TwoSum.tla           # e.g. a = <<0, 0, 1>>, t = 1
java -cp tla2tools.jar tlc2.TLC -config Unique_decoy.cfg Unique.tla           # a = <<U>>
java -cp tla2tools.jar tlc2.TLC -config FilterNotin_decoy.cfg FilterNotin.tla # b = <<U>>
java -cp tla2tools.jar tlc2.TLC -config Drain_decoy.cfg Drain.tla             # e.g. a = <<0, 1>>
java -cp tla2tools.jar tlc2.TLC -config WindowSum_decoy.cfg WindowSum.tla     # e.g. a = <<0, 1>>, k = 1
java -cp tla2tools.jar tlc2.TLC -config FloorGuard_decoy.cfg FloorGuard.tla   # AgreesWithOriginal, e.g. k = -2
java -cp tla2tools.jar tlc2.TLC -config TextGuard_decoy.cfg TextGuard.tla   # AgreesWithOriginal, a list
java -cp tla2tools.jar tlc2.TLC -config ListFacts_decoy.cfg ListFacts.tla   # MergeAgrees, e.g. b = <<-1, -2>>
java -cp tla2tools.jar tlc2.TLC -config ListFacts_floor_decoy.cfg ListFacts.tla   # WaterAgrees, e.g. a = <<-2, -2>>
java -cp tla2tools.jar tlc2.TLC -config ListFacts_repeat_decoy.cfg ListFacts.tla   # MissingAgrees, e.g. a = <<2>>
java -cp tla2tools.jar tlc2.TLC -config Interleave_decoy.cfg Interleave.tla   # a = <<0, 1, 0, 1>>
java -cp tla2tools.jar tlc2.TLC -config WindowMinDeque_decoy.cfg WindowMinDeque.tla # e.g. a = <<0, 1>>, k = 1
java -cp tla2tools.jar tlc2.TLC -config NextGreater_decoy.cfg NextGreater.tla  # e.g. a = <<0, 1>>
java -cp tla2tools.jar tlc2.TLC -config PrefixMax_decoy.cfg PrefixMax.tla      # e.g. a = <<1, 0>>
java -cp tla2tools.jar tlc2.TLC -config AffinePrefix_decoy.cfg AffinePrefix.tla # e.g. xs = <<0, 0, 1>>, ys = <<0, 1, 1>>
java -cp tla2tools.jar tlc2.TLC -config Merge_decoy.cfg Merge.tla              # e.g. a = <<0>>, b = << >>
java -cp tla2tools.jar tlc2.TLC -config Majority_decoy.cfg Majority.tla        # e.g. a = <<0, 1>>
java -cp tla2tools.jar tlc2.TLC -config Cycle_decoy.cfg Cycle.tla              # e.g. a = <<1>> (IndexError)
java -cp tla2tools.jar tlc2.TLC -config CountingSort_decoy.cfg CountingSort.tla # e.g. a = <<-1>> (IndexError)
java -cp tla2tools.jar tlc2.TLC -config ComparisonSort_decoy.cfg ComparisonSort.tla # e.g. a = <<0, 1>>
java -cp tla2tools.jar tlc2.TLC -config SortByKey_decoy.cfg SortByKey.tla      # e.g. keys <<-2, -2>> swap their tags
java -cp tla2tools.jar tlc2.TLC -config MatrixTrace_decoy.cfg MatrixTrace.tla  # e.g. m = <<<< >>>> (IndexError)
java -cp tla2tools.jar tlc2.TLC -config SetMatrixZeroes_decoy.cfg SetMatrixZeroes.tla # e.g. m = <<<<0, 1>>, <<1, 1>>>>
java -cp tla2tools.jar tlc2.TLC -config SubmatrixSumK_decoy.cfg SubmatrixSumK.tla # e.g. m = <<<<1>>>>, k = 1
java -cp tla2tools.jar tlc2.TLC -config MatrixPower_decoy.cfg MatrixPower.tla  # e.g. A = <<<<0>>>>, k = 0
java -cp tla2tools.jar tlc2.TLC -config Determinant_decoy.cfg Determinant.tla  # e.g. A = <<<<0, -1>>, <<-1, -1>>>>
java -cp tla2tools.jar tlc2.TLC -config LinearSolve_decoy.cfg LinearSolve.tla  # e.g. A = <<<<0, -1>>, <<-1, -1>>>>, b = <<-1, -1>>
java -cp tla2tools.jar tlc2.TLC -config TridiagonalSolve_decoy.cfg TridiagonalSolve.tla  # e.g. n = 2, c[1] symbolic
java -cp tla2tools.jar tlc2.TLC -config BandedSolve_decoy.cfg BandedSolve.tla  # e.g. n = 2, A[1][2] symbolic, A[2][1] = 0
java -cp tla2tools.jar tlc2.TLC -config Myers_decoy.cfg Myers.tla              # e.g. a = <<0>>, b = <<1, 1>>
java -cp tla2tools.jar tlc2.TLC -config Myers_sim_decoy.cfg Myers.tla          # e.g. a = <<0>>, b = <<1, 0>>
java -cp tla2tools.jar tlc2.TLC -config Coarse_decoy.cfg Coarse.tla            # e.g. a = <<0>>, b = <<0>>
java -cp tla2tools.jar tlc2.TLC -config PaintSpans_decoy.cfg PaintSpans.tla    # sp = <<<<0, 1>>, <<0, 2>>>>
java -cp tla2tools.jar tlc2.TLC -config OverlapCount_decoy.cfg OverlapCount.tla # w = <<<<0, 1>>, <<1, 1>>>>
java -cp tla2tools.jar tlc2.TLC -config Centered_decoy.cfg Centered.tla        # e.g. a = <<0, 1>>
java -cp tla2tools.jar tlc2.TLC -config TreeDist_decoy.cfg TreeDist.tla        # p = <<0, 1>>
java -cp tla2tools.jar tlc2.TLC -config EdgeComponents_decoy.cfg EdgeComponents.tla # g = <<<<1>>, <<2>>, <<1, 2>>>>
java -cp tla2tools.jar tlc2.TLC -config Pareto_decoy.cfg Pareto.tla            # two equal points
java -cp tla2tools.jar tlc2.TLC -config SubtreeShapes_decoy.cfg SubtreeShapes.tla # 7 nodes, mirrored leaves
java -cp tla2tools.jar tlc2.TLC -config RevDist_decoy.cfg RevDist.tla          # q = <<2, 1>>
java -cp tla2tools.jar tlc2.TLC -config TriPairs_decoy.cfg TriPairs.tla    # e.g. n = 0
java -cp tla2tools.jar tlc2.TLC -config TriPairsIncl_decoy.cfg TriPairsIncl.tla # e.g. n = 0
java -cp tla2tools.jar tlc2.TLC -config PowerSwap_decoy.cfg PowerSwap.tla # e.g. n = 2
java -cp tla2tools.jar tlc2.TLC -config PowerSwap_diagonal_decoy.cfg PowerSwap.tla # e.g. n = 1
java -cp tla2tools.jar tlc2.TLC -config PowerSwap_once_decoy.cfg PowerSwap.tla # e.g. n = 4
java -cp tla2tools.jar tlc2.TLC -config MatrixMultiply_decoy.cfg MatrixMultiply.tla # e.g. n = 2
java -cp tla2tools.jar tlc2.TLC -config MatrixMultiply_short_decoy.cfg MatrixMultiply.tla # e.g. n = 1
java -cp tla2tools.jar tlc2.TLC -config MatrixMultiplyStrassen_decoy.cfg MatrixMultiplyStrassen.tla # e.g. A = B = <<1, 0, 0, 0>>
java -cp tla2tools.jar tlc2.TLC -config MatrixMultiplyKronecker_decoy.cfg MatrixMultiplyKronecker.tla # e.g. A = B = <<<<-1>>>>
java -cp tla2tools.jar tlc2.TLC -config FallingPathSum_decoy.cfg FallingPathSum.tla # grid <<(0, 2), (2, 0)>>
java -cp tla2tools.jar tlc2.TLC -config PrefixSums_decoy.cfg PrefixSums.tla # e.g. a = <<1>>
java -cp tla2tools.jar tlc2.TLC -config SuffixMax_decoy.cfg SuffixMax.tla # e.g. a = <<1, 2>>
java -cp tla2tools.jar tlc2.TLC -config PrefixMin_decoy.cfg PrefixMin.tla # e.g. a = <<2>>
java -cp tla2tools.jar tlc2.TLC -config FilterIn_decoy.cfg FilterIn.tla # b = <<U>>
java -cp tla2tools.jar tlc2.TLC -config SubsetCheck_decoy.cfg SubsetCheck.tla # b = <<U>>
java -cp tla2tools.jar tlc2.TLC -config CountEach_decoy.cfg CountEach.tla # a = <<U>>
java -cp tla2tools.jar tlc2.TLC -config Normalized_decoy.cfg Normalized.tla # e.g. a = <<1, 2>>
java -cp tla2tools.jar tlc2.TLC -config MinShifted_decoy.cfg MinShifted.tla # e.g. a = <<3, 1>>
java -cp tla2tools.jar tlc2.TLC -config MaxScaled_decoy.cfg MaxScaled.tla # e.g. a = <<1, 2>>
java -cp tla2tools.jar tlc2.TLC -config SingleSum_decoy.cfg SingleSum.tla # e.g. n = 1, g[0] = 1, f(0, 0) = 1
java -cp tla2tools.jar tlc2.TLC -config MaxProfit_decoy.cfg MaxProfit.tla # e.g. a = <<1, 0>>
java -cp tla2tools.jar tlc2.TLC -config MaxSubarray_decoy.cfg MaxSubarray.tla # e.g. a = <<-1>>
java -cp tla2tools.jar tlc2.TLC -config SubarraySumK_decoy.cfg SubarraySumK.tla # e.g. a = <<2>>, k = 2
java -cp tla2tools.jar tlc2.TLC -config PairCountDiff_decoy.cfg PairCountDiff.tla # e.g. a = <<0>>, k = 0
java -cp tla2tools.jar tlc2.TLC -config LongestConsecutive_decoy.cfg LongestConsecutive.tla # e.g. a = <<0, 0>>
java -cp tla2tools.jar tlc2.TLC -config PrependBuild_decoy.cfg PrependBuild.tla # e.g. two one-character pieces
java -cp tla2tools.jar tlc2.TLC -config LisLength_decoy.cfg LisLength.tla # e.g. a = <<0, 0>>
java -cp tla2tools.jar tlc2.TLC -config CountInversions_decoy.cfg CountInversions.tla # e.g. a = <<0, 0>>
java -cp tla2tools.jar tlc2.TLC -config MinPairDiff_decoy.cfg MinPairDiff.tla # e.g. a = <<-1, 3, 0>>
java -cp tla2tools.jar tlc2.TLC -config SubstringAll_decoy.cfg SubstringAll.tla # e.g. pat = <<"a">>, text = <<"a">>
java -cp tla2tools.jar tlc2.TLC -config LongestPalindrome_decoy.cfg LongestPalindrome.tla # e.g. RadIsOracle on a short string
java -cp tla2tools.jar tlc2.TLC -config Factorial_decoy.cfg Factorial.tla # PairCorrect, n = 4
java -cp tla2tools.jar tlc2.TLC -config Fibonacci_decoy.cfg Fibonacci.tla # PairCorrect, at Init (a = 1)
java -cp tla2tools.jar tlc2.TLC -config MinCoins_decoy.cfg MinCoins.tla # FinalCorrect, upto = 6 (greedy 3, oracle 2)
java -cp tla2tools.jar tlc2.TLC -config ActivitySelection_decoy.cfg ActivitySelection.tla # FinalCorrect, start order (scan 1, oracle 2)
java -cp tla2tools.jar tlc2.TLC -config MissingNumber_decoy.cfg MissingNumber.tla # FinalCorrect, ⟨0, 2⟩ (wrong-max -1, missing 1)
java -cp tla2tools.jar tlc2.TLC -config BinarySearch_decoy.cfg BinarySearch.tla # FinalCorrect, t = 1 on ⟨1, 1, 2⟩ (last 1, first 0)
java -cp tla2tools.jar tlc2.TLC -config MaxNonAdjacent_decoy.cfg MaxNonAdjacent.tla # FinalCorrect, upto = 3 on ⟨5, 9, 6⟩ (greedy 9, oracle 11)
java -cp tla2tools.jar tlc2.TLC -config WordBreak_decoy.cfg WordBreak.tla # FinalCorrect, "aaaa" with ["aaa", "aa"] (greedy False, oracle True)
java -cp tla2tools.jar tlc2.TLC -config SubsetSum_decoy.cfg SubsetSum.tla # FinalCorrect, required sum 10 on ⟨6, 5, 5⟩ (greedy False, oracle True)
java -cp tla2tools.jar tlc2.TLC -config SubsetSum_hugeshift_decoy.cfg SubsetSum.tla # WidthBounded, required sum 0 on ⟨6, 5, 5⟩
java -cp tla2tools.jar tlc2.TLC -config SubsetSumSparse_decoy.cfg SubsetSumSparse.tla # FinalCorrect, required sum 3 on ⟨3, 4, 5⟩ (no empty right subset False, oracle True)
java -cp tla2tools.jar tlc2.TLC -config SubsetSumSparse_reuse_decoy.cfg SubsetSumSparse.tla # SideExact, ⟨2, 5, 7⟩ (an element repeats: 4 reached)
java -cp tla2tools.jar tlc2.TLC -config IsIsomorphic_decoy.cfg IsIsomorphic.tla # FinalCorrect, t = ⟨0, 0, 0⟩ on ⟨0, 1, 0⟩ (forward True, oracle False)
java -cp tla2tools.jar tlc2.TLC -config HIndex_decoy.cfg HIndex.tla # FinalCorrect, ⟨1, 1, 1⟩ (strict scan 2, oracle 1)
java -cp tla2tools.jar tlc2.TLC -config OptimalMerge_decoy.cfg OptimalMerge.tla # FinalCorrect, ⟨2, 3, 1⟩ (in-order 11, oracle 9)
java -cp tla2tools.jar tlc2.TLC -config IsPrime_decoy.cfg IsPrime.tla # FinalCorrect, N = 49 (small-divisor test True, oracle False)
java -cp tla2tools.jar tlc2.TLC -config Mode_decoy.cfg Mode.tla # FinalCorrect, ⟨1, 1, 2, 3⟩ (median 2, mode {1})
java -cp tla2tools.jar tlc2.TLC -config SearchSortedMatrix_decoy.cfg SearchSortedMatrix.tla # FinalCorrect, ⟨1, 3, 2, 4⟩ T=2 (flat bisect misses)
java -cp tla2tools.jar tlc2.TLC -config Josephus_decoy.cfg Josephus.tla # FinalCorrect, N=2 K=1 (off-by-one 1, oracle 2)
java -cp tla2tools.jar tlc2.TLC -config Sudoku_decoy.cfg Sudoku.tla # FinalCorrect, 4x4 rows 1-2 empty (box-free completion differs)
java -cp tla2tools.jar tlc2.TLC -config RemoveDigit_decoy.cfg RemoveDigit.tla # FinalCorrect, digits ⟨1, 5, 2⟩ (last deletion 15, best 52)
java -cp tla2tools.jar tlc2.TLC -config LargestDivisibleChain_decoy.cfg LargestDivisibleChain.tla # FinalCorrect, ⟨2, 3, 4, 8, 9⟩ (greedy 2, longest chain 3)
java -cp tla2tools.jar tlc2.TLC -config MinimumCostPath_decoy.cfg MinimumCostPath.tla # FinalCorrect, ⟨⟨1,1,1⟩, ⟨2,2,3⟩, ⟨1,1,1⟩⟩ (greedy 7, optimum 6)
java -cp tla2tools.jar tlc2.TLC -config OsaDistance_decoy.cfg OsaDistance.tla # FinalCorrect, ⟨0,1⟩ -> ⟨1,0⟩ (plain Levenshtein 2, OSA 1)
java -cp tla2tools.jar tlc2.TLC -config MinPalindromeCuts_decoy.cfg MinPalindromeCuts.tla # FinalCorrect, ⟨0,1,1,0⟩ (unequal-neighbour cuts 2, optimum 0)
java -cp tla2tools.jar tlc2.TLC -config PartitionCount_decoy.cfg PartitionCount.tla # FinalCorrect, n = 5 (parts ≥ 2 only: 2, correct 7)
java -cp tla2tools.jar tlc2.TLC -config LongestPalindromicSubsequenceLength_decoy.cfg LongestPalindromicSubsequenceLength.tla # FinalCorrect, ⟨1,1,1,0,1⟩ (substring 3, subsequence 4)
java -cp tla2tools.jar tlc2.TLC -config DiscreteLog_decoy.cfg DiscreteLog.tla # FinalCorrect, p = 2, g = 1, h = 1 (overwrite 1, oracle 0)
java -cp tla2tools.jar tlc2.TLC -config RemoveAll_decoy.cfg RemoveAll.tla # FinalCorrect, a = ⟨0,0⟩, x = 0 (once ⟨0⟩, oracle ⟨⟩)
java -cp tla2tools.jar tlc2.TLC -config FirstPositions_decoy.cfg FirstPositions.tla # FinalCorrect, a = ⟨0,0⟩, queries ⟨0⟩ (last 2, first 1)
java -cp tla2tools.jar tlc2.TLC -config PartitionLabels_decoy.cfg PartitionLabels.tla # FinalCorrect, ⟨0,0⟩ (first-position piece never closes)
java -cp tla2tools.jar tlc2.TLC -config PivotIndex_decoy.cfg PivotIndex.tla # FinalCorrect, ⟨1⟩ (none, oracle 1)
java -cp tla2tools.jar tlc2.TLC -config SubarrayMinSum_decoy.cfg SubarrayMinSum.tla # FinalCorrect, equal minima counted twice
java -cp tla2tools.jar tlc2.TLC -config MaxWidthRamp_decoy.cfg MaxWidthRamp.tla # FinalCorrect, a start forgotten by the running minimum
java -cp tla2tools.jar tlc2.TLC -config DistinctInWindows_decoy.cfg DistinctInWindows.tla # FinalCorrect, a stale key counted
java -cp tla2tools.jar tlc2.TLC -config AnagramStarts_decoy.cfg AnagramStarts.tla # FinalCorrect, equal character sets with unequal counts
java -cp tla2tools.jar tlc2.TLC -config GroupAnagrams_decoy.cfg GroupAnagrams.tla # FinalCorrect, ⟨⟨1⟩, ⟨1,1⟩⟩ (one set key, two count classes)
java -cp tla2tools.jar tlc2.TLC -config KthLargest_decoy.cfg KthLargest.tla # FinalCorrect, too few distinct values (IndexError)
java -cp tla2tools.jar tlc2.TLC -config SubarraySumsTotal_decoy.cfg SubarraySumsTotal.tla # FinalCorrect, ⟨1⟩ (short 0, oracle 1)
java -cp tla2tools.jar tlc2.TLC -config OddSumSubarrays_decoy.cfg OddSumSubarrays.tla # FinalCorrect, odd items instead of odd runs
java -cp tla2tools.jar tlc2.TLC -config MultiplesSum_decoy.cfg MultiplesSum.tla # FinalCorrect, n = 16 (no overlap 75, oracle 60)
java -cp tla2tools.jar tlc2.TLC -config FigurateIntersection_decoy.cfg FigurateIntersection.tla # FinalCorrect, n = 120 (decoy accepts H(8) = 120)
java -cp tla2tools.jar tlc2.TLC -config StreakCount_decoy.cfg StreakCount.tla # FinalCorrect, s = 1, N = 4 (first term 2, oracle 1)
java -cp tla2tools.jar tlc2.TLC -config EulercoinSum_decoy.cfg EulercoinSum.tla # FinalCorrect, inc = 2, m = 5 (first run 2, oracle 3)
java -cp tla2tools.jar tlc2.TLC -config PrimePairConnection_decoy.cfg PrimePairConnection.tla # FinalCorrect, p1 = 1, p2 = 11 (decoy 101, walk 11)
java -cp tla2tools.jar tlc2.TLC -config Totient_decoy.cfg Totient.tla # FinalCorrect, n = 2 (no leftover 2, oracle 1)
java -cp tla2tools.jar tlc2.TLC -config BinomPrimeFactorSum_decoy.cfg BinomPrimeFactorSum.tla # FinalCorrect, n = 4, r = 1 (distinct 2, oracle 4)
java -cp tla2tools.jar tlc2.TLC -config TotientChainLengths_decoy.cfg TotientChainLengths.tla # FinalCorrect, L = 1 (seed [0, 0], oracle [0, 1])
java -cp tla2tools.jar tlc2.TLC -config ReciprocalPairCount_decoy.cfg ReciprocalPairCount.tla # FinalCorrect, n = 1 (half 0, oracle 1)
java -cp tla2tools.jar tlc2.TLC -config DivisorPowerSummatory_decoy.cfg DivisorPowerSummatory.tla # FinalCorrect, n = 2, k = 0 (block end 4, oracle 3)
java -cp tla2tools.jar tlc2.TLC -config FloorDivSum_decoy.cfg FloorDivSum.tla # FinalCorrect, n = 1 (no square 2, oracle 1)
java -cp tla2tools.jar tlc2.TLC -config BlockFillCount_decoy.cfg BlockFillCount.tla # FinalCorrect, n = 3 (long prefix 3, oracle 2)
java -cp tla2tools.jar tlc2.TLC -config AliquotSumsUpto_decoy.cfg AliquotSumsUpto.tla # FinalCorrect, n = 1 (self [0, 1], oracle [0, 0])
java -cp tla2tools.jar tlc2.TLC -config DivisorCountsUpto_decoy.cfg DivisorCountsUpto.tla # FinalCorrect, n = 1 (half [0, 0], oracle [0, 1])
java -cp tla2tools.jar tlc2.TLC -config DivisorSquareSumsUpto_decoy.cfg DivisorSquareSumsUpto.tla # FinalCorrect, n = 1 (skip self [0, 0], oracle [0, 1])
java -cp tla2tools.jar tlc2.TLC -config TotientsUpto_decoy.cfg TotientsUpto.tla # FinalCorrect, n = 4 (per power 1, oracle 2)
java -cp tla2tools.jar tlc2.TLC -config MobiusUpto_decoy.cfg MobiusUpto.tla # FinalCorrect, n = 4 (no square μ(4) = 1, oracle 0)
java -cp tla2tools.jar tlc2.TLC -config SmallestFactorUpto_decoy.cfg SmallestFactorUpto.tla # FinalCorrect, n = 6 (largest 3, oracle 2)
java -cp tla2tools.jar tlc2.TLC -config RadicalsUpto_decoy.cfg RadicalsUpto.tla # FinalCorrect, n = 4 (per power 4, oracle 2)
java -cp tla2tools.jar tlc2.TLC -config FirstNPrimes_decoy.cfg FirstNPrimes.tla # FinalCorrect, n = 2 (bound 0 gives [], oracle [2, 3])
java -cp tla2tools.jar tlc2.TLC -config SmallestPrimeFactorSum_decoy.cfg SmallestPrimeFactorSum.tla # FinalCorrect, n = 1 (with one 1, oracle 0)
java -cp tla2tools.jar tlc2.TLC -config SquarefreeCount_decoy.cfg SquarefreeCount.tla # FinalCorrect, n = 1 (below 0, oracle 1)
java -cp tla2tools.jar tlc2.TLC -config SemiprimeCount_decoy.cfg SemiprimeCount.tla # FinalCorrect, n = 4 (no square 0, oracle 1)
java -cp tla2tools.jar tlc2.TLC -config SmoothCount_decoy.cfg SmoothCount.tla # FinalCorrect, L = 2, B = 2 (strict 1, oracle 2)
java -cp tla2tools.jar tlc2.TLC -config CubeFullDivisorCount_decoy.cfg CubeFullDivisorCount.tla # FinalCorrect, N = 16 (cubes 18, oracle 19)
java -cp tla2tools.jar tlc2.TLC -config EightDivisorCount_decoy.cfg EightDivisorCount.tla # FinalCorrect, N = 16 (fourth power 1, oracle 0)
java -cp tla2tools.jar tlc2.TLC -config GcdPairSum_decoy.cfg GcdPairSum.tla # FinalCorrect, N = 1 (off-diagonal 0, oracle 1)
java -cp tla2tools.jar tlc2.TLC -config CoprimePairCount_decoy.cfg CoprimePairCount.tla # FinalCorrect, n = 1 (with one 1, oracle 0)
java -cp tla2tools.jar tlc2.TLC -config RangeLcmSum_decoy.cfg RangeLcmSum.tla # FinalCorrect, N = 4 (product 84, oracle 60)
java -cp tla2tools.jar tlc2.TLC -config SumTwoSquares_decoy.cfg SumTwoSquares.tla # FinalCorrect, N = 0 (primitive 0, oracle 1)
java -cp tla2tools.jar tlc2.TLC -config RightTriangleCount_decoy.cfg RightTriangleCount.tla # FinalCorrect, p = 12 (unordered 2, oracle 1)
java -cp tla2tools.jar tlc2.TLC -config MaxWindowProduct_decoy.cfg MaxWindowProduct.tla # FinalCorrect, [0, 1] with k = 1 (sticky zero 0, oracle 1)
java -cp tla2tools.jar tlc2.TLC -config PowerOfTwoWithPrefix_decoy.cfg PowerOfTwoWithPrefix.tla # FinalCorrect, (1, 1, 7) (from one 4, oracle 0)
java -cp tla2tools.jar tlc2.TLC -config MaxSquareRemainder_decoy.cfg MaxSquareRemainder.tla # FinalCorrect, a = 4 (floor 16, oracle 8)
java -cp tla2tools.jar tlc2.TLC -config TripleSum_decoy.cfg TripleSum.tla # FinalCorrect, n = 60 (last (15, 20, 25), oracle (10, 24, 26))
java -cp tla2tools.jar tlc2.TLC -config AbundantSumFree_decoy.cfg AbundantSumFree.tla # FinalCorrect, l = 1 (covered 0, oracle 1)
java -cp tla2tools.jar tlc2.TLC -config BalancedMobiusRanges_decoy.cfg BalancedMobiusRanges.tla # FinalCorrect, n = 2 (short 0, oracle -1)
java -cp tla2tools.jar tlc2.TLC -config LongestPrimeRunSum_decoy.cfg LongestPrimeRunSum.tla # FinalCorrect, a = <<2, 1>>, L = 3 (first 2, oracle 3)
java -cp tla2tools.jar tlc2.TLC -config PrimesUpto_decoy.cfg PrimesUpto.tla # PrimesKept, n = 4
java -cp tla2tools.jar tlc2.TLC -config TransitiveClosure_decoy.cfg TransitiveClosure.tla # FinalCorrect, a 3-cycle
java -cp tla2tools.jar tlc2.TLC -config MaxSubarrayNinf_decoy.cfg MaxSubarrayNinf.tla # BestIsOracle, the empty list
java -cp tla2tools.jar tlc2.TLC -config MaxProduct_decoy.cfg MaxProduct.tla # BestIsOracle, a = <<-2, 1, -2>>
java -cp tla2tools.jar tlc2.TLC -config ClosestPair_decoy.cfg ClosestPair.tla # FinalCorrect, a = <<-1, 3, 0>>
java -cp tla2tools.jar tlc2.TLC -config LongestPalindromeStr_decoy.cfg LongestPalindromeStr.tla # FinalCorrect, s = <<0, 1>>
java -cp tla2tools.jar tlc2.TLC -config PascalTable_decoy.cfg PascalTable.tla # RowsAreOracle, n = 1
java -cp tla2tools.jar tlc2.TLC -config CoprimeSieve_decoy.cfg CoprimeSieve.tla # KeptIsCoprime, n = 1
java -cp tla2tools.jar tlc2.TLC -config CongruentBuckets_decoy.cfg CongruentBuckets.tla # FinalCorrect, a = <<0, 1, 1, 0, 0>>
java -cp tla2tools.jar tlc2.TLC -config GoldbachSieve_decoy.cfg GoldbachSieve.tla # FinalCorrect, n = 4
java -cp tla2tools.jar tlc2.TLC -config ConvexHullMonotone_decoy.cfg ConvexHullMonotone.tla # FinalCorrect, a triangle
java -cp tla2tools.jar tlc2.TLC -config DistSymmetric_decoy.cfg DistSymmetric.tla # CellsAreOracle, two distinct points
java -cp tla2tools.jar tlc2.TLC -config KnapRow_decoy.cfg KnapRow.tla # RowIsOracle, capacity 2
java -cp tla2tools.jar tlc2.TLC -config Milp_decoy.cfg Milp.tla # FrontierCovers, c = <<1>>
java -cp tla2tools.jar tlc2.TLC -config Pslq_decoy.cfg Pslq.tla # MatrixOK, z stale after the first reduction
java -cp tla2tools.jar tlc2.TLC -config BinomSumIncl_decoy.cfg BinomSum.tla # FinalCorrect, n = 0
java -cp tla2tools.jar tlc2.TLC -config BinomSumExcl_decoy.cfg BinomSum.tla # FinalCorrect, n = 0
java -cp tla2tools.jar tlc2.TLC -config BinomSumPos_decoy.cfg BinomSum.tla # FinalCorrect, n = 0
java -cp tla2tools.jar tlc2.TLC -config Gcd_decoy.cfg Gcd.tla # FinalCorrect, a = 2, b = 1
java -cp tla2tools.jar tlc2.TLC -config PrimeFactors_decoy.cfg PrimeFactors.tla # FinalCorrect, n = 4
java -cp tla2tools.jar tlc2.TLC -config Legendre_decoy.cfg Legendre.tla # FinalCorrect, q = 9, p = 2
java -cp tla2tools.jar tlc2.TLC -config Mult_decoy.cfg Mult.tla # FinalCorrect, x = 1, y = 1
java -cp tla2tools.jar tlc2.TLC -config Powmod_decoy.cfg Powmod.tla # FinalCorrect, b = 0, e = 0, m = 1
java -cp tla2tools.jar tlc2.TLC -config SubMod_decoy.cfg SubMod.tla # FinalCorrect, a = 1, n = 1
java -cp tla2tools.jar tlc2.TLC -config SubDivmod_decoy.cfg SubDivmod.tla # FinalCorrect, d = 1, n = 1
java -cp tla2tools.jar tlc2.TLC -config Pow10_decoy.cfg Pow10.tla # FinalCorrect, x = 1, p = 1
java -cp tla2tools.jar tlc2.TLC -config Tchoukaillon_decoy.cfg Tchoukaillon.tla # FinalCorrect, n = 1
java -cp tla2tools.jar tlc2.TLC -config TrappingRain_decoy.cfg TrappingRain.tla # PassedBarsAreFinal, a = <<0, 0, 1>>
java -cp tla2tools.jar tlc2.TLC -config MinWindow_decoy.cfg MinWindow.tla # FinalCorrect, s = <<1, 2>>, t = <<2>>
java -cp tla2tools.jar tlc2.TLC -config ProductExceptSelf_decoy.cfg ProductExceptSelf.tla # FinalCorrect, a = <<-1, -1>>
java -cp tla2tools.jar tlc2.TLC -config Candy_decoy.cfg Candy.tla # FinalCorrect, r = <<1, 0>>
java -cp tla2tools.jar tlc2.TLC -config GasStation_decoy.cfg GasStation.tla # FinalCorrect, g = <<0>>, c = <<1>>
java -cp tla2tools.jar tlc2.TLC -config RotateArray_decoy.cfg RotateArray.tla # FinalCorrect, k beyond the length
java -cp tla2tools.jar tlc2.TLC -config MergeIntervals_decoy.cfg MergeIntervals.tla # PrefixMerged, two copies of <<0, 0>>
java -cp tla2tools.jar tlc2.TLC -config MergeIntervals_lastend_decoy.cfg MergeIntervals.tla # PrefixMerged, a = <<<<0, 2>>, <<1, 1>>>>
java -cp tla2tools.jar tlc2.TLC -config JumpGame_decoy.cfg JumpGame.tla # FinalCorrect, a = <<0, 0>>
java -cp tla2tools.jar tlc2.TLC -config LongestUnique_decoy.cfg LongestUnique.tla # WindowDistinct, s = <<1, 2, 2, 1>>
java -cp tla2tools.jar tlc2.TLC -config ContainerWater_decoy.cfg ContainerWater.tla # Dominated, a = <<0, 1, 1>>
java -cp tla2tools.jar tlc2.TLC -config ContainerWater_width_decoy.cfg ContainerWater.tla # Achieved, a = <<1, 1>>
java -cp tla2tools.jar tlc2.TLC -config ZArray_decoy.cfg ZArray.tla # ZIsOracle, s = <<0, 0, 0>>
java -cp tla2tools.jar tlc2.TLC -config PrefixFunction_decoy.cfg PrefixFunction.tla # PiIsOracle, s = <<0, 0, 0, 1>>
java -cp tla2tools.jar tlc2.TLC -config PalindromeRadii_decoy.cfg PalindromeRadii.tla # FinalCorrect, s = <<0, 0>>
java -cp tla2tools.jar tlc2.TLC -config LcsLength_decoy.cfg LcsLength.tla # PartialCorrect, a = b = <<0>>
java -cp tla2tools.jar tlc2.TLC -config DistinctSubstrings_decoy.cfg DistinctSubstrings.tla # TotalCorrect, s = <<0, 0>>
java -cp tla2tools.jar tlc2.TLC -config Minimax_decoy.cfg Minimax.tla # FinalCorrect, s = <<0,0,0,0,1,1,1,1>>
java -cp tla2tools.jar tlc2.TLC -config Alphabeta_decoy.cfg Alphabeta.tla # FinalCorrect, s = <<2>> in window [0, 1]
java -cp tla2tools.jar tlc2.TLC -config PrincipalVariationSearch_decoy.cfg PrincipalVariationSearch.tla # FinalCorrect, s = <<-1,-1,2,2>> in window [0, 2]
java -cp tla2tools.jar tlc2.TLC -config Expectiminimax_decoy.cfg Expectiminimax.tla # FinalCorrect, a=b=c=d=-4,e=f=-1
java -cp tla2tools.jar tlc2.TLC -config Expectiminimax_fixedbounds_decoy.cfg Expectiminimax.tla # FinalCorrect, every leaf -4
java -cp tla2tools.jar tlc2.TLC -config UniqueIntersection_decoy.cfg UniqueIntersection.tla # NoRaise, b = <<U>>
java -cp tla2tools.jar tlc2.TLC -config Mulmod_decoy.cfg Mulmod.tla # FinalCorrect, a = 1, b = 3, m = 3
java -cp tla2tools.jar tlc2.TLC -config TreeEval_swap_decoy.cfg TreeEval.tla # NodeExact, children exchanged
java -cp tla2tools.jar tlc2.TLC -config TreeEval_level_decoy.cfg TreeEval.tla # NodeExact, one table per level
java -cp tla2tools.jar tlc2.TLC -config CleanInterpolationSum_nosign_decoy.cfg CleanInterpolationSum.tla # FinalCorrect, c0 = 1 (the sum is -p(x))
java -cp tla2tools.jar tlc2.TLC -config CleanInterpolationSum_short_decoy.cfg CleanInterpolationSum.tla # FinalCorrect, c0 = 1 (the term for w^(P-1) is missing)
java -cp tla2tools.jar tlc2.TLC -config ThreeSum_decoy.cfg ThreeSum.tla # FinalCorrect, <<3, 3, 3, 3>> (the value triple emitted twice)
java -cp tla2tools.jar tlc2.TLC -config RodCutting_decoy.cfg RodCutting.tla # FinalCorrect, upto = 4 on P = <<1, 5, 8, 9>> (9, not 10)
java -cp tla2tools.jar tlc2.TLC -config RabinKarp_decoy.cfg RabinKarp.tla # FinalCorrect, text <<1, 2, 1, 2>>, pattern <<2, 1>> (hash collision emitted)
java -cp tla2tools.jar tlc2.TLC -config DailyTemperatures_decoy.cfg DailyTemperatures.tla # FinalCorrect, a = <<0, 0>>
java -cp tla2tools.jar tlc2.TLC -config ValidParentheses_decoy.cfg ValidParentheses.tla # FinalCorrect, a = <<1>>
java -cp tla2tools.jar tlc2.TLC -config FirstMissingPositive_decoy.cfg FirstMissingPositive.tla # FinalCorrect, a = <<>>
java -cp tla2tools.jar tlc2.TLC -config MoveZeroes_decoy.cfg MoveZeroes.tla # FinalCorrect, a = <<0, 1, 2>>
java -cp tla2tools.jar tlc2.TLC -config MinSubarrayLen_decoy.cfg MinSubarrayLen.tla # FinalCorrect, a = <<1, 1, 3>>, t = 3
java -cp tla2tools.jar tlc2.TLC -config FirstUnique_decoy.cfg FirstUnique.tla # FinalCorrect, a = <<0, 0>>
java -cp tla2tools.jar tlc2.TLC -config Mtf_decoy.cfg Mtf.tla # OutCorrect, a = <<2>> (rank after the move 0, oracle 1)
java -cp tla2tools.jar tlc2.TLC -config Unmtf_decoy.cfg Unmtf.tla # OutCorrect, a = <<1, 2>> (kept copy: 1, 1, oracle 1, 2)
java -cp tla2tools.jar tlc2.TLC -config WeightedSums_decoy.cfg WeightedSums.tla # ResultCorrect, w = v = <<1>> (0, oracle 1)
```

`tla2tools.jar` is the TLA+ tools release
(<https://github.com/tlaplus/tlaplus/releases>). The bounds are values {0, 1, 2}
(heights {0..3}) and length ≤ 6, which matches the exhaustive domain in `acl.py`.
`TwoSum` uses values {0..3}, targets {0..6} and length ≤ 5: the Python domain
shifted by one, because TLC configs take no negative numbers. `Merge` takes
sorted inputs only; `Cycle` uses values −1..MaxLen and length ≤ 5;
`CountingSort` values −3..3 and length ≤ 5; `ComparisonSort` and `SortByKey` values (keys) −2..2 and length ≤ 5; `Myers` alphabet {0, 1, 2} and
length ≤ 4; `Coarse` alphabet {0, 1}, length ≤ 5 and blocks of 2;
`PaintSpans` ≤ 3 spans with offsets 0..2 and sizes 0..3; `OverlapCount` ≤ 4
windows with starts 0..3 and widths 1..2; `Centered` values {0..3}, length ≤ 6;
`TreeDist` ≤ 6 nodes; `EdgeComponents` ≤ 4 seeds holding ≤ 2 of edges {1, 2};
`Pareto` ≤ 4 points over {0, 1, 2}²; `SubtreeShapes` ≤ 7 nodes, labels {0, 1};
`RevDist` every signed permutation with n ≤ 4; `TriPairs`/`TriPairsIncl` every
n ≤ 8 (negative n, where the ranges are empty, is Python-only); `PowerSwap` every n ≤ 9
(negative n and n = 0, where the ranges are empty, are Python-only); `FallingPathSum`
rows and cols ≤ 3, values {0, 1, 2}. `PrefixSums`, `SuffixMax`, `PrefixMin`, `Normalized`, `MinShifted` and `MaxScaled`
use values {0..3} and length ≤ 6; `FilterIn`, `SubsetCheck` and `UniqueIntersection` the `FilterNotin`
bounds; `DailyTemperatures` values {0..2}, length ≤ 6; `ValidParentheses` six symbols, length ≤ 6; `FirstMissingPositive` values −1..3, length ≤ 5; `MoveZeroes` values {0..2}, length ≤ 6 (mixed zero spellings are Python-only); `MinSubarrayLen` values {0..3}, length ≤ 5, t in 1..6 (negative items and t < 1 are Python-only); `FirstUnique` values {0..2}, length ≤ 6; `Mulmod` a ≤ 4, b ≤ 9 and m ≤ 6 (negative a, where `%` is floored, is Python-only); `CountEach` values {0, 1} plus `U`, length ≤ 5; `SingleSum` every
n ≤ 3, every g in [0..2 → 0..3] and every f over the six staircase pairs to
{0, 1} (negative n and g(k) < 0, where the ranges are empty, is Python-only).
`MaxProfit` values −1..2 and length ≤ 6; `MaxSubarray` values −2..2 and length ≤ 6;
`SubarraySumK` values −1..2, length ≤ 5 and k in −2..3; `PairCountDiff` values {0..3}, length ≤ 6 and k in
−2..2 (the negative ranges are written in the module: TLC configs take no negative numbers);
`LongestConsecutive` values {0..3} and length ≤ 5; `PrependBuild` ≤ 4 pieces of ≤ 2 characters over {1, 2}.
`LisLength` values −1..2 and length ≤ 6; `CountInversions` values {0..3} and length ≤ 5; `MinPairDiff` values
−1..3 and length ≤ 6; `SubstringAll` texts of length ≤ 6 and patterns of length ≤ 3 over {a, b}; `LongestPalindrome`
strings of length ≤ 6 over {0, 1} with 0 also the separator; `Factorial` n ≤ 12 (TLC integers are 32 bits) with a cutoff of 3 factors; `Fibonacci` n ≤ 10; `MinCoins` amounts ≤ 6 over coins ⟨1, 3, 4⟩ (decoy ⟨4, 3, 1⟩); `ActivitySelection` ≤ 3 activities (decoy in start order); `MissingNumber` lengths 1..3 with one value missing; `BinarySearch` ⟨1, 2, 4⟩ with targets −1..5 (decoy ⟨1, 1, 2⟩); `MaxNonAdjacent` ⟨2, 7, 9⟩ prefixes (decoy ⟨5, 9, 6⟩); `WordBreak` "aaaa" with ["aaa", "aa"] (decoy longest-first); `SubsetSum` ⟨2, 4, 6⟩ with required sums 0..12 (decoy ⟨6, 5, 5⟩); `TreeEval` height 2, k = 2, every leaf assignment and every triple of tables (decoys: all of them); `CleanInterpolationSum` P = 5, root 2, degree ≤ 2 and every x and tau; `SubsetSumSparse` ⟨2, 4, 6⟩ with required sums 0..12 (decoys ⟨3, 4, 5⟩ and ⟨2, 5, 7⟩); `IsIsomorphic` ⟨0, 1, 0⟩ against every t over {0, 1} (decoy forward-only); `HIndex` ⟨0, 1, 3⟩ sorted (decoy ⟨1, 1, 1⟩ strict); `OptimalMerge` ⟨1, 2, 3⟩ (decoy ⟨2, 3, 1⟩ in-order); `IsPrime` N = 25 (decoy N = 49 small-divisors); `DiscreteLog` 2 ≤ p ≤ 13, every unit g and every h < p; `RemoveAll` lists of length ≤ 6 over {0..2} and every target; `FirstPositions` lists of length ≤ 4 over {0..2} and ≤ 2 queries over {0..3}; `PartitionLabels` strings of length ≤ 6 over {0..2}; `PivotIndex`, `SubarrayMinSum`, `SubarraySumsTotal` and `OddSumSubarrays` values −1..2 and length ≤ 5; `MaxWidthRamp` values −1..2 and length ≤ 6; `DistinctInWindows` values {0..2}, length ≤ 5 and every k in 1..len + 1; `AnagramStarts` texts of length ≤ 6 and patterns of length ≤ 3 over {1, 2}; `GroupAnagrams` ≤ 3 words of length ≤ 2 over {1, 2}; `KthLargest` values {0..2}, length 1..5 and every valid k; `Mtf` and `Unmtf` every input of length ≤ 4 over the alphabet {1, 2, 3} (decoys: the rank taken after the move, the kept copy). The size cutoffs of the twelve list and string replacements keep the reference loop and are not modelled; `RemoveAll` models its phase limits (4 reference copies, 64 deletions) as `Plain` = 1 and `Hops` = 2; `Mode` ⟨1, 1, 2, 3⟩ (decoy median); `SearchSortedMatrix` ⟨1, 3, 2, 4⟩ T=2 (decoy flat bisect); `Josephus` N=7 K=3 (decoy off-by-one); `Sudoku` 4x4 with rows 1–2 empty (decoy ignores the box); `RemoveDigit` digit strings ⟨1, 5, 2⟩, ⟨6, 3, 8, 5⟩, ⟨1, 1, 2⟩, ⟨3, 2, 1⟩, ⟨1, 0, 0⟩ (decoy deletes the last digit); `LargestDivisibleChain` ⟨2, 3, 4, 8, 9⟩, ⟨1, 4, 7, 8, 16⟩, ⟨3, 5, 7⟩, ⟨1, 2, 4, 8⟩, ⟨6, 10, 15⟩ (decoy greedy from the maximum); `MinimumCostPath` the 3x3 trap ⟨⟨1,1,1⟩, ⟨2,2,3⟩, ⟨1,1,1⟩⟩, ⟨⟨2,1,4⟩, ⟨2,1,3⟩, ⟨3,2,1⟩⟩, 1x1, 1x3, 3x1 and a 2x2 with negatives (decoy step-greedy); `OsaDistance` six short pairs over {0, 1, 2} including ⟨0,1⟩ → ⟨1,0⟩ and ⟨2,0⟩ → ⟨0,1,2⟩ (decoy drops the transposition); `MinPalindromeCuts` ⟨0,1,1,0⟩, ⟨0,0,1⟩, ⟨0,1,0⟩, ⟨0,1,2⟩, ⟨0⟩, ⟨0,0,1,1⟩ and the empty string (decoy cuts between unequal neighbours); `PartitionCount` n ≤ 7 (decoy admits part sizes ≥ 2 only); `LongestPalindromicSubsequenceLength` ⟨1,1,1,0,1⟩, ⟨0,1,0⟩, ⟨0,1,1,0⟩, ⟨0,1,2⟩, ⟨0⟩, ⟨0,0,1⟩ and the empty string (decoy longest palindromic substring); `BinomSum` every n ≤ 12 in each of its three variants. `MaxSubarrayNinf` values −2..2 and length ≤ 6; `MaxProduct` values −2..2 and length ≤ 5; `ClosestPair` as `MinPairDiff`; `LongestPalindromeStr` as `LongestPalindrome`; `PascalTable` n ≤ 8; `CoprimeSieve` n ≤ 14; `CongruentBuckets` values −2..3, lengths 2..5, moduli 1..3; `GoldbachSieve` 4 ≤ n ≤ 40; `ConvexHullMonotone` 2..5 points of a 4 × 4 grid, no three collinear; `DistSymmetric` ≤ 3 points of a 3 × 3 grid; `KnapRow` ≤ 3 items, weights 0..2, values −1..2, capacity ≤ 4. `Milp` ≤ 2 variables, ≤ 1 row, coefficients −1..1 (the decoy drops the fixed part from the bound: c = ⟨1⟩ ends with 0, not 1). `Pslq` x = ⟨6, 10, 15⟩ with B entries ≤ 30 (the decoy keeps z stale). `ConnectedComponents` 3 nodes with ≤ 2 edges (the raw-root decoy). The size cutoffs of `pascal_rows`, `coprime_sieve` and `dist_symmetric` keep the original loop and are not modelled. `PrimesUpto` 2 ≤ n ≤ 40; `TransitiveClosure` every graph on ≤ 3 nodes. `Gcd` 1 ≤ a, b ≤ 40; `PrimeFactors` 4 ≤ n ≤ 120; `Legendre` 1 ≤ q ≤ 40 and 0 ≤ p ≤ 40; `Mult` 0 ≤ x, y ≤ 20; `Powmod` 0 ≤ base ≤ 3, 0 ≤ exponent ≤ 5 and 1 ≤ modulus ≤ 5; `SubMod` 1 ≤ a ≤ 12 and 0 ≤ n ≤ 24; `SubDivmod` as `SubMod`; `Pow10` 0 ≤ x ≤ 3 and 0 ≤ p ≤ 8; `Tchoukaillon` 0 ≤ n ≤ 7 (TLC integers are 32 bits, a(7) = 66013 is the largest value below 2^31). `TrappingRain`, `JumpGame` and `ContainerWater` values {0..2}, {0..3} and {0..3} with length ≤ 6; `MinWindow` strings of length ≤ 6 and non-empty `t` of length ≤ 3 over {1, 2}; `ProductExceptSelf` values −1..2 and length ≤ 5; `Candy` values {0..2} and length ≤ 6; `GasStation` pairs of lists of length ≤ 4 over {0..2}; `RotateArray` non-empty lists of length ≤ 4 over {0..2} and k in −6..6; `MergeIntervals` ≤ 3 intervals with ends in 0..3; `LongestUnique` strings of length ≤ 6 over {1, 2, 3}; `WeightedSums` pairs of lists of length ≤ 4 over {0, 1, 2}, the values list at least as long as the weights. `Auc` sorted score sequences of length ≤ 4 over 0..1 and every label sequence (the sort is the input's precondition); `DropColumns` ≤ 2 rows of length ≤ 2 over 0..1 and column values ≤ 2 (the list-scan cost of the reference is timed in Python only); `BenjaminiHochberg` ascending p-value sequences of length ≤ 4 over 1..3 (the sort is the input's precondition, p-values scaled); `MaxBipartiteMatching` every graph with ≤ 3 left and ≤ 3 right nodes (the flip is one atomic step over any augmenting path); `NthPermutation` item sequences of length ≤ 4 over 0..2 and every n in −1..k! (the float-index and n < 3k scan paths are checked in Python only); `CountLargerPerms` digit sequences of length ≤ 4 over 0..2 (leading zeros included: equal length, so greater is lexicographically greater; the under-4-digit scan path is not modelled); `RestrictedStringsCount` days ≤ 5 (the decoys widen the DP's state space: a run of 3, two lates); `SubsetSumCounts` item sequences of length ≤ 3 over 0..2; `PrimePartitionCount` n ≤ 12 (the sieve is the primality predicate; the ordered decoy is checked in Python only); `PermutationRank` every permutation of 1..k, k ≤ 4 (the Fenwick tree is modelled as the set of seen items it counts; the under-40 scan path is not modelled); `InversePermutation` every sequence of length ≤ 4 over 0..4, permutations or not (the under-32 scan path is not modelled); `IsPermutation` every pair of sequences of length ≤ 3 over 0..2 (the under-32 scan path is not modelled); `PermutationParity` every permutation of 0..n-1, n ≤ 5 (the under-12 scan path and the non-permutation fallback are not modelled); `TriangleMaxPath` every triangle of ≤ 3 rows over {0, 1, 3}; `CollatzLongest` every ub ≤ 28, the ub ≤ 4 shortcut included (the cap decoy cfg runs without it: the decoy has none); `SquareDigitChainCount` every limit ≤ 130, three digits (the under-40 scan path is not modelled); `DigitCountUpto` every n ≤ 300 and d in 0..9 (the non-int and non-digit scan path is not modelled); `NextPolyTerms` every sequence of length ≤ 5 over {0, 1, 3} (the non-int fallback and the float decoy are checked in Python only); `CubeRootsOfUnityCount` every n ≤ 400 (the non-int scan and the n ≤ 2 shortcut are not modelled); `LargestIdempotent` every n ≤ 400 (the 2048 cutover and the non-int scan are not modelled); `FareyCountBetween` every limit ≤ 120 (μ is its definition, not the sieve; the table below 40 and the non-int scan are not modelled); `MatrixTrace` and `SetMatrixZeroes` ≤ 3 rows of length ≤ 3, ragged included; `SubmatrixSumK` rows ≤ 3 and cols ≤ 2 over −1..1, k in −1..2 (one row pair's column sums are one step; the guarded scan is checked in Python); `MatrixPower` n ≤ 2 over −1..1 and k ≤ 6 (one bit of k per step; the guarded loop is checked in Python); `Determinant` and `LinearSolve` n ≤ 3 over −1..1 (one column per step; the guarded Leibniz sum and Cramer's rule are checked in Python); `TridiagonalSolve` n ≤ 4 (one row per step; the dense fallback is checked in Python); `BandedSolve` n ≤ 4 (one row step per step, 1.07M states; the dense fallback is checked in Python); `Cache` scripts of ≤ 3 get/put operations over 3 keys and 2 values, `MaxEntries` 2. The loop-bound decoy of `rain_boundary_decoy`, the division decoy of `product_except_self`, the overwrite decoy of `candy`, the no-reset decoy of `gas_station`, the swapped-cut decoy of `rotate_array`, the record-after decoy of `min_window`, the strict backward greedy of `jump_game`, the restart decoy of `longest_unique` and the no-fractional-fill bound decoy of `knap_branch_bound` have no model loop; they are checked in Python. The odd/even-centre decoys of `longest_palindrome`,
the disjoint and empty-pattern decoys of `substring_all`, the neighbour decoy of `count_inversions`, the append-only
decoy of `lis_length`, the `0` for "no pair" decoy of `min_pair_diff`, the 0-for-empty decoys of `closest_pair`, the odd-centre decoy of `longest_palindrome_str`, the short-table decoy of `pascal_table`, the `j`-outer decoy of `coprime_pairs`, the equal-values decoy of `congruent_pairs`, the `p < q` decoy of `goldbach_pairs`, the clockwise decoy of `convex_hull`, the unrooted decoy of `distance_matrix`, the strict-capacity decoy of `knapsack`, the shift-based decoy of `mult`, the short-exponent decoy of `powmod`, the swapped decoys of `sub_mod` and `sub_divmod`, the no-guard decoy of `pow10`, and the decoys of `ncr` (whose replacement is one `math.comb` call) have no model loop; they are checked in Python. The replacement of `floyd_warshall` (`floyd_rows`) is the same recurrence as its reference loop with the inner loop moved into C, so it has no model either; its decoys are checked in Python. `matrix_multiply` is modelled (`MatrixMultiply`, `MatrixMultiplyStrassen`, `MatrixMultiplyKronecker`): the loop, the zip form, one Strassen level and the Kronecker packing against the oracle, all four decoys. The replacements of `a352881`, `ascii_valid`, `concat_reversed`, `digit_multiply`, `euler_quadratic_primes`, `integer_period`, `longest_common_prefix`, `count_palindromic_substrings`, `decode_string`, `dijkstra`, `strongly_connected_components`, `bridges`, `articulation_points` and `eulerian_trail` have no TLA+ model yet; they are checked in Python (`acl.py`) only. The replacements of `mult`, `powmod`, `sub_mod`, `sub_divmod` and `pow10` are single arithmetic builtins (`x * y`, three-argument `pow`, `%`, `divmod`, `x * 10 ** (p - 1)`) with a guard for non-`int` and out-of-domain arguments, so their models check the reference loops against the oracle instead.
Float, NaN
and non-int paths are outside these models. The Python specs exercise them only where their
random inputs include such values (for example `duplicate`, `unique`,
`two_sum`, `majority_vote`, `levenshtein`, `centered`, `pareto_front`); for the
comparison patterns such as `nge_stack` they are untested.

## Lean 4 (`lean/`)

Core Lean only, with no Mathlib, so building it needs nothing beyond the
toolchain pinned in `lean-toolchain`:

```bash
cd formal/lean && lake build
```

| file | main results |
|---|---|
| `Quadfix/Nearest.lean` | `nearestStack_correct`: the stack algorithm equals `oracle_nearest` on every input. `findBelow_some_iff` / `findBelow_none_iff`: the spec is the `max{j < i : a j < a i}` of the oracle. `nearestStack_pops_le`: the inner loop runs ≤ n times in total (the AIR amortization rule). |
| `Quadfix/Duplicate.lean` | `guarded_correct`: `dup_guarded` equals `dup_pairs` on every list, assuming `==` is symmetric and a value unequal to itself is equal to nothing (`Lawful`), that a list row equals no plain item (`Apart`), and modelling the sets by "hash agrees with `==`". Anything the row loop gives up on falls back to the pairwise scan, as in the Python. `rows_correct`: both assumptions hold for lists and tuples whose cells compare by identity, then `==`. `one_set_wrong`: `dup_rows_tuple_decoy` answers True on `[[0], (0,)]`. Transitivity of `==` is not needed. |
| `Quadfix/NextGreater.lean` | `ngeStack_correct`: `nge_stack` equals the next-greater spec on every input (the mirror of `Nearest.lean`). `findUp_some_iff` / `findUp_none_iff`: the spec is the smallest `j > i` with `a i < a j`. `ngeStack_pops_le`: the inner loop runs ≤ n times in total. |
| `Quadfix/PrefixMax.lean` | `pmaxRunning_correct`: one output per element, and output `m` bounds `a 0 .. a m` and is one of them (`max`). |
| `Quadfix/Majority.lean` | `boyer_correct`: `majority_boyer` returns `v` exactly when `v` occurs more than `len // 2` times; `boyer_none`: otherwise `None`. The key step is the vote invariant (`Inv`). Elements are `Int`. |
| `Quadfix/Strassen.lean` | `brent_holds`: `matmul_strassen`'s table `U`, `V`, `W` satisfies the 64 Brent equations of the 2 x 2 product tensor (kernel `decide`). `strassen_step`: its seven products and four sums equal the 2 x 2 product for every `Int` input. Blocks larger than 1 x 1 are not modelled. |
| `Quadfix/Kronecker.lean` | `pack_add`, `pack_smul`: packing a row is linear, so `matmul_kronecker`'s `sum_j A[i][j] * packed[j]` is the packed row `i` of `C`. `unpack_pack`: peeling `n` signed `s`-bit slots off a packed row gives its `n` cells back, for every `s >= 1` and every `Int` row whose cells lie in `[-2^(s-1), 2^(s-1))`. `decoy_slot_short`: the decoy's one-bit slot reads cell 1 back as -1. The width rule's bound on the cells is checked in TLA+ only. |
| `Quadfix/Cegis.lean` | `cegis_correct`: the loop with the counterexample cache returns exactly the candidates that pass every input, in order. Hence `cegis_sound` and `cegis_complete`. |

The key step for `nearest_stack` is a stronger invariant than "the top is the
answer". Before index `i`, popping the stack with any threshold `x` yields the
nearest element below `x` (`Inv`). This holds because popping with a lower
threshold after a higher one is the same as popping with the lower one alone
(`popWhile_popWhile`). With this invariant no monotonicity argument about the
stack is needed.

### Not covered in Lean

`window_deque`, `hist_stack`, `two_sum_guarded`, `unique_guarded`, `filter_notin_guarded`,
`drain_iter`, `wsum_running`, `interleave_stack`, `swmin_deque`, `merge_two`,
`cycle_visited`, `cycle_floyd`, `csort_counting`, `lev_myers_bitparallel`,
`sim_myers_normalised`, `lev_coarse_blockdiff`, `paint_skiplist`,
`overlap_bisect`, `center_hoisted`, `tdist_reroot`, `ecomp_unionfind`,
`pareto_sweep`, `shapes_intern`, `revdist_stack`, `tri_pairs_closed`,
`tri_pairs_incl_closed` and `single_sum_scan` are only model-checked in
TLA+ (bounded). `hamming_distance` has no replacement to check. Their
all-input proofs, and a link between these models and the Python source (the
Lean and TLA+ code is a hand translation), are left open.
