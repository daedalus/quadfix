# Handover: library candidates (2026-12-05, updated 2026-12-08)

Baseline: 107 specs in `SPECS`; `python -m quadfix demo` ends with "All self-checks passed." Gaps come from the README "Built-in problems" table. Tiers 1–3 below are now implemented, plus the first Tier-4 batch (`z_array`, `prefix_function`, `palindrome_radii`, `lcs_length`, `distinct_substrings`) and the game-tree pair (`minimax`, `alpha_beta`); the remaining string tables are the candidates. Slow/fast/decoy behaviour for the remaining Tier-4 items is untested.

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

## Tier 4: string algorithms — missing (100 specs, 12 string-shaped)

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

- Tier 4 string items remaining (first batch done 2026-12-08: `z_array`, `prefix_function`, `palindrome_radii`, `lcs_length`, `distinct_substrings`): `multi_pattern_search`, `rabin_karp`, `suffix_array`, `lcp_array`, `longest_repeating_substring`, `longest_common_substring`, `count_palindromes`, `shortest_palindrome`, `levenshtein_align`, `wildcard_match`, `regex_match`, `min_rotation`, `burrows_wheeler_transform`.
- Build test-first, one commit per problem; run only affected tests.
- Formal models per item (TLC pass + decoy violation).
