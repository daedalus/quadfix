# Handover: library candidates (2026-12-05)

Analysis only. No code changed. Baseline: `8751c5a`, `python -m quadfix demo --quick` ends with "All self-checks passed."

Gaps come from the README "Built-in problems" table. No candidate below has been prototyped; slow/fast/decoy behaviour is untested.

## Rules for every item (AGENTS.md)

- Register in `SPECS` (`specs.py`): oracle from the definition, bounded-exhaustive inputs, random inputs, adversarial inputs for growth.
- `[[impl]]` slow, fast and decoy in `library.toml`; the decoy must fail with a minimal counterexample.
- Sketch in `SKETCHES` only if CEGIS can find it.
- `formal/tla` model + `_decoy.cfg` (Rule 20); README row; `demo` must pass.
- Tests first; one falsification and one adversarial test per feature (Rules 22, 23). Control: reference against itself (Rule 19).
- Edge cases (Rule 29): empty, length 1, all equal, NaN, `1 == True`, unhashable, negatives.
- Float sums drift from `sum()`: running-sum fast paths are ints-only (as `window_sum`).

## Tier 1: cheap, reuse existing specs and guards

| spec | slow | fast | decoy |
|---|---|---|---|
| `prefix_sums` | `sum(a[:i+1])` per `i` | running total, ints only | off-by-one on inclusive bound |
| `suffix_max`, `prefix_min` | `max(a[i:])`, `min(a[:i+1])` | running value (CEGIS sketch, sibling of `prefix_max`) | strict vs non-strict compare |
| `filter_in` | `[x for x in a if x in b]` | guarded hash set of `b` (as `filter_notin`) | `set(a) & set(b)`: loses order and duplicates |
| `subset_check` | `all(x in b for x in a)` | guarded `issubset` | hash-only: raises on unhashable |
| `count_each` | `[a.count(x) for x in a]` | `Counter`, guarded for NaN/unhashable (as `unique`) | `Counter` without guard |
| `hoist_invariant` | `x / sum(a)`, `x - min(a)`, `x / max(a)` per element | invariant hoisted (generalizes `centered`) | stale cached value |

## Tier 2: classic, verifiable

| spec | slow | fast | decoy |
|---|---|---|---|
| `max_profit` | max `a[j] - a[i]`, `i < j` | running minimum | global max - min, ignores order |
| `max_subarray` | all-pairs sums | Kadane | empty subarray allowed; reset to 0 on all-negative |
| `subarray_sum_k` | count subarrays summing to `k` | prefix-sum dict | positive-only sliding window (fails on negatives) |
| `pair_count_diff` | pairs `a[j] - a[i] == k` | `Counter` | double count at `k == 0` |
| `longest_consecutive` | scan `x+1, x+2...` per `x` | set, run starts only | duplicates mishandled |
| `prepend_build` | `acc = c + acc` (str), `insert(0, x)` | append, then reverse | append without reverse |

## Tier 3: O(n log n), not linear (precedent: `pareto_front`, `overlap_count`)

| spec | slow | fast | decoy |
|---|---|---|---|
| `lis_length` | O(n^2) DP | patience + bisect | strict vs non-strict (`bisect_left`/`bisect_right`) |
| `count_inversions` | all pairs | merge-sort count | adjacent swaps only |
| `min_pair_diff` | all pairs | sort, adjacent | adjacent in original order |
| `substring_all` | naive, overlapping matches | Z-function | non-overlapping (`str.count`) |
| `longest_palindrome` | expand around center | Manacher | odd length only |

## Analyzer hints (`air.py`), not specs

- `acc = acc + [x]` in a loop -> `append`.
- `s = s + piece`, `s = piece + s` on strings -> list + `join`.
- `while x in a: a.remove(x)` -> filter. Specs compare return values, not mutations, so hint only.

## Out of scope

- 3-sum, k-sum: no linear fix.
- Float variants of running-sum problems: not exact; ints-only with guards.

## Newly added in this session (2026-12-07)
From `levenshtein_distance` evolution:
- `levenshtein_dp` (classic two‑row DP)
- `levenshtein_myers` (bit‑parallel Myers O(ND))
- `levenshtein_numpy` (vectorized numpy DP, 51× speedup)
- `levenshtein_coarse` (block diff script fallback)
- `hamming_distance`
- `levenshtein_similarity`

And earlier (2026-12-02):
- `sliding_window_min`, `merge_two_sorted_lists`, `prefix_max`, `majority_vote`, `cycle_detection`, `counting_sort`, `next_greater_element`.

## Pending

- Pick tier/items; build test-first, one commit per problem.
- Formal models per item (TLC pass + decoy violation).
