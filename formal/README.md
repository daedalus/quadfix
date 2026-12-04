# Formal models

`acl.py` checks each linear replacement against its specification on a
bounded-exhaustive input set plus random inputs. This directory goes further in
two ways:

- **`tla/`, TLA+ models for TLC.** Each replacement is written as a state
  machine, one step per loop iteration. TLC checks it on every input up to a
  size bound and checks the loop invariants, the amortized cost bound and
  termination, not only the final output. The decoys from the library are
  included, and each one should fail with a short counterexample.
- **`lean/`, Lean 4 proofs.** These cover all inputs. They close part of what
  the main README lists under "Not established": `nearest_stack` and
  `dup_guarded`, `nge_stack`, `pmax_running` and `majority_boyer` are proved
  equal to their specifications for every input, the amortized bounds of
  `nearest_stack` and `nge_stack` are proved, and the CEGIS loop is proved
  to return exactly the correct candidates.

> **Status: machine-checked.** TLC finds no error in the 19 model cfgs (7k–156k
> distinct states each, under 20 seconds per model, temporal properties
> included), and reports a violation for each decoy cfg. `lake build`
> with Lean 4.15.0 checks every proof without `sorry`; the main theorems use
> only the standard axioms `propext` and `Quot.sound`.

## TLA+ (`tla/`)

| module | models | checked |
|---|---|---|
| `NearestStack` | `nearest_stack` / `nearest_leq_decoy` | output = oracle, monotonic stack, top of stack = answer after the pops, pops + stack = pushes ≤ n, termination |
| `WindowDeque` | `window_deque` / `window_noexpiry_decoy` | output = oracle for every k, indices increasing and values strictly decreasing, front = window max, pops ≤ n, termination |
| `HistogramStack` | `hist_stack` / `hist_width_decoy` | best ≤ oracle at every step, best = oracle at the end, heights non-decreasing on the stack, pops ≤ n + 1, termination |
| `TwoSum` | `two_sum_guarded` (int path) / `two_sum_onepass_decoy` | output = oracle, `last` = last index after pass 1, no pair starts before the scan, termination |
| `Unique` | `unique_guarded` / `unique_fromkeys_decoy` | output = oracle on every prefix, set = range of output, unhashable `U` takes the list fallback, termination |
| `Drain` | `drain_iter` / `drain_pop_decoy` | total = front-to-back fold of the consumed prefix, queue empty at the end, termination; `+` is modelled by the order-sensitive `2 * acc + x` (float rounding) |
| `WindowSum` | `wsum_running` (int path) / `wsum_offbyone_decoy` | output = oracle for every k, running total = current window, termination |
| `Interleave` | `interleave_stack` (Bader–Moret–Yan) / `interleave_ownend_decoy` | output = interleaving components (Theorem 1), no empty-stack access, parents point left, stack begins increasing, pops + stack ≤ n, termination |
| `WindowMinDeque` | `swmin_deque` / `swmin_noexpiry_decoy` | output = oracle for every k, indices increasing and values strictly increasing, front = window min, pops ≤ n, termination |
| `NextGreater` | `nge_stack` / `nge_left_decoy` | output = oracle on every visited index, stack decreasing, top of stack = answer after the pops, pops + stack = pushes ≤ n, termination |
| `PrefixMax` | `pmax_running` / `pmax_identity_decoy` | output = oracle, best = max of the prefix, termination |
| `Merge` | `merge_two` / `merge_b_tail_decoy` | output sorted and a permutation of `a ++ b`, emitted prefix ≤ everything left, one element per step, termination |
| `Majority` | `majority_boyer` / `majority_first_decoy` | output = oracle, the vote invariant (pairs of distinct values + `count` copies of the candidate), a majority is the candidate after pass 1, termination |
| `Cycle` | `cycle_visited`, `cycle_floyd` (`Cycle_floyd.cfg`) / `cycle_meeting_decoy` | output = oracle (first repeated node of the walk, values in −1..n), seen = walk prefix, Floyd: slow = node t and fast = node 2t, ≤ 3n steps, termination |
| `CountingSort` | `csort_counting` / `csort_nooffset_decoy` | output sorted with the input's counts, counts = prefix counts, emitted = sorted values below `lo + c`, O(n + range), termination |
| `Myers` | `lev_myers_bitparallel`, `sim_myers_normalised` / `lev_myers_wrong_sign_decoy` (`Myers_decoy.cfg`), the divide-by-shorter bug of `sim_leftright_swap` (`Myers_sim_decoy.cfg`) | distance = DP, similarity = 1 − DP / max length (as fractions), Myers' invariant (score = last DP row, `pv`/`mv` bits = vertical deltas), one step per symbol, termination; bit operations on unbounded naturals as in Python |
| `Coarse` | `lev_coarse_blockdiff` / `lev_coarse_nooffset_decoy` | output = differing blocks, counted position by position, one step per block, termination; block size 2 instead of 64 |
| `Cegis` | the `cegis` loop, abstracted | soundness, completeness (the cache never prunes a correct candidate), every counterexample refutes a tried candidate, verifier calls = solutions + counterexamples ≤ |correct| + |inputs|, termination |

`Cegis` picks the candidate/input pass table in its initial state, so one TLC run
covers every 3 × 3 candidate space, every candidate order and every choice of
failing input.

```bash
cd formal/tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config NearestStack.cfg NearestStack.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config WindowDeque.cfg WindowDeque.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config HistogramStack.cfg HistogramStack.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Cegis.cfg Cegis.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config TwoSum.cfg TwoSum.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Unique.cfg Unique.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Drain.cfg Drain.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config WindowSum.cfg WindowSum.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Interleave.cfg Interleave.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config WindowMinDeque.cfg WindowMinDeque.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config NextGreater.cfg NextGreater.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config PrefixMax.cfg PrefixMax.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Merge.cfg Merge.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Majority.cfg Majority.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Cycle.cfg Cycle.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Cycle_floyd.cfg Cycle.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config CountingSort.cfg CountingSort.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Myers.cfg Myers.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Coarse.cfg Coarse.tla
# decoys: each reports an invariant violation (with -workers auto the
# counterexample found first can vary)
java -cp tla2tools.jar tlc2.TLC -config NearestStack_decoy.cfg NearestStack.tla    # e.g. a = <<1, 1>>
java -cp tla2tools.jar tlc2.TLC -config WindowDeque_decoy.cfg WindowDeque.tla      # e.g. a = <<1, 0>>, k = 1
java -cp tla2tools.jar tlc2.TLC -config HistogramStack_decoy.cfg HistogramStack.tla # e.g. h = <<1, 0>>
java -cp tla2tools.jar tlc2.TLC -config TwoSum_decoy.cfg TwoSum.tla           # e.g. a = <<0, 0, 1>>, t = 1
java -cp tla2tools.jar tlc2.TLC -config Unique_decoy.cfg Unique.tla           # a = <<U>>
java -cp tla2tools.jar tlc2.TLC -config Drain_decoy.cfg Drain.tla             # e.g. a = <<0, 1>>
java -cp tla2tools.jar tlc2.TLC -config WindowSum_decoy.cfg WindowSum.tla     # e.g. a = <<0, 1>>, k = 1
java -cp tla2tools.jar tlc2.TLC -config Interleave_decoy.cfg Interleave.tla   # a = <<0, 1, 0, 1>>
java -cp tla2tools.jar tlc2.TLC -config WindowMinDeque_decoy.cfg WindowMinDeque.tla # e.g. a = <<0, 1>>, k = 1
java -cp tla2tools.jar tlc2.TLC -config NextGreater_decoy.cfg NextGreater.tla  # e.g. a = <<0, 1>>
java -cp tla2tools.jar tlc2.TLC -config PrefixMax_decoy.cfg PrefixMax.tla      # e.g. a = <<1, 0>>
java -cp tla2tools.jar tlc2.TLC -config Merge_decoy.cfg Merge.tla              # e.g. a = <<0>>, b = << >>
java -cp tla2tools.jar tlc2.TLC -config Majority_decoy.cfg Majority.tla        # e.g. a = <<0, 1>>
java -cp tla2tools.jar tlc2.TLC -config Cycle_decoy.cfg Cycle.tla              # e.g. a = <<1>> (IndexError)
java -cp tla2tools.jar tlc2.TLC -config CountingSort_decoy.cfg CountingSort.tla # e.g. a = <<-1>> (IndexError)
java -cp tla2tools.jar tlc2.TLC -config Myers_decoy.cfg Myers.tla              # e.g. a = <<0>>, b = <<1, 1>>
java -cp tla2tools.jar tlc2.TLC -config Myers_sim_decoy.cfg Myers.tla          # e.g. a = <<0>>, b = <<1, 0>>
java -cp tla2tools.jar tlc2.TLC -config Coarse_decoy.cfg Coarse.tla            # e.g. a = <<0>>, b = <<0>>
```

`tla2tools.jar` is the TLA+ tools release
(<https://github.com/tlaplus/tlaplus/releases>). The bounds are values {0, 1, 2}
(heights {0..3}) and length ≤ 6, which matches the exhaustive domain in `acl.py`.
`TwoSum` uses values {0..3}, targets {0..6} and length ≤ 5: the Python domain
shifted by one, because TLC configs take no negative numbers. `Merge` takes
sorted inputs only; `Cycle` uses values −1..MaxLen and length ≤ 5;
`CountingSort` values −2..2 and length ≤ 5; `Myers` alphabet {0, 1, 2} and
length ≤ 4; `Coarse` alphabet {0, 1}, length ≤ 5 and blocks of 2. Float, NaN and
non-int paths are covered by the Python tests, not by these models.

## Lean 4 (`lean/`)

Core Lean only, with no Mathlib, so building it needs nothing beyond the
toolchain pinned in `lean-toolchain`:

```bash
cd formal/lean && lake build
```

| file | main results |
|---|---|
| `Quadfix/Nearest.lean` | `nearestStack_correct`: the stack algorithm equals `oracle_nearest` on every input. `findBelow_some_iff` / `findBelow_none_iff`: the spec is the `max{j < i : a j < a i}` of the oracle. `nearestStack_pops_le`: the inner loop runs ≤ n times in total (the AIR amortization rule). |
| `Quadfix/Duplicate.lean` | `guarded_correct`: `dup_guarded` equals `dup_pairs` on every list, assuming `==` is symmetric and a value unequal to itself is equal to nothing (`Lawful`), and modelling the set by "hash agrees with `==`". Unhashable elements fall back to the pairwise scan, as in the Python. Transitivity of `==` is not needed. |
| `Quadfix/NextGreater.lean` | `ngeStack_correct`: `nge_stack` equals the next-greater spec on every input (the mirror of `Nearest.lean`). `findUp_some_iff` / `findUp_none_iff`: the spec is the smallest `j > i` with `a i < a j`. `ngeStack_pops_le`: the inner loop runs ≤ n times in total. |
| `Quadfix/PrefixMax.lean` | `pmaxRunning_correct`: one output per element, and output `m` bounds `a 0 .. a m` and is one of them (`max`). |
| `Quadfix/Majority.lean` | `boyer_correct`: `majority_boyer` returns `v` exactly when `v` occurs more than `len // 2` times; `boyer_none`: otherwise `None`. The key step is the vote invariant (`Inv`). Elements are `Int`. |
| `Quadfix/Cegis.lean` | `cegis_correct`: the loop with the counterexample cache returns exactly the candidates that pass every input, in order. Hence `cegis_sound` and `cegis_complete`. |

The key step for `nearest_stack` is a stronger invariant than "the top is the
answer". Before index `i`, popping the stack with any threshold `x` yields the
nearest element below `x` (`Inv`). This holds because popping with a lower
threshold after a higher one is the same as popping with the lower one alone
(`popWhile_popWhile`). With this invariant no monotonicity argument about the
stack is needed.

### Not covered in Lean

`window_deque`, `hist_stack`, `two_sum_guarded`, `unique_guarded`,
`drain_iter`, `wsum_running`, `interleave_stack`, `swmin_deque`, `merge_two`,
`cycle_visited`, `cycle_floyd`, `csort_counting`, `lev_myers_bitparallel`,
`sim_myers_normalised` and `lev_coarse_blockdiff` are only model-checked in
TLA+ (bounded). `hamming_distance` has no replacement to check. Their
all-input proofs, and a link between these models and the Python source (the
Lean and TLA+ code is a hand translation), are left open.
