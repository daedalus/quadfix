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
  `dup_guarded` are proved equal to their specifications for every input, the
  amortized bound of `nearest_stack` is proved, and the CEGIS loop is proved
  to return exactly the correct candidates.

> **Status: machine-checked.** TLC 2026.12.03 finds no error in the four
> models (17k–156k distinct states each, a few seconds per model, temporal
> properties included), and reports a violation for each decoy. `lake build`
> with Lean 4.15.0 checks every proof without `sorry`; the main theorems use
> only the standard axioms `propext` and `Quot.sound`.

## TLA+ (`tla/`)

| module | models | checked |
|---|---|---|
| `NearestStack` | `nearest_stack` / `nearest_leq_decoy` | output = oracle, monotonic stack, top of stack = answer after the pops, pops + stack = pushes ≤ n, termination |
| `WindowDeque` | `window_deque` / `window_noexpiry_decoy` | output = oracle for every k, indices increasing and values strictly decreasing, front = window max, pops ≤ n, termination |
| `HistogramStack` | `hist_stack` / `hist_width_decoy` | best ≤ oracle at every step, best = oracle at the end, heights non-decreasing on the stack, pops ≤ n + 1, termination |
| `Cegis` | the `cegis` loop, abstracted | soundness, completeness (the cache never prunes a correct candidate), every counterexample refutes a tried candidate, verifier calls = solutions + counterexamples ≤ \|correct\| + \|inputs\|, termination |

`Cegis` picks the candidate/input pass table in its initial state, so one TLC run
covers every 3 × 3 candidate space, every candidate order and every choice of
failing input.

```bash
cd formal/tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config NearestStack.cfg NearestStack.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config WindowDeque.cfg WindowDeque.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config HistogramStack.cfg HistogramStack.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config Cegis.cfg Cegis.tla
# decoys: each reports an invariant violation (with -workers auto the
# counterexample found first can vary)
java -cp tla2tools.jar tlc2.TLC -config NearestStack_decoy.cfg NearestStack.tla    # e.g. a = <<1, 1>>
java -cp tla2tools.jar tlc2.TLC -config WindowDeque_decoy.cfg WindowDeque.tla      # e.g. a = <<1, 0>>, k = 1
java -cp tla2tools.jar tlc2.TLC -config HistogramStack_decoy.cfg HistogramStack.tla # e.g. h = <<1, 0>>
```

`tla2tools.jar` is the TLA+ tools release
(<https://github.com/tlaplus/tlaplus/releases>). The bounds are values {0, 1, 2}
(heights {0..3}) and length ≤ 6, which matches the exhaustive domain in `acl.py`.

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
| `Quadfix/Cegis.lean` | `cegis_correct`: the loop with the counterexample cache returns exactly the candidates that pass every input, in order. Hence `cegis_sound` and `cegis_complete`. |

The key step for `nearest_stack` is a stronger invariant than "the top is the
answer". Before index `i`, popping the stack with any threshold `x` yields the
nearest element below `x` (`Inv`). This holds because popping with a lower
threshold after a higher one is the same as popping with the lower one alone
(`popWhile_popWhile`). With this invariant no monotonicity argument about the
stack is needed.

### Not covered in Lean

`window_deque` and `hist_stack` are only model-checked in TLA+ (bounded). Their
all-input proofs, and a link between these models and the Python source (the
Lean and TLA+ code is a hand translation), are left open.
