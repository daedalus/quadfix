# PAPER_NOTES.md — the Cook–Mertz paper in quadfix

James Cook and Ian Mertz, *Tree Evaluation Is in Space O(log n · log log n)*,
STOC '24 (doi 10.1145/3618260.3649664). What the repo carries from the paper,
and what it deliberately does not.

## The mapping

| paper concept | quadfix artifact |
|---|---|
| TreeEval definition (§1.1) | spec `tree_eval` + `oracle_tree_eval` (`specs.py`); `samples/treeval.py` is the recursion that re-checks both children, the surface quadfix rewrites |
| The Ω(h·log k) intuition made O(n²) | `tree_eval_recheck` (each child called twice per node, `4^h = n²` for n leaves) |
| The bottom-up evaluation | `tree_eval_bottom_up`, one array pass, O(n) |
| Lemma 7 (−Σⱼ ∏ᵢ(ωʲτᵢ + xᵢ) = ∏ᵢ xᵢ) | spec `clean_product_roots` + `clean_product_roots` / `clean_product_direct` impls, `nosign` and `short` decoys; TLA+ `CleanProductRoots` at P = 5 |
| Lemma 8 (−Σⱼ p(ωʲτ + x) = p(x)) | spec `clean_interpolation_sum`; TLA+ `CleanInterpolationSum` at P = 5 |
| Lemma 9 (the per-node register program) | TLA+ `RegisterTreeEval`: scale → children → evaluate → undo → unscale on a height-1 node over GF(5), junk restored at every boundary |
| Lemma 10 (the rescaled loop, no child inverse) | TLA+ `CleanInterpSubfield` over GF(3) ⊆ GF(9); Lean `RootsOfUnity` runs the same program over GF(25) |
| Definition 6 + Proposition 12 (catalytic / amortized branching programs) | TLA+ `CatalyticBP`: AND by the Ben-Or/Cleve clean register program, two sources sharing the layers |
| CEGIS lineage (§1.2, Buhrman et al.) | `cegis.py`, TLA+ `Cegis`, Lean `Quadfix/Cegis.lean` |

## Why Lemma 10 is not a library problem

A Python spec for the rescaled interpolation over F ⊆ K would *compute the same
function* as `clean_interpolation_sum` (both oracles are Horner's `p(x)` mod P),
so `identify()` could never tell them apart and
`test_regression_no_two_specs_compute_the_same_function` would fail. The
subfield structure lives in the *mechanism*, not the input-output behavior;
the TLA+ and Lean artifacts carry it instead. A table-function version
(`f: F² → F` via Fermat indicators, Lemma 10's general form) would be a distinct
function, but its cost is pinned to `|K| · |F|² ~ p⁴` with prime-square
quantization: no smooth growth curve, so it cannot be measured as ~n² vs ~n.
Lemma 10's guard `a(|F|−1) < |K|−1` appears as the small-field decoy story
(the `no_rescale` and `short` modes in `CleanInterpSubfield`).

## The Lemma 10 constants

The paper's five-line program (its line 2) is `R ← (ω⁻ʲ − 1)⁻¹ · R`. The
STOC PDF's text layer mangles the formula; the constants below are derived
from the paper's own invariant `R = ωʲ⁻¹(g−x) + x` at the start of iteration
j, which forces the combined effect of lines 2–4 to be `R ← ω·R + (1−ω)·x`:
any `(A, B)` with `B·A = ω` and `B·(A+1) = 1` works, and the unique solution
is `A = ω/(1−ω)`, `B = 1−ω`. `A` as printed would also divide by zero at
`j = |K|−1` (`ω^{−(|K|−1)} = 1`); the constant form has no singularity. The
TLA+ model derives `A` and `B` from `ω` by field arithmetic and checks the
invariant; TLC passing over every GF(9) case is the evidence the derivation
matches the paper's intent.

## What the repo does not carry

The asymptotic content — the space analysis (Theorems 1, 4–9), the field-size
choices (`K = F₂^⌈log(2^⌈log k⌉+2)⌉`), the uniformity bookkeeping, the KRW
consequences (Theorem 2) and the catalytic branching program sizes
(Theorem 3) — is mathematics about asymptotics, not executable behavior at
fixed finite size, and quadfix only rewrites what it can verify at fixed
size. The finite instances above are chosen exactly at the paper's smallest
admissible parameters (degree < P−1, t < P−1, the guard `a(|F|−1) < |K|−1`),
the same way `TreeEval.tla` fixed k = 2, h = 2.
