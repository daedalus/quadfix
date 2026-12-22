/-!
# Roots of unity: the Cook–Mertz clean-computation identities at P = 5

`library.toml` checks `clean_product_roots` (Lemma 7) against its oracle on a
bounded-exhaustive input set plus random inputs, and the `CleanInterpolationSum`,
`RegisterTreeEval` and `CleanInterpSubfield` TLA+ models check Lemma 8 and the
Lemma 10 register program at P = 5 and GF(9). Here the same identities are
checked by kernel evaluation for every case at P = 5 with the primitive root `2`:

* Lemma 7 (two factors): `-∑ⱼ (ωʲ·τ₁ + x₁)·(ωʲ·τ₂ + x₂) = x₁·x₂` — every one of
  the `5^4 = 625` `(x₁, x₂, τ₁, τ₂)` below 5.
* Lemma 8 (degree ≤ 2): `-∑ⱼ p(ωʲ·τ + x) = p(x)` — every one of the
  `5^5 = 3125` `(c₀, c₁, c₂, x, τ)` below 5.
* Lemma 10 (the rescaled register program over GF(25) = GF(5)(t), `t² = 2`):
  after the `|K| - 1 = 24` iterations the junk register is
  restored and the total is `p(x)` — every `(c₀, c₁, x, τ)` with `c₀, c₁` in
  `{0, 1}`, `x` below 5 and `τ` below 25 (`500` cases).

The sums run over `j = 1..4`, the powers of `2` in `GF(5)×`. The general
statement over any prime needs mathlib (`ZMod`, `Finset.sum` machinery), which
this project does not depend on; the kernel-checked instances mirror the TLA+
models' P = 5 / GF(9) instances.
-/
namespace Quadfix.RootsOfUnity

/-- Addition mod 5. -/
def add5 (a b : Nat) : Nat := (a + b) % 5

/-- Multiplication mod 5. -/
def mul5 (a b : Nat) : Nat := (a * b) % 5

/-- `b ^ e` mod 5, one `mul5` per step. -/
def pow5 : Nat → Nat → Nat
  | b, 0 => 1
  | b, e + 1 => mul5 b (pow5 b e)

/-- `(a - b) mod 5` for `a b < 5` (negation-safe: `5 - b` never underflows). -/
def sub5 (a b : Nat) : Nat := (a + 5 - b) % 5

/-- Lemma 7's root-sum for two factors: `-∑ⱼ (ωʲ·τ₁ + x₁)·(ωʲ·τ₂ + x₂)`. -/
def rootSum2 (x1 x2 tau1 tau2 : Nat) : Nat :=
  sub5 0 (List.range 4 |>.foldl
    (fun acc j =>
      add5 acc (mul5 (add5 (mul5 (pow5 2 (j + 1)) tau1) x1)
                     (add5 (mul5 (pow5 2 (j + 1)) tau2) x2)))
    0)

/-- Lemma 7 for two factors at P = 5, every case kernel-checked. -/
theorem clean_product_roots_p5 :
    (List.range 625).all (fun i =>
      rootSum2 (i % 5) ((i / 5) % 5) ((i / 25) % 5) ((i / 125) % 5)
        == mul5 (i % 5) ((i / 5) % 5)) = true := by
  decide +kernel

/-- `c0 + c1·y + c2·y²` mod 5. -/
def poly5 (c0 c1 c2 y : Nat) : Nat :=
  add5 c0 (add5 (mul5 c1 y) (mul5 c2 (mul5 y y)))

/-- Lemma 8's root-sum: `-∑ⱼ p(ωʲ·τ + x)`. -/
def rootSumP (c0 c1 c2 x tau : Nat) : Nat :=
  sub5 0 (List.range 4 |>.foldl
    (fun acc j => add5 acc (poly5 c0 c1 c2 (add5 (mul5 (pow5 2 (j + 1)) tau) x)))
    0)

/-- Lemma 8 for degree ≤ 2 at P = 5, every case kernel-checked. -/
theorem clean_interpolation_sum_p5 :
    (List.range 3125).all (fun i =>
      rootSumP (i % 5) ((i / 5) % 5) ((i / 25) % 5) ((i / 125) % 5) ((i / 625) % 5)
        == poly5 (i % 5) ((i / 5) % 5) ((i / 25) % 5) ((i / 125) % 5)) = true := by
  decide +kernel

/-- GF(25) = GF(5)(t) with `t² = 2`; an element `a + b·t` is encoded `a + 5·b`. -/
def addK (u v : Nat) : Nat :=
  (((u % 5) + (v % 5)) % 5) + (5 * (((u / 5) + (v / 5)) % 5))

def negK (u : Nat) : Nat :=
  ((5 - (u % 5)) % 5) + (5 * ((5 - (u / 5)) % 5))

def subK (u v : Nat) : Nat := addK u (negK v)

def mulK (u v : Nat) : Nat :=
  (((u % 5) * (v % 5) + 2 * ((u / 5) * (v / 5))) % 5)
    + (5 * (((u % 5) * (v / 5) + (v % 5) * (u / 5)) % 5))

/-- The primitive root `ω = 2 + t` of GF(25)× (order `|K| - 1 = 24`). -/
def omegaK : Nat := 7

/-- `1 - ω = 4 + 4t`. -/
def oneMinusOmegaK : Nat := 24

/-- `A = ω / (1 - ω) = 4t`, so `A · (1 - ω) = ω`. -/
def rescaleAK : Nat := 20

/-- One iteration of the Lemma 10 program on the register: rescale by `A`,
add `x`, rescale by `1 - ω`; the register ends at `ω·r + (1 - ω)·x`. -/
def stepK (x r : Nat) : Nat :=
  mulK oneMinusOmegaK (addK x (mulK rescaleAK r))

/-- The full rescaled program on junk `tau`: after the `|K| - 1 = 24`
iterations the register is the restored junk and the total is `c0 + c1·x`.
Returns whether both hold. -/
def subfieldProgram (c0 c1 x tau : Nat) : Bool :=
  let walk : Nat × Nat := (List.range 24).foldl
    (fun acc _ =>
      let r := stepK x acc.1
      (r, subK acc.2 (addK c0 (mulK c1 r))))
    (tau, 0)
  walk.1 == tau && walk.2 == ((c0 + c1 * x) % 5)

/-- Lemma 10's program over GF(25), kernel-checked: junk restored, `p(x)` out. -/
theorem clean_subfield_program_p5 :
    (List.range 500).all (fun i =>
      subfieldProgram (i % 2) ((i / 2) % 2) ((i / 4) % 5) ((i / 20) % 25)) = true := by
  decide +kernel

end Quadfix.RootsOfUnity
