/-!
# Kronecker: `matmul_kronecker` reads every cell back from its packed row

`library.toml`'s `matmul_kronecker` packs each row of `B` into one integer with
`s`-bit signed slots and reads row `i` of `C` off `sum_j A[i][j] * packed[j]`:

```python
packed = [sum(v << (s * k) for k, v in enumerate(row)) for row in B]
acc = sum(a * p for a, p in zip(row, packed) if a)
for _ in range(n):
    v = acc & mask                 # acc mod 2^s
    if v >= half: v -= 1 << s      # the signed slot
    out.append(v); acc = (acc - v) >> s
```

The `MatrixMultiplyKronecker` TLA+ model checks this on bounded inputs. Here,
for every slot width `s` and every integer row:

* `pack_add`, `pack_smul`: packing is linear, so `acc` is the packed row of `C`
  (`sum_j A[i][j] * B[j]`, cell by cell).
* `unpack_pack`: peeling `n` signed slots off a packed row of `n` cells gives
  the cells back whenever each lies in `[-2^(s-1), 2^(s-1))`, the bound the
  library's width rule guarantees. The decoy's slot one bit short breaks it.

Modelling choices: `acc & mask` is `acc % 2^s` (Python's `&` with a positive
mask on an `int`) and `>> s` is exact division here (the low slot was taken
off first). The width rule's bound on `|C[i][j]|` is checked in TLA+ only.
-/
namespace Quadfix.Kronecker

/-- `sum(v << (s * k) for k, v in enumerate(row))`, base `b = 2^s`. -/
def pack (b : Int) : List Int → Int
  | [] => 0
  | c :: cs => c + b * pack b cs

/-- The signed low slot: `v = acc & mask; if v >= half: v -= 1 << s`. -/
def low (s : Nat) (acc : Int) : Int :=
  if acc % 2 ^ s ≥ 2 ^ (s - 1) then acc % 2 ^ s - 2 ^ s else acc % 2 ^ s

/-- `n` slots peeled off `acc`, lowest first. -/
def unpack (s : Nat) : Nat → Int → List Int
  | 0, _ => []
  | n + 1, acc => low s acc :: unpack s n ((acc - low s acc) / 2 ^ s)

theorem pack_add (b : Int) :
    ∀ xs ys : List Int, xs.length = ys.length →
      pack b (List.zipWith (· + ·) xs ys) = pack b xs + pack b ys
  | [], [], _ => by simp [pack]
  | x :: xs, y :: ys, h => by
    simp only [List.zipWith, pack, pack_add b xs ys (by simpa using h), Int.mul_add]
    omega

theorem pack_smul (b a : Int) : ∀ xs : List Int, pack b (xs.map (a * ·)) = a * pack b xs
  | [] => by simp [pack]
  | x :: xs => by
    simp only [List.map, pack, pack_smul b a xs, Int.mul_add]
    rw [Int.mul_left_comm]

/-- One slot: a cell inside the signed bound comes back, and the rest is exact. -/
theorem low_peel (s : Nat) (hs : 0 < s) (v rest : Int)
    (hv : -2 ^ (s - 1) ≤ v ∧ v < 2 ^ (s - 1)) :
    low s (v + 2 ^ s * rest) = v ∧ (v + 2 ^ s * rest - low s (v + 2 ^ s * rest)) / 2 ^ s = rest := by
  have hb : (2 : Int) ^ s = 2 * 2 ^ (s - 1) := by
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    simp [Int.pow_succ, Int.mul_comm]
  have hh : (0 : Int) < 2 ^ (s - 1) := by
    have := Nat.pos_pow_of_pos (s - 1) (by decide : 0 < 2)
    have h : ((2 ^ (s - 1) : Nat) : Int) = (2 : Int) ^ (s - 1) := Int.natCast_pow 2 (s - 1)
    omega
  have hmod : (v + 2 ^ s * rest) % 2 ^ s = v % 2 ^ s := Int.add_mul_emod_self_left v (2 ^ s) rest
  have hlow : low s (v + 2 ^ s * rest) = v := by
    unfold low
    rw [hmod]
    by_cases hneg : v < 0
    · have h1 : (v + 2 ^ s) % 2 ^ s = v % 2 ^ s := Int.add_emod_self
      have h2 : (v + 2 ^ s) % 2 ^ s = v + 2 ^ s := Int.emod_eq_of_lt (by omega) (by omega)
      have hv' : v % 2 ^ s = v + 2 ^ s := by omega
      rw [hv']
      split <;> omega
    · have hv' : v % 2 ^ s = v := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hv']
      split <;> omega
  refine ⟨hlow, ?_⟩
  rw [hlow, show v + 2 ^ s * rest - v = 2 ^ s * rest by omega]
  exact Int.mul_ediv_cancel_left rest (by omega)

theorem unpack_pack (s : Nat) (hs : 0 < s) :
    ∀ cs : List Int, (∀ c ∈ cs, -2 ^ (s - 1) ≤ c ∧ c < 2 ^ (s - 1)) →
      unpack s cs.length (pack (2 ^ s) cs) = cs
  | [], _ => rfl
  | c :: cs, h => by
    have ⟨hl, hr⟩ := low_peel s hs c (pack (2 ^ s) cs) (h c (List.mem_cons_self _ _))
    rw [hl] at hr
    simp only [List.length_cons, unpack, pack, hl, hr]
    rw [unpack_pack s hs cs (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- The decoy's width: `s = 1` for `[[-1]] * [[-1]]` (cell `1`) reads back `-1`. -/
theorem decoy_slot_short : unpack 1 1 (pack (2 ^ 1) [1]) = [-1] := by decide

end Quadfix.Kronecker
