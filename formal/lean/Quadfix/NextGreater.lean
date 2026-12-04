/-!
# Next greater element: `nge_stack` is correct for all inputs

The mirror image of `Nearest.lean`: the stack is built from the right, and it
keeps the elements strictly greater than the threshold. `library.toml` checks
`nge_stack` on a bounded-exhaustive input set plus random inputs; here the
claim is proved for every input, with the amortization bound.

Modelling choices:
* the input is a function `a : Nat → Int` read at indices `0 .. n-1`;
* the answer is the index `j` (Python returns `a[j]`), and `none` stands for
  Python's `-1`;
* the stack is a `List Nat` whose head is the top (`stack[-1]`).

```python
def nge_stack(a):
    out = [-1] * len(a)
    stack = []
    for i in range(len(a) - 1, -1, -1):
        while stack and a[stack[-1]] <= a[i]:
            stack.pop()
        if stack:
            out[i] = a[stack[-1]]
        stack.append(i)
    return out
```
-/

namespace Quadfix.NextGreater

/-! ## Specification -/

/-- The smallest `m` in `j .. j+fuel-1` with `x < a m`, scanning up from `j`. -/
def findUp (a : Nat → Int) (x : Int) : Nat → Nat → Option Nat
  | _, 0 => none
  | j, fuel + 1 => if x < a j then some j else findUp a x (j + 1) fuel

/-- `oracle_next_greater_element` (as an index): the smallest `j > i`, `j < n`,
with `a i < a j`. -/
def spec (a : Nat → Int) (n i : Nat) : Option Nat := findUp a (a i) (i + 1) (n - (i + 1))

theorem findUp_succ (a : Nat → Int) (x : Int) (j fuel : Nat) :
    findUp a x j (fuel + 1) = if x < a j then some j else findUp a x (j + 1) fuel := rfl

/-- `findUp` returns `m` exactly when `m` is the first index in range with a
greater value. -/
theorem findUp_some_iff (a : Nat → Int) (x : Int) (m : Nat) :
    ∀ fuel j, findUp a x j fuel = some m ↔
      (j ≤ m ∧ m < j + fuel ∧ x < a m ∧ ∀ q, j ≤ q → q < m → ¬ x < a q)
  | 0, j => by
    constructor
    · intro hc
      have hc' : (none : Option Nat) = some m := hc
      cases hc'
    · intro h
      omega
  | fuel + 1, j => by
    rw [findUp_succ]
    by_cases h : x < a j
    · rw [if_pos h]
      constructor
      · intro hjm
        have hjm' : j = m := Option.some.inj hjm
        subst hjm'
        refine ⟨Nat.le_refl j, by omega, h, ?_⟩
        intro q hq1 hq2
        omega
      · intro hm
        obtain ⟨hm1, _, _, hall⟩ := hm
        rcases Nat.lt_or_ge j m with hlt | hge
        · exact absurd h (hall j (Nat.le_refl j) hlt)
        · have hjm : j = m := by omega
          rw [hjm]
    · rw [if_neg h, findUp_some_iff a x m fuel (j + 1)]
      constructor
      · intro hm
        obtain ⟨hm1, hm2, hm3, hall⟩ := hm
        refine ⟨by omega, by omega, hm3, ?_⟩
        intro q hq1 hq2
        by_cases hqj : q = j
        · rw [hqj]
          exact h
        · exact hall q (by omega) hq2
      · intro hm
        obtain ⟨hm1, hm2, hm3, hall⟩ := hm
        have hjm : j ≠ m := by
          intro hjm
          rw [hjm] at h
          exact h hm3
        exact ⟨by omega, by omega, hm3, fun q hq1 hq2 => hall q (by omega) hq2⟩

/-- `findUp` returns nothing exactly when no index in range has a greater value. -/
theorem findUp_none_iff (a : Nat → Int) (x : Int) :
    ∀ fuel j, findUp a x j fuel = none ↔ ∀ q, j ≤ q → q < j + fuel → ¬ x < a q
  | 0, j => by
    constructor
    · intro _ q hq1 hq2
      omega
    · intro _
      rfl
  | fuel + 1, j => by
    rw [findUp_succ]
    by_cases h : x < a j
    · rw [if_pos h]
      constructor
      · intro hc
        cases hc
      · intro hall
        exact absurd h (hall j (Nat.le_refl j) (by omega))
    · rw [if_neg h, findUp_none_iff a x fuel (j + 1)]
      constructor
      · intro hall q hq1 hq2
        by_cases hqj : q = j
        · rw [hqj]
          exact h
        · exact hall q (by omega) (by omega)
      · intro hall q hq1 hq2
        exact hall q (by omega) (by omega)

/-! ## The monotonic-stack algorithm -/

/-- `while stack and a[stack[-1]] <= x: stack.pop()` -/
def popWhile (a : Nat → Int) (x : Int) : List Nat → List Nat
  | [] => []
  | j :: s => if x < a j then j :: s else popWhile a x s

theorem popWhile_cons (a : Nat → Int) (x : Int) (j : Nat) (s : List Nat) :
    popWhile a x (j :: s) = if x < a j then j :: s else popWhile a x s := rfl

/-- The `for` loop over indices `k-1, k-2, .., 0` with stack `s`; the answers
come out in index order. -/
def loop (a : Nat → Int) : Nat → List Nat → List (Option Nat)
  | 0, _ => []
  | k + 1, s =>
    let p := popWhile a (a k) s
    loop a k (k :: p) ++ [p.head?]

/-- `nge_stack` on `a[0 .. n-1]`. -/
def ngeStack (a : Nat → Int) (n : Nat) : List (Option Nat) := loop a n []

/-! ## Correctness -/

/-- Popping with a higher threshold after a lower one is the same as popping with
the higher one directly. -/
theorem popWhile_popWhile (a : Nat → Int) {x y : Int} (h : y ≤ x) :
    ∀ s, popWhile a x (popWhile a y s) = popWhile a x s
  | [] => rfl
  | j :: s => by
    by_cases hy : y < a j
    · rw [popWhile_cons a y j s, if_pos hy]
    · have hx : ¬ x < a j := by omega
      rw [popWhile_cons a y j s, if_neg hy, popWhile_popWhile a h s,
        popWhile_cons a x j s, if_neg hx]

/-- The loop invariant: once indices `i .. n-1` are processed, the stack answers
the next-greater query from `i` for *every* threshold `x`. -/
def Inv (a : Nat → Int) (n i : Nat) (s : List Nat) : Prop :=
  ∀ x, (popWhile a x s).head? = findUp a x i (n - i)

theorem inv_start (a : Nat → Int) (n : Nat) : Inv a n n [] := by
  intro x
  rw [Nat.sub_self]
  rfl

theorem inv_step (a : Nat → Int) (n k : Nat) (hk : k < n) (s : List Nat)
    (hs : Inv a n (k + 1) s) : Inv a n k (k :: popWhile a (a k) s) := by
  intro x
  have e : n - k = (n - (k + 1)) + 1 := by omega
  rw [popWhile_cons, e, findUp_succ]
  by_cases hx : x < a k
  · rw [if_pos hx, if_pos hx] <;> rfl
  · have hle : a k ≤ x := by omega
    rw [if_neg hx, if_neg hx, popWhile_popWhile a hle s]
    exact hs x

theorem loop_spec (a : Nat → Int) (n : Nat) :
    ∀ (k : Nat) (s : List Nat), k ≤ n → Inv a n k s →
      loop a k s = (List.range k).map (spec a n)
  | 0, _, _, _ => rfl
  | k + 1, s, hk, hs => by
    have hhead : (popWhile a (a k) s).head? = spec a n k := hs (a k)
    have ih := loop_spec a n k (k :: popWhile a (a k) s) (by omega)
      (inv_step a n k (by omega) s hs)
    show loop a k (k :: popWhile a (a k) s) ++ [(popWhile a (a k) s).head?]
        = (List.range (k + 1)).map (spec a n)
    rw [List.range_succ, List.map_append, ih, hhead]
    rfl

/-- **`nge_stack` equals `oracle_next_greater_element` on every input.** -/
theorem ngeStack_correct (a : Nat → Int) (n : Nat) :
    ngeStack a n = (List.range n).map (spec a n) :=
  loop_spec a n n [] (Nat.le_refl n) (inv_start a n)

/-! ## Amortized cost -/

/-- Number of iterations of the inner `while` loop for threshold `x`. -/
def popCount (a : Nat → Int) (x : Int) : List Nat → Nat
  | [] => 0
  | j :: s => if x < a j then 0 else popCount a x s + 1

theorem popCount_add (a : Nat → Int) (x : Int) :
    ∀ s, popCount a x s + (popWhile a x s).length = s.length
  | [] => rfl
  | j :: s => by
    have ih := popCount_add a x s
    have e : popCount a x (j :: s) = if x < a j then 0 else popCount a x s + 1 := rfl
    rw [e, popWhile_cons]
    by_cases h : x < a j
    · rw [if_pos h, if_pos h]
      simp
    · rw [if_neg h, if_neg h]
      simp only [List.length_cons]
      omega

/-- Total inner-loop iterations over the run of `loop`. -/
def totalPops (a : Nat → Int) : Nat → List Nat → Nat
  | 0, _ => 0
  | k + 1, s => popCount a (a k) s + totalPops a k (k :: popWhile a (a k) s)

theorem totalPops_le (a : Nat → Int) :
    ∀ (k : Nat) (s : List Nat), totalPops a k s ≤ k + s.length
  | 0, _ => Nat.zero_le _
  | k + 1, s => by
    have h1 := popCount_add a (a k) s
    have h2 := totalPops_le a k (k :: popWhile a (a k) s)
    have e : totalPops a (k + 1) s =
        popCount a (a k) s + totalPops a k (k :: popWhile a (a k) s) := rfl
    rw [e]
    simp only [List.length_cons] at h2
    omega

/-- **Amortization for `nge_stack`:** the inner `while` loop runs at most `n`
times in total. -/
theorem ngeStack_pops_le (a : Nat → Int) (n : Nat) : totalPops a n [] ≤ n := by
  have h := totalPops_le a n []
  simpa using h

end Quadfix.NextGreater
