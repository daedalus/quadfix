/-!
# Nearest strictly smaller element: `nearest_stack` is correct for all inputs

`acl.py` checks `nearest_stack` against `oracle_nearest` on a bounded-exhaustive
input set plus random inputs. Here the same claim is proved for every input,
together with the amortization bound the AIR analysis relies on (the inner
`while` loop pops at most `n` times in total).

Modelling choices:
* the input is a function `a : Nat → Int` read at indices `0 .. n-1`
  (only those indices are ever read);
* `none` stands for Python's `-1`;
* the stack is a `List Nat` whose head is the top (`stack[-1]`).

```python
def nearest_stack(a):
    stack = []
    result = []
    for i, x in enumerate(a):
        while stack and a[stack[-1]] >= x:
            stack.pop()
        result.append(stack[-1] if stack else -1)
        stack.append(i)
    return result
```
-/

namespace Quadfix.Nearest

/-! ## Specification -/

/-- The largest `j < i` with `a j < x`, scanning down from `i - 1`. -/
def findBelow (a : Nat → Int) (x : Int) : Nat → Option Nat
  | 0 => none
  | j + 1 => if a j < x then some j else findBelow a x j

/-- `oracle_nearest`: index of the nearest strictly smaller element to the left. -/
def spec (a : Nat → Int) (i : Nat) : Option Nat := findBelow a (a i) i

theorem findBelow_succ (a : Nat → Int) (x : Int) (j : Nat) :
    findBelow a x (j + 1) = if a j < x then some j else findBelow a x j := rfl

/-- `findBelow` returns nothing exactly when no earlier element is smaller. -/
theorem findBelow_none_iff (a : Nat → Int) (x : Int) :
    ∀ i, findBelow a x i = none ↔ ∀ m, m < i → ¬ a m < x
  | 0 => by
    constructor
    · intro _ m hm
      exact absurd hm (Nat.not_lt_zero m)
    · intro _
      rfl
  | i + 1 => by
    rw [findBelow_succ]
    by_cases h : a i < x
    · rw [if_pos h]
      constructor
      · intro hc
        cases hc
      · intro hall
        exact absurd h (hall i (Nat.lt_succ_self i))
    · rw [if_neg h, findBelow_none_iff a x i]
      constructor
      · intro hall m hm
        by_cases hmi : m < i
        · exact hall m hmi
        · have hmeq : m = i := by omega
          rw [hmeq]
          exact h
      · intro hall m hm
        exact hall m (Nat.lt_succ_of_lt hm)

/-- `findBelow` returns `j` exactly when `j` is the largest earlier index with a
smaller value: this is `max{ j < i : a j < x }` from `oracle_nearest`. -/
theorem findBelow_some_iff (a : Nat → Int) (x : Int) (j : Nat) :
    ∀ i, findBelow a x i = some j ↔
      (j < i ∧ a j < x ∧ ∀ m, j < m → m < i → ¬ a m < x)
  | 0 => by
    constructor
    · intro hc
      have hc' : (none : Option Nat) = some j := hc
      cases hc'
    · intro hj
      exact absurd hj.1 (Nat.not_lt_zero j)
  | i + 1 => by
    rw [findBelow_succ]
    by_cases h : a i < x
    · rw [if_pos h]
      constructor
      · intro hij
        have hij' : i = j := Option.some.inj hij
        subst hij'
        refine ⟨Nat.lt_succ_self i, h, ?_⟩
        intro m hm1 hm2
        omega
      · intro hj
        obtain ⟨hj1, _, hall⟩ := hj
        rcases Nat.lt_or_ge j i with hlt | hge
        · exact absurd h (hall i hlt (Nat.lt_succ_self i))
        · have hji : i = j := by omega
          rw [hji]
    · rw [if_neg h, findBelow_some_iff a x j i]
      constructor
      · intro hj
        obtain ⟨hj1, hj2, hall⟩ := hj
        refine ⟨Nat.lt_succ_of_lt hj1, hj2, ?_⟩
        intro m hm1 hm2
        by_cases hmi : m < i
        · exact hall m hm1 hmi
        · have hmeq : m = i := by omega
          rw [hmeq]
          exact h
      · intro hj
        obtain ⟨hj1, hj2, hall⟩ := hj
        have hji : j < i := by
          by_cases hji : j = i
          · rw [hji] at hj2
            exact absurd hj2 h
          · omega
        exact ⟨hji, hj2, fun m hm1 hm2 => hall m hm1 (Nat.lt_succ_of_lt hm2)⟩

/-! ## The monotonic-stack algorithm -/

/-- `while stack and a[stack[-1]] >= x: stack.pop()` -/
def popWhile (a : Nat → Int) (x : Int) : List Nat → List Nat
  | [] => []
  | j :: s => if a j < x then j :: s else popWhile a x s

theorem popWhile_cons (a : Nat → Int) (x : Int) (j : Nat) (s : List Nat) :
    popWhile a x (j :: s) = if a j < x then j :: s else popWhile a x s := rfl

/-- The `for` loop, from index `i` for `fuel` more elements, with stack `s`. -/
def loop (a : Nat → Int) : Nat → Nat → List Nat → List (Option Nat)
  | 0, _, _ => []
  | fuel + 1, i, s =>
    let p := popWhile a (a i) s
    p.head? :: loop a fuel (i + 1) (i :: p)

/-- `nearest_stack` on `a[0 .. n-1]`. -/
def nearestStack (a : Nat → Int) (n : Nat) : List (Option Nat) := loop a n 0 []

/-! ## Correctness -/

/-- Popping with a lower threshold after a higher one is the same as popping with
the lower one directly. -/
theorem popWhile_popWhile (a : Nat → Int) {x y : Int} (h : x ≤ y) :
    ∀ s, popWhile a x (popWhile a y s) = popWhile a x s
  | [] => rfl
  | j :: s => by
    by_cases hy : a j < y
    · rw [popWhile_cons a y j s, if_pos hy]
    · have hx : ¬ a j < x := by omega
      rw [popWhile_cons a y j s, if_neg hy, popWhile_popWhile a h s,
        popWhile_cons a x j s, if_neg hx]

/-- The loop invariant: before processing index `i`, the stack answers the
nearest-smaller query for *every* threshold `x`, not just `a i`. -/
def Inv (a : Nat → Int) (i : Nat) (s : List Nat) : Prop :=
  ∀ x, (popWhile a x s).head? = findBelow a x i

theorem inv_nil (a : Nat → Int) : Inv a 0 [] := fun _ => rfl

theorem inv_step (a : Nat → Int) (i : Nat) (s : List Nat) (hs : Inv a i s) :
    Inv a (i + 1) (i :: popWhile a (a i) s) := by
  intro x
  rw [popWhile_cons, findBelow_succ]
  by_cases hx : a i < x
  · rw [if_pos hx, if_pos hx] <;> rfl
  · have hle : x ≤ a i := by omega
    rw [if_neg hx, if_neg hx, popWhile_popWhile a hle s]
    exact hs x

theorem loop_spec (a : Nat → Int) :
    ∀ (fuel i : Nat) (s : List Nat), Inv a i s →
      loop a fuel i s = (List.range' i fuel).map (spec a)
  | 0, _, _, _ => rfl
  | fuel + 1, i, s, hs => by
    have hhead : (popWhile a (a i) s).head? = spec a i := hs (a i)
    have ih := loop_spec a fuel (i + 1) (i :: popWhile a (a i) s) (inv_step a i s hs)
    show (popWhile a (a i) s).head? :: loop a fuel (i + 1) (i :: popWhile a (a i) s)
        = spec a i :: (List.range' (i + 1) fuel).map (spec a)
    rw [hhead, ih]

/-- **`nearest_stack` equals `oracle_nearest` on every input.** -/
theorem nearestStack_correct (a : Nat → Int) (n : Nat) :
    nearestStack a n = (List.range' 0 n).map (spec a) :=
  loop_spec a n 0 [] (inv_nil a)

/-! ## Amortized cost -/

/-- Number of iterations of the inner `while` loop for threshold `x`. -/
def popCount (a : Nat → Int) (x : Int) : List Nat → Nat
  | [] => 0
  | j :: s => if a j < x then 0 else popCount a x s + 1

theorem popCount_add (a : Nat → Int) (x : Int) :
    ∀ s, popCount a x s + (popWhile a x s).length = s.length
  | [] => rfl
  | j :: s => by
    have ih := popCount_add a x s
    have e : popCount a x (j :: s) = if a j < x then 0 else popCount a x s + 1 := rfl
    rw [e, popWhile_cons]
    by_cases h : a j < x
    · rw [if_pos h, if_pos h]
      simp
    · rw [if_neg h, if_neg h]
      simp only [List.length_cons]
      omega

/-- Total inner-loop iterations over the run of `loop`. -/
def totalPops (a : Nat → Int) : Nat → Nat → List Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, i, s =>
    popCount a (a i) s + totalPops a fuel (i + 1) (i :: popWhile a (a i) s)

theorem totalPops_le (a : Nat → Int) :
    ∀ (fuel i : Nat) (s : List Nat), totalPops a fuel i s ≤ fuel + s.length
  | 0, _, _ => Nat.zero_le _
  | fuel + 1, i, s => by
    have h1 := popCount_add a (a i) s
    have h2 := totalPops_le a fuel (i + 1) (i :: popWhile a (a i) s)
    have e : totalPops a (fuel + 1) i s =
        popCount a (a i) s + totalPops a fuel (i + 1) (i :: popWhile a (a i) s) := rfl
    rw [e]
    simp only [List.length_cons] at h2
    omega

/-- **The AIR amortization rule for `nearest_stack`:** however the input looks,
the inner `while` loop runs at most `n` times in total, so the function is
`O(n)` although its loops are nested. -/
theorem nearestStack_pops_le (a : Nat → Int) (n : Nat) : totalPops a n 0 [] ≤ n := by
  have h := totalPops_le a n 0 []
  simpa using h

end Quadfix.Nearest
