/-!
# Prefix maximum: `pmax_running` is correct for all inputs

`library.toml` checks `pmax_running` against `oracle_prefix_max`
(`max(a[: i + 1])`) on a bounded-exhaustive input set plus random inputs. Here
the claim is proved for every input: the `i`-th output bounds `a 0 .. a i`
and is one of them, which is what `max` means.

Modelling choices:
* the input is a function `a : Nat → Int` read at indices `0 .. n-1`;
* `best = None` is `Option.none`.

```python
def pmax_running(a):
    best = None
    result = []
    for x in a:
        if best is None or x > best:
            best = x
        result.append(best)
    return result
```
-/

namespace Quadfix.PrefixMax

/-- One update of `best`. -/
def update (best : Option Int) (x : Int) : Int :=
  match best with
  | none => x
  | some b => if x > b then x else b

/-- The `for` loop from index `i` for `fuel` more elements. -/
def loop (a : Nat → Int) : Nat → Nat → Option Int → List Int
  | 0, _, _ => []
  | fuel + 1, i, best =>
    let b := update best (a i)
    b :: loop a fuel (i + 1) (some b)

/-- `pmax_running` on `a[0 .. n-1]`. -/
def pmaxRunning (a : Nat → Int) (n : Nat) : List Int := loop a n 0 none

/-- `v` is the maximum of `a 0 .. a i`: an upper bound that is attained. -/
def IsMax (a : Nat → Int) (i : Nat) (v : Int) : Prop :=
  (∀ j, j ≤ i → a j ≤ v) ∧ ∃ j, j ≤ i ∧ a j = v

/-- The state before index `i`: nothing seen at `i = 0`, else the maximum so far. -/
def Inv (a : Nat → Int) : Nat → Option Int → Prop
  | 0, best => best = none
  | i + 1, best => ∃ b, best = some b ∧ IsMax a i b

theorem update_isMax (a : Nat → Int) :
    ∀ (i : Nat) (best : Option Int), Inv a i best → IsMax a i (update best (a i))
  | 0, best, h => by
    have h' : best = none := h
    subst h'
    refine ⟨fun j hj => ?_, ⟨0, Nat.le_refl 0, rfl⟩⟩
    have hj0 : j = 0 := by omega
    subst hj0
    exact Int.le_refl _
  | i + 1, best, h => by
    obtain ⟨b, hb, hup, j0, hj0, hj0v⟩ := h
    subst hb
    show IsMax a (i + 1) (if a (i + 1) > b then a (i + 1) else b)
    by_cases hx : a (i + 1) > b
    · rw [if_pos hx]
      refine ⟨fun j hj => ?_, ⟨i + 1, Nat.le_refl _, rfl⟩⟩
      by_cases hji : j = i + 1
      · subst hji
        exact Int.le_refl _
      · have := hup j (by omega)
        omega
    · rw [if_neg hx]
      refine ⟨fun j hj => ?_, ⟨j0, by omega, hj0v⟩⟩
      by_cases hji : j = i + 1
      · subst hji
        omega
      · exact hup j (by omega)

theorem loop_spec (a : Nat → Int) :
    ∀ (fuel i : Nat) (best : Option Int), Inv a i best →
      ∀ m, m < fuel → ∃ v, (loop a fuel i best)[m]? = some v ∧ IsMax a (i + m) v
  | 0, _, _, _, m, hm => absurd hm (Nat.not_lt_zero m)
  | fuel + 1, i, best, h, m, hm => by
    have hb := update_isMax a i best h
    cases m with
    | zero =>
      refine ⟨update best (a i), ?_, hb⟩
      show (update best (a i) :: loop a fuel (i + 1) (some (update best (a i))))[0]? = _
      rw [List.getElem?_cons_zero]
    | succ m =>
      have hinv : Inv a (i + 1) (some (update best (a i))) := ⟨_, rfl, hb⟩
      obtain ⟨v, hv, hmax⟩ := loop_spec a fuel (i + 1) _ hinv m (by omega)
      refine ⟨v, ?_, ?_⟩
      · show (update best (a i) :: loop a fuel (i + 1) (some (update best (a i))))[m + 1]? = _
        rw [List.getElem?_cons_succ]
        exact hv
      have e : i + (m + 1) = i + 1 + m := by omega
      rw [e]
      exact hmax

theorem loop_length (a : Nat → Int) :
    ∀ (fuel i : Nat) (best : Option Int), (loop a fuel i best).length = fuel
  | 0, _, _ => rfl
  | fuel + 1, i, best => by
    show (loop a fuel (i + 1) _).length + 1 = fuel + 1
    rw [loop_length a fuel (i + 1)]

/-- **`pmax_running` equals `oracle_prefix_max` on every input:** one output per
element, and output `m` is the maximum of `a 0 .. a m`. -/
theorem pmaxRunning_correct (a : Nat → Int) (n : Nat) :
    (pmaxRunning a n).length = n ∧
      ∀ m, m < n → ∃ v, (pmaxRunning a n)[m]? = some v ∧ IsMax a m v := by
  refine ⟨loop_length a n 0 none, fun m hm => ?_⟩
  have h := loop_spec a n 0 none rfl m hm
  simpa using h

end Quadfix.PrefixMax
