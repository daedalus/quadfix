/-!
# Majority vote: `majority_boyer` is correct for all inputs

`library.toml` checks the Boyer–Moore vote against `oracle_majority_vote` (the
value occurring more than `len(a) // 2` times, else `None`) on a
bounded-exhaustive input set plus random inputs. Here the claim is proved for
every list.

Modelling choices: the elements are `Int` (so `==` is decidable equality);
`None` is `Option.none`. `x is candidate` adds nothing to `x == candidate` on
integers, so it is left out; it only matters for values unequal to themselves
(NaN), which are not modelled.

```python
def majority_boyer(a):
    candidate = None
    count = 0
    for x in a:
        if count == 0:
            candidate = x
            count = 1
        elif x is candidate or x == candidate:
            count += 1
        else:
            count -= 1
    hits = sum(1 for x in a if x is candidate or x == candidate)
    return candidate if hits > len(a) // 2 else None
```
-/

namespace Quadfix.Majority

/-- Occurrences of `w` in a list. -/
def cnt (w : Int) : List Int → Nat
  | [] => 0
  | x :: xs => (if x = w then 1 else 0) + cnt w xs

theorem cnt_append (w : Int) :
    ∀ (xs ys : List Int), cnt w (xs ++ ys) = cnt w xs + cnt w ys
  | [], ys => by simp [cnt]
  | x :: xs, ys => by
    show (if x = w then 1 else 0) + cnt w (xs ++ ys) = (if x = w then 1 else 0) + cnt w xs + cnt w ys
    rw [cnt_append w xs ys]
    omega

theorem cnt_single (w x : Int) : cnt w [x] = if x = w then 1 else 0 := by
  simp [cnt]

/-- `oracle_majority_vote`, as a predicate: `v` occurs more than `len // 2` times. -/
def IsMajority (xs : List Int) (v : Int) : Prop := cnt v xs > xs.length / 2

/-! ## The algorithm -/

/-- One vote: the state is `(candidate, count)`. -/
def vote (st : Option Int × Nat) (x : Int) : Option Int × Nat :=
  if st.2 = 0 then (some x, 1)
  else if st.1 = some x then (st.1, st.2 + 1)
  else (st.1, st.2 - 1)

/-- Pass 1 over the list. -/
def votes (xs : List Int) : Option Int × Nat := xs.foldl vote (none, 0)

/-- `majority_boyer`: pass 1, then the counting check. -/
def boyer (xs : List Int) : Option Int :=
  match (votes xs).1 with
  | none => none
  | some v => if cnt v xs > xs.length / 2 then some v else none

/-! ## Correctness -/

/-- The vote invariant over the scanned prefix `ps`: it splits into pairs of
distinct values plus `count` copies of the candidate. So a value other than the
candidate fills at most `len - count` of it, half of each pair, and the
candidate at most `len + count`. -/
def Inv (ps : List Int) (st : Option Int × Nat) : Prop :=
  (∀ w, (st.1 ≠ some w ∨ st.2 = 0) → 2 * cnt w ps + st.2 ≤ ps.length) ∧
  (∀ w, st.1 = some w → 2 * cnt w ps ≤ ps.length + st.2)

theorem inv_nil : Inv [] (none, 0) := by
  refine ⟨fun w _ => ?_, fun w h => ?_⟩
  · simp [cnt]
  · cases h

theorem inv_step (ps : List Int) (st : Option Int × Nat) (x : Int) (h : Inv ps st) :
    Inv (ps ++ [x]) (vote st x) := by
  obtain ⟨hA, hB⟩ := h
  obtain ⟨c, k⟩ := st
  simp only at hA hB
  unfold vote
  simp only
  by_cases hk : k = 0
  · -- a fresh candidate x with count 1
    rw [if_pos hk]
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · have hwx : x ≠ w := by
        intro e
        subst e
        simp at hw
      have := hA w (Or.inr hk)
      simp only [cnt_append, cnt_single, if_neg hwx, List.length_append, List.length_singleton]
      omega
    · have hwx : x = w := Option.some.inj hw
      subst hwx
      have := hA x (Or.inr hk)
      rw [cnt_append, cnt_single, if_pos rfl]
      simp only [List.length_append, List.length_singleton]
      omega
  · rw [if_neg hk]
    by_cases hc : c = some x
    · -- the candidate gains a vote
      rw [if_pos hc]
      refine ⟨fun w hw => ?_, fun w hw => ?_⟩
      · have hcw : c ≠ some w := by
          rcases hw with hw | hw
          · exact hw
          · omega
        have hwx : x ≠ w := by
          intro e
          subst e
          exact hcw hc
        have := hA w (Or.inl hcw)
        simp only [cnt_append, cnt_single, if_neg hwx, List.length_append, List.length_singleton]
        omega
      · have hwx : x = w := by
          rw [hc] at hw
          exact Option.some.inj hw
        subst hwx
        have := hB x hc
        rw [cnt_append, cnt_single, if_pos rfl]
        simp only [List.length_append, List.length_singleton]
        omega
    · -- x cancels one vote of the candidate
      rw [if_neg hc]
      refine ⟨fun w hw => ?_, fun w hw => ?_⟩
      · rcases hw with hw | hw
        · have := hA w (Or.inl hw)
          simp only [cnt_append, cnt_single, List.length_append, List.length_singleton]
          split <;> omega
        · -- count drops to 0: w is the old candidate, and x differs from it
          by_cases hcw : c = some w
          · have hwx : x ≠ w := by
              intro e
              subst e
              exact hc hcw
            have := hB w hcw
            simp only [cnt_append, cnt_single, if_neg hwx, List.length_append,
              List.length_singleton]
            omega
          · have := hA w (Or.inl hcw)
            simp only [cnt_append, cnt_single, List.length_append, List.length_singleton]
            split <;> omega
      · have hwx : x ≠ w := by
          intro e
          subst e
          exact hc hw
        have := hB w hw
        simp only [cnt_append, cnt_single, if_neg hwx, List.length_append, List.length_singleton]
        omega

theorem inv_foldl :
    ∀ (xs ps : List Int) (st : Option Int × Nat), Inv ps st →
      Inv (ps ++ xs) (xs.foldl vote st)
  | [], ps, st, h => by simpa using h
  | x :: xs, ps, st, h => by
    have := inv_foldl xs (ps ++ [x]) (vote st x) (inv_step ps st x h)
    simpa using this

/-- After pass 1, a majority value is the candidate. -/
theorem majority_is_candidate (xs : List Int) (v : Int) (hv : IsMajority xs v) :
    (votes xs).1 = some v := by
  have h := inv_foldl xs [] (none, 0) inv_nil
  simp only [List.nil_append] at h
  obtain ⟨hA, _⟩ := h
  unfold IsMajority at hv
  by_cases hc : (votes xs).1 = some v
  · exact hc
  · have := hA v (Or.inl hc)
    unfold votes at hc
    omega

/-- **`majority_boyer` equals `oracle_majority_vote` on every list:** it returns
`v` exactly when `v` occurs more than `len // 2` times. -/
theorem boyer_correct (xs : List Int) (v : Int) : boyer xs = some v ↔ IsMajority xs v := by
  constructor
  · intro h
    unfold boyer at h
    split at h
    · cases h
    · rename_i w _
      by_cases hw : cnt w xs > xs.length / 2
      · rw [if_pos hw] at h
        have e : w = v := Option.some.inj h
        subst e
        exact hw
      · rw [if_neg hw] at h
        cases h
  · intro hv
    have hc := majority_is_candidate xs v hv
    unfold boyer
    rw [hc]
    show (if cnt v xs > xs.length / 2 then some v else none) = some v
    rw [if_pos (show cnt v xs > xs.length / 2 from hv)]

/-- With no majority value, `majority_boyer` returns `None`. -/
theorem boyer_none (xs : List Int) (h : ∀ v, ¬ IsMajority xs v) : boyer xs = none := by
  cases hb : boyer xs with
  | none => rfl
  | some v => exact absurd ((boyer_correct xs v).mp hb) (h v)

end Quadfix.Majority
