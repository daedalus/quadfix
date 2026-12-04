/-!
# Duplicate detection: the guarded hash-set rewrite is exact

`acl.py` replaces the pairwise scan `dup_pairs` with `dup_guarded`, and its
README lists the assumptions that rewrite needs. This file states those
assumptions as hypotheses and proves that, under them, `dup_guarded` returns
the same answer as the pairwise specification for every list.

```python
def dup_guarded(a):
    seen = set()
    try:
        for x in a:
            if x != x:          # NaN-like: equal to nothing, skip it
                continue
            if x in seen:       # hashes x: TypeError if unhashable
                return True
            seen.add(x)
        return False
    except TypeError:
        return dup_pairs(a)     # the exact pairwise scan
```

Modelling choices:
* `eqv x y` is Python's `x == y`; `x != x` is `!(eqv x x)`.
* The hash set is modelled by what membership means when hashing agrees with
  `==` (README assumption 1): `x in seen` holds when some `s` in `seen` has
  `s == x`. So `seen` is a list here; only its meaning is modelled, not its cost.
* `hashable x = false` means hashing `x` raises `TypeError`; the scan then
  returns `none` and the pairwise fallback runs. `==` is assumed to have no side
  effects (README assumption 3), so restarting from scratch is harmless.

Assumptions (`Lawful`), which the scan needs and the pairwise spec does not:
* `symm`: `==` is symmetric;
* `isolated`: a value that is not equal to itself (NaN-like) is equal to
  nothing (README assumption 2, read as "`==` is reflexive except on values
  that compare unequal to everything").
No transitivity is needed: `seen` keeps one representative per value found, and
the proof never compares two elements of `seen` with each other.
-/

namespace Quadfix.Duplicate

/-- `any` over a list, defined here so the proofs depend on nothing in the
library beyond the definition. -/
def anyB {β : Type} (p : β → Bool) : List β → Bool
  | [] => false
  | x :: xs => p x || anyB p xs

theorem anyB_cons {β : Type} (p : β → Bool) (x : β) (xs : List β) :
    anyB p (x :: xs) = (p x || anyB p xs) := rfl

private theorem or4 (a b c d : Bool) :
    ((a || b) || (c || d)) = ((a || c) || (b || d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem ite_or (s a b d : Bool) :
    (if s = true then true else ((a || b) || d)) = ((s || b) || (a || d)) := by
  cases s <;> cases a <;> cases b <;> cases d <;> rfl

private theorem or_drop (b d : Bool) : (b || d) = ((false || b) || (false || d)) := by
  cases b <;> cases d <;> rfl

theorem anyB_or {β : Type} (f g : β → Bool) :
    ∀ l, anyB (fun y => f y || g y) l = (anyB f l || anyB g l)
  | [] => rfl
  | x :: xs => by
    show ((f x || g x) || anyB (fun y => f y || g y) xs)
        = ((f x || anyB f xs) || (g x || anyB g xs))
    rw [anyB_or f g xs]
    exact or4 _ _ _ _

theorem anyB_of_forall_false {β : Type} (p : β → Bool) (hp : ∀ y, p y = false) :
    ∀ l, anyB p l = false
  | [] => rfl
  | x :: xs => by
    rw [anyB_cons, hp x, anyB_of_forall_false p hp xs] <;> rfl

/-- The assumptions under which the rewrite is exact. -/
structure Lawful {α : Type} (eqv : α → α → Bool) : Prop where
  symm : ∀ x y, eqv x y = eqv y x
  isolated : ∀ x y, eqv x x = false → eqv x y = false

variable {α : Type} (eqv : α → α → Bool)

/-- The specification `oracle_duplicate` / `dup_pairs`: is there a pair `i < j`
with `a[i] == a[j]`? -/
def dupPairs : List α → Bool
  | [] => false
  | x :: xs => anyB (fun y => eqv x y) xs || dupPairs xs

/-- The set-based loop of `dup_guarded`, assuming every element is hashable. -/
def scan : List α → List α → Bool
  | _, [] => false
  | seen, x :: xs =>
    if eqv x x = true then
      (if anyB (fun s => eqv s x) seen = true then true else scan (x :: seen) xs)
    else scan seen xs

theorem scan_cons (seen : List α) (x : α) (xs : List α) :
    scan eqv seen (x :: xs) =
      (if eqv x x = true then
        (if anyB (fun s => eqv s x) seen = true then true else scan eqv (x :: seen) xs)
      else scan eqv seen xs) := rfl

/-- What the scan computes from any starting set: a later element equal to
something already seen, or a duplicate pair among the remaining elements. -/
theorem scan_eq (h : Lawful eqv) :
    ∀ (l seen : List α),
      scan eqv seen l =
        (anyB (fun y => anyB (fun s => eqv s y) seen) l || dupPairs eqv l)
  | [], _ => rfl
  | x :: xs, seen => by
    have ih1 := scan_eq h xs (x :: seen)
    have ih2 := scan_eq h xs seen
    have hsplit : anyB (fun y => anyB (fun s => eqv s y) (x :: seen)) xs
        = (anyB (fun y => eqv x y) xs || anyB (fun y => anyB (fun s => eqv s y) seen) xs) :=
      anyB_or (fun y => eqv x y) (fun y => anyB (fun s => eqv s y) seen) xs
    show scan eqv seen (x :: xs) =
      ((anyB (fun s => eqv s x) seen || anyB (fun y => anyB (fun s => eqv s y) seen) xs)
        || (anyB (fun y => eqv x y) xs || dupPairs eqv xs))
    rw [scan_cons]
    by_cases hx : eqv x x = true
    · rw [if_pos hx, ih1, hsplit] <;> exact ite_or _ _ _ _
    · have hxf : eqv x x = false := by
        cases hc : eqv x x with
        | false => rfl
        | true => exact absurd hc hx
      have hS : anyB (fun s => eqv s x) seen = false :=
        anyB_of_forall_false (fun s => eqv s x)
          (fun s => (h.symm s x).trans (h.isolated x s hxf)) seen
      have hA : anyB (fun y => eqv x y) xs = false :=
        anyB_of_forall_false (fun y => eqv x y) (fun y => h.isolated x y hxf) xs
      rw [if_neg hx, ih2, hS, hA] <;> exact or_drop _ _

/-- Starting from an empty set, the scan is exactly the pairwise specification. -/
theorem scan_correct (h : Lawful eqv) (l : List α) : scan eqv [] l = dupPairs eqv l := by
  have hnil : anyB (fun y => anyB (fun s => eqv s y) ([] : List α)) l = false :=
    anyB_of_forall_false (fun y => anyB (fun s => eqv s y) ([] : List α)) (fun _ => rfl) l
  rw [scan_eq eqv h l [], hnil] <;> rfl

/-! ## With unhashable elements -/

/-- The `try` block of `dup_guarded`: `none` when hashing an element raises. -/
def scanH (hashable : α → Bool) : List α → List α → Option Bool
  | _, [] => some false
  | seen, x :: xs =>
    if eqv x x = true then
      if hashable x = true then
        (if anyB (fun s => eqv s x) seen = true then some true
         else scanH hashable (x :: seen) xs)
      else none
    else scanH hashable seen xs

theorem scanH_cons (hashable : α → Bool) (seen : List α) (x : α) (xs : List α) :
    scanH eqv hashable seen (x :: xs) =
      (if eqv x x = true then
        (if hashable x = true then
          (if anyB (fun s => eqv s x) seen = true then some true
           else scanH eqv hashable (x :: seen) xs)
         else none)
      else scanH eqv hashable seen xs) := rfl

/-- `dup_guarded`: the set scan, or the pairwise scan after a `TypeError`. -/
def guarded (hashable : α → Bool) (l : List α) : Bool :=
  match scanH eqv hashable [] l with
  | some b => b
  | none => dupPairs eqv l

/-- Whenever the `try` block finishes, it agrees with the hashable-only scan. -/
theorem scanH_sound (hashable : α → Bool) :
    ∀ (l seen : List α) (b : Bool), scanH eqv hashable seen l = some b → b = scan eqv seen l
  | [], _, b, hb => by
    have h1 : false = b := Option.some.inj hb
    subst h1
    rfl
  | x :: xs, seen, b, hb => by
    rw [scanH_cons] at hb
    rw [scan_cons]
    by_cases hx : eqv x x = true
    · by_cases hh : hashable x = true
      · by_cases hs : anyB (fun s => eqv s x) seen = true
        · rw [if_pos hx, if_pos hh, if_pos hs] at hb
          have h1 : true = b := Option.some.inj hb
          subst h1
          rw [if_pos hx, if_pos hs]
        · rw [if_pos hx, if_pos hh, if_neg hs] at hb
          rw [if_pos hx, if_neg hs]
          exact scanH_sound hashable xs (x :: seen) b hb
      · rw [if_pos hx, if_neg hh] at hb
        cases hb
    · rw [if_neg hx] at hb
      rw [if_neg hx]
      exact scanH_sound hashable xs seen b hb

/-- **`dup_guarded` equals `dup_pairs` on every list**, given `Lawful eqv`
(hashing consistent with `==` is built into the model of `seen`). -/
theorem guarded_correct (h : Lawful eqv) (hashable : α → Bool) (l : List α) :
    guarded eqv hashable l = dupPairs eqv l := by
  unfold guarded
  cases hr : scanH eqv hashable [] l with
  | none => rfl
  | some b =>
    show b = dupPairs eqv l
    rw [scanH_sound eqv hashable l [] b hr]
    exact scan_correct eqv h l

end Quadfix.Duplicate
