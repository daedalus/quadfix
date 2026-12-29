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
        n = len(a)
    if n >= 16:
        seen, row_keys = set(), set()
        try:
            for x in a:
                if type(x) is list and len(x) <= n:
                    x_key, key_set = tuple(x), row_keys # TypeError if a cell is unhashable
                elif type(x) in plain_types:             # int, str, float, tuple, bool, None
                    x_key, key_set = x, seen
                else:
                    break
                if x_key != x_key:
                    continue
                if x_key in key_set:
                    return True
                key_set.add(x_key)
            else:
                return False
        except TypeError:
            pass
    return dup_pairs(a)         # the exact pairwise scan
```

Modelling choices:
* `eqv x y` is Python's `x == y`; `x != x` is `!(eqv x x)`.
* The hash set is modelled by what membership means when hashing agrees with
  `==` (README assumption 1): `x in seen` holds when some `s` in `seen` has
  `s == x`. So `seen` is a list here; only its meaning is modelled, not its cost.
* `hashable x = false` means hashing `x` raises `TypeError`; the scan then
  returns `none` and the pairwise fallback runs. `==` is assumed to have no side
  effects (README assumption 3), so restarting from scratch is harmless.
* `kind x` is the branch the second loop takes: `row` (a flat list, hashed as a
  tuple), `plain`, or `other` for whatever ends the loop: a `break`, or the
  `TypeError` of an unhashable cell. `long` is the test `n >= 16`.
* A row's key compares as the row does: lists and tuples both compare cells by
  identity, then `==` (`cellsEq`), so `x_key in row_keys` is again a test with `eqv`.

Assumptions (`Lawful`), which the scan needs and the pairwise spec does not:
* `symm`: `==` is symmetric;
* `isolated`: a value that is not equal to itself (NaN-like) is equal to
  nothing (README assumption 2, read as "`==` is reflexive except on values
  that compare unequal to everything").
The row loop also needs `Apart`: a row equals no plain item (`[1] != (1,)`).
`itemEq_apart` proves it for lists and tuples, and `one_set_wrong` shows that
the scan with a single set (`dup_rows_tuple_decoy`) is wrong without it.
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

/-! ## Flat list rows, hashed as tuples -/

/-- The branch the second loop takes for an item. -/
inductive Kind where
  | row
  | plain
  | other

/-- A row never equals a plain item. -/
def Apart (kind : α → Kind) : Prop :=
  ∀ x y, kind x = Kind.row → kind y = Kind.plain → eqv x y = false

/-- The second loop, with one set per kind: `none` when it gives up. -/
def scanRows (kind : α → Kind) : List α → List α → List α → Option Bool
  | _, _, [] => some false
  | rows, seen, x :: xs =>
    match kind x with
    | Kind.other => none
    | Kind.row =>
      if eqv x x = true then
        (if anyB (fun s => eqv s x) rows = true then some true
         else scanRows kind (x :: rows) seen xs)
      else scanRows kind rows seen xs
    | Kind.plain =>
      if eqv x x = true then
        (if anyB (fun s => eqv s x) seen = true then some true
         else scanRows kind rows (x :: seen) xs)
      else scanRows kind rows seen xs

/-- If each of the two sets answers for its kind as one set `all` of every item
would, a finished row loop agrees with the one-set scan. -/
theorem scanRows_sound (h : Lawful eqv) (kind : α → Kind) (hap : Apart eqv kind) :
    ∀ (l rows seen all : List α) (b : Bool),
      (∀ y, kind y = Kind.row → anyB (fun s => eqv s y) rows = anyB (fun s => eqv s y) all) →
      (∀ y, kind y = Kind.plain → anyB (fun s => eqv s y) seen = anyB (fun s => eqv s y) all) →
      scanRows eqv kind rows seen l = some b → b = scan eqv all l
  | [], _, _, _, _, _, _, hb => (Option.some.inj hb).symm
  | x :: xs, rows, seen, all, b, hrow, hplain, hb => by
    rw [scan_cons]
    unfold scanRows at hb
    cases hk : kind x with
    | other => rw [hk] at hb; cases hb
    | row =>
      rw [hk] at hb
      dsimp only at hb
      by_cases hx : eqv x x = true
      · rw [if_pos hx] at hb
        rw [if_pos hx, ← hrow x hk]
        by_cases hs : anyB (fun s => eqv s x) rows = true
        · rw [if_pos hs] at hb
          rw [if_pos hs]
          exact (Option.some.inj hb).symm
        · rw [if_neg hs] at hb
          rw [if_neg hs]
          refine scanRows_sound h kind hap xs (x :: rows) seen (x :: all) b ?_ ?_ hb
          · intro y hy
            rw [anyB_cons, anyB_cons, hrow y hy]
          · intro y hy
            rw [anyB_cons, hap x y hk hy, hplain y hy]
            rfl
      · rw [if_neg hx] at hb
        rw [if_neg hx]
        exact scanRows_sound h kind hap xs rows seen all b hrow hplain hb
    | plain =>
      rw [hk] at hb
      dsimp only at hb
      by_cases hx : eqv x x = true
      · rw [if_pos hx] at hb
        rw [if_pos hx, ← hplain x hk]
        by_cases hs : anyB (fun s => eqv s x) seen = true
        · rw [if_pos hs] at hb
          rw [if_pos hs]
          exact (Option.some.inj hb).symm
        · rw [if_neg hs] at hb
          rw [if_neg hs]
          refine scanRows_sound h kind hap xs rows (x :: seen) (x :: all) b ?_ ?_ hb
          · intro y hy
            rw [anyB_cons, h.symm x y, hap y x hy hk, hrow y hy]
            rfl
          · intro y hy
            rw [anyB_cons, anyB_cons, hplain y hy]
      · rw [if_neg hx] at hb
        rw [if_neg hx]
        exact scanRows_sound h kind hap xs rows seen all b hrow hplain hb

/-- `dup_guarded`: the set scan; after a `TypeError` the row loop, if the list is
long; the pairwise scan if that gives up too. -/
def guarded (hashable : α → Bool) (kind : α → Kind) (long : Bool) (l : List α) : Bool :=
  match scanH eqv hashable [] l with
  | some b => b
  | none =>
    match (if long = true then scanRows eqv kind [] [] l else none) with
    | some b => b
    | none => dupPairs eqv l

/-- **`dup_guarded` equals `dup_pairs` on every list**, given `Lawful eqv` and
`Apart eqv kind` (hashing consistent with `==` is built into the model of the
sets). -/
theorem guarded_correct (h : Lawful eqv) (hashable : α → Bool) (kind : α → Kind)
    (hap : Apart eqv kind) (long : Bool) (l : List α) :
    guarded eqv hashable kind long l = dupPairs eqv l := by
  unfold guarded
  cases hr : scanH eqv hashable [] l with
  | some b =>
    show b = dupPairs eqv l
    rw [scanH_sound eqv hashable l [] b hr]
    exact scan_correct eqv h l
  | none =>
    cases long with
    | false => rfl
    | true =>
      show (match scanRows eqv kind [] [] l with
        | some b => b
        | none => dupPairs eqv l) = dupPairs eqv l
      cases hq : scanRows eqv kind [] [] l with
      | none => rfl
      | some b =>
        show b = dupPairs eqv l
        rw [scanRows_sound eqv h kind hap l [] [] [] b (fun _ _ => rfl) (fun _ _ => rfl) hq]
        exact scan_correct eqv h l

/-! ## The assumptions hold for lists and tuples -/

/-- `==` of two lists, and of two tuples: equal lengths and cells that are the
same object or equal (`same`). -/
def cellsEq {β : Type} (same : β → β → Bool) : List β → List β → Bool
  | [], [] => true
  | x :: xs, y :: ys => same x y && cellsEq same xs ys
  | [], _ :: _ => false
  | _ :: _, [] => false

inductive Item (β : Type) where
  | list : List β → Item β
  | tuple : List β → Item β

/-- Python's `==` on them: a list never equals a tuple. -/
def itemEq {β : Type} (same : β → β → Bool) : Item β → Item β → Bool
  | Item.list a, Item.list b => cellsEq same a b
  | Item.tuple a, Item.tuple b => cellsEq same a b
  | Item.list _, Item.tuple _ => false
  | Item.tuple _, Item.list _ => false

/-- Flat rows are hashed by cells; `flat a = false` sends the row to `other`. -/
def itemKind {β : Type} (flat : List β → Bool) : Item β → Kind
  | Item.list a => if flat a = true then Kind.row else Kind.other
  | Item.tuple _ => Kind.plain

theorem cellsEq_refl {β : Type} (same : β → β → Bool) (hr : ∀ x, same x x = true) :
    ∀ a, cellsEq same a a = true
  | [] => rfl
  | x :: xs => by
    show (same x x && cellsEq same xs xs) = true
    rw [hr x, cellsEq_refl same hr xs]
    rfl

theorem cellsEq_symm {β : Type} (same : β → β → Bool) (hs : ∀ x y, same x y = same y x) :
    ∀ a b, cellsEq same a b = cellsEq same b a
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    show (same x y && cellsEq same xs ys) = (same y x && cellsEq same ys xs)
    rw [hs x y, cellsEq_symm same hs xs ys]

/-- `same` is reflexive even on NaN (identity comes first), so `[nan] == [nan]`
for one NaN object and no row is ever skipped. -/
theorem itemEq_lawful {β : Type} (same : β → β → Bool) (hr : ∀ x, same x x = true)
    (hs : ∀ x y, same x y = same y x) : Lawful (itemEq same) where
  symm := fun x y => by
    cases x <;> cases y <;> first | rfl | exact cellsEq_symm same hs _ _
  isolated := fun x y hx => by
    have ht : itemEq same x x = true := by
      cases x <;> exact cellsEq_refl same hr _
    rw [ht] at hx
    cases hx

theorem itemEq_apart {β : Type} (same : β → β → Bool) (flat : List β → Bool) :
    Apart (itemEq same) (itemKind flat) := by
  intro x y hx hy
  cases x with
  | tuple a => cases hx
  | list a =>
    cases y with
    | tuple b => rfl
    | list b =>
      dsimp only [itemKind] at hy
      by_cases hf : flat b = true
      · rw [if_pos hf] at hy; cases hy
      · rw [if_neg hf] at hy; cases hy

/-- `dup_guarded` is exact on every list of lists and tuples. -/
theorem rows_correct {β : Type} (same : β → β → Bool) (hr : ∀ x, same x x = true)
    (hs : ∀ x y, same x y = same y x) (hashable : Item β → Bool) (flat : List β → Bool)
    (long : Bool) (l : List (Item β)) :
    guarded (itemEq same) hashable (itemKind flat) long l = dupPairs (itemEq same) l :=
  guarded_correct _ (itemEq_lawful same hr hs) hashable _ (itemEq_apart same flat) long l

/-- `dup_rows_tuple_decoy`: one set of cells, so a row meets a tuple. -/
def cells {β : Type} : Item β → List β
  | Item.list a => a
  | Item.tuple a => a

/-- The decoy's counterexample `[[0], (0,)]`: it answers True, `==` says False. -/
theorem one_set_wrong :
    scan (fun x y => cellsEq Nat.beq (cells x) (cells y)) [] [Item.list [0], Item.tuple [0]] = true
      ∧ dupPairs (itemEq Nat.beq) [Item.list [0], Item.tuple [0]] = false :=
  ⟨rfl, rfl⟩

end Quadfix.Duplicate
