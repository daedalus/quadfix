/-!
# The CEGIS loop finds exactly the correct candidates

`acl.py`'s `cegis` tries every filling of a sketch. A candidate that disagrees
with a counterexample learned earlier is pruned without calling the verifier;
otherwise the verifier runs it over the whole input set and either accepts it
or records the first failing input as a new counterexample.

The demo relies on two properties of that loop:
* it accepts only candidates that pass the verifier (soundness), and
* the counterexample cache never prunes a candidate the verifier would accept,
  so the loop finds every correct filling, and "no solution" (duplicate
  detection in the frontier grammar) is a real negative result (completeness).

Both follow from one equation: the loop's output is the list of candidates
that pass every input, in order (`cegis_correct`). Candidates and inputs are
abstract; `ok c x` says candidate `c` gives the oracle's output on input `x`.

```python
for candidate in space:
    if not all(spec.agrees(fn, cex) for cex in counterexamples):
        continue                                  # pruned
    cex, _ = spec.verify(fn)                      # first failing input
    if cex is None: solutions.append(candidate)
    else:           counterexamples.append(cex)
```

`acl.py` appends new counterexamples at the end; here they go to the front.
The order does not matter: the cache is only ever checked with `all`.
-/

namespace Quadfix.Cegis

/-- `all` over a list. -/
def allB {β : Type} (p : β → Bool) : List β → Bool
  | [] => true
  | x :: xs => p x && allB p xs

/-- `filter`, defined here so the proofs depend only on this file. -/
def keep {β : Type} (p : β → Bool) : List β → List β
  | [] => []
  | c :: cs => if p c = true then c :: keep p cs else keep p cs

theorem allB_of_mem {β : Type} (p : β → Bool) :
    ∀ (l : List β), (∀ x, x ∈ l → p x = true) → allB p l = true
  | [], _ => rfl
  | y :: ys, h => by
    show (p y && allB p ys) = true
    rw [Bool.and_eq_true]
    exact ⟨h y (List.Mem.head _), allB_of_mem p ys (fun x hx => h x (List.Mem.tail _ hx))⟩

theorem mem_of_allB {β : Type} (p : β → Bool) :
    ∀ (l : List β), allB p l = true → ∀ x, x ∈ l → p x = true
  | [], _, x, hm => by
    have hm' : x ∈ ([] : List β) := hm
    cases hm'
  | y :: ys, h, x, hm => by
    have h' : (p y && allB p ys) = true := h
    rw [Bool.and_eq_true] at h'
    cases hm with
    | head => exact h'.1
    | tail _ hm' => exact mem_of_allB p ys h'.2 x hm'

theorem allB_false_of_mem {β : Type} (p : β → Bool) (x : β) (hp : p x = false) :
    ∀ (l : List β), x ∈ l → allB p l = false
  | [], hm => by
    have hm' : x ∈ ([] : List β) := hm
    cases hm'
  | y :: ys, hm => by
    show (p y && allB p ys) = false
    cases hm with
    | head => rw [hp] <;> rfl
    | tail _ hm' => rw [allB_false_of_mem p x hp ys hm', Bool.and_false]

theorem keep_cons_pos {β : Type} (p : β → Bool) (c : β) (cs : List β) (h : p c = true) :
    keep p (c :: cs) = c :: keep p cs := by
  show (if p c = true then c :: keep p cs else keep p cs) = c :: keep p cs
  rw [if_pos h]

theorem keep_cons_neg {β : Type} (p : β → Bool) (c : β) (cs : List β) (h : ¬ p c = true) :
    keep p (c :: cs) = keep p cs := by
  show (if p c = true then c :: keep p cs else keep p cs) = keep p cs
  rw [if_neg h]

theorem mem_keep {β : Type} (p : β → Bool) :
    ∀ (l : List β) (c : β), c ∈ keep p l → c ∈ l ∧ p c = true
  | [], c, h => by
    have h' : c ∈ ([] : List β) := h
    cases h'
  | d :: ds, c, h => by
    by_cases hd : p d = true
    · rw [keep_cons_pos p d ds hd] at h
      cases h with
      | head => exact ⟨List.Mem.head _, hd⟩
      | tail _ h' =>
        have r := mem_keep p ds c h'
        exact ⟨List.Mem.tail _ r.1, r.2⟩
    · rw [keep_cons_neg p d ds hd] at h
      have r := mem_keep p ds c h
      exact ⟨List.Mem.tail _ r.1, r.2⟩

theorem keep_mem {β : Type} (p : β → Bool) :
    ∀ (l : List β) (c : β), c ∈ l → p c = true → c ∈ keep p l
  | [], c, h, _ => by
    have h' : c ∈ ([] : List β) := h
    cases h'
  | d :: ds, c, h, hc => by
    by_cases hd : p d = true
    · rw [keep_cons_pos p d ds hd]
      cases h with
      | head => exact List.Mem.head _
      | tail _ h' => exact List.Mem.tail _ (keep_mem p ds c h' hc)
    · rw [keep_cons_neg p d ds hd]
      cases h with
      | head => exact absurd hc hd
      | tail _ h' => exact keep_mem p ds c h' hc

section
variable {C I : Type} (ok : C → I → Bool) (inputs : List I)

/-- The verifier: the first input on which candidate `c` fails, if any. -/
def firstFail (c : C) : List I → Option I
  | [] => none
  | x :: xs => if ok c x = true then firstFail c xs else some x

theorem firstFail_cons (c : C) (x : I) (xs : List I) :
    firstFail ok c (x :: xs) = if ok c x = true then firstFail ok c xs else some x := rfl

/-- The CEGIS loop over the candidate list, with counterexample cache `cexs`. -/
def cegis : List I → List C → List C
  | _, [] => []
  | cexs, c :: cs =>
    if allB (ok c) cexs = true then
      match firstFail ok c inputs with
      | none => c :: cegis cexs cs
      | some x => cegis (x :: cexs) cs
    else cegis cexs cs

theorem firstFail_none (c : C) :
    ∀ (l : List I), firstFail ok c l = none → allB (ok c) l = true
  | [], _ => rfl
  | y :: ys, h => by
    rw [firstFail_cons] at h
    by_cases hy : ok c y = true
    · rw [if_pos hy] at h
      show (ok c y && allB (ok c) ys) = true
      rw [hy, firstFail_none c ys h] <;> rfl
    · rw [if_neg hy] at h
      cases h

theorem firstFail_some (c : C) :
    ∀ (l : List I) (x : I), firstFail ok c l = some x → x ∈ l ∧ ok c x = false
  | [], x, h => by
    have h' : (none : Option I) = some x := h
    cases h'
  | y :: ys, x, h => by
    rw [firstFail_cons] at h
    by_cases hy : ok c y = true
    · rw [if_pos hy] at h
      have r := firstFail_some c ys x h
      exact ⟨List.Mem.tail _ r.1, r.2⟩
    · rw [if_neg hy] at h
      have hxy : y = x := Option.some.inj h
      subst hxy
      refine ⟨List.Mem.head _, ?_⟩
      cases hc : ok c y with
      | false => rfl
      | true => exact absurd hc hy

/-- The invariant: as long as every cached counterexample is a real input, the
rest of the loop returns exactly the remaining candidates that pass all inputs. -/
theorem cegis_eq :
    ∀ (cands : List C) (cexs : List I), (∀ x, x ∈ cexs → x ∈ inputs) →
      cegis ok inputs cexs cands = keep (fun c => allB (ok c) inputs) cands
  | [], _, _ => rfl
  | c :: cs, cexs, hsub => by
    by_cases hc : allB (ok c) cexs = true
    · cases hf : firstFail ok c inputs with
      | none =>
        have hall : allB (ok c) inputs = true := firstFail_none ok c inputs hf
        have e : cegis ok inputs cexs (c :: cs) = c :: cegis ok inputs cexs cs := by
          simp only [cegis, if_pos hc, hf]
        rw [e, keep_cons_pos (fun c => allB (ok c) inputs) c cs hall,
          cegis_eq cs cexs hsub]
      | some x =>
        have hx := firstFail_some ok c inputs x hf
        have hall : allB (ok c) inputs = false :=
          allB_false_of_mem (ok c) x hx.2 inputs hx.1
        have hn : ¬ allB (ok c) inputs = true := by
          rw [hall]
          intro h
          cases h
        have hsub' : ∀ y, y ∈ x :: cexs → y ∈ inputs := by
          intro y hy
          cases hy with
          | head => exact hx.1
          | tail _ hy' => exact hsub y hy'
        have e : cegis ok inputs cexs (c :: cs) = cegis ok inputs (x :: cexs) cs := by
          simp only [cegis, if_pos hc, hf]
        rw [e, keep_cons_neg (fun c => allB (ok c) inputs) c cs hn]
        exact cegis_eq cs (x :: cexs) hsub'
    · have hn : ¬ allB (ok c) inputs = true := by
        intro hall
        exact hc (allB_of_mem (ok c) cexs
          (fun x hx => mem_of_allB (ok c) inputs hall x (hsub x hx)))
      have e : cegis ok inputs cexs (c :: cs) = cegis ok inputs cexs cs := by
        simp only [cegis, if_neg hc]
      rw [e, keep_cons_neg (fun c => allB (ok c) inputs) c cs hn]
      exact cegis_eq cs cexs hsub

/-- **The loop returns exactly the candidates that pass every input.** -/
theorem cegis_correct (cands : List C) :
    cegis ok inputs [] cands = keep (fun c => allB (ok c) inputs) cands :=
  cegis_eq ok inputs cands [] (fun x hx => by
    have hx' : x ∈ ([] : List I) := hx
    cases hx')

/-- Soundness: every accepted candidate passes every input. -/
theorem cegis_sound (cands : List C) (c : C) (h : c ∈ cegis ok inputs [] cands) :
    ∀ x, x ∈ inputs → ok c x = true := by
  rw [cegis_correct] at h
  exact mem_of_allB (ok c) inputs (mem_keep _ cands c h).2

/-- Completeness: the counterexample cache never prunes a correct candidate. -/
theorem cegis_complete (cands : List C) (c : C) (hc : c ∈ cands)
    (hok : ∀ x, x ∈ inputs → ok c x = true) : c ∈ cegis ok inputs [] cands := by
  rw [cegis_correct]
  exact keep_mem _ cands c hc (allB_of_mem (ok c) inputs hok)

end

end Quadfix.Cegis
