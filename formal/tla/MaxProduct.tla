------------------------------ MODULE MaxProduct ------------------------------
(***************************************************************************)
(* maxprod_extremes from library.toml (int path) as a state machine,       *)
(* checked against the `max_product` specification on every input of       *)
(* length <= MaxLen over Vals.                                             *)
(*                                                                         *)
(*   best = -inf; hi = lo = 1                                              *)
(*   for x in a:                                                           *)
(*       ends = (hi * x, lo * x, 1 * x)                                    *)
(*       hi, lo = max(ends), min(ends)                                     *)
(*       if hi > best: best = hi                                           *)
(*   return best                                                           *)
(*                                                                         *)
(* -inf is modelled by the flag `have` = FALSE.                            *)
(*                                                                         *)
(* MaxOnly = FALSE is maxprod_extremes. MaxOnly = TRUE is                  *)
(* maxprod_maxonly_decoy: only the best product is carried, so a negative  *)
(* cannot turn the worst one into the best (MaxProduct_decoy.cfg). The     *)
(* no-fresh-start decoy has no model loop; it is checked in Python.        *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxLen, MaxOnly

\* the cfg parser rejects negative literals, so the values are fixed here
Vals == -2..2

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

RECURSIVE Prod(_, _, _)
Prod(a, p, q) == IF p > q THEN 1 ELSE a[p] * Prod(a, p + 1, q)

MaxOf(S) == CHOOSE v \in S : \A w \in S : w <= v
MinOf(S) == CHOOSE v \in S : \A w \in S : v <= w

\* oracle_max_product over a[1..m] (m >= 1): the largest product of a non-empty run.
Oracle(a, m) == MaxOf(UNION { { Prod(a, p, q) : q \in p..m } : p \in 1..m })

\* the largest and smallest product of a run that ends at a[m] (m >= 1)
EndMax(a, m) == MaxOf({ Prod(a, p, m) : p \in 1..m })
EndMin(a, m) == MinOf({ Prod(a, p, m) : p \in 1..m })

VARIABLES a, i, have, hi, lo, best
vars == <<a, i, have, hi, lo, best>>

Init ==
    /\ a \in Inputs
    /\ i = 1
    /\ have = FALSE
    /\ hi = 1
    /\ lo = 1
    /\ best = 0

Step ==
    /\ i <= Len(a)
    /\ LET x == a[i]
           ends == IF MaxOnly THEN { hi * x, x } ELSE { hi * x, lo * x, x }
           h == MaxOf(ends)
       IN /\ hi' = h
          /\ lo' = IF MaxOnly THEN lo ELSE MinOf(ends)
          /\ IF ~have \/ h > best
             THEN best' = h /\ have' = TRUE
             ELSE UNCHANGED <<best, have>>
    /\ i' = i + 1
    /\ UNCHANGED a

Done == i > Len(a) /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ i \in 1..(MaxLen + 1)
    /\ have \in BOOLEAN

\* nothing scanned: -inf. Otherwise best is the answer for the prefix scanned so far.
BestIsOracle == IF i = 1 THEN ~have ELSE have /\ best = Oracle(a, i - 1)

\* hi and lo are the extreme products of the runs ending at the last scanned element.
EndsAreExtremes == i > 1 => (hi = EndMax(a, i - 1) /\ lo = EndMin(a, i - 1))

FinalCorrect == i > Len(a) => (IF Len(a) = 0 THEN ~have ELSE have /\ best = Oracle(a, Len(a)))

Terminates == <>(i > Len(a))
=============================================================================
