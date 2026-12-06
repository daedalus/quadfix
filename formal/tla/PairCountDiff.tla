----------------------------- MODULE PairCountDiff ---------------------------
(***************************************************************************)
(* pairdiff_counter from library.toml (int path) as a state machine,       *)
(* checked against the `pair_count_diff` specification on every input of   *)
(* length <= MaxLen over Vals and every k in Ks.                           *)
(*                                                                         *)
(*   seen = {}; count = 0                                                  *)
(*   for x in a:                                                           *)
(*       count += seen.get(x - k, 0)                                       *)
(*       seen[x] = seen.get(x, 0) + 1                                      *)
(*   return count                                                          *)
(*                                                                         *)
(* The dict is a function over Vals; a key outside it was never inserted,  *)
(* so `get` returns 0.                                                     *)
(*                                                                         *)
(* Self = FALSE is pairdiff_counter.                                       *)
(* Self = TRUE  is pairdiff_self_decoy: x is counted before its own        *)
(* lookup, so at k = 0 it pairs with itself (PairCountDiff_decoy.cfg). The *)
(* order-blind product decoy is checked in Python.                         *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, Self

\* the cfg parser rejects negative literals, so Ks is fixed here
Vals == 0..3
Ks == -2..2

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

\* oracle_pair_count_diff over a[1..m]: index pairs p < q with a[q] - a[p] = k.
Oracle(a, k, m) ==
    Cardinality({ pq \in (1..m) \X (1..m) : pq[1] < pq[2] /\ a[pq[2]] - a[pq[1]] = k })

Lookup(seen, v) == IF v \in Vals THEN seen[v] ELSE 0

VARIABLES a, k, i, seen, count
vars == <<a, k, i, seen, count>>

Init ==
    /\ a \in Inputs
    /\ k \in Ks
    /\ i = 1
    /\ seen = [v \in Vals |-> 0]
    /\ count = 0

Step ==
    /\ i <= Len(a)
    /\ LET x == a[i]
           after == [seen EXCEPT ![x] = @ + 1]
       IN /\ seen' = after
          /\ count' = count + Lookup(IF Self THEN after ELSE seen, x - k)
    /\ i' = i + 1
    /\ UNCHANGED <<a, k>>

Done == i > Len(a) /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ k \in Ks
    /\ i \in 1..(MaxLen + 1)
    /\ seen \in [Vals -> Nat]

\* count is the answer for the prefix scanned so far.
CountIsOracle == count = Oracle(a, k, i - 1)

\* seen[v] is the number of scanned items equal to v.
SeenIsCounts ==
    \A v \in Vals : seen[v] = Cardinality({ j \in 1..(i - 1) : a[j] = v })

FinalCorrect == i > Len(a) => count = Oracle(a, k, Len(a))

Terminates == <>(i > Len(a))
=============================================================================
