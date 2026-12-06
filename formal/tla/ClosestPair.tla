------------------------------ MODULE ClosestPair ------------------------------
(***************************************************************************)
(* closest_inf_sorted from library.toml (int path) as a state machine, checked *)
(* against the `closest_pair` specification on every input of length <=   *)
(* MaxLen over Vals.                                                       *)
(*                                                                         *)
(*   if len(a) < 2: return inf                                             *)
(*   s = sorted(a)                                                         *)
(*   return min(s[i + 1] - s[i] for i in range(len(s) - 1))                *)
(*                                                                         *)
(* inf is modelled by hasbest = FALSE.                                    *)
(*                                                                         *)
(* Sorted = TRUE  is closest_inf_sorted. Sorted = FALSE is                     *)
(* closest_inf_order_decoy: the neighbours of the original order            *)
(* (ClosestPair_decoy.cfg). The inf-as-0 decoy has no loop; it is checked *)
(* in Python.                                                              *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, Sorted

\* the cfg parser rejects negative literals, so the values are fixed here
Vals == -1..3

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

Abs(x) == IF x < 0 THEN -x ELSE x
Min0(S) == CHOOSE v \in S : \A w \in S : v <= w

RECURSIVE Insert(_, _)
Insert(x, t) ==
    IF t = <<>> THEN <<x>>
    ELSE IF x <= Head(t) THEN <<x>> \o t ELSE <<Head(t)>> \o Insert(x, Tail(t))

RECURSIVE SortSeq(_)
SortSeq(t) == IF t = <<>> THEN <<>> ELSE Insert(Head(t), SortSeq(Tail(t)))

\* oracle_closest_pair over t[1..m]: the smallest |t[q] - t[p]|, p < q; defined for m >= 2.
Oracle(t, m) ==
    Min0({ Abs(t[x[2]] - t[x[1]]) : x \in { y \in (1..m) \X (1..m) : y[1] < y[2] } })

Count(t, v) == Cardinality({ p \in 1..Len(t) : t[p] = v })

VARIABLES a, s, i, best, hasbest
vars == <<a, s, i, best, hasbest>>

Init ==
    /\ a \in Inputs
    /\ Len(a) >= 2
    /\ s = IF Sorted THEN SortSeq(a) ELSE a
    /\ i = 1
    /\ best = 0
    /\ hasbest = FALSE

\* one term of the generator: the difference of neighbours i and i + 1
Step ==
    /\ i < Len(s)
    /\ LET d == Abs(s[i + 1] - s[i])
       IN IF ~hasbest \/ d < best
          THEN best' = d /\ hasbest' = TRUE
          ELSE UNCHANGED <<best, hasbest>>
    /\ i' = i + 1
    /\ UNCHANGED <<a, s>>

Done == i >= Len(s) /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ s \in Seq(Vals)
    /\ i \in 1..MaxLen
    /\ hasbest \in BOOLEAN

\* s is a permutation of a, non-decreasing when sorted
IsPermutation == \A v \in Vals : Count(s, v) = Count(a, v)
IsSorted == Sorted => \A p \in 1..(Len(s) - 1) : s[p] <= s[p + 1]

\* the neighbours seen so far give the closest pair of the prefix s[1..i]
BestIsOracle == (i >= 2) => (hasbest /\ best = Oracle(s, i))

\* at the end the answer is the oracle on the whole input (inf for < 2 items is
\* decided before the loop: Init only takes len(a) >= 2)
FinalCorrect == i >= Len(s) => (hasbest /\ best = Oracle(a, Len(a)))

Terminates == <>(i >= Len(s))
=============================================================================
