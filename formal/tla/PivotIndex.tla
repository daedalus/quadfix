------------------------------ MODULE PivotIndex ----------------------------
(***************************************************************************)
(* pivot_index_running from library.toml (int path) as a state machine,    *)
(* checked against the `pivot_index` specification on every list of        *)
(* length <= MaxLen over Vals. Positions are 1-based, 0 for none (Python:  *)
(* the index, or -1).                                                      *)
(*                                                                         *)
(*   total = sum(a); left = 0                                              *)
(*   for i, x in enumerate(a):                                             *)
(*       if left == total - left - x: return i                             *)
(*       left += x                                                         *)
(*                                                                         *)
(* Decoy = TRUE is pivot_index_right_includes_decoy: the test is           *)
(* left == total - left (PivotIndex_decoy.cfg).                            *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxLen, Decoy

Vals == -1..2

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

RECURSIVE Sum(_, _, _)
Sum(a, lo, hi) == IF lo > hi THEN 0 ELSE a[lo] + Sum(a, lo + 1, hi)

IsPivot(a, p) == Sum(a, 1, p - 1) = Sum(a, p + 1, Len(a))

\* oracle_pivot_index: smallest p whose left and right sums agree, 0 if none
Oracle(a) == IF \E p \in 1..Len(a) : IsPivot(a, p)
             THEN CHOOSE p \in 1..Len(a) : IsPivot(a, p) /\ \A q \in 1..(p - 1) : ~IsPivot(a, q)
             ELSE 0

VARIABLES a, i, left, res
vars == <<a, i, left, res>>

Init ==
    /\ a \in Inputs
    /\ i = 1
    /\ left = 0
    /\ res = -1

Hit == IF Decoy THEN left = Sum(a, 1, Len(a)) - left
       ELSE left = Sum(a, 1, Len(a)) - left - a[i]

Step ==
    /\ res = -1 /\ i <= Len(a)
    /\ IF Hit THEN res' = i /\ UNCHANGED <<i, left>>
       ELSE left' = left + a[i] /\ i' = i + 1 /\ UNCHANGED res
    /\ UNCHANGED a

Finish == res = -1 /\ i > Len(a) /\ res' = 0 /\ UNCHANGED <<a, i, left>>

Done == res >= 0 /\ UNCHANGED vars

Next == Step \/ Finish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step \/ Finish)

-----------------------------------------------------------------------------
TypeOK == a \in Inputs /\ i \in 1..(MaxLen + 1) /\ res \in -1..MaxLen

\* left is the sum of the items before i, and no earlier position was a pivot
LeftSum == left = Sum(a, 1, i - 1)
NoEarlierPivot == ~Decoy => \A q \in 1..(i - 1) : ~IsPivot(a, q)

FinalCorrect == res >= 0 => res = Oracle(a)

Terminates == <>(res >= 0)
=============================================================================
