---------------------------- MODULE PairwiseGapSum ----------------------------
(***************************************************************************)
(* gap_sorted from library.toml as a state machine, checked against the     *)
(* `pairwise_gap_sum` specification on every list of length <= MaxLen over  *)
(* Vals. The sort is the sorted permutation (counting_sort has its model).  *)
(*                                                                          *)
(*   for i, x in enumerate(sorted(a)):                                      *)
(*       total += i * x - before                                            *)
(*       before += x                                                        *)
(*                                                                          *)
(* Sort = FALSE sweeps the input order (gap_unsorted_decoy): <<1, 0>> gives *)
(* -1, not 1 (PairwiseGapSum_decoy.cfg).                                    *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, Sort

Vals == -2..2  \* negative: TLC configs take no negative numbers
Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

\* items before position p in the stable order: smaller, or equal and earlier
Rank(a, p) == Cardinality({q \in 1..Len(a) : a[q] < a[p] \/ (a[q] = a[p] /\ q < p)})
Sorted(a) == [r \in 1..Len(a) |-> a[CHOOSE p \in 1..Len(a) : Rank(a, p) = r - 1]]

Gap(x, y) == IF x < y THEN y - x ELSE x - y

RECURSIVE Row(_, _, _), Pairs(_, _), Sum(_, _)
Row(a, j, i) == IF i = 0 THEN 0 ELSE Row(a, j, i - 1) + Gap(a[i], a[j])
Pairs(a, m) == IF m = 0 THEN 0 ELSE Pairs(a, m - 1) + Row(a, m, m - 1)
Sum(a, m) == IF m = 0 THEN 0 ELSE Sum(a, m - 1) + a[m]

VARIABLES a, s, i, before, total, pc
vars == <<a, s, i, before, total, pc>>

Init ==
    /\ a \in Inputs
    /\ s = IF Sort THEN Sorted(a) ELSE a
    /\ i = 0
    /\ before = 0
    /\ total = 0
    /\ pc = "sweep"

Step ==
    /\ pc = "sweep" /\ i < Len(s)
    /\ total' = total + i * s[i + 1] - before
    /\ before' = before + s[i + 1]
    /\ i' = i + 1
    /\ UNCHANGED <<a, s, pc>>

Finish ==
    /\ pc = "sweep" /\ i = Len(s)
    /\ pc' = "done"
    /\ UNCHANGED <<a, s, i, before, total>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Finish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step \/ Finish)

-----------------------------------------------------------------------------
TypeOK == i \in 0..Len(a) /\ Len(s) = Len(a) /\ pc \in {"sweep", "done"}
Ordered == \A p \in 1..(Len(s) - 1) : s[p] <= s[p + 1]
RunningSum == before = Sum(s, i)
Partial == total = Pairs(s, i)
FinalCorrect == pc = "done" => total = Pairs(a, Len(a))
Terminates == <>(pc = "done")
=============================================================================
