---------------------------------- MODULE Auc ----------------------------------
(***************************************************************************)
(* auc_rank from library.toml as the tie-group rank walk, checked against  *)
(* the auc specification (the pairwise-wins oracle below) for every sorted *)
(* score sequence of length <= MaxLen over 0..1 and every label sequence. *)
(*                                                                         *)
(* The sort is the input's precondition here: a is nondecreasing, so equal *)
(* scores are contiguous and the walk is exactly what the sort feeds.      *)
(*                                                                         *)
(*   i = 1; dsum = 0 (twice the positive rank sum); npos = 0                *)
(*   while i <= n:                                                         *)
(*       j = the last index with a[j] = a[i]                               *)
(*       avg2 = i + j  (twice the average 1-based rank of the group)        *)
(*       dsum += avg2 * #{t in i..j : y[t] = 1}; npos += that count        *)
(*       i = j + 1                                                         *)
(*   U2 = dsum - npos * (npos + 1)  (twice the Mann-Whitney U)              *)
(*                                                                         *)
(* NoAvg = 1 is auc_no_ties_decoy: each item keeps its position as rank,   *)
(* no averaging inside the group. TLC should report a violation            *)
(* (Auc_decoy.cfg): a = <<0, 0>>, y = <<1, 0>> gives U2 = 0, not 1.        *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, NoAvg

Inputs == UNION {[1..n -> 0..1] : n \in 0..MaxLen}

\* the rank walk is fed by the sort: only nondecreasing score sequences
SortedInputs == {s \in Inputs : \A i \in 1..(Len(s) - 1) : s[i] <= s[i + 1]}

VARIABLES a, y, i, dsum, npos, pc
vars == <<a, y, i, dsum, npos, pc>>

\* doubled contribution of the unordered pair {p, q}: 2 for a cross-class
\* win, 1 for a cross-class tie, 0 for a loss or a same-class pair
PairScore(p, q) ==
    LET hi == IF a[p] >= a[q] THEN p ELSE q
        lo == IF a[p] >= a[q] THEN q ELSE p
    IN IF y[hi] = y[lo] THEN 0
       ELSE IF a[hi] = a[lo] THEN 1
       ELSE IF y[hi] = 1 THEN 2
       ELSE 0

RECURSIVE PairRow(_, _)
PairRow(m, p) == IF p < 1 THEN 0 ELSE PairScore(p, m) + PairRow(m, p - 1)

RECURSIVE Pairs2(_)
Pairs2(m) == IF m <= 1 THEN 0 ELSE Pairs2(m - 1) + PairRow(m, m - 1)

Init ==
    /\ a \in SortedInputs
    /\ y \in [1..Len(a) -> 0..1]
    /\ i = 1
    /\ dsum = 0
    /\ npos = 0
    /\ pc = IF Len(a) = 0 THEN "done" ELSE "loop"

\* one tie group: advance the doubled rank sum and the positive count
Step ==
    /\ pc = "loop"
    /\ LET j == CHOOSE t \in i..Len(a) :
                      /\ a[t] = a[i]
                      /\ (t = Len(a) \/ a[t + 1] # a[i])
           avg2 == IF NoAvg = 1 THEN 2 * i ELSE i + j
           hits == Cardinality({t \in i..j : y[t] = 1})
       IN /\ dsum' = dsum + avg2 * hits
          /\ npos' = npos + hits
          /\ i' = j + 1
          /\ pc' = IF j = Len(a) THEN "done" ELSE "loop"
    /\ UNCHANGED <<a, y>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ y \in [1..Len(a) -> 0..1]
    /\ i \in 1..(Len(a) + 1)
    /\ dsum \in 0..(MaxLen * (MaxLen + 1))
    /\ npos \in 0..MaxLen
    /\ pc \in {"loop", "done"}

\* at every group boundary the doubled U equals the pairwise oracle
PrefixCorrect == dsum - npos * (npos + 1) = Pairs2(i - 1)

FinalCorrect == pc = "done" => dsum - npos * (npos + 1) = Pairs2(Len(a))

Terminates == <>(pc = "done")
===============================================================================
