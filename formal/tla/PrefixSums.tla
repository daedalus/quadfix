----------------------------- MODULE PrefixSums -----------------------------
(***************************************************************************)
(* psum_running from library.toml as a state machine, checked against the  *)
(* `prefix_sums` specification on every input of length <= MaxLen over     *)
(* Vals.                                                                   *)
(*                                                                         *)
(*   total = 0; result = []                                                *)
(*   for x in a:                                                           *)
(*       total += x                                                        *)
(*       result.append(total)                                              *)
(*                                                                         *)
(* Integers only (the Python guards the fast path on exact int/bool; float *)
(* rounding is checked there). OffByOne = TRUE is psum_offbyone_decoy: it  *)
(* appends the total before adding x (PrefixSums_decoy.cfg).               *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Vals, MaxLen, OffByOne

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

RECURSIVE Sum(_, _)
Sum(a, m) == IF m = 0 THEN 0 ELSE Sum(a, m - 1) + a[m]

\* oracle_prefix_sums: the m-th output is sum(a[1..m]).
Oracle(a, m) == Sum(a, m)

VARIABLES a, i, total, result
vars == <<a, i, total, result>>

Init ==
    /\ a \in Inputs
    /\ i = 1
    /\ total = 0
    /\ result = << >>

\* One loop iteration: total += x; append the total (the decoy appends it first).
Step ==
    /\ i <= Len(a)
    /\ total' = total + a[i]
    /\ result' = Append(result, IF OffByOne THEN total ELSE total + a[i])
    /\ i' = i + 1
    /\ UNCHANGED a

Done == i > Len(a) /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ i \in 1..(MaxLen + 1)
    /\ total \in Int
    /\ result \in Seq(Int)

ResultCorrect == \A m \in 1..Len(result) : result[m] = Oracle(a, m)

FinalCorrect == i > Len(a) => Len(result) = Len(a) /\ ResultCorrect

\* total is the sum of the prefix scanned so far.
TotalIsPrefixSum == total = Sum(a, i - 1)

Terminates == <>(i > Len(a))
=============================================================================
