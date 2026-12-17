------------------------------ MODULE WeightedSums ------------------------------
(***************************************************************************)
(* weighted_sums_running (int path) from library.py as a state machine,     *)
(* checked against the `weighted_sums` specification (oracle_weighted_sums)  *)
(* on every pair of integer lists of length <= MaxLen over Vals with         *)
(* Len(values) >= Len(weights).                                             *)
(*                                                                          *)
(*   total = 0; result = << >>                                              *)
(*   for i in range(len(weights)):                                          *)
(*       total += weights[i] * values[i]                                   *)
(*       result.append(total)                                               *)
(*                                                                          *)
(* Exclusive = TRUE is weighted_sums_exclusive_decoy: the emitted prefix    *)
(* ends one item early (w = v = <<1>> emits 0, not 1). The non-int path     *)
(* (sum() per prefix) is the specification itself; floats and the           *)
(* unguarded decoy are covered by the Python tests only.                    *)
(* TLC should report a violation (WeightedSums_decoy.cfg).                   *)
(* 1-based: Python weights[i] is w[i + 1] here.                             *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Vals, MaxLen, Exclusive

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

RECURSIVE WSum(_, _, _)
WSum(w, v, i) == IF i <= 0 THEN 0 ELSE w[i] * v[i] + WSum(w, v, i - 1)

\* oracle_weighted_sums: the weighted prefix sum over 1..i, for every i.
Oracle(w, v) == [i \in 1..Len(w) |-> WSum(w, v, i)]

VARIABLES w, v, i, total, result, pc
vars == <<w, v, i, total, result, pc>>

\* the emitted prefix: one item shorter in the decoy
Out == IF Exclusive THEN total ELSE total + w[i] * v[i]

Init ==
    /\ w \in Inputs
    /\ v \in Inputs
    /\ Len(v) >= Len(w)
    /\ i = 1
    /\ total = 0
    /\ result = << >>
    /\ pc = IF Len(w) = 0 THEN "done" ELSE "step"

\* total += w[i] * v[i]; result.append(the prefix that just closed)
Step ==
    /\ pc = "step"
    /\ result' = Append(result, Out)
    /\ total' = total + w[i] * v[i]
    /\ i' = i + 1
    /\ pc' = IF i = Len(w) THEN "done" ELSE "step"
    /\ UNCHANGED <<w, v>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ w \in Inputs
    /\ v \in Inputs
    /\ Len(v) >= Len(w)
    /\ i \in 1..(Len(w) + 1)
    /\ pc \in {"step", "done"}

\* Every emitted weighted prefix sum equals the oracle's.
ResultCorrect == \A p \in 1..Len(result) : result[p] = WSum(w, v, p)

\* The running total is the weighted sum of the last emitted prefix.
TotalIsPrefix == Len(result) > 0 => total = WSum(w, v, Len(result))

FinalCorrect == pc = "done" => result = Oracle(w, v)

\* One step per item.
Bounded == Len(result) <= Len(w)

Terminates == <>(pc = "done")
=============================================================================
