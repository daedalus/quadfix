------------------------------ MODULE HIndex ------------------------------
(***************************************************************************)
(* h_index_sorted from library.toml as a state machine, checked against    *)
(* the `h_index` specification (oracle_h_index) on the fixed sorted array  *)
(* <<A1, A2, A3>>. The Python sorts first; the model takes the sorted      *)
(* array as given (the cfg arrays are sorted ascending).                   *)
(*                                                                         *)
(*   for i in 0..2:                                                        *)
(*       if a[2 - i] <= i: result = i; done                                *)
(*   result = 3                                                            *)
(*                                                                         *)
(* Each array entry is a scalar constant (the cfg parser rejects sequence  *)
(* literals). At step i the (i+1)-th largest citation is a[2 - i]; the     *)
(* first i with a[2 - i] <= i is the h-index because exactly i papers are  *)
(* strictly above the scan point from here.                                *)
(*                                                                         *)
(* Strict = TRUE is h_index_strict_decoy (`<` instead of `<=`): on          *)
(* <<1, 1, 1>> it returns 2, the oracle is 1. TLC should report a           *)
(* violation (HIndex_decoy.cfg).                                           *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS A1, A2, A3, Strict

Aval(i) == CASE i = 0 -> A1 [] i = 1 -> A2 [] i = 2 -> A3 [] OTHER -> 0

\* largest h in 0..3 with at least h entries >= h
OracleH ==
    CHOOSE h \in 0..3 :
        /\ Cardinality({j \in 0..2 : Aval(j) >= h}) >= h
        /\ \A k \in 0..3 : k > h =>
               Cardinality({j \in 0..2 : Aval(j) >= k}) < k

VARIABLES i, result, pc
vars == <<i, result, pc>>

Init ==
    /\ i = 0
    /\ result = 0
    /\ pc = "run"

Fires == IF Strict THEN Aval(2 - i) < i ELSE Aval(2 - i) <= i

Step ==
    /\ pc = "run"
    /\ IF i >= 3
       THEN /\ pc' = "done"
            /\ result' = 3
            /\ UNCHANGED <<i>>
       ELSE IF Fires
            THEN /\ pc' = "done"
                 /\ result' = i
                 /\ UNCHANGED <<i>>
            ELSE /\ i' = i + 1
                 /\ UNCHANGED <<result, pc>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ i \in 0..3
    /\ result \in 0..3
    /\ pc \in {"run", "done"}

\* Same value as the oracle: largest h with at least h entries >= h.
FinalCorrect == pc = "done" => result = OracleH

\* The scan counter never passes the array.
Bounded == i <= 3

Terminates == <>(pc = "done")
=============================================================================
