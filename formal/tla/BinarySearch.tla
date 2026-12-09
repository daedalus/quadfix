---------------------------- MODULE BinarySearch ----------------------------
(***************************************************************************)
(* binary_search_log from library.toml as a state machine, checked         *)
(* against the `binary_search` specification (oracle_binary_search) on    *)
(* the fixed sorted array <<A1, A2, A3>> and every target in -1..5.       *)
(*                                                                         *)
(*   lo = 0; hi = 3                                                        *)
(*   while lo < hi:                                                        *)
(*       mid = (lo + hi) \div 2                                            *)
(*       if a[mid] < t then lo = mid + 1 else hi = mid                     *)
(*   result = lo if lo < 3 /\ a[lo] = t else -1                            *)
(*                                                                         *)
(* Each array entry is a scalar constant (the cfg parser rejects sequence  *)
(* literals). The loop invariant is that everything before lo is < t and  *)
(* everything from hi on is >= t, so lo ends at the first occurrence.     *)
(*                                                                         *)
(* Last = TRUE is binary_search_last_decoy (bisect_right, last            *)
(* occurrence): with <<1, 1, 2>> and t = 1 it returns 1, the oracle is 0.  *)
(* TLC should report a violation (BinarySearch_decoy.cfg).                 *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS A1, A2, A3, Last

Aval(i) == CASE i = 0 -> A1 [] i = 1 -> A2 [] i = 2 -> A3 [] OTHER -> 0

\* first index holding t in <<A1, A2, A3>>, or -1
FirstIdx(tt) ==
    LET S == {i \in 0..2 : Aval(i) = tt}
    IN IF S = {} THEN -1
       ELSE CHOOSE i \in S : \A j \in S : i <= j

VARIABLES t, lo, hi, result, pc
vars == <<t, lo, hi, result, pc>>

Init ==
    /\ t \in -1..5
    /\ lo = 0
    /\ hi = 3
    /\ result = 0
    /\ pc = "run"

Step ==
    /\ pc = "run"
    /\ IF lo < hi
       THEN LET mid == (lo + hi) \div 2
                        goesRight == IF Last THEN Aval(mid) <= t ELSE Aval(mid) < t
            IN /\ lo' = IF goesRight THEN mid + 1 ELSE lo
               /\ hi' = IF goesRight THEN hi ELSE mid
               /\ UNCHANGED <<t, result, pc>>
       ELSE /\ pc' = "done"
            /\ result' = IF Last
                         THEN IF lo > 0 /\ Aval(lo - 1) = t THEN lo - 1 ELSE -1
                         ELSE IF lo < 3 /\ Aval(lo) = t THEN lo ELSE -1
            /\ UNCHANGED <<t, lo, hi>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ t \in -1..5
    /\ lo \in 0..3
    /\ hi \in 0..3
    /\ result \in -1..3
    /\ pc \in {"run", "done"}

\* everything before lo is < t, everything from hi on is >= t
Halves ==
    /\ 0 <= lo /\ lo <= hi /\ hi <= 3
    /\ (lo = 0 \/ Aval(lo - 1) < t)
    /\ (hi = 3 \/ Aval(hi) >= t)

\* Same index as the oracle: first occurrence, or -1 when absent.
FinalCorrect == pc = "done" => result = FirstIdx(t)

\* The bracket never leaves the array.
Bounded == lo <= hi /\ hi <= 3

Terminates == <>(pc = "done")
=============================================================================
