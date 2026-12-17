------------------------ MODULE MultiplicativeOrder ------------------------
(***************************************************************************)
(* order_reduce as a state machine, checked against the smallest exponent  *)
(* k >= 1 with a^k = 1 (mod n), -1 when a is not a unit, for every a <= MaxA *)
(* and n <= MaxN. The machine keeps x = a^k (mod n) and stops the first     *)
(* time x = 1. StartTwo = TRUE starts at k = 2, the repo's simple scan     *)
(* (TLC should report a violation: a = 3, n = 2 already has a^1 = 1).       *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxN, MaxA, StartTwo

RECURSIVE GCD(_, _)
GCD(x, y) == IF y = 0 THEN x ELSE GCD(y, x % y)

RECURSIVE PowMod(_, _, _)
PowMod(a, k, n) == IF k = 0 THEN 1 % n ELSE (a * PowMod(a, k - 1, n)) % n

Order(a, n) ==
    IF n = 1 THEN 1
    ELSE IF GCD(a, n) # 1 THEN -1
    ELSE LET S == {k \in 1..n : PowMod(a, k, n) = 1}
         IN CHOOSE m \in S : \A j \in S : m <= j

VARIABLES a, n, k, x, result, pc
vars == <<a, n, k, x, result, pc>>

Init ==
    /\ a \in 0..MaxA
    /\ n \in 1..MaxN
    /\ k = IF StartTwo /\ n > 1 THEN 2 ELSE 1
    /\ x = PowMod(a, k, n)
    /\ result = -1
    /\ pc = IF n = 1 THEN "finish"
            ELSE IF GCD(a, n) # 1 THEN "done"
            ELSE IF x = 1 THEN "finish"
            ELSE "scan"

Scan ==
    /\ pc = "scan"
    /\ k < n
    /\ k' = k + 1
    /\ x' = (x * a) % n
    /\ pc' = IF x' = 1 THEN "finish" ELSE "scan"
    /\ UNCHANGED <<a, n, result>>

Finish ==
    /\ pc = "finish"
    /\ result' = k
    /\ pc' = "done"
    /\ UNCHANGED <<a, n, k, x>>

Done == pc = "done" /\ UNCHANGED vars

Next == Scan \/ Finish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Scan \/ Finish)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in 0..MaxA
    /\ n \in 1..MaxN
    /\ k \in 1..MaxN
    /\ result \in -1..MaxN
    /\ pc \in {"scan", "finish", "done"}

\* while searching, x is a^k and no smaller positive exponent hit 1 yet
FirstHit ==
    pc \in {"scan", "finish"} =>
        /\ x = PowMod(a, k, n)
        /\ \A j \in 1..k - 1 : PowMod(a, j, n) # 1

FinalCorrect == pc = "done" => result = Order(a, n)

Terminates == <>(pc = "done")
=============================================================================
