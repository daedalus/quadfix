---------------------------- MODULE ProperDivisors --------------------------
(***************************************************************************)
(* divisors_pairs as a state machine, checked against the set of divisors   *)
(* below n for every n <= MaxN. The scan walks d = 2, 3, ... while          *)
(* d * d <= n (StrictSquare = TRUE makes it d * d < n, the decoy), adding   *)
(* d and its cofactor n \div d whenever d divides n.                         *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxN, StrictSquare

ProperDivs(n) == {k \in 1..n - 1 : n % k = 0}

InBound(d, n) == IF StrictSquare THEN d * d < n ELSE d * d <= n

VARIABLES n, d, out, pc
vars == <<n, d, out, pc>>

Init ==
    /\ n \in 0..MaxN
    /\ d = 2
    /\ out = IF n > 1 THEN {1} ELSE {}
    /\ pc = IF InBound(d, n) THEN "scan" ELSE "done"

Scan ==
    /\ pc = "scan"
    /\ InBound(d, n)
    /\ out' = IF n % d = 0 THEN out \cup {d, n \div d} ELSE out
    /\ d' = d + 1
    /\ pc' = IF InBound(d', n) THEN "scan" ELSE "done"
    /\ UNCHANGED n

Done == pc = "done" /\ UNCHANGED vars

Next == Scan \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Scan)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxN
    /\ d \in 2..MaxN + 2
    /\ out \subseteq ProperDivs(n)
    /\ pc \in {"scan", "done"}

\* every candidate already scanned, and its cofactor, is in out
Partial ==
    pc = "scan" =>
        LET found == {k \in 1..d - 1 : n % k = 0}
        IN /\ found \subseteq out
           /\ {n \div k : k \in found \ {1}} \subseteq out

FinalCorrect == pc = "done" => out = ProperDivs(n)

Terminates == <>(pc = "done")
=============================================================================
