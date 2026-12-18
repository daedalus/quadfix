------------------------------ MODULE Celebrity ------------------------------
(***************************************************************************)
(* celeb_eliminate: if c knows i, c is out, else i is out; the survivor is *)
(* the only possible celebrity, and one pass verifies it. Checked against  *)
(* the all-candidates definition for every 0/1 matrix up to N x N (the     *)
(* diagonal included: it is ignored).                                      *)
(* NoVerify = TRUE is the decoy that returns the survivor unverified (TLC  *)
(* should report a violation of FinalCorrect).                             *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS N, NoVerify

\* people are 0..n-1; knows[i][j] for i, j in 0..n-1
Matrices == UNION {[0..n - 1 -> [0..n - 1 -> BOOLEAN]] : n \in 0..N}

Size(m) == Cardinality(DOMAIN m)

IsCeleb(m, c) == \A j \in DOMAIN m : j /= c => (~m[c][j] /\ m[j][c])

Oracle(m) == IF \E c \in DOMAIN m : IsCeleb(m, c)
             THEN CHOOSE c \in DOMAIN m : IsCeleb(m, c) ELSE -1

VARIABLES m, i, c, result, pc
vars == <<m, i, c, result, pc>>

Init ==
    /\ m \in Matrices
    /\ i = 1
    /\ c = 0
    /\ result = -1
    /\ pc = IF Size(m) = 0 THEN "done" ELSE "eliminate"

\* one elimination: the candidate falls if it knows i
Eliminate ==
    /\ pc = "eliminate"
    /\ IF i < Size(m)
       THEN /\ c' = IF m[c][i] THEN i ELSE c
            /\ i' = i + 1
            /\ UNCHANGED <<result, pc>>
       ELSE /\ i' = 0
            /\ IF NoVerify
               THEN /\ result' = c /\ pc' = "done"
               ELSE /\ pc' = "verify" /\ UNCHANGED result
            /\ UNCHANGED c
    /\ UNCHANGED m

Verify ==
    /\ pc = "verify"
    /\ IF i = Size(m)
       THEN /\ result' = c /\ pc' = "done" /\ UNCHANGED i
       ELSE IF i /= c /\ (m[c][i] \/ ~m[i][c])
            THEN /\ result' = -1 /\ pc' = "done" /\ UNCHANGED i
            ELSE /\ i' = i + 1 /\ UNCHANGED <<result, pc>>
    /\ UNCHANGED <<m, c>>

Done == pc = "done" /\ UNCHANGED vars

Next == Eliminate \/ Verify \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Eliminate \/ Verify)

-----------------------------------------------------------------------------
TypeOK ==
    /\ m \in Matrices
    /\ i \in 0..N
    /\ c \in 0..N
    /\ result \in -1..N
    /\ pc \in {"eliminate", "verify", "done"}

\* nobody eliminated so far can be the celebrity
Eliminated == pc = "eliminate" => \A p \in 0..i - 1 : p /= c => ~IsCeleb(m, p)

FinalCorrect == pc = "done" => result = Oracle(m)

Terminates == <>(pc = "done")
=============================================================================
