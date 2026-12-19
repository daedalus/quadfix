------------------------- MODULE InversePermutation -------------------------
(***************************************************************************)
(* invperm_scatter as a state machine: q[perm[i]] = i, one position per    *)
(* step, falling back (the index() scan raises) on a value out of range or *)
(* repeated. Checked against the oracle (q[v] = the position holding v;    *)
(* raises when some v in 0..n-1 is missing) for every sequence of length   *)
(* <= MaxLen over 0..MaxLen. The under-32 cutoff runs the reference scan   *)
(* and is not modelled.                                                    *)
(* Mode = "square" is invperm_square_decoy, Mode = "copy" invperm_copy_    *)
(* decoy: TLC should report a violation of FinalCorrect.                   *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, Mode

Inputs == UNION {[0..k - 1 -> 0..MaxLen] : k \in 0..MaxLen}

N(p) == Cardinality(DOMAIN p)
IsPerm(p) == \A v \in 0..N(p) - 1 : \E i \in DOMAIN p : p[i] = v
Oracle(p) == [v \in 0..N(p) - 1 |-> CHOOSE i \in DOMAIN p : p[i] = v]

VARIABLES perm, i, q, pc
vars == <<perm, i, q, pc>>

Init ==
    /\ perm \in Inputs
    /\ i = 0
    /\ q = [v \in 0..N(perm) - 1 |-> -1]
    /\ pc = IF Mode = "scatter" THEN "loop" ELSE "decoy"

\* one position: a fresh in-range value is written, anything else raises
Step ==
    /\ pc = "loop"
    /\ IF i = N(perm)
       THEN pc' = "done" /\ UNCHANGED <<i, q>>
       ELSE LET v == perm[i]
            IN IF v < N(perm) /\ q[v] < 0
               THEN q' = [q EXCEPT ![v] = i] /\ i' = i + 1 /\ UNCHANGED pc
               ELSE pc' = "raised" /\ UNCHANGED <<i, q>>
    /\ UNCHANGED perm

\* the decoys compute their output in one step (no raise)
Decoy ==
    /\ pc = "decoy"
    /\ q' = IF Mode = "square" THEN [v \in DOMAIN perm |-> IF perm[v] \in DOMAIN perm THEN perm[perm[v]] ELSE -1]
            ELSE perm
    /\ pc' = "done"
    /\ UNCHANGED <<perm, i>>

Finish == pc \in {"done", "raised"} /\ UNCHANGED vars

Next == Step \/ Decoy \/ Finish
Spec == Init /\ [][Next]_vars /\ WF_vars(Step \/ Decoy)

-----------------------------------------------------------------------------
TypeOK ==
    /\ perm \in Inputs
    /\ i \in 0..N(perm)
    /\ pc \in {"loop", "decoy", "done", "raised"}

\* the positions before i are written exactly where the oracle puts them,
\* and nothing else is
Inv ==
    pc = "loop" =>
        \A v \in DOMAIN q : q[v] = IF \E j \in 0..i - 1 : perm[j] = v
                                   THEN CHOOSE j \in 0..i - 1 : perm[j] = v ELSE -1

\* a raise exactly when perm is not a permutation; otherwise the oracle
FinalCorrect ==
    /\ pc = "raised" => ~IsPerm(perm)
    /\ pc = "done" => IsPerm(perm) /\ q = Oracle(perm)

Terminates == <>(pc \in {"done", "raised"})
=============================================================================
