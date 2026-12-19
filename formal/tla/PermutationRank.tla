-------------------------- MODULE PermutationRank --------------------------
(***************************************************************************)
(* prank_fenwick as a state machine: from the right, each Lehmer digit is  *)
(* the count of inserted (later) items below the current one (the Fenwick  *)
(* tree is abstracted to the set it counts), then a Horner fold. Checked   *)
(* against the oracle (how many orderings are lexicographically smaller)   *)
(* for every permutation of 1..k, k <= MaxLen.                             *)
(* SelfCount = TRUE inserts before the query (prank_selfcount_decoy);      *)
(* Anywhere = TRUE counts earlier items too (prank_anywhere_decoy). Either *)
(* should make TLC report a violation of Inv.                              *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, SelfCount, Anywhere

Perms(k) == {p \in [1..k -> 1..k] : \A a, b \in 1..k : a # b => p[a] # p[b]}
Inputs == UNION {Perms(k) : k \in 0..MaxLen}

LexLess(p, q) == \E i \in DOMAIN p : p[i] < q[i] /\ \A t \in 1..i - 1 : p[t] = q[t]
Oracle(p) == Cardinality({q \in Perms(Len(p)) : LexLess(q, p)})

Lehmer(p, i) == Cardinality({j \in i + 1..Len(p) : p[j] < p[i]})

VARIABLES perm, i, seen, digits, rank, pc
vars == <<perm, i, seen, digits, rank, pc>>

Init ==
    /\ perm \in Inputs
    /\ i = Len(perm)
    /\ seen = {}
    /\ digits = [j \in 1..Len(perm) |-> 0]
    /\ rank = 0
    /\ pc = IF Len(perm) = 0 THEN "done" ELSE "digits"

\* one digit from the right: query the items seen so far, then insert
Query ==
    /\ pc = "digits"
    /\ LET pool == IF Anywhere THEN {perm[j] : j \in DOMAIN perm}
                   ELSE IF SelfCount THEN seen \cup {perm[i]} ELSE seen
       IN digits' = [digits EXCEPT ![i] = Cardinality({v \in pool : v <= perm[i] /\ (v < perm[i] \/ SelfCount)})]
    /\ seen' = seen \cup {perm[i]}
    /\ i' = IF i = 1 THEN 1 ELSE i - 1
    /\ pc' = IF i = 1 THEN "fold" ELSE "digits"
    /\ UNCHANGED <<perm, rank>>

\* the Horner fold, left to right: rank = rank * (n - i + 1) + digit
Fold ==
    /\ pc = "fold"
    /\ rank' = rank * (Len(perm) - i + 1) + digits[i]
    /\ i' = i + 1
    /\ pc' = IF i = Len(perm) THEN "done" ELSE "fold"
    /\ UNCHANGED <<perm, seen, digits>>

Finish == pc = "done" /\ UNCHANGED vars

Next == Query \/ Fold \/ Finish
Spec == Init /\ [][Next]_vars /\ WF_vars(Query \/ Fold)

-----------------------------------------------------------------------------
TypeOK ==
    /\ perm \in Inputs
    /\ rank \in Nat
    /\ pc \in {"digits", "fold", "done"}

\* digits right of the cursor are the Lehmer digits, the seen set is the
\* items there; in the fold, rank is the rank of the prefix's digits
RECURSIVE Horner(_, _)
Horner(p, m) == IF m = 0 THEN 0 ELSE Horner(p, m - 1) * (Len(p) - m + 1) + Lehmer(p, m)

Inv ==
    /\ pc = "digits" =>
        /\ seen = {perm[j] : j \in i + 1..Len(perm)}
        /\ \A j \in i + 1..Len(perm) : digits[j] = Lehmer(perm, j)
    /\ pc = "fold" =>
        /\ \A j \in DOMAIN perm : digits[j] = Lehmer(perm, j)
        /\ rank = Horner(perm, i - 1)

FinalCorrect == pc = "done" => rank = Oracle(perm)

Terminates == <>(pc = "done")
=============================================================================
