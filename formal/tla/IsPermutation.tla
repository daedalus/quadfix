--------------------------- MODULE IsPermutation ---------------------------
(***************************************************************************)
(* isperm_counter as a state machine: one count map per side, one item per *)
(* step (a, then b), then the maps compared. Checked against the oracle    *)
(* (a bijection of positions matching equal items) for every pair of       *)
(* sequences of length <= MaxLen over Vals. The under-32 count() scan is   *)
(* the reference and is not modelled.                                      *)
(* Mode = "set" is isperm_set_decoy, Mode = "member" isperm_member_decoy:  *)
(* TLC should report a violation of FinalCorrect.                          *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, Vals, Mode

Seqs == UNION {[1..k -> Vals] : k \in 0..MaxLen}

Range(s) == {s[i] : i \in DOMAIN s}
Bij(m, n) == {f \in [1..m -> 1..n] : \A i, j \in 1..m : i # j => f[i] # f[j]}
Oracle(a, b) == Len(a) = Len(b) /\ \E f \in Bij(Len(a), Len(b)) : \A i \in 1..Len(a) : b[f[i]] = a[i]

Zero == [v \in Vals |-> 0]

VARIABLES a, b, ca, cb, i, out, pc
vars == <<a, b, ca, cb, i, out, pc>>

Init ==
    /\ a \in Seqs
    /\ b \in Seqs
    /\ ca = Zero
    /\ cb = Zero
    /\ i = 1
    /\ out = FALSE
    /\ pc = IF Mode = "counter" THEN "a" ELSE "decoy"

\* count one item of a, then of b; then compare (different lengths: False)
CountA ==
    /\ pc = "a"
    /\ IF i <= Len(a)
       THEN ca' = [ca EXCEPT ![a[i]] = @ + 1] /\ i' = i + 1 /\ UNCHANGED pc
       ELSE pc' = "b" /\ i' = 1 /\ UNCHANGED ca
    /\ UNCHANGED <<a, b, cb, out>>

CountB ==
    /\ pc = "b"
    /\ IF i <= Len(b)
       THEN cb' = [cb EXCEPT ![b[i]] = @ + 1] /\ i' = i + 1 /\ UNCHANGED <<pc, out>>
       ELSE out' = (Len(a) = Len(b) /\ ca = cb) /\ pc' = "done" /\ UNCHANGED <<i, cb>>
    /\ UNCHANGED <<a, b, ca>>

Decoy ==
    /\ pc = "decoy"
    /\ out' = IF Mode = "set" THEN Range(a) = Range(b)
              ELSE Len(a) = Len(b) /\ \A k \in DOMAIN a : a[k] \in Range(b)
    /\ pc' = "done"
    /\ UNCHANGED <<a, b, ca, cb, i>>

Finish == pc = "done" /\ UNCHANGED vars

Next == CountA \/ CountB \/ Decoy \/ Finish
Spec == Init /\ [][Next]_vars /\ WF_vars(CountA \/ CountB \/ Decoy)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Seqs /\ b \in Seqs
    /\ out \in BOOLEAN
    /\ pc \in {"a", "b", "decoy", "done"}

Occ(s, v, upto) == Cardinality({k \in 1..upto : s[k] = v})

\* the maps hold exactly the occurrences counted so far
Inv ==
    /\ pc = "a" => \A v \in Vals : ca[v] = Occ(a, v, i - 1) /\ cb[v] = 0
    /\ pc = "b" => \A v \in Vals : ca[v] = Occ(a, v, Len(a)) /\ cb[v] = Occ(b, v, i - 1)

FinalCorrect == pc = "done" => out = Oracle(a, b)

Terminates == <>(pc = "done")
=============================================================================
