--------------------------- MODULE CountSmallerAfter ---------------------------
(***************************************************************************)
(* csa_fenwick: right to left, a Fenwick tree over value ranks counts the  *)
(* items seen so far below a[i]'s rank. Checked against the pair count for *)
(* every list of length <= MaxLen over Vals.                               *)
(* Leq = TRUE is the decoy that queries the rank itself, so an equal later *)
(* item counts (TLC should report a violation of FinalCorrect).            *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, Vals, Leq

Inputs == UNION {[1..m -> Vals] : m \in 0..MaxLen}

\* the largest power of two dividing r > 0 (r & -r)
LowBit(r) == CHOOSE p \in {1, 2, 4, 8} : r % p = 0 /\ (r \div p) % 2 = 1

\* rank of v among the distinct values of a, from 1
Rank(a, v) == Cardinality({w \in {a[j] : j \in 1..Len(a)} : w <= v})
Ranks(a) == Cardinality({a[j] : j \in 1..Len(a)})

\* the Fenwick prefix query: tree[r] + tree[r - lowbit(r)] + ...
RECURSIVE Query(_, _)
Query(t, r) == IF r <= 0 THEN 0 ELSE t[r] + Query(t, r - LowBit(r))

Seen(a, i, r) == Cardinality({j \in i + 1..Len(a) : Rank(a, a[j]) <= r})

Oracle(a) == [i \in 1..Len(a) |-> Cardinality({j \in i + 1..Len(a) : a[j] < a[i]})]

VARIABLES a, i, r, total, tree, out, pc
vars == <<a, i, r, total, tree, out, pc>>

Init ==
    /\ a \in Inputs
    /\ i = Len(a)
    /\ r = 0
    /\ total = 0
    /\ tree = [k \in 1..Ranks(a) |-> 0]
    /\ out = [k \in 1..Len(a) |-> 0]
    /\ pc = IF Len(a) = 0 THEN "done" ELSE "start"

\* query from the rank below a[i]'s (the decoy: from a[i]'s own rank)
Start ==
    /\ pc = "start"
    /\ r' = IF Leq THEN Rank(a, a[i]) ELSE Rank(a, a[i]) - 1
    /\ total' = 0
    /\ pc' = "query"
    /\ UNCHANGED <<a, i, tree, out>>

QueryStep ==
    /\ pc = "query"
    /\ IF r > 0
       THEN /\ total' = total + tree[r]
            /\ r' = r - LowBit(r)
            /\ UNCHANGED <<out, pc>>
       ELSE /\ out' = [out EXCEPT ![i] = total]
            /\ r' = Rank(a, a[i])
            /\ pc' = "update"
            /\ UNCHANGED total
    /\ UNCHANGED <<a, i, tree>>

UpdateStep ==
    /\ pc = "update"
    /\ IF r <= Ranks(a)
       THEN /\ tree' = [tree EXCEPT ![r] = @ + 1]
            /\ r' = r + LowBit(r)
            /\ UNCHANGED <<i, pc>>
       ELSE /\ i' = i - 1
            /\ pc' = IF i = 1 THEN "done" ELSE "start"
            /\ UNCHANGED <<tree, r>>
    /\ UNCHANGED <<a, total, out>>

Done == pc = "done" /\ UNCHANGED vars

Next == Start \/ QueryStep \/ UpdateStep \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Start \/ QueryStep \/ UpdateStep)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ i \in 0..MaxLen
    /\ total \in 0..MaxLen
    /\ pc \in {"start", "query", "update", "done"}

\* between items the tree answers every prefix query for the items seen so far
TreeCorrect == pc = "start" => \A k \in 0..Ranks(a) : Query(tree, k) = Seen(a, i, k)

FinalCorrect == pc = "done" => out = Oracle(a)

Terminates == <>(pc = "done")
=============================================================================
