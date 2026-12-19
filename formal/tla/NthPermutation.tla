--------------------------- MODULE NthPermutation ---------------------------
(***************************************************************************)
(* nthperm_factoradic as a state machine: digit j of n in base (j-1)!      *)
(* picks the next position from the pool. Checked against the oracle (the *)
(* n-th of every ordering of positions, in lexicographic order) for every *)
(* item sequence of length <= MaxLen over Vals and every n in -1..k!.      *)
(* OneBased = TRUE is nthperm_onebased_decoy (n - 1); Sorted = TRUE is     *)
(* nthperm_sorted_decoy (the pool sorted by value). Either should make TLC *)
(* report a violation of Inv.                                              *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets, TLC

CONSTANTS MaxLen, Vals, OneBased, Sorted

Inputs == UNION {[1..k -> Vals] : k \in 0..MaxLen}

RECURSIVE Fact(_)
Fact(k) == IF k <= 1 THEN 1 ELSE k * Fact(k - 1)

\* orderings of the positions 1..k, ranked lexicographically
Perms(k) == {p \in [1..k -> 1..k] : \A a, b \in 1..k : a # b => p[a] # p[b]}
LexLess(p, q) == \E i \in DOMAIN p : p[i] < q[i] /\ \A t \in 1..i - 1 : p[t] = q[t]
Rank(p, k) == Cardinality({q \in Perms(k) : LexLess(q, p)})

Valid(seq, m) == 0 <= m /\ m < Fact(Len(seq))

Oracle(seq, m) ==
    LET k == Len(seq)
        p == CHOOSE p \in Perms(k) : Rank(p, k) = m
    IN [i \in 1..k |-> seq[p[i]]]

VARIABLES items, n0, n, f, j, pool, out, pc
vars == <<items, n0, n, f, j, pool, out, pc>>

Init ==
    /\ items \in Inputs
    /\ n0 \in -1..Fact(Len(items))
    /\ n = IF OneBased THEN n0 - 1 ELSE n0
    /\ f = Fact(Len(items))
    /\ j = Len(items)
    /\ pool = IF Sorted THEN SortSeq(items, <) ELSE items
    /\ out = <<>>
    /\ pc = IF n < 0 \/ n >= f THEN "none" ELSE IF j = 0 THEN "done" ELSE "loop"

\* one digit: idx = n div (j-1)!, take pool[idx + 1], keep the remainder
Step ==
    /\ pc = "loop"
    /\ LET g == f \div j
           idx == n \div g
       IN /\ out' = Append(out, pool[idx + 1])
          /\ pool' = SubSeq(pool, 1, idx) \o SubSeq(pool, idx + 2, Len(pool))
          /\ n' = n % g
          /\ f' = g
          /\ j' = j - 1
          /\ pc' = IF j = 1 THEN "done" ELSE "loop"
    /\ UNCHANGED <<items, n0>>

Finish == pc \in {"done", "none"} /\ UNCHANGED vars

Next == Step \/ Finish
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ items \in Inputs
    /\ j \in 0..Len(items)
    /\ Len(out) + Len(pool) = Len(items)
    /\ pc \in {"loop", "done", "none"}

\* None exactly outside [0, k!); otherwise the remainder fits the rest and
\* the output so far is a prefix of the oracle's answer
Inv ==
    /\ (pc = "none") <=> ~Valid(items, n0)
    /\ pc # "none" =>
        /\ f = Fact(j) /\ 0 <= n /\ n < f
        /\ out = SubSeq(Oracle(items, n0), 1, Len(out))

FinalCorrect == pc = "done" => out = Oracle(items, n0)

Terminates == <>(pc \in {"done", "none"})
=============================================================================
