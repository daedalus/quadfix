-------------------------- MODULE SubsetSumCounts ---------------------------
(***************************************************************************)
(* ssc_dp as a state machine: item by item, sums from the total down to    *)
(* the item, ways[s] += ways[s - x]. Checked against the subset-count      *)
(* oracle for every item sequence of length <= MaxLen over Vals.           *)
(* Forward = TRUE walks the sums upward (ssc_forward_decoy: an item is     *)
(* reused in its own pass); Reach = TRUE keeps 0/1 instead of counts       *)
(* (ssc_reachable_decoy). Either should make TLC report a violation of Inv.*)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, Vals, Forward, Reach

Inputs == UNION {[1..k -> Vals] : k \in 0..MaxLen}

RECURSIVE SumOver(_, _)
SumOver(seq, S) == IF S = {} THEN 0 ELSE LET i == CHOOSE i \in S : TRUE IN seq[i] + SumOver(seq, S \ {i})

Total(seq) == SumOver(seq, DOMAIN seq)

\* subsets of the first m positions summing to s
Ways(seq, m, s) == Cardinality({S \in SUBSET (1..m) : SumOver(seq, S) = s})

VARIABLES items, i, a, ways, pc
vars == <<items, i, a, ways, pc>>

\* the pass over item i visits a from Start down to the item (or up)
Start(seq, k) == IF Forward THEN seq[k] ELSE Total(seq)
Last(seq, k) == IF Forward THEN Total(seq) ELSE seq[k]

Init ==
    /\ items \in Inputs
    /\ i = 1
    /\ a = IF Len(items) = 0 THEN 0 ELSE Start(items, 1)
    /\ ways = [p \in 0..Total(items) |-> IF p = 0 THEN 1 ELSE 0]
    /\ pc = IF Len(items) = 0 THEN "done" ELSE "loop"

\* one cell, then the next a; the last cell of a pass moves to the next item
Step ==
    /\ pc = "loop"
    /\ LET x == items[i]
           v == ways[a] + ways[a - x]
       IN /\ ways' = [ways EXCEPT ![a] = IF Reach THEN (IF v > 0 THEN 1 ELSE 0) ELSE v]
          /\ IF a = Last(items, i) \/ Total(items) < x
             THEN /\ i' = i + 1
                  /\ a' = IF i < Len(items) THEN Start(items, i + 1) ELSE 0
                  /\ pc' = IF i < Len(items) THEN "loop" ELSE "done"
             ELSE /\ a' = IF Forward THEN a + 1 ELSE a - 1
                  /\ UNCHANGED <<i, pc>>
    /\ UNCHANGED items

Finish == pc = "done" /\ UNCHANGED vars

Next == Step \/ Finish
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ items \in Inputs
    /\ i \in 1..Len(items) + 1
    /\ \A p \in 0..Total(items) : ways[p] \in Nat
    /\ pc \in {"loop", "done"}

\* mid-pass (descending): sums above a use the first i items, the rest the
\* first i - 1; between passes every sum uses the items so far
Inv ==
    \A p \in 0..Total(items) :
        ways[p] = IF pc = "loop" /\ p > a THEN Ways(items, i, p) ELSE Ways(items, i - 1, p)

FinalCorrect == pc = "done" => \A p \in 0..Total(items) : ways[p] = Ways(items, Len(items), p)

Terminates == <>(pc = "done")
=============================================================================
