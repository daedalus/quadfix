--------------------------- MODULE ColumnAgreement ---------------------------
(***************************************************************************)
(* agree_counts from library.toml as a state machine, checked against the   *)
(* `column_agreement_pairs` specification on every table of <= MaxRows rows *)
(* and Width columns over Vals.                                             *)
(*                                                                          *)
(*   for each column of rows:                                               *)
(*       seen = {}                                                          *)
(*       for x in column:                                                   *)
(*           k = seen.get(x, 0)                                             *)
(*           total += k                                                     *)
(*           seen[x] = k + 1                                                *)
(*                                                                          *)
(* AddOne = TRUE adds 1 per repeat instead of k (agree_repeats_decoy):      *)
(* three equal rows give 2, not 3 (ColumnAgreement_decoy.cfg).              *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS Vals, MaxRows, Width, AddOne

VARIABLES n, rows, c, i, seen, total, pc
vars == <<n, rows, c, i, seen, total, pc>>

\* agreeing pairs (p, q), p < q, in column col among its first m rows
Agree(col, m) == Cardinality({pq \in (1..m) \X (1..m) :
                    pq[1] < pq[2] /\ rows[pq[1]][col] = rows[pq[2]][col]})

RECURSIVE Columns(_)
Columns(k) == IF k = 0 THEN 0 ELSE Columns(k - 1) + Agree(k, n)

Init ==
    /\ n \in 0..MaxRows
    /\ rows \in [1..n -> [1..Width -> Vals]]
    /\ c = 1
    /\ i = 1
    /\ seen = [v \in Vals |-> 0]
    /\ total = 0
    /\ pc = "scan"

Item ==
    /\ pc = "scan" /\ c <= Width /\ i <= n
    /\ LET x == rows[i][c]
           k == seen[x]
       IN /\ total' = total + (IF AddOne THEN (IF k > 0 THEN 1 ELSE 0) ELSE k)
          /\ seen' = [seen EXCEPT ![x] = k + 1]
    /\ i' = i + 1
    /\ UNCHANGED <<n, rows, c, pc>>

NextColumn ==
    /\ pc = "scan" /\ c <= Width /\ i > n
    /\ c' = c + 1
    /\ i' = 1
    /\ seen' = [v \in Vals |-> 0]
    /\ UNCHANGED <<n, rows, total, pc>>

Finish ==
    /\ pc = "scan" /\ c > Width
    /\ pc' = "done"
    /\ UNCHANGED <<n, rows, c, i, seen, total>>

Done == pc = "done" /\ UNCHANGED vars

Next == Item \/ NextColumn \/ Finish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Item \/ NextColumn \/ Finish)

-----------------------------------------------------------------------------
TypeOK ==
    /\ c \in 1..(Width + 1)
    /\ i \in 1..(n + 1)
    /\ seen \in [Vals -> 0..MaxRows]
    /\ pc \in {"scan", "done"}

\* the total is the finished columns plus the pairs among the rows read so far
Partial == pc = "scan" =>
    total = Columns(c - 1) + (IF c <= Width THEN Agree(c, i - 1) ELSE 0)

FinalCorrect == pc = "done" => total = Columns(Width)

Terminates == <>(pc = "done")
=============================================================================
