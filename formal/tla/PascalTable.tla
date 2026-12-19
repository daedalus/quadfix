------------------------------ MODULE PascalTable ------------------------------
(***************************************************************************)
(* pascal_rows from library.toml (the n >= 256 path) as a state machine,   *)
(* checked against the `pascal_table` specification for every n <= MaxN.   *)
(*                                                                         *)
(*   row = [1]; rows = [[1] + [0] * n]                                     *)
(*   for i in range(1, n + 1):                                             *)
(*       row = [1, *map(add, row, row[1:]), 1]                             *)
(*       rows.append(row + [0] * (n - i))                                  *)
(*   return rows                                                           *)
(*                                                                         *)
(* The cutoff below 256 keeps the cell loop and is a speed rule, not a     *)
(* behaviour: it is not modelled.                                          *)
(*                                                                         *)
(* Pad = TRUE is pascal_rows. Pad = FALSE is pascal_ragged_decoy: each     *)
(* stored row stops at the diagonal, unpadded (PascalTable_decoy.cfg).     *)
(* The one-row-short decoy has no model loop; it is checked in Python.    *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxN, Pad

RECURSIVE Comb(_, _)
Comb(i, j) ==
    IF j < 0 \/ j > i THEN 0
    ELSE IF j = 0 \/ j = i THEN 1
    ELSE Comb(i - 1, j - 1) + Comb(i - 1, j)

\* oracle_pascal_table row i (0-based) of the (n + 1) x (n + 1) table; entry j is C(i, j - 1)
OracleRow(i, n) == [j \in 1..(n + 1) |-> Comb(i, j - 1)]

VARIABLES n, cur, rows
vars == <<n, cur, rows>>

Init ==
    /\ n \in 0..MaxN
    /\ cur = << 1 >>
    /\ rows = << [j \in 1..(n + 1) |-> IF j = 1 THEN 1 ELSE 0] >>

Zeros(k) == [j \in 1..k |-> 0]

\* row' = [1] + sums of adjacent entries + [1], up to the diagonal; stored padded
\* with zeros to n + 1 entries
Step ==
    /\ Len(rows) <= n
    /\ LET new == << 1 >> \o [j \in 1..(Len(cur) - 1) |-> cur[j] + cur[j + 1]] \o << 1 >>
       IN /\ cur' = new
          /\ rows' = Append(rows, IF Pad THEN new \o Zeros(n - Len(new) + 1) ELSE new)
    /\ UNCHANGED n

Done == Len(rows) > n /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxN
    /\ Len(rows) \in 1..(n + 1)

\* every stored row is the oracle's row, entry for entry
RowsAreOracle == \A k \in 1..Len(rows) : rows[k] = OracleRow(k - 1, n)

\* cur is the last stored row up to the diagonal
CurIsLast == cur = SubSeq(OracleRow(Len(rows) - 1, n), 1, Len(rows))

FinalCorrect == Len(rows) > n => rows = [k \in 1..(n + 1) |-> OracleRow(k - 1, n)]

Terminates == <>(Len(rows) > n)
=============================================================================
