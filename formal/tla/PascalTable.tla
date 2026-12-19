------------------------------ MODULE PascalTable ------------------------------
(***************************************************************************)
(* pascal_rows from library.toml (the n >= 256 path) as a state machine,   *)
(* checked against the `pascal_table` specification for every n <= MaxN.   *)
(*                                                                         *)
(*   C = [[0] * (n + 1) for _ in range(n + 1)]; C[0][0] = 1                *)
(*   for i in range(1, n + 1):                                             *)
(*       prev, row = C[i - 1], C[i]                                        *)
(*       row[0] = row[i] = 1                                               *)
(*       row[1:i] = map(add, prev, islice(prev, 1, i))                     *)
(*   return C                                                              *)
(*                                                                         *)
(* The cutoff below 256 keeps the cell loop and is a speed rule, not a     *)
(* behaviour: it is not modelled.                                          *)
(*                                                                         *)
(* `adds` counts the add calls. The earlier form added across the zero     *)
(* padding, n + 1 adds a row, and lost to the cell loop on CI; values      *)
(* alone could not show it. AddsAreTriangle pins one add per interior      *)
(* cell, the cell loop's count.                                            *)
(*                                                                         *)
(* Pad = TRUE is pascal_rows. Pad = FALSE is pascal_ragged_decoy: each     *)
(* stored row stops at the diagonal (PascalTable_decoy.cfg). The one-row-  *)
(* short decoy has no model loop; it is checked in Python.                 *)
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

\* a row as stored: the full preallocated width, or (decoy) cut at the diagonal
Width(i, n) == IF Pad THEN n + 1 ELSE i + 1

VARIABLES n, rows, adds
vars == <<n, rows, adds>>

Init ==
    /\ n \in 0..MaxN
    /\ rows = << [j \in 1..Width(0, n) |-> IF j = 1 THEN 1 ELSE 0] >>
    /\ adds = 0

\* row i: both ends 1, the interior the previous row's adjacent sums (i - 1 adds),
\* the padding past the diagonal left at the preallocated 0
Step ==
    /\ Len(rows) <= n
    /\ LET i == Len(rows)
           prev == rows[i]
           new == [j \in 1..Width(i, n) |->
                     IF j = 1 \/ j = i + 1 THEN 1
                     ELSE IF j <= i THEN prev[j - 1] + prev[j]
                     ELSE 0]
       IN /\ rows' = Append(rows, new)
          /\ adds' = adds + (i - 1)
    /\ UNCHANGED n

Done == Len(rows) > n /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxN
    /\ Len(rows) \in 1..(n + 1)
    /\ adds \in Nat

\* every stored row is the oracle's row, entry for entry
RowsAreOracle == \A k \in 1..Len(rows) : rows[k] = OracleRow(k - 1, n)

\* one add per interior cell so far: rows 1..r-1 hold 0 + 1 + ... + (r - 2)
AddsAreTriangle == adds = ((Len(rows) - 1) * (Len(rows) - 2)) \div 2

FinalCorrect == Len(rows) > n => rows = [k \in 1..(n + 1) |-> OracleRow(k - 1, n)]

Terminates == <>(Len(rows) > n)
=============================================================================
