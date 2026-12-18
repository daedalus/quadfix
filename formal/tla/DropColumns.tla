------------------------------ MODULE DropColumns ------------------------------
(***************************************************************************)
(* drop_columns_mask from library.toml as a state machine, checked against *)
(* the drop_columns specification (the per-row filter oracle below) for    *)
(* every list of rows over 0..1 and every column list over 0..MaxCols,     *)
(* rows of length <= MaxLen, at most MaxRows rows, at most MaxCols columns. *)
(*                                                                         *)
(*   drop = set(columns)                                                    *)
(*   for row in rows:                                                      *)
(*       kept = []                                                         *)
(*       for i, ch in enumerate(row):                                       *)
(*           if i not in drop: kept.append(ch)                              *)
(*       out.append("".join(kept))                                          *)
(*                                                                         *)
(* OneBased = 1 is drop_columns_offbyone_decoy: the 0-based index is        *)
(* tested as if columns were 1-based, so column 1 drops position 0 instead *)
(* of position 1. TLC should report a violation (DropColumns_decoy.cfg):    *)
(* rows = <<<<0, 1>>>>, columns = <<1>> gives <<<<1>>>>, not <<<<0>>>>.     *)
(* The list-scan cost of the reference is the timed side, checked in       *)
(* Python; here the set membership is the algorithm's own step.           *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxRows, MaxLen, MaxCols, OneBased

Chars == 0..1

RowsInputs ==
    UNION { [1..m -> UNION {[1..l -> Chars] : l \in 0..MaxLen}] : m \in 0..MaxRows }

ColumnsInputs == UNION { [1..c -> 0..MaxCols] : c \in 0..MaxCols }

VARIABLES rows, columns, r, i, cur, out, pc
vars == <<rows, columns, r, i, cur, out, pc>>

ColSet == {columns[t] : t \in 1..Len(columns)}

\* the position rule of the machine: the decoy reads the index as 1-based
MachineDrop(pos) == IF OneBased = 1 THEN pos \in ColSet ELSE (pos - 1) \in ColSet

\* the oracle: row with the 0-based positions in columns removed
RECURSIVE KeepCorrect(_, _)
KeepCorrect(row, pos) ==
    IF pos > Len(row)
    THEN <<>>
    ELSE IF (pos - 1) \in ColSet
         THEN KeepCorrect(row, pos + 1)
         ELSE <<row[pos]>> \o KeepCorrect(row, pos + 1)

OracleRow(row) == KeepCorrect(row, 1)

\* the machine's kept characters of row, positions 1..stop
RECURSIVE KeepMachine(_, _, _)
KeepMachine(row, pos, stop) ==
    IF pos > stop
    THEN <<>>
    ELSE IF MachineDrop(pos)
         THEN KeepMachine(row, pos + 1, stop)
         ELSE <<row[pos]>> \o KeepMachine(row, pos + 1, stop)

Init ==
    /\ rows \in RowsInputs
    /\ columns \in ColumnsInputs
    /\ r = 1
    /\ i = 1
    /\ cur = <<>>
    /\ out = <<>>
    /\ pc = IF Len(rows) = 0 THEN "done" ELSE "row"

\* keep or drop character i of row r
Step ==
    /\ pc = "row"
    /\ i <= Len(rows[r])
    /\ cur' = IF MachineDrop(i) THEN cur ELSE Append(cur, rows[r][i])
    /\ i' = i + 1
    /\ UNCHANGED <<rows, columns, r, out, pc>>

\* the row is finished: flush it and start the next
FinishRow ==
    /\ pc = "row"
    /\ i > Len(rows[r])
    /\ out' = Append(out, cur)
    /\ cur' = <<>>
    /\ i' = 1
    /\ r' = r + 1
    /\ pc' = IF r = Len(rows) THEN "done" ELSE "row"
    /\ UNCHANGED <<rows, columns>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ FinishRow \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step \/ FinishRow)

-----------------------------------------------------------------------------
TypeOK ==
    /\ rows \in RowsInputs
    /\ columns \in ColumnsInputs
    /\ r \in 1..(Len(rows) + 1)
    /\ i \in 1..(MaxLen + 1)
    /\ cur \in UNION {[1..l -> Chars] : l \in 0..MaxLen}
    /\ out \in UNION {[1..m -> UNION {[1..l -> Chars] : l \in 0..MaxLen}] : m \in 0..MaxRows}
    /\ pc \in {"row", "done"}

\* every flushed row already equals its oracle
PrefixCorrect ==
    /\ Len(out) <= Len(rows)
    /\ \A t \in 1..Len(out) : out[t] = OracleRow(rows[t])

\* the open row holds exactly the kept characters scanned so far
CurrentCorrect == pc = "row" => cur = KeepMachine(rows[r], 1, i - 1)

FinalCorrect == pc = "done" => out = [t \in 1..Len(rows) |-> OracleRow(rows[t])]

Terminates == <>(pc = "done")
===============================================================================
