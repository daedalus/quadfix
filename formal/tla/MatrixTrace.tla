----------------------------- MODULE MatrixTrace -----------------------------
(***************************************************************************)
(* trace_diagonal from library.toml as a state machine, checked against    *)
(* the `matrix_trace` specification (oracle_matrix_trace: every cell       *)
(* (r, c) with r = c, row by row) on every list of at most MaxRows rows,   *)
(* each of length <= MaxLen over Vals (ragged rows included).              *)
(*                                                                         *)
(*   total = 0                                                             *)
(*   for i in range(len(m)):                                               *)
(*       if i < len(m[i]): total += m[i][i]                                *)
(*                                                                         *)
(* Rows and columns are 1-based here. Square = FALSE is trace_diagonal.    *)
(* Square = TRUE is trace_square_decoy: the length check dropped, so a     *)
(* row too short for the diagonal raises IndexError (err). TLC should      *)
(* report a violation (MatrixTrace_decoy.cfg): m = <<<<>>>> raises, the    *)
(* oracle gives 0.                                                         *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxRows, MaxLen, Square

\* the cfg parser rejects negative literals, so the values are fixed here
Vals == -1..1

Rows == UNION { [1..l -> Vals] : l \in 0..MaxLen }
Inputs == UNION { [1..k -> Rows] : k \in 0..MaxRows }

\* oracle_matrix_trace: the diagonal cells among columns 1..q of row r
RECURSIVE RowDiag(_, _, _)
RowDiag(x, r, q) ==
    IF q = 0 THEN 0 ELSE RowDiag(x, r, q - 1) + (IF q = r THEN x[r][q] ELSE 0)

\* ... summed over rows 1..p
RECURSIVE Oracle(_, _)
Oracle(x, p) == IF p = 0 THEN 0 ELSE Oracle(x, p - 1) + RowDiag(x, p, Len(x[p]))

VARIABLES m, i, total, err
vars == <<m, i, total, err>>

Init ==
    /\ m \in Inputs
    /\ i = 1
    /\ total = 0
    /\ err = FALSE

\* one row: its diagonal cell if the row reaches it
Step ==
    /\ i <= Len(m)
    /\ ~err
    /\ IF i <= Len(m[i])
          THEN /\ total' = total + m[i][i]
               /\ i' = i + 1
               /\ UNCHANGED err
          ELSE IF Square
                  THEN /\ err' = TRUE
                       /\ UNCHANGED <<total, i>>
                  ELSE /\ i' = i + 1
                       /\ UNCHANGED <<total, err>>
    /\ UNCHANGED m

Done == (i > Len(m) \/ err) /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ m \in Inputs
    /\ i \in 1..(MaxRows + 1)
    /\ total \in (-MaxRows)..MaxRows
    /\ err \in BOOLEAN

\* the IndexError of the decoy never happens
NoError == ~err

\* the total holds the oracle of the rows scanned so far
PrefixCorrect == ~err => total = Oracle(m, i - 1)

FinalCorrect == i > Len(m) => total = Oracle(m, Len(m))

Terminates == <>(i > Len(m) \/ err)
=============================================================================
