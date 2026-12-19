--------------------------- MODULE SetMatrixZeroes ---------------------------
(***************************************************************************)
(* zeroes_marks from library.toml as a state machine, checked against the  *)
(* `set_matrix_zeroes` specification (oracle_set_matrix_zeroes: cell      *)
(* (r, c) is 0 when row r or column c of the input holds a 0) on every    *)
(* list of at most MaxRows rows, each of length <= MaxLen over 0..1        *)
(* (ragged rows included).                                                 *)
(*                                                                         *)
(*   zero_rows, zero_cols = set(), set()                                   *)
(*   for i, row in enumerate(m):                     # pass 1: one cell    *)
(*       for j, v in enumerate(row):                 #   per step          *)
(*           if v == 0: zero_rows.add(i); zero_cols.add(j)                 *)
(*   out = [[0 if i in zero_rows or j in zero_cols else v                  *)
(*           for j, v in enumerate(row)] for i, row in enumerate(m)]       *)
(*                                                   # pass 2: one row     *)
(*                                                   #   per step          *)
(*                                                                         *)
(* Form = "marks" is zeroes_marks. Form = "cascade" is                     *)
(* zeroes_cascade_decoy: a copy scanned and cleared in place, so written   *)
(* zeros clear more rows and columns. TLC should report a violation        *)
(* (SetMatrixZeroes_decoy.cfg): <<<<0, 1>>, <<1, 1>>>> gives all zeros,     *)
(* not <<<<0, 0>>, <<0, 1>>>>.                                             *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxRows, MaxLen, Form

Vals == 0..1
Rows == UNION { [1..l -> Vals] : l \in 0..MaxLen }
Inputs == UNION { [1..k -> Rows] : k \in 0..MaxRows }

ZeroInRow(x, r) == \E t \in 1..Len(x[r]) : x[r][t] = 0
ZeroInCol(x, c) == \E q \in 1..Len(x) : c <= Len(x[q]) /\ x[q][c] = 0

\* oracle_set_matrix_zeroes
Oracle(x) ==
    [r \in 1..Len(x) |->
        [c \in 1..Len(x[r]) |-> IF ZeroInRow(x, r) \/ ZeroInCol(x, c) THEN 0 ELSE x[r][c]]]

\* one cleared row and column of g (the cascade decoy's write)
Clear(g, r0, c0) ==
    [r \in 1..Len(g) |-> [c \in 1..Len(g[r]) |-> IF r = r0 \/ c = c0 THEN 0 ELSE g[r][c]]]

VARIABLES m, zr, zc, out, i, j, pc
vars == <<m, zr, zc, out, i, j, pc>>

Init ==
    /\ m \in Inputs
    /\ zr = {}
    /\ zc = {}
    /\ out = IF Form = "cascade" THEN m ELSE <<>>
    /\ i = 1
    /\ j = 1
    /\ pc = IF Form = "cascade" THEN "scan" ELSE "mark"

\* the next cell of the row-major walk over x, rows past the end finish
Advance(x, done) ==
    IF j < Len(x[i]) THEN /\ j' = j + 1 /\ UNCHANGED <<i, pc>>
    ELSE /\ i' = i + 1
         /\ j' = 1
         /\ pc' = IF i = Len(x) THEN done ELSE pc

\* pass 1: one cell, its row and column marked if it is 0
Mark ==
    /\ pc = "mark"
    /\ IF Len(m) = 0
          THEN /\ pc' = "build" /\ UNCHANGED <<zr, zc, i, j>>
          ELSE IF Len(m[i]) = 0
                  THEN /\ i' = i + 1
                       /\ j' = 1
                       /\ pc' = IF i = Len(m) THEN "build" ELSE pc
                       /\ UNCHANGED <<zr, zc>>
                  ELSE /\ zr' = IF m[i][j] = 0 THEN zr \cup {i} ELSE zr
                       /\ zc' = IF m[i][j] = 0 THEN zc \cup {j} ELSE zc
                       /\ Advance(m, "build")
    /\ UNCHANGED <<m, out>>

\* pass 2: one output row from the marks
Build ==
    /\ pc = "build"
    /\ IF Len(out) = Len(m)
          THEN pc' = "done" /\ UNCHANGED out
          ELSE LET r == Len(out) + 1
               IN /\ out' = Append(out,
                        [c \in 1..Len(m[r]) |-> IF r \in zr \/ c \in zc THEN 0 ELSE m[r][c]])
                  /\ UNCHANGED pc
    /\ UNCHANGED <<m, zr, zc, i, j>>

\* the decoy: one cell of the copy, cleared in place when it reads 0
Cascade ==
    /\ pc = "scan"
    /\ IF Len(out) = 0
          THEN /\ pc' = "done" /\ UNCHANGED <<out, i, j>>
          ELSE IF Len(out[i]) = 0
                  THEN /\ i' = i + 1
                       /\ j' = 1
                       /\ pc' = IF i = Len(out) THEN "done" ELSE pc
                       /\ UNCHANGED out
                  ELSE /\ out' = IF out[i][j] = 0 THEN Clear(out, i, j) ELSE out
                       /\ Advance(out, "done")
    /\ UNCHANGED <<m, zr, zc>>

Done == pc = "done" /\ UNCHANGED vars

Next == Mark \/ Build \/ Cascade \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Mark \/ Build \/ Cascade)

-----------------------------------------------------------------------------
TypeOK ==
    /\ m \in Inputs
    /\ zr \subseteq 1..MaxRows
    /\ zc \subseteq 1..MaxLen
    /\ i \in 1..(MaxRows + 1)
    /\ j \in 1..(MaxLen + 1)
    /\ pc \in {"mark", "build", "scan", "done"}

\* after pass 1 the marks are exactly the zero rows and zero columns
MarksExact ==
    (Form = "marks" /\ pc \in {"build", "done"}) =>
        /\ zr = {r \in 1..Len(m) : ZeroInRow(m, r)}
        /\ zc = {c \in 1..MaxLen : ZeroInCol(m, c)}

\* every built row already equals its oracle row
PrefixCorrect ==
    Form = "marks" => \A t \in 1..Len(out) : out[t] = Oracle(m)[t]

FinalCorrect == pc = "done" => out = Oracle(m)

Terminates == <>(pc = "done")
=============================================================================
