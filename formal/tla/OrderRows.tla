---------------------------- MODULE OrderRows ----------------------------
(***************************************************************************)
(* order_rows_sorted from library.toml, modelled as two stable insertion   *)
(* passes (least significant key first), checked against the ordering rule *)
(* on every list of length <= MaxLen of rows <<a, b, id>> with a, b in    *)
(* Vals and id = the row's input position. NULL is 0 (not a value of Vals).*)
(*                                                                         *)
(* The ordering rule: rows are ordered by key (a, descending if Desc1),    *)
(* ties broken by the next key (b, descending if Desc2), and a NULL or     *)
(* missing value sorts last whatever the direction. Stability means rows    *)
(* with equal keys keep their input order, which is why id is carried.      *)
(*                                                                         *)
(* The implementation inserts each row at the end of the prefix that does  *)
(* not come strictly after it (InsertPos), so `out` is sorted after every  *)
(* step (OutSorted) and stable. The oracle is the same rule written as      *)
(* repeated first-minimum selection (OraclePass).                         *)
(*                                                                         *)
(* NullsFirst = TRUE is order_rows_none_first_decoy: NULLs sort first on   *)
(* every key, so a row with a = NULL moves before a = 1                   *)
(* (OrderRows_decoy.cfg). TLC should report a violation of FinalCorrect.   *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS Vals, MaxLen, Desc1, Desc2, NullsFirst

NULL == 0
All == Vals \cup {NULL}
PairSeqs == UNION { [1..m -> All \X All] : m \in 0..MaxLen }
RowSeqs == UNION { [1..m -> All \X All \X (1..MaxLen)] : m \in 0..MaxLen }

\* rows carry their input position as `id` so stability is observable
Rows(seq) == [i \in 1..Len(seq) |-> <<seq[i][1], seq[i][2], i>>]

\* strict comparison of two rows on column col (1 or 2); NULL is 0
Before(r, t, col, desc, nulls_first) ==
    LET vr == r[col] vt == t[col]
    IN IF vr = NULL /\ vt = NULL THEN FALSE
       ELSE IF vr = NULL THEN nulls_first
       ELSE IF vt = NULL THEN ~nulls_first
       ELSE IF desc THEN vr > vt ELSE vr < vt

ImplBefore(r, t, col, desc) == Before(r, t, col, desc, NullsFirst)
TrueBefore(r, t, col, desc) == Before(r, t, col, desc, FALSE)

\* first index of a minimum under TrueBefore: ties go to the leftmost
RECURSIVE MinIdxFrom(_, _, _, _)
MinIdxFrom(seq, col, desc, i) ==
    IF i >= Len(seq)
    THEN Len(seq)
    ELSE LET rest == MinIdxFrom(seq, col, desc, i + 1)
         IN IF TrueBefore(seq[rest], seq[i], col, desc) THEN rest ELSE i

\* the ordering rule: take the first minimum repeatedly
RECURSIVE OraclePass(_, _, _)
OraclePass(seq, col, desc) ==
    IF Len(seq) = 0
    THEN <<>>
    ELSE LET i == MinIdxFrom(seq, col, desc, 1)
             rest == SubSeq(seq, 1, i - 1) \o SubSeq(seq, i + 1, Len(seq))
         IN <<seq[i]>> \o OraclePass(rest, col, desc)

\* pass 1 sorts by b (column 2), pass 2 by a (column 1)
Oracle(rows) == OraclePass(OraclePass(rows, 2, Desc2), 1, Desc1)

\* position after the last row that does not come strictly after item
InsertPos(out, item, col, desc) ==
    1 + Cardinality({k \in 1..Len(out) : ~ImplBefore(item, out[k], col, desc)})

InsertAt(seq, item, pos) ==
    SubSeq(seq, 1, pos - 1) \o <<item>> \o SubSeq(seq, pos, Len(seq))

VARIABLES pairs, rows, phase, remaining, out, pc
vars == <<pairs, rows, phase, remaining, out, pc>>

Init ==
    /\ pairs \in PairSeqs
    /\ rows = Rows(pairs)
    /\ phase = 1
    /\ remaining = rows
    /\ out = <<>>
    /\ pc = "insert"

\* insert the next row into the sorted prefix of the current pass
InsertStep ==
    /\ pc = "insert"
    /\ Len(remaining) > 0
    /\ LET col == IF phase = 1 THEN 2 ELSE 1
            desc == IF phase = 1 THEN Desc2 ELSE Desc1
            item == remaining[1]
            pos == InsertPos(out, item, col, desc)
       IN /\ out' = InsertAt(out, item, pos)
          /\ remaining' = Tail(remaining)
    /\ UNCHANGED <<pairs, rows, phase, pc>>

\* pass 1 done: sort its result by column 1; pass 2 done: finish
NextPhase ==
    /\ pc = "insert"
    /\ Len(remaining) = 0
    /\ IF phase = 1
       THEN /\ phase' = 2
            /\ remaining' = out
            /\ out' = <<>>
            /\ pc' = "insert"
            /\ UNCHANGED <<pairs, rows>>
       ELSE /\ pc' = "done"
            /\ UNCHANGED <<pairs, rows, phase, remaining, out>>

Done == pc = "done" /\ UNCHANGED vars

Next == InsertStep \/ NextPhase \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(InsertStep \/ NextPhase)

-----------------------------------------------------------------------------
TypeOK ==
    /\ pairs \in PairSeqs
    /\ rows \in RowSeqs
    /\ phase \in {1, 2}
    /\ remaining \in RowSeqs
    /\ out \in RowSeqs
    /\ pc \in {"insert", "done"}

\* the current pass keeps `out` sorted under the comparator
OutSorted ==
    pc = "insert" =>
        \A k \in 1..(Len(out) - 1) :
            ~ImplBefore(
                out[k + 1],
                out[k],
                IF phase = 1 THEN 2 ELSE 1,
                IF phase = 1 THEN Desc2 ELSE Desc1
            )

FinalCorrect == pc = "done" => out = Oracle(rows)

Terminates == <>(pc = "done")
=============================================================================
