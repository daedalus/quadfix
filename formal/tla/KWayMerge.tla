------------------------------ MODULE KWayMerge ------------------------------
(***************************************************************************)
(* kway_heap as a merge machine: at every step the row with the smallest    *)
(* head is read (the smallest row index on ties, as sorted() is stable),    *)
(* checked against the k-way-merge oracle for every list of sorted rows    *)
(* with at most MaxRows rows of length at most MaxRow over Vals.            *)
(* Drop = TRUE is kway_emptyrow_decoy's cousin: the rest of a row is       *)
(* dropped after its head is read (TLC should report a violation).         *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxRows, MaxRow, Vals, Drop, Top

Sorted(s) == \A p \in 1..(Len(s) - 1) : s[p] <= s[p + 1]

OneRow == UNION {[1..m -> Vals] : m \in 0..MaxRow}

Rows == UNION {[1..k -> OneRow] : k \in 0..MaxRows}

SortedRows(rows) == \A j \in 1..Len(rows) : Sorted(rows[j])

VARIABLES rows, heads, out, pc
vars == <<rows, heads, out, pc>>

Init ==
    /\ rows \in Rows
    /\ SortedRows(rows)
    /\ heads = [j \in 1..Len(rows) |-> 1]
    /\ out = <<>>
    /\ pc = "loop"

\* the current head of row m, Top once the row is exhausted (Top above Vals)
Peek(m) == IF heads[m] <= Len(rows[m]) THEN rows[m][heads[m]] ELSE Top

\* read the smallest head; ties go to the smallest row index
Step ==
    /\ pc = "loop"
    /\ \E j \in 1..Len(rows) :
         /\ heads[j] <= Len(rows[j])
         /\ \A m \in 1..Len(rows) : Peek(j) <= Peek(m)
         /\ \A m \in 1..(j - 1) : Peek(m) /= Peek(j)
         /\ out' = Append(out, Peek(j))
         /\ heads' = [heads EXCEPT ![j] = IF Drop THEN Len(rows[j]) + 1 ELSE heads[j] + 1]
         /\ UNCHANGED <<rows, pc>>

Finish ==
    /\ pc = "loop"
    /\ \A j \in 1..Len(rows) : heads[j] > Len(rows[j])
    /\ pc' = "done"
    /\ UNCHANGED <<rows, heads, out>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Finish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step \/ Finish)

-----------------------------------------------------------------------------
TypeOK ==
    /\ rows \in Rows
    /\ SortedRows(rows)
    /\ \A j \in 1..Len(rows) : heads[j] \in 1..Len(rows[j]) + 1
    /\ pc \in {"loop", "done"}

\* stable insertion sort of a sequence
RECURSIVE Sort(_), Insert(_, _)
Insert(x, s) ==
    IF Len(s) = 0 THEN <<x>>
    ELSE IF x <= Head(s) THEN <<x>> \o s
    ELSE <<Head(s)>> \o Insert(x, Tail(s))
Sort(s) ==
    IF Len(s) = 0 THEN <<>> ELSE Insert(Head(s), Sort(Tail(s)))

\* the elements read so far: the first heads[m] - 1 of every row, concatenated
RECURSIVE Consumed(_, _, _)
Consumed(rr, hh, m) ==
    IF m = 0
    THEN <<>>
    ELSE Consumed(rr, hh, m - 1) \o [p \in 1..(hh[m] - 1) |-> rr[m][p]]

AllHeadsPast == [m \in 1..Len(rows) |-> Len(rows[m]) + 1]

\* what has been output is exactly the sorted consumed prefix
PrefixCorrect == out = Sort(Consumed(rows, heads, Len(rows)))

FinalCorrect ==
    pc = "done" => out = Sort(Consumed(rows, AllHeadsPast, Len(rows)))

Terminates == <>(pc = "done")
=============================================================================
