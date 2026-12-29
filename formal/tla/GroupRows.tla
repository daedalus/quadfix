---------------------------- MODULE GroupRows ----------------------------
(***************************************************************************)
(* group_rows_dict from library.toml as a state machine, checked against   *)
(* the `group_rows` specification on every list of length <= MaxLen of rows *)
(* <<a, b>> over Vals (grouped by the whole row).                         *)
(*                                                                         *)
(*   groups = {}                                                         *)
(*   for row in rows:                                                    *)
(*       key = row                                                        *)
(*       if key not in groups: groups[key] = 0                          *)
(*       groups[key] += 1                                                *)
(*   return [(key, groups[key]) for key in groups]  # insertion order    *)
(*                                                                         *)
(* The model keeps `count` as a function from keys to counts and `order`  *)
(* as the sequence of keys in first-appearance order. One step consumes    *)
(* one row.                                                               *)
(*                                                                         *)
(* FirstOnly = TRUE is group_rows_first_column_decoy: it groups by the    *)
(* first column only, so <<1, 1>> and <<1, 2>> become one group of 2      *)
(* (GroupRows_decoy.cfg). TLC should report a violation of FinalCorrect.  *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS Vals, MaxLen, FirstOnly

Inputs == UNION { [1..m -> Vals \X Vals] : m \in 0..MaxLen }
\* 0 is never in Vals: it is the first-column decoy's second coordinate
AllKeys == Vals \X (Vals \cup {0})

\* the key a row is grouped by; the decoy reads only its first column
KeyOf(row) == IF FirstOnly THEN <<row[1], 0>> ELSE row

\* oracle_group_rows: distinct rows in first-appearance order
RECURSIVE FirstRows(_)
FirstRows(seq) ==
    IF Len(seq) = 0
    THEN <<>>
    ELSE <<seq[1]>> \o FirstRows(SelectSeq(Tail(seq), LAMBDA r : r # seq[1]))

OracleResult(rows) ==
    [k \in 1..Len(FirstRows(rows)) |->
        [key |-> FirstRows(rows)[k],
         count |-> Len(SelectSeq(rows, LAMBDA r : r = FirstRows(rows)[k]))]]

VARIABLES rows, i, count, order, pc
vars == <<rows, i, count, order, pc>>

Init ==
    /\ rows \in Inputs
    /\ i = 1
    /\ count = [k \in AllKeys |-> 0]
    /\ order = <<>>
    /\ pc = "loop"

\* one row: count it and record its key the first time it appears
Step ==
    /\ pc = "loop"
    /\ IF i > Len(rows)
       THEN /\ pc' = "done"
            /\ UNCHANGED <<i, count, order>>
       ELSE /\ LET key == KeyOf(rows[i])
              IN /\ count' = [count EXCEPT ![key] = count[key] + 1]
                 /\ order' = IF count[key] = 0 THEN Append(order, key) ELSE order
                 /\ i' = i + 1
                 /\ pc' = "loop"
    /\ UNCHANGED rows

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ rows \in Inputs
    /\ i \in 1..(MaxLen + 1)
    /\ count \in [AllKeys -> 0..MaxLen]
    /\ order \in UNION { [1..m -> AllKeys] : m \in 0..MaxLen }
    /\ pc \in {"loop", "done"}

\* the counts so far are exactly the counts in the prefix read
PrefixCounts ==
    \A k \in AllKeys :
        count[k] = Len(SelectSeq(SubSeq(rows, 1, i - 1), LAMBDA r : KeyOf(r) = k))

Result ==
    [k \in 1..Len(order) |->
        [key |-> order[k], count |-> count[order[k]]]]

FinalCorrect == pc = "done" => Result = OracleResult(rows)

Terminates == <>(pc = "done")
=============================================================================
