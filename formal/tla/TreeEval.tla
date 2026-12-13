------------------------------ MODULE TreeEval ------------------------------
(***************************************************************************)
(* tree_eval_bottom_up from library.toml as a state machine, checked       *)
(* against the `tree_eval` specification (oracle_tree_eval) on a full      *)
(* binary tree of height 2 in heap order: internal nodes 0..2, leaves at   *)
(* nodes 3..6, k = 2. Every leaf assignment and every triple of 2 x 2      *)
(* tables is explored: table t is the bit mask of its four entries,        *)
(* entry (a, b) = bit 2a + b of t.                                         *)
(*                                                                         *)
(*   values = [0] * 3 + leaves                                             *)
(*   for i in 2, 1, 0: values[i] = tables[i][values[2i+1]][values[2i+2]]   *)
(*   result = values[0]                                                    *)
(*                                                                         *)
(* Mode = "swap" is tree_eval_swapped_decoy (left and right exchanged).    *)
(* Mode = "level" is tree_eval_level_table_decoy (the first table of the   *)
(* level for every node of it). TLC should report a NodeExact or           *)
(* FinalCorrect violation (TreeEval_swap_decoy.cfg, _level_decoy.cfg).     *)
(***************************************************************************)
EXTENDS Integers

CONSTANT Mode

Entry(t, a, b) == (t \div (2 ^ (2 * a + b))) % 2

RECURSIVE Val(_, _, _)
\* value of node i from the oracle's recursion
Val(i, ts, ls) ==
    IF i >= 3 THEN ls[i - 3]
    ELSE Entry(ts[i], Val(2 * i + 1, ts, ls), Val(2 * i + 2, ts, ls))

\* the table the library variant applies at node i
TableAt(i, ts) ==
    IF Mode = "level" /\ i \in {1, 2} THEN ts[1] ELSE ts[i]

Combine(i, ts, l, r) ==
    IF Mode = "swap" THEN Entry(TableAt(i, ts), r, l) ELSE Entry(TableAt(i, ts), l, r)

VARIABLES ts, ls, vals, i, pc
vars == <<ts, ls, vals, i, pc>>

Init ==
    /\ ts \in [0..2 -> 0..15]
    /\ ls \in [0..3 -> 0..1]
    /\ vals = [j \in 0..6 |-> IF j >= 3 THEN ls[j - 3] ELSE 0]
    /\ i = 2
    /\ pc = "run"

Step ==
    /\ pc = "run"
    /\ vals' = [vals EXCEPT ![i] = Combine(i, ts, vals[2 * i + 1], vals[2 * i + 2])]
    /\ IF i = 0
       THEN /\ pc' = "done" /\ i' = 0
       ELSE /\ pc' = "run" /\ i' = i - 1
    /\ UNCHANGED <<ts, ls>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ ts \in [0..2 -> 0..15]
    /\ ls \in [0..3 -> 0..1]
    /\ vals \in [0..6 -> 0..1]
    /\ i \in 0..2
    /\ pc \in {"run", "done"}

\* every node already computed holds the oracle's value for it
NodeExact ==
    \A j \in 0..6 :
        (j > i \/ pc = "done") => vals[j] = Val(j, ts, ls)

\* The root equals the oracle's value.
FinalCorrect == pc = "done" => vals[0] = Val(0, ts, ls)

Terminates == <>(pc = "done")
=============================================================================
