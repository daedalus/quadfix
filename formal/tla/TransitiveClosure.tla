--------------------------- MODULE TransitiveClosure ------------------------
(***************************************************************************)
(* closure_bitset from library.toml as a state machine, checked against    *)
(* the `transitive_closure` specification (oracle_transitive_closure) for  *)
(* every graph on n <= MaxN nodes. Rows are sets of columns: bit j of      *)
(* row i is j \in rows[i], and the big-int OR is a set union. Below 8      *)
(* nodes the library runs the plain triple loop (the reference form).      *)
(*                                                                         *)
(*   for k in range(n):                                                    *)
(*       for i in range(n):                                                *)
(*           if rows[i] & (1 << k):                                        *)
(*               rows[i] |= rows[k]                                        *)
(*                                                                         *)
(* Swap = TRUE is closure_swapped_order_decoy (i outer, k inner). TLC      *)
(* should report a violation (TransitiveClosure_decoy.cfg).                *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS MaxN, Swap

VARIABLES n, g, rows, a, b, pc
vars == <<n, g, rows, a, b, pc>>

\* g[i][j] = 1: an edge i -> j
Nbr(i) == {j \in 0..(n - 1) : g[i][j] = 1}

\* the loop indices: a is the outer one, b the inner one
K == IF Swap THEN b ELSE a
I == IF Swap THEN a ELSE b

Init ==
    /\ n \in 0..MaxN
    /\ g \in [0..(n - 1) -> [0..(n - 1) -> {0, 1}]]
    /\ rows = [i \in 0..(n - 1) |-> {j \in 0..(n - 1) : g[i][j] = 1}]
    /\ a = 0
    /\ b = 0
    /\ pc = "loop"

\* if rows[i] & (1 << k): rows[i] |= rows[k]
Step ==
    /\ pc = "loop"
    /\ IF a = n
       THEN pc' = "done" /\ UNCHANGED <<a, b, rows>>
       ELSE /\ rows' = IF K \in rows[I]
                       THEN [rows EXCEPT ![I] = rows[I] \cup rows[K]]
                       ELSE rows
            /\ IF b + 1 = n
               THEN a' = a + 1 /\ b' = 0
               ELSE a' = a /\ b' = b + 1
            /\ UNCHANGED pc
    /\ UNCHANGED <<n, g>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
\* The oracle: a node reached by a walk of >= 1 edges, grown n times from the neighbours.
RECURSIVE Walk(_, _)
Walk(i, m) ==
    IF m = 0 THEN Nbr(i)
    ELSE Walk(i, m - 1) \cup UNION {Nbr(v) : v \in Walk(i, m - 1)}

\* The Warshall recurrence: R(s, x, y) holds when x reaches y with intermediates in 0..s-1.
RECURSIVE R(_, _, _)
R(s, x, y) ==
    IF s = 0 THEN y \in Nbr(x)
    ELSE R(s - 1, x, y) \/ (R(s - 1, x, s - 1) /\ R(s - 1, s - 1, y))

TypeOK ==
    /\ n \in 0..MaxN
    /\ a \in 0..n
    /\ b \in 0..(IF n = 0 THEN 0 ELSE n - 1)
    /\ pc \in {"loop", "done"}

\* Rows already visited in this stage hold stage k + 1, the others stage k.
StageCorrect ==
    (pc = "loop" /\ a < n /\ ~Swap) =>
        \A x \in 0..(n - 1) :
            rows[x] = {y \in 0..(n - 1) : R(IF x < b THEN a + 1 ELSE a, x, y)}

\* Same result as the oracle.
FinalCorrect ==
    pc = "done" => \A x \in 0..(n - 1) : rows[x] = Walk(x, n)

Terminates == <>(pc = "done")
=============================================================================
