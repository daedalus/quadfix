------------------------- MODULE TravellingSalesman -------------------------
(***************************************************************************)
(* tsp_held_karp as a state machine: one transition per set size. layer    *)
(* maps every set of `size` visited nodes (0 left out) and a last node j   *)
(* in it to the cheapest path from 0 through the set ending in j; the next *)
(* layer reads only this one. The oracle takes the minimum over every      *)
(* order of the nodes, there and back, for every n <= MaxN and every       *)
(* directed cost matrix over Vals.                                         *)
(* Mode = "nearest" is tsp_nearest_decoy (always the nearest node left)    *)
(* and Mode = "open" is tsp_open_path_decoy (no way home): both should     *)
(* violate FinalCorrect. The scan the code keeps below 7 nodes and for     *)
(* anything but exact ints is the oracle itself and is not modelled.       *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxN, Vals, Mode

Nodes == 0..MaxN - 1

SetMin(S) == CHOOSE x \in S : \A y \in S : x <= y

VARIABLES n, dist, size, layer, result, pc
vars == <<n, dist, size, layer, result, pc>>

Others == 1..n - 1

\* the cost of every order of S walked from `at`, the way on from the last node
\* being `home` (one cost per order)
RECURSIVE Walks(_, _, _)
Walks(at, S, home) ==
    IF S = {} THEN {home[at]}
    ELSE UNION {{dist[at][j] + c : c \in Walks(j, S \ {j}, home)} : j \in S}

Oracle ==
    IF n = 0 THEN 0
    ELSE SetMin(Walks(0, Others, [k \in Nodes |-> dist[k][0]]))

\* the nearest node left first, the lowest number on a tie, then home
RECURSIVE Nearest(_, _)
Nearest(at, S) ==
    IF S = {} THEN dist[at][0]
    ELSE LET j == CHOOSE x \in S : \A y \in S :
                    dist[at][x] < dist[at][y] \/ (dist[at][x] = dist[at][y] /\ x <= y)
         IN dist[at][j] + Nearest(j, S \ {j})

Sets(k) == {S \in SUBSET Others : Cardinality(S) = k}

\* cells outside the n x n matrix are 0, and so is a diagonal no tour uses
Init ==
    /\ n \in 0..MaxN
    /\ dist \in [Nodes -> [Nodes -> Vals \cup {0}]]
    /\ \A i, j \in Nodes :
           (i >= n \/ j >= n \/ (i = j /\ n > 1)) => dist[i][j] = 0
    /\ size = 1
    /\ layer = [S \in Sets(1) |-> [j \in S |-> dist[0][j]]]
    /\ result = 0
    /\ pc = "grow"

Grow ==
    /\ pc = "grow"
    /\ size < n - 1
    /\ layer' = [S \in Sets(size + 1) |->
           [j \in S |-> SetMin({layer[S \ {j}][k] + dist[k][j] : k \in S \ {j}})]]
    /\ size' = size + 1
    /\ UNCHANGED <<n, dist, result, pc>>

Finish ==
    /\ pc = "grow"
    /\ size >= n - 1
    /\ result' =
           IF n = 0 THEN 0
           ELSE IF Mode = "nearest" THEN Nearest(0, Others)
           ELSE IF n = 1 THEN dist[0][0]
           ELSE SetMin({layer[Others][k] + (IF Mode = "open" THEN 0 ELSE dist[k][0]) :
                            k \in Others})
    /\ pc' = "done"
    /\ UNCHANGED <<n, dist, size, layer>>

Done == pc = "done" /\ UNCHANGED vars

Next == Grow \/ Finish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Grow \/ Finish)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxN
    /\ size \in 1..MaxN
    /\ DOMAIN layer = Sets(size)
    /\ pc \in {"grow", "done"}

\* each cell is the cheapest path 0 -> (S without j, any order) -> j
LayerExact ==
    \A S \in DOMAIN layer : \A j \in S :
        layer[S][j] = SetMin(Walks(0, S \ {j}, [k \in Nodes |-> dist[k][j]]))

FinalCorrect == pc = "done" => result = Oracle

Terminates == <>(pc = "done")
=============================================================================
