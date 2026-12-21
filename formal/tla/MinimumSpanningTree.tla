----------------------- MODULE MinimumSpanningTree ----------------------------
(***************************************************************************)
(* mst_kruskal from library.toml as a state machine, checked against the   *)
(* minimum_spanning_tree specification (the every-tree oracle below) for   *)
(* every set of at most MaxE edges over MaxN nodes with weights 0..MaxW     *)
(* (the input is a set: Kruskal never reads the order).                     *)
(*                                                                         *)
(*   parent = every node its own root                                      *)
(*   while an edge is unread and fewer than n - 1 are chosen:              *)
(*       take the lightest unread edge e                                    *)
(*       ru = find(e.u), rv = find(e.v)                                     *)
(*       if ru != rv: parent[max] = min; total += e.w; chosen += e         *)
(*                                                                         *)
(* Find walks the parent chain without compression (an operator cannot    *)
(* assign). Greedy = 1 is mst_component_decoy: the graph never checked     *)
(* for being disconnected, so the isolated nodes are silently dropped.     *)
(* TLC should report a violation (MinimumSpanningTree_decoy.cfg):          *)
(* edges 1-2 only with n = 3 gives 0, not "none".                           *)
(***************************************************************************)
EXTENDS Integers, FiniteSets, Sequences

CONSTANTS MaxN, MaxE, MaxW, Greedy

Nodes == 1..MaxN

Min(a, b) == IF a <= b THEN a ELSE b
Max(a, b) == IF a >= b THEN a ELSE b
EdgeSet == Nodes \X Nodes \X (0..MaxW)

VARIABLES n, edges, parent, total, chosen, read, pc
vars == <<n, edges, parent, total, chosen, read, pc>>

\* the root of x, walking the parent chain
RECURSIVE Find(_)
Find(x) == IF parent[x] = x THEN x ELSE Find(parent[x])

\* the nodes reachable from S over the edges of a set, by repeated closure
RECURSIVE Spread(_, _, _)
Spread(S, es, rounds) ==
    IF rounds = 0
    THEN S
    ELSE LET S2 == S \cup {y \in Nodes :
                             \E e \in es :
                                 (e[1] \in S /\ y = e[2]) \/ (e[2] \in S /\ y = e[1])}
         IN Spread(S2, es, rounds - 1)

\* the weights of a set of edges
RECURSIVE SumW(_)
SumW(es) ==
    IF es = {}
    THEN 0
    ELSE LET e == CHOOSE x \in es : TRUE
         IN e[3] + SumW(es \ {e})

\* the oracle: the lightest spanning tree, every n - 1 edge subset tried
Trees == {es \in SUBSET edges :
             Cardinality(es) = n - 1 /\ Spread({1}, es, n) = 1..n}

\* <<1, weight>> for a spanning tree, <<0, 0>> when the graph is disconnected
Oracle ==
    IF Trees = {}
    THEN <<0, 0>>
    ELSE LET totals == {SumW(es) : es \in Trees}
         IN <<1, CHOOSE t \in totals : \A u \in totals : t <= u>>

Init ==
    /\ n \in 1..MaxN
    /\ edges \in {es \in SUBSET EdgeSet :
                     Cardinality(es) <= MaxE /\ \A e \in es : e[1] <= n /\ e[2] <= n}
    /\ parent = [x \in Nodes |-> x]
    /\ total = 0
    /\ chosen = {}
    /\ read = {}
    /\ pc = IF n = 1 \/ edges = {} THEN "done" ELSE "scan"

\* one edge: the lightest unread one, joined when its ends differ
Step ==
    /\ pc = "scan"
    /\ LET rest == edges \ read
           e == CHOOSE x \in rest : \A f \in rest : x[3] <= f[3]
           ru == Find(e[1])
           rv == Find(e[2])
       IN /\ read' = read \cup {e}
          /\ IF ru # rv
             THEN /\ chosen' = chosen \cup {e}
                  /\ parent' = [parent EXCEPT ![Max(ru, rv)] = Min(ru, rv)]
                  /\ total' = total + e[3]
             ELSE /\ chosen' = chosen
                  /\ parent' = parent
                  /\ total' = total
    /\ pc' = IF read' = edges
             \/ (Greedy = 0 /\ Cardinality(chosen') = n - 1)
             THEN "done" ELSE "scan"
    /\ UNCHANGED <<n, edges>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

Result == IF Greedy = 1 \/ Cardinality(chosen) = n - 1 THEN <<1, total>> ELSE <<0, 0>>
-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 1..MaxN
    /\ edges \in SUBSET EdgeSet
    /\ parent \in [Nodes -> Nodes]
    /\ total \in -(MaxE * MaxW)..(MaxE * MaxW)
    /\ chosen \subseteq edges
    /\ read \subseteq edges
    /\ pc \in {"scan", "done"}

\* every root is the smallest node of its component, and the chosen edges
\* connect exactly the nodes that share a root
PartitionOK ==
    /\ \A x \in Nodes : Find(x) <= x
    /\ \A x, y \in Nodes : (Find(x) = Find(y)) <=> (y \in Spread({x}, chosen, n))

\* the total is the chosen edges' weights
TotalOK == total = SumW(chosen)

FinalCorrect == IF pc = "done" THEN Result = Oracle ELSE TRUE

Terminates == <>(pc = "done")
===============================================================================
