----------------------- MODULE LongestDagPath -----------------------
(***************************************************************************)
(* ldp_topo as a state machine: one transition per settled node of        *)
(* Kahn's order. A settle step takes order[i], relaxes dist along its     *)
(* edges, decrements the indegrees and appends the freshly ready          *)
(* successors to the order. The oracle tries every vertex order and      *)
(* keeps the longest run of consecutive edges.                            *)
(* Mode = "bfs" is ldp_bfs_decoy (each node keeps its first discovery    *)
(* depth, the BFS depth: 0 -> 1 -> 2 beside 0 -> 2 gives 1, not 2) and    *)
(* Mode = "nodes" is ldp_nodes_decoy (vertices counted instead of edges:  *)
(* a single edge gives 2, not 1): both should violate FinalCorrect.     *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets, TLC

CONSTANTS MaxN, Mode

Min(a, b) == IF a <= b THEN a ELSE b
Max(a, b) == IF a >= b THEN a ELSE b

\* every DAG on MaxN nodes: adj[u] holds only successors above u, so the
\* graph is acyclic by construction
Dags ==
    {adj \in [1..MaxN -> SUBSET (1..MaxN)] :
        \A u \in 1..MaxN : \A v \in adj[u] : v > u}

\* all vertex orders as sequences
RECURSIVE PermSeqs(_)
PermSeqs(S) ==
    IF S = {} THEN {<< >>}
    ELSE UNION { {Append(p, e) : p \in PermSeqs(S \ {e})} : e \in S }

\* the longest run of consecutive edges along a vertex order, from position i
RECURSIVE RunFrom(_, _, _)
RunFrom(perm, adj, i) ==
    IF i >= Len(perm) THEN 0
    ELSE IF perm[i + 1] \in adj[perm[i]]
         THEN 1 + RunFrom(perm, adj, i + 1)
         ELSE 0

\* the longest run of consecutive edges anywhere along a vertex order
RECURSIVE MaxRunOf(_, _)
MaxRunOf(p, adj) ==
    IF Len(p) = 0 THEN 0
    ELSE Max(RunFrom(p, adj, 1), MaxRunOf(Tail(p), adj))

RECURSIVE BestRun(_, _)
BestRun(adj, S) ==
    IF S = {} THEN 0
    ELSE LET p == CHOOSE x \in S : TRUE
         IN Max(MaxRunOf(p, adj), BestRun(adj, S \ {p}))

Oracle(adj) == BestRun(adj, PermSeqs(1..MaxN))

\* append a set of vertices as a sequence (the order inside the ready set
\* is Kahn's nondeterministic choice)
RECURSIVE PushAll(_, _)
PushAll(q, s) ==
    IF s = {} THEN q
    ELSE LET v == CHOOSE e \in s : TRUE IN PushAll(Append(q, v), s \ {v})

IndegOf(adj) == [u \in 1..MaxN |-> Cardinality({w \in 1..MaxN : u \in adj[w]})]

VARIABLES adj, indeg, dist, order, i, pc
vars == <<adj, indeg, dist, order, i, pc>>

Init ==
    /\ adj \in Dags
    /\ indeg = IndegOf(adj)
    /\ dist = [u \in 1..MaxN |-> IF Mode = "nodes" THEN 1 ELSE 0]
    /\ order = PushAll(<< >>, {u \in 1..MaxN : indeg[u] = 0})
    /\ i = 1
    /\ pc = "settle"

\* settle order[i]: relax its edges (the topological max; the BFS decoy only
\* sets a first depth), decrement indegrees, append the freshly ready
SettleStep ==
    /\ pc = "settle"
    /\ i <= Len(order)
    /\ LET u == order[i]
       IN /\ i' = i + 1
          /\ dist' = [v \in 1..MaxN |->
                IF v \in adj[u]
                THEN IF Mode = "bfs" /\ dist[v] # 0
                     THEN dist[v]
                     ELSE IF Mode = "bfs"
                          THEN dist[u] + 1
                          ELSE Max(dist[v], dist[u] + 1)
                ELSE dist[v]]
          /\ order' = order \o PushAll(<< >>, {v \in adj[u] : indeg[v] = 1})
          /\ indeg' = [v \in 1..MaxN |-> IF v \in adj[u] THEN indeg[v] - 1 ELSE indeg[v]]
          /\ UNCHANGED <<adj, pc>>

DoneStep ==
    /\ pc = "settle"
    /\ i > Len(order)
    /\ pc' = "done"
    /\ UNCHANGED <<adj, indeg, dist, order, i>>

Finish == pc = "done" /\ UNCHANGED vars

Next == SettleStep \/ DoneStep \/ Finish
Spec == Init /\ [][Next]_vars /\ WF_vars(SettleStep \/ DoneStep)

\* the answer: the longest distance to a node (the nodes decoy seeded 1s)
RECURSIVE SetMax(_)
SetMax(s) == IF s = {} THEN 0 ELSE LET e == CHOOSE x \in s : TRUE IN IF e > 0 THEN Max(e, SetMax(s \ {e})) ELSE SetMax(s \ {e})

Answer == SetMax({dist[u] : u \in 1..MaxN} \cup {0})

FinalCorrect == pc = "done" => Answer = Oracle(adj)
Terminates == <>(pc = "done")
=============================================================================
