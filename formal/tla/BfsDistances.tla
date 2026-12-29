---------------------------- MODULE BfsDistances ----------------------------
(***************************************************************************)
(* bfs_distances_relax from library.toml as a state machine, checked against *)
(* the `bfs_distances` specification (oracle_bfs_distances) on every        *)
(* directed graph on Nodes nodes, each node with at most MaxEdges           *)
(* successors. adj[u] lists u's successors, and node 1 is Python's node 0.  *)
(*                                                                         *)
(*   dist = [-1] * n; dist[0] = 0; changed = True                         *)
(*   while changed:                                                      *)
(*       changed = False                                                 *)
(*       for u in range(n):                                              *)
(*           if dist[u] < 0: continue                                    *)
(*           for v in adj[u]:                                            *)
(*               if dist[v] < 0 or dist[u] + 1 < dist[v]:                *)
(*                   dist[v] = dist[u] + 1; changed = True               *)
(*   return dist                                                         *)
(*                                                                         *)
(* One ScanStep relaxes all edges out of node u; PassReset starts the next *)
(* pass when something changed; Finish stops when a whole pass changed     *)
(* nothing.                                                                *)
(*                                                                         *)
(* ZeroAsUnreachable = TRUE is bfs_distances_zero_decoy: unreachable nodes *)
(* report 0 instead of -1 (BfsDistances_decoy.cfg), violating FinalCorrect  *)
(* on e.g. an empty graph. TLC should report a violation.                  *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS Nodes, MaxEdges, ZeroAsUnreachable

Rows == UNION { [1..m -> 1..Nodes] : m \in 0..MaxEdges }
Inputs == [1..Nodes -> Rows]

Range(s) == { s[j] : j \in 1..Len(s) }

\* oracle_bfs_distances: shortest number of edges from node 1, -1 unreachable
RECURSIVE ReachSet(_, _)
ReachSet(adj, k) ==
    IF k = 0
    THEN {1}
    ELSE LET prev == ReachSet(adj, k - 1)
         IN prev \cup {v \in 1..Nodes : \E u \in prev : v \in Range(adj[u])}

Oracle(adj) ==
    [v \in 1..Nodes |->
        IF \E k \in 0..Nodes : v \in ReachSet(adj, k)
        THEN CHOOSE k \in 0..Nodes : v \in ReachSet(adj, k)
        ELSE -1]

VARIABLES adj, dist, u, changed, steps, pc
vars == <<adj, dist, u, changed, steps, pc>>

Init ==
    /\ adj \in Inputs
    /\ dist = [v \in 1..Nodes |-> IF v = 1 THEN 0 ELSE -1]
    /\ u = 1
    /\ changed = TRUE
    /\ steps = 0
    /\ pc = "scan"

\* one node's outgoing edges relaxed, then u advances
Hit(node) == {v \in Range(adj[node]) : dist[v] = -1 \/ dist[node] + 1 < dist[v]}

ScanUnreached ==
    /\ pc = "scan"
    /\ u <= Nodes
    /\ dist[u] < 0
    /\ u' = u + 1
    /\ steps' = steps + 1
    /\ UNCHANGED <<adj, dist, changed, pc>>

ScanReached ==
    /\ pc = "scan"
    /\ u <= Nodes
    /\ dist[u] >= 0
    /\ dist' = [v \in 1..Nodes |->
                IF v \in Hit(u) THEN dist[u] + 1 ELSE dist[v]]
    /\ changed' = (changed \/ (Hit(u) # {}))
    /\ u' = u + 1
    /\ steps' = steps + 1
    /\ UNCHANGED <<adj, pc>>

PassReset ==
    /\ pc = "scan"
    /\ u > Nodes
    /\ changed
    /\ changed' = FALSE
    /\ u' = 1
    /\ steps' = steps + 1
    /\ UNCHANGED <<adj, dist, pc>>

Finish ==
    /\ pc = "scan"
    /\ u > Nodes
    /\ ~changed
    /\ pc' = "done"
    /\ UNCHANGED <<adj, dist, u, changed, steps>>

Done == pc = "done" /\ UNCHANGED vars

Next == ScanUnreached \/ ScanReached \/ PassReset \/ Finish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(ScanUnreached \/ ScanReached \/ PassReset \/ Finish)

-----------------------------------------------------------------------------
TypeOK ==
    /\ adj \in Inputs
    /\ dist \in [1..Nodes -> -1..Nodes]
    /\ u \in 1..(Nodes + 1)
    /\ changed \in BOOLEAN
    /\ steps \in 0..(Nodes + 1) * (Nodes + 1)
    /\ pc \in {"scan", "done"}

\* every positive distance is realized by a path of that many edges
DistSound ==
    \A v \in 1..Nodes : dist[v] >= 0 => v \in ReachSet(adj, dist[v])

Result == IF ZeroAsUnreachable
          THEN [v \in 1..Nodes |-> IF dist[v] = -1 THEN 0 ELSE dist[v]]
          ELSE dist

FinalCorrect == pc = "done" => Result = Oracle(adj)

Terminates == <>(pc = "done")
=============================================================================
