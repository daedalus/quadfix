------------------------ MODULE ConnectedComponents -------------------------
(***************************************************************************)
(* components_unionfind from library.toml as a state machine, checked      *)
(* against the `connected_components` specification on every list of at    *)
(* most MaxEdges edges between Nodes nodes.                                 *)
(*                                                                         *)
(*   for a, b in edges:                                                    *)
(*       while parent[a] != a: parent[a] = parent[parent[a]]; a = parent[a] *)
(*       while parent[b] != b: parent[b] = parent[parent[b]]; b = parent[b] *)
(*       if a == b: continue                                               *)
(*       if rank[a] < rank[b]: a, b = b, a                                  *)
(*       parent[b] = a                                                    *)
(*       if rank[a] == rank[b]: rank[a] += 1                                *)
(*   for x in range(n):                                                   *)
(*       while parent[x] != x: parent[x] = parent[parent[x]]; x = parent[x] *)
(*       out.append(x)                                                    *)
(*   low[r] = min(x for x with out[x] = r); return [low[r] for r in out]    *)
(*                                                                         *)
(* RawRoot = TRUE drops the canonicalisation: every node is labelled by   *)
(* its raw root (ConnectedComponents_decoy.cfg, a violation of            *)
(* FinalCorrect, e.g. one edge <<2, 1>>: [2, 2], not [1, 1]).              *)
(* Node v here is Python node v - 1.                                       *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS Nodes, MaxEdges, RawRoot

Pairs == (1..Nodes) \X (1..Nodes)
Inputs == UNION { [1..m -> Pairs] : m \in 0..MaxEdges }
Min(S) == CHOOSE m \in S : \A s \in S : m <= s

\* oracle_connected_components: smallest node reachable over the undirected edges.
Linked(g, u, v) == \E k \in 1..Len(g) : \/ (g[k][1] = u /\ g[k][2] = v)
                                        \/ (g[k][1] = v /\ g[k][2] = u)
RECURSIVE Reach(_, _)
Reach(g, S) ==
    LET T == S \cup { v \in 1..Nodes : \E u \in S : Linked(g, u, v) }
    IN IF T = S THEN S ELSE Reach(g, T)
Oracle(g) == [v \in 1..Nodes |-> Min(Reach(g, {v}))]

VARIABLES es, k, parent, rank, a, b, pc, i, x, out, low
vars == <<es, k, parent, rank, a, b, pc, i, x, out, low>>

Init ==
    /\ es \in Inputs
    /\ k = 1
    /\ parent = [v \in 1..Nodes |-> v]
    /\ rank = [v \in 1..Nodes |-> 0]
    /\ a = 0 /\ b = 0
    /\ pc = "edge"
    /\ i = 1 /\ x = 0
    /\ out = [v \in 1..Nodes |-> v]
    /\ low = [v \in 1..Nodes |-> v]

\* Next edge: a, b = its ends (or the label pass when there is none).
Edge ==
    /\ pc = "edge"
    /\ IF k > Len(es)
       THEN pc' = "label_start" /\ UNCHANGED <<k, parent, rank, a, b, i, x, out, low>>
       ELSE /\ a' = es[k][1] /\ b' = es[k][2] /\ pc' = "find_a"
            /\ UNCHANGED <<k, parent, rank, i, x, out, low>>
    /\ UNCHANGED es

\* while parent[a] != a: parent[a] = parent[parent[a]]; a = parent[a]
FindA ==
    /\ pc = "find_a"
    /\ IF parent[a] # a
       THEN /\ parent' = [parent EXCEPT ![a] = parent[parent[a]]]
            /\ a' = parent[parent[a]]
            /\ UNCHANGED <<b, rank, pc>>
       ELSE pc' = "find_b" /\ UNCHANGED <<parent, a, b, rank>>
    /\ UNCHANGED <<es, k, i, x, out, low>>

FindB ==
    /\ pc = "find_b"
    /\ IF parent[b] # b
       THEN /\ parent' = [parent EXCEPT ![b] = parent[parent[b]]]
            /\ b' = parent[parent[b]]
            /\ UNCHANGED <<a, rank, pc>>
       ELSE pc' = "union" /\ UNCHANGED <<parent, a, b, rank>>
    /\ UNCHANGED <<es, k, i, x, out, low>>

\* Union by rank; the next edge follows.
Union ==
    /\ pc = "union"
    /\ LET ra == IF rank[a] < rank[b] THEN b ELSE a
           rb == IF rank[a] < rank[b] THEN a ELSE b
       IN IF a = b
          THEN /\ pc' = "edge" /\ k' = k + 1
               /\ UNCHANGED <<parent, rank>>
          ELSE /\ parent' = [parent EXCEPT ![rb] = ra]
               /\ rank' = IF rank[ra] = rank[rb]
                          THEN [rank EXCEPT ![ra] = rank[ra] + 1]
                          ELSE rank
               /\ pc' = "edge" /\ k' = k + 1
    /\ UNCHANGED <<es, a, b, i, x, out, low>>

\* The label pass: x = i, halved down to its root.
LabelStart ==
    /\ pc = "label_start"
    /\ IF i > Nodes
       THEN pc' = "canon_start" /\ i' = 1
            /\ UNCHANGED <<parent, x, out, low>>
       ELSE /\ x' = i /\ pc' = "label_find"
            /\ UNCHANGED <<parent, i, out, low>>
    /\ UNCHANGED <<es, k, a, b, rank>>

LabelFind ==
    /\ pc = "label_find"
    /\ IF parent[x] # x
       THEN /\ parent' = [parent EXCEPT ![x] = parent[parent[x]]]
            /\ x' = parent[parent[x]]
            /\ UNCHANGED <<i, out, low, pc>>
       ELSE /\ out' = [out EXCEPT ![i] = x]
            /\ i' = i + 1 /\ pc' = "label_start"
            /\ UNCHANGED <<parent, x, low>>
    /\ UNCHANGED <<es, k, a, b, rank>>

\* low[r] = the smallest node whose root is r.
CanonStart ==
    /\ pc = "canon_start"
    /\ IF i > Nodes
       THEN pc' = "done" /\ UNCHANGED <<i, low>>
       ELSE /\ low' = [low EXCEPT ![out[i]] = IF i < low[out[i]] THEN i ELSE low[out[i]]]
            /\ i' = i + 1
            /\ UNCHANGED pc
    /\ UNCHANGED <<es, k, parent, rank, a, b, x, out>>

Done == pc = "done" /\ UNCHANGED vars

Next == Edge \/ FindA \/ FindB \/ Union \/ LabelStart \/ LabelFind \/ CanonStart \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)

\* The final output: the canonical label per node (raw roots for the decoy).
RECURSIVE Chase(_)
Chase(v) == IF parent[v] = v THEN v ELSE Chase(parent[v])
Result ==
    IF RawRoot
    THEN [v \in 1..Nodes |-> Chase(v)]
    ELSE [v \in 1..Nodes |-> low[Chase(v)]]

-----------------------------------------------------------------------------
TypeOK ==
    /\ es \in Inputs
    /\ parent \in [1..Nodes -> 1..Nodes]
    /\ rank \in [1..Nodes -> 0..Nodes]
    /\ a \in 0..Nodes /\ b \in 0..Nodes
    /\ pc \in {"edge", "find_a", "find_b", "union", "label_start", "label_find", "canon_start", "done"}
    /\ i \in 1..Nodes + 1
    /\ x \in 0..Nodes
    /\ out \in [1..Nodes -> 1..Nodes]
    /\ low \in [1..Nodes -> 1..Nodes]

\* Soundness at every step: every node's root is in its reachable component.
Sound == \A v \in 1..Nodes : Chase(v) \in Reach(es, {v})

FinalCorrect == pc = "done" => Result = Oracle(es)

Terminates == <>(pc = "done")
=============================================================================
