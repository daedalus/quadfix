----------------------- MODULE IsBipartite -----------------------
(***************************************************************************)
(* bip_bfs as a state machine: one transition per BFS visit. A start step  *)
(* colours the next uncoloured vertex 0 and seeds the queue; a visit step  *)
(* pops u, colours its uncoloured neighbours 1 - c(u) and pushes them, and  *)
(* flags a conflict when a coloured neighbour agrees with u. The oracle    *)
(* asks whether some colouring of all n vertices separates every edge.     *)
(* Mode = "greedy" is bip_greedy_decoy (first-fit colouring in vertex      *)
(* order, rejected past two colours: the crown graph needs a third) and    *)
(* Mode = "first" is bip_firstcomponent_decoy (only vertex 1's component    *)
(* coloured): both should violate FinalCorrect.                            *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets, TLC

CONSTANTS MaxN, Mode

\* every undirected graph on n <= MaxN nodes (self-loops allowed)
Graphs(n) ==
    {adj \in [1..n -> SUBSET (1..n)] :
        \A u, v \in 1..n : (v \in adj[u]) <=> (u \in adj[v])}

\* the extra cases the decoys need: the crown (K3,3 minus a matching), vertex
\* order a0, b0, b1, b2, a1, a2, and a triangle in a second component
CrownAdj ==
    [u \in 1..6 |-> {v \in 1..6 :
        \/ (u = 1 /\ v \in {3, 4})
        \/ (u = 2 /\ v \in {5, 6})
        \/ (u = 3 /\ v \in {1, 6})
        \/ (u = 4 /\ v \in {1, 5})
        \/ (u = 5 /\ v \in {2, 3})
        \/ (u = 6 /\ v \in {2, 3, 4})}]

TriangleAfterAdj ==
    [u \in 1..5 |-> {v \in 1..5 :
        \/ (u = 1 /\ v = 2)
        \/ (u = 2 /\ v = 1)
        \/ (u = 3 /\ v \in {4, 5})
        \/ (u = 4 /\ v \in {3, 5})
        \/ (u = 5 /\ v \in {3, 4})}]

InitAdj == Graphs(MaxN) \union {CrownAdj, TriangleAfterAdj}

\* the oracle: some colouring separates every edge (a self-loop never passes)
Oracle(adj) ==
    \E mask \in 0..(2 ^ Len(adj) - 1) :
        \A u \in 1..Len(adj) :
            \A v \in adj[u] :
                (mask \div (2 ^ (u - 1))) % 2 # (mask \div (2 ^ (v - 1))) % 2

\* append a set of vertices to the queue (the BFS order among them is
\* immaterial: the colouring of a component is forced up to its phase)
RECURSIVE PushAll(_, _)
PushAll(q, s) ==
    IF s = {} THEN q
    ELSE LET v == CHOOSE e \in s : TRUE IN PushAll(Append(q, v), s \ {v})

VARIABLES adj, color, queue, start, conflict, pc
vars == <<adj, color, queue, start, conflict, pc>>

Init ==
    /\ adj \in InitAdj
    /\ color = [u \in 1..Len(adj) |-> -1]
    /\ queue = << >>
    /\ start = 1
    /\ conflict = FALSE
    /\ pc = "next"

\* colour the next uncoloured vertex and seed the queue (the BFS modes), or
\* first-fit colour it in vertex order (the greedy decoy)
StartStep ==
    /\ pc = "next"
    /\ Len(queue) = 0
    /\ start <= Len(adj)
    /\ color[start] = -1
    /\ (Mode # "first" \/ start = 1)
    /\ LET taken == {color[v] : v \in {w \in adj[start] : color[w] >= 0}}
           c == CHOOSE k \in 0..(Len(adj) + 1) :
                    k \notin taken /\ \A j \in 0..(k - 1) : j \in taken
       IN /\ start' = start + 1
          /\ color' = IF Mode = "greedy"
                      THEN [color EXCEPT ![start] = c]
                      ELSE [color EXCEPT ![start] = 0]
          /\ queue' = IF Mode = "greedy" THEN queue ELSE <<start>>
          /\ conflict' = (conflict \/ (Mode = "greedy" /\ c > 1))
          /\ UNCHANGED <<adj, pc>>

\* an already coloured start is skipped, as the code's `continue` does
SkipStep ==
    /\ pc = "next"
    /\ Len(queue) = 0
    /\ start <= Len(adj)
    /\ color[start] # -1
    /\ start' = start + 1
    /\ UNCHANGED <<adj, color, queue, conflict, pc>>

\* the component loop ends when every vertex is coloured (the first-component
\* decoy stops after vertex 1)
DoneStep ==
    /\ pc = "next"
    /\ Len(queue) = 0
    /\ start = Len(adj) + 1 \/ (Mode = "first" /\ start = 2)
    /\ pc' = "done"
    /\ UNCHANGED <<adj, color, queue, start, conflict>>

\* one BFS visit: colour the uncoloured neighbours, flag conflicts
VisitStep ==
    /\ pc = "next"
    /\ Mode # "greedy"
    /\ Len(queue) > 0
    /\ LET u == Head(queue)
           fresh == {v \in adj[u] : color[v] = -1}
       IN /\ queue' = PushAll(Tail(queue), fresh)
          /\ color' = [vtx \in 1..Len(adj) |->
                IF vtx \in adj[u] /\ color[vtx] = -1 THEN 1 - color[u] ELSE color[vtx]]
          /\ conflict' = (conflict \/ \E v \in adj[u] : color[v] = color[u])
          /\ UNCHANGED <<adj, start, pc>>

Finish == pc = "done" /\ UNCHANGED vars
Next == StartStep \/ SkipStep \/ DoneStep \/ VisitStep \/ Finish
Spec == Init /\ [][Next]_vars /\ WF_vars(StartStep \/ SkipStep \/ DoneStep \/ VisitStep)

FinalCorrect == pc = "done" => (conflict = FALSE) = Oracle(adj)
Terminates == <>(pc = "done")
=============================================================================
