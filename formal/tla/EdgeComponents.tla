---------------------------- MODULE EdgeComponents ----------------------------
(***************************************************************************)
(* ecomp_unionfind from library.toml as a state machine, checked against   *)
(* the `edge_components` specification on every list of at most MaxSeeds   *)
(* seeds, each holding a sequence of at most MaxHeld edges from Edges.     *)
(*                                                                         *)
(*   for i, held in enumerate(edges):                                      *)
(*       for e in held:                                                    *)
(*           j = owner.setdefault(e, i)                                    *)
(*           while root[j] != j: root[j] = root[root[j]]; j = root[j]      *)
(*           x = i                                                         *)
(*           while root[x] != x: root[x] = root[root[x]]; x = root[x]      *)
(*           root[max(x, j)] = min(x, j)                                   *)
(*   result: i if root[i] == i else result[root[i]]   (ascending i)        *)
(*                                                                         *)
(* One step per halving iteration and per link. NoUnion = TRUE is          *)
(* ecomp_onepass_decoy: seed i takes min(i, first owners of its edges),    *)
(* with no find and no union (EdgeComponents_decoy.cfg).                   *)
(* Seed v here is Python seed v - 1.                                       *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS Edges, MaxSeeds, MaxHeld, NoUnion

Held == UNION { [1..k -> Edges] : k \in 0..MaxHeld }
Inputs == UNION { [1..n -> Held] : n \in 0..MaxSeeds }
Min(S) == CHOOSE m \in S : \A s \in S : m <= s
Elems(s) == { s[k] : k \in 1..Len(s) }

\* oracle_edge_components: seeds sharing an edge, transitively; smallest seed.
Linked(g, u, v) == Elems(g[u]) \cap Elems(g[v]) # {}
RECURSIVE Reach(_, _, _)
Reach(g, S, n) ==
    IF n = 0 THEN S
    ELSE Reach(g, S \cup { v \in 1..Len(g) : \E u \in S : Linked(g, u, v) }, n - 1)
Oracle(g) == [v \in 1..Len(g) |-> Min(Reach(g, {v}, Len(g)))]

VARIABLES g, i, k, owner, root, j, x, pc
vars == <<g, i, k, owner, root, j, x, pc>>

E == g[i][k]

Init ==
    /\ g \in Inputs
    /\ i = 1 /\ k = 1
    /\ owner = [e \in Edges |-> 0]       \* 0: no owner yet
    /\ root = [v \in 1..Len(g) |-> v]
    /\ j = 0 /\ x = 0
    /\ pc = "edge"

\* Next incidence (i, k): j = owner.setdefault(e, i).
NextEdge ==
    /\ pc = "edge"
    /\ IF i > Len(g)
       THEN pc' = "done" /\ UNCHANGED <<i, k, owner, root, j, x>>
       ELSE IF k > Len(g[i])
       THEN i' = i + 1 /\ k' = 1 /\ UNCHANGED <<owner, root, j, x, pc>>
       ELSE LET o == IF owner[E] = 0 THEN i ELSE owner[E]
            IN /\ owner' = [owner EXCEPT ![E] = o]
               /\ j' = o
               /\ x' = i
               /\ IF NoUnion
                  THEN /\ root' = [root EXCEPT ![i] = IF o < @ THEN o ELSE @]
                       /\ k' = k + 1
                       /\ UNCHANGED <<i, pc>>
                  ELSE pc' = "findj" /\ UNCHANGED <<i, k, root>>
    /\ UNCHANGED g

\* while root[j] != j: root[j] = root[root[j]]; j = root[j]
FindJ ==
    /\ pc = "findj"
    /\ IF root[j] # j
       THEN /\ root' = [root EXCEPT ![j] = root[root[j]]]
            /\ j' = root[root[j]]
            /\ UNCHANGED pc
       ELSE pc' = "findx" /\ UNCHANGED <<root, j>>
    /\ UNCHANGED <<g, i, k, owner, x>>

FindX ==
    /\ pc = "findx"
    /\ IF root[x] # x
       THEN /\ root' = [root EXCEPT ![x] = root[root[x]]]
            /\ x' = root[root[x]]
            /\ UNCHANGED pc
       ELSE pc' = "link" /\ UNCHANGED <<root, x>>
    /\ UNCHANGED <<g, i, k, owner, j>>

\* root[max(x, j)] = min(x, j)
Link ==
    /\ pc = "link"
    /\ root' = [root EXCEPT ![IF x > j THEN x ELSE j] = IF x > j THEN j ELSE x]
    /\ k' = k + 1
    /\ pc' = "edge"
    /\ UNCHANGED <<g, i, owner, j, x>>

Done == pc = "done" /\ UNCHANGED vars

Next == NextEdge \/ FindJ \/ FindX \/ Link \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(NextEdge \/ FindJ \/ FindX \/ Link)

\* The final sweep: result[v] = v if root[v] = v else result[root[v]]
\* (the decoy returns its labels as they are).
RECURSIVE Chase(_)
Chase(v) == IF root[v] = v THEN v ELSE Chase(root[v])
Result == IF NoUnion THEN root ELSE [v \in 1..Len(g) |-> Chase(v)]

-----------------------------------------------------------------------------
TypeOK ==
    /\ g \in Inputs
    /\ owner \in [Edges -> 0..MaxSeeds]
    /\ root \in [1..Len(g) -> 1..MaxSeeds]
    /\ pc \in {"edge", "findj", "findx", "link", "done"}

\* Parents point left, so roots are the smallest seed of their tree and the
\* final sweep is one ascending pass.
RootsLeft == \A v \in 1..Len(g) : root[v] <= v

\* Soundness at every step: seeds in one tree are linked in the input.
Sound == \A v \in 1..Len(g) : Chase(v) \in Reach(g, {v}, Len(g))

FinalCorrect == pc = "done" => Result = Oracle(g)

Terminates == <>(pc = "done")
=============================================================================
