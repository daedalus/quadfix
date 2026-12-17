-------------------------- MODULE TopologicalOrder --------------------------
(***************************************************************************)
(* The Kahn machine of topo_heap over every directed graph on 1..N: at     *)
(* each step a ready node (in-degree 0) is emitted, its out-edges relax.    *)
(* MinPick picks the smallest ready node; Drop says a stuck machine still  *)
(* returns what it has instead of <<>> (the no-cycle-check decoy).         *)
(* FinalCorrect: the result is the lexicographically smallest topological  *)
(* order, <<>> when the graph is cyclic.                                    *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS N, MinPick, Drop

Nodes == 1..N
Graphs == SUBSET (Nodes \X Nodes)

VARIABLES E, indeg, out, pc
vars == <<E, indeg, out, pc>>

Init ==
    /\ E \in Graphs
    /\ indeg = [u \in Nodes |-> Cardinality({v \in Nodes : <<v, u>> \in E})]
    /\ out = <<>>
    /\ pc = "loop"

Ready == {u \in Nodes : indeg[u] = 0}

Step ==
    /\ pc = "loop"
    /\ Ready /= {}
    /\ \E u \in Ready :
         /\ MinPick => \A w \in Ready : u <= w
         /\ out' = Append(out, u)
         /\ indeg' = [x \in Nodes |->
                          IF x = u THEN -1
                          ELSE indeg[x] - (IF <<u, x>> \in E THEN 1 ELSE 0)]
    /\ UNCHANGED <<E, pc>>

Finish ==
    /\ pc = "loop"
    /\ Ready = {}
    /\ out' = IF Drop \/ Len(out) = N THEN out ELSE <<>>
    /\ pc' = "done"
    /\ UNCHANGED <<E, indeg>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Finish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step \/ Finish)

-----------------------------------------------------------------------------
TypeOK ==
    /\ E \in Graphs
    /\ \A u \in Nodes : indeg[u] \in -1..N
    /\ Len(out) <= N
    /\ pc \in {"loop", "done"}

RECURSIVE Perms(_)
Perms(S) ==
    IF S = {} THEN {<<>>}
    ELSE UNION {{<<x>> \o q : q \in Perms(S \ {x})} : x \in S}

Pos(seq, x) == CHOOSE i \in 1..Len(seq) : seq[i] = x

IsTopo(seq) ==
    /\ Len(seq) = N
    /\ \A e \in E : Pos(seq, e[1]) < Pos(seq, e[2])

RECURSIVE SeqLeq(_, _)
SeqLeq(x, y) ==
    IF Len(x) = 0 THEN TRUE
    ELSE IF Len(y) = 0 THEN FALSE
    ELSE IF Head(x) < Head(y) THEN TRUE
    ELSE IF Head(x) > Head(y) THEN FALSE
    ELSE SeqLeq(Tail(x), Tail(y))

Oracle ==
    LET good == {q \in Perms(Nodes) : IsTopo(q)}
    IN IF good = {} THEN <<>> ELSE CHOOSE m \in good : \A x \in good : SeqLeq(m, x)

\* what was emitted is a prefix of a valid order: every edge with both ends
\* emitted points forward
PrefixValid ==
    \A e \in E :
        e[1] \notin {out[u] : u \in 1..Len(out)}
            \/ e[2] \notin {out[u] : u \in 1..Len(out)}
            \/ Pos(out, e[1]) < Pos(out, e[2])

FinalCorrect == pc = "done" => out = Oracle

Terminates == <>(pc = "done")
=============================================================================
