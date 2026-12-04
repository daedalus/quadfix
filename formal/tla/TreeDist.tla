------------------------------- MODULE TreeDist -------------------------------
(***************************************************************************)
(* tdist_reroot from library.toml as a state machine, checked against the  *)
(* `tree_distance_sums` specification on every parent array of length     *)
(* <= MaxLen (parents[i] < i, root parents[0] = -1).                       *)
(*                                                                         *)
(*   for i in range(n - 1, 0, -1):          # bottom-up                    *)
(*       size[parents[i]] += size[i]                                       *)
(*       down[parents[i]] += down[i] + size[i]                             *)
(*   result[0] = down[0]                                                   *)
(*   for i in range(1, n):                  # top-down: reroot at i        *)
(*       result[i] = result[parents[i]] + n - 2 * size[i]                  *)
(*                                                                         *)
(* One step per loop iteration. Subtree = TRUE is tdist_subtree_decoy: it  *)
(* returns down, skipping the top-down pass (TreeDist_decoy.cfg).          *)
(* Node v here is Python node v - 1; parent 0 means root.                  *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, Subtree

\* every parent array: par[v] \in 1..(v - 1) for v > 1, par[1] = 0
Trees(n) == { p \in [1..n -> 0..n] : (n = 0 \/ p[1] = 0) /\ \A v \in 2..n : p[v] \in 1..(v - 1) }
Inputs == UNION { Trees(n) : n \in 0..MaxLen }

RECURSIVE Anc(_, _)
Anc(p, v) == IF v = 0 THEN << >> ELSE <<v>> \o Anc(p, p[v])
RECURSIVE IndexOf(_, _)
IndexOf(s, x) == IF s[1] = x THEN 0 ELSE 1 + IndexOf(Tail(s), x)

\* oracle_tree_distance_sums: per node, path lengths to every node.
Elems(s) == { s[k] : k \in 1..Len(s) }
Dist(p, u, v) ==
    LET au == Anc(p, u)
        av == Anc(p, v)
        k == CHOOSE k \in 1..Len(au) :     \* first common ancestor
                 au[k] \in Elems(av) /\ \A m \in 1..(k - 1) : au[m] \notin Elems(av)
    IN (k - 1) + IndexOf(av, au[k])
RECURSIVE SumOver(_, _)
SumOver(f, S) == IF S = {} THEN 0
                 ELSE LET x == CHOOSE y \in S : TRUE IN f[x] + SumOver(f, S \ {x})
Oracle(p, u) == SumOver([v \in DOMAIN p |-> Dist(p, u, v)], DOMAIN p)

\* subtree of v, for the bottom-up invariant
Desc(p, v) == { u \in DOMAIN p : \E k \in 1..Len(Anc(p, u)) : Anc(p, u)[k] = v }

VARIABLES p, i, size, down, result, pc
vars == <<p, i, size, down, result, pc>>
N == Len(p)

Init ==
    /\ p \in Inputs
    /\ i = N
    /\ size = [v \in DOMAIN p |-> 1]
    /\ down = [v \in DOMAIN p |-> 0]
    /\ result = [v \in DOMAIN p |-> 0]
    /\ pc = IF N = 0 THEN "done" ELSE "up"

Up ==
    /\ pc = "up"
    /\ IF i > 1
       THEN /\ size' = [size EXCEPT ![p[i]] = @ + size[i]]
            /\ down' = [down EXCEPT ![p[i]] = @ + down[i] + size[i]]
            /\ i' = i - 1
            /\ UNCHANGED <<result, pc>>
       ELSE /\ result' = IF Subtree THEN down ELSE [result EXCEPT ![1] = down[1]]
            /\ i' = 2
            /\ pc' = IF Subtree THEN "done" ELSE "reroot"
            /\ UNCHANGED <<size, down>>
    /\ UNCHANGED p

Reroot ==
    /\ pc = "reroot"
    /\ IF i <= N
       THEN /\ result' = [result EXCEPT ![i] = result[p[i]] + N - 2 * size[i]]
            /\ i' = i + 1
            /\ UNCHANGED pc
       ELSE pc' = "done" /\ UNCHANGED <<i, result>>
    /\ UNCHANGED <<p, size, down>>

Done == pc = "done" /\ UNCHANGED vars

Next == Up \/ Reroot \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Up \/ Reroot)

-----------------------------------------------------------------------------
TypeOK ==
    /\ p \in Inputs
    /\ pc \in {"up", "reroot", "done"}
    /\ size \in [DOMAIN p -> 1..MaxLen]

\* Bottom-up: once every child of v is folded in (children are > i), size
\* and down describe v's subtree.
Folded(v) == \A u \in DOMAIN p : p[u] = v => u > i
UpInvariant ==
    pc = "up" =>
        \A v \in DOMAIN p :
            Folded(v) => /\ size[v] = Cardinality(Desc(p, v))
                         /\ down[v] = SumOver([u \in Desc(p, v) |-> Dist(p, v, u)], Desc(p, v))

\* Top-down: every node before i has its final sum.
RerootInvariant ==
    pc = "reroot" => \A v \in 1..(i - 1) : result[v] = Oracle(p, v)

FinalCorrect == pc = "done" => \A v \in DOMAIN p : result[v] = Oracle(p, v)

Terminates == <>(pc = "done")
=============================================================================
