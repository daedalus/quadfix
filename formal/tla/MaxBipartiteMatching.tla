----------------------- MODULE MaxBipartiteMatching ----------------------------
(***************************************************************************)
(* matching_kuhn from library.toml as a state machine, checked against the *)
(* max_bipartite_matching specification (the exhaustive oracle below) for  *)
(* every bipartite graph with at most MaxL left and MaxR right nodes.      *)
(*                                                                         *)
(*   match[r] = the left node matched to right r (0 = free)                 *)
(*   for u in 1..L:                                                        *)
(*       find an augmenting path from u over free rights and owners        *)
(*       (AugPaths below is the alternating reachability closure)          *)
(*       if one exists, flip the matching along it (size + 1)              *)
(*                                                                         *)
(* The flip is one atomic step over any augmenting path: after it the      *)
(* matching is maximum for the lefts 1..u (Berge, and adding one left      *)
(* raises the maximum by at most one), which is the invariant below.       *)
(*                                                                         *)
(* Greedy = 1 is matching_greedy_decoy: each left takes the smallest free  *)
(* right, no rerouting. TLC should report a violation                      *)
(* (MaxBipartiteMatching_decoy.cfg): adj = <<{1, 2}, {1}>> leaves size 1    *)
(* while the maximum is 2.                                                 *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxL, MaxR, Greedy

VARIABLES adj, L, R, match, u, pc
vars == <<adj, L, R, match, u, pc>>

\* the largest element of a nonempty integer set
MaxOf(S) == CHOOSE x \in S : \A y \in S : y <= x

\* the exhaustive oracle: best matching of lefts 1..m into unused rights
RECURSIVE BestMatching(_, _)
BestMatching(m, used) ==
    IF m = 0
    THEN 0
    ELSE LET extend == {1 + BestMatching(m - 1, used \cup {r}) : r \in adj[m] \ used}
             keep == BestMatching(m - 1, used)
         IN IF extend = {} THEN keep ELSE MaxOf({keep} \cup extend)

MatchingSize == Cardinality({r \in 1..R : match[r] # 0})

\* one left node owns at most one right node
IsMatching == \A r1, r2 \in 1..R : (match[r1] # 0 /\ match[r1] = match[r2]) => r1 = r2

\* augmenting paths from left u: sequences of rights, alternating free and
\* owned, each right seen at most once and the last one free
RECURSIVE AugPaths(_, _)
AugPaths(x, seen) ==
    LET cand == adj[x] \ seen
    IN UNION {
           IF match[r] = 0
           THEN {<<r>>}
           ELSE {<<r>> \o tail : tail \in AugPaths(match[r], seen \cup {r})}
           : r \in cand
       }

\* the matching after flipping along P from u: right P[t] goes to the left
\* that reached it (u for t = 1, its old owner otherwise)
Flipped(P) ==
    LET x[t \in 0..Len(P)] == IF t = 0 THEN u ELSE match[P[t]]
    IN [r \in 1..R |->
           IF \E t \in 1..Len(P) : P[t] = r
           THEN x[(CHOOSE t \in 1..Len(P) : P[t] = r) - 1]
           ELSE match[r]]

Init ==
    /\ L \in 1..MaxL
    /\ R \in 1..MaxR
    /\ adj \in [1..L -> SUBSET 1..R]
    /\ match = [r \in 1..R |-> 0]
    /\ u = 1
    /\ pc = "augment"

\* Kuhn's step: flip along some augmenting path of u
Augment ==
    /\ Greedy = 0
    /\ pc = "augment"
    /\ u <= L
    /\ \E P \in AugPaths(u, {}) :
         /\ match' = Flipped(P)
         /\ u' = u + 1
    /\ UNCHANGED <<adj, L, R, pc>>

\* nothing reachable: u stays unmatched
Skip ==
    /\ Greedy = 0
    /\ pc = "augment"
    /\ u <= L
    /\ AugPaths(u, {}) = {}
    /\ u' = u + 1
    /\ UNCHANGED <<adj, L, R, match, pc>>

\* the decoy: first free right, no rerouting
GreedyStep ==
    /\ Greedy = 1
    /\ pc = "augment"
    /\ u <= L
    /\ LET free == adj[u] \ {r \in 1..R : match[r] # 0}
           pick == CHOOSE r \in free : \A s \in free : r <= s
       IN IF free = {}
          THEN /\ u' = u + 1
               /\ UNCHANGED match
          ELSE /\ match' = [match EXCEPT ![pick] = u]
               /\ u' = u + 1
    /\ UNCHANGED <<adj, L, R, pc>>

Exit ==
    /\ pc = "augment"
    /\ u > L
    /\ pc' = "done"
    /\ UNCHANGED <<adj, L, R, match, u>>

Done == pc = "done" /\ UNCHANGED vars

Next == Augment \/ Skip \/ GreedyStep \/ Exit \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Augment \/ Skip \/ GreedyStep \/ Exit)

-----------------------------------------------------------------------------
TypeOK ==
    /\ adj \in [1..L -> SUBSET 1..R]
    /\ match \in [1..R -> 0..L]
    /\ u \in 1..(L + 1)
    /\ pc \in {"augment", "done"}

\* the matching only uses lefts already processed
ProcessedOnly == \A r \in 1..R : match[r] \in 0..(u - 1)

\* the invariant: after every augment the matching is maximum for 1..u - 1
MaxAfterU ==
    /\ IsMatching
    /\ MatchingSize = BestMatching(u - 1, {})

FinalCorrect == pc = "done" => MatchingSize = BestMatching(L, {})

Terminates == <>(pc = "done")
===============================================================================
