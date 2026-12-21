------------------------------- MODULE MaxFlow --------------------------------
(***************************************************************************)
(* The augmenting-path machine of flow_dinic (a phase grows the residual   *)
(* reachable set from S, then augments along one path) as a state machine,  *)
(* checked against the max_flow specification (the min cut over every set  *)
(* separating S and T) for every capacity matrix on MaxN nodes with        *)
(* capacities 0..MaxC.                                                     *)
(*                                                                         *)
(*   R = {S}; the residual cap = cap0                                       *)
(*   while T not reachable from R:                                          *)
(*       grow R by one residual edge                                       *)
(*   augment along one residual path S -> ... -> T, R = {S}                *)
(*   stop when R is closed without T                                        *)
(*                                                                         *)
(* The invariants are the textbook proof: flow is a valid flow, it never   *)
(* exceeds any cut, and at the end it equals the cut of the closed R, so   *)
(* it equals the minimum cut.                                               *)
(*                                                                         *)
(* NoReverse = 1 drops the reverse residual capacity: TLC should report a  *)
(* violation (MaxFlow_decoy.cfg), the classic rerouting case.              *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxN, MaxC, NoReverse

Nodes == 1..MaxN
S == 1
T == MaxN

VARIABLES n, cap0, cap, flow, R, pc
vars == <<n, cap0, cap, flow, R, pc>>

Min(a, b) == IF a <= b THEN a ELSE b
Max(a, b) == IF a >= b THEN a ELSE b

\* residual paths from S: sequences of nodes after S, ending at T
RECURSIVE Paths(_, _)
Paths(x, seen) ==
    LET cand == {v \in 1..n : cap[x][v] > 0 /\ v \notin seen}
    IN UNION { IF v = T THEN {<<v>>} ELSE {<<v>> \o tail : tail \in Paths(v, seen \cup {v})}
               : v \in cand }

\* the node before path[t]: S for t = 1, else the previous entry
Before(path, t) == IF t = 1 THEN S ELSE path[t - 1]

RECURSIVE MinTo(_, _)
MinTo(path, t) ==
    IF t = 1 THEN cap[S][path[1]] ELSE Min(MinTo(path, t - 1), cap[path[t - 1]][path[t]])

\* the residual after pushing `push` along path (and its reverse if kept)
Pushed(path, push) ==
    [u \in 1..n |->
        [v \in 1..n |->
            cap[u][v]
            - (IF \E t \in 1..Len(path) : Before(path, t) = u /\ path[t] = v THEN push ELSE 0)
            + (IF NoReverse = 1 THEN 0
               ELSE IF \E t \in 1..Len(path) : Before(path, t) = v /\ path[t] = u THEN push ELSE 0)
        ]]

\* sums over rows and columns, for the cut capacities
RECURSIVE SumRow(_, _, _)
SumRow(x, u, v) ==
    IF v = 0 THEN 0 ELSE SumRow(x, u, v - 1) + (IF v \in x THEN 0 ELSE cap0[u][v])

RECURSIVE SumRows(_, _)
SumRows(x, u) ==
    IF u = 0 THEN 0 ELSE SumRows(x, u - 1) + (IF u \in x THEN SumRow(x, u, n) ELSE 0)

Cuts == {x \in SUBSET (1..n) : S \in x /\ T \notin x}
CutCap(x) == SumRows(x, n)

\* net flow out of a node: the pushed amount, from the residual bookkeeping
RECURSIVE NetOut(_, _)
NetOut(u, v) ==
    IF v = 0
    THEN 0
    ELSE NetOut(u, v - 1) + cap0[u][v] - cap[u][v]

MinCut ==
    LET caps == {CutCap(x) : x \in Cuts}
    IN CHOOSE c \in caps : \A d \in caps : c <= d

Init ==
    /\ n \in 2..MaxN
    /\ cap0 \in [1..n -> [1..n -> 0..MaxC]]
    /\ cap = cap0
    /\ flow = 0
    /\ R = {S}
    /\ pc = "reach"

\* grow the residual reachable set by one edge
Grow ==
    /\ pc = "reach"
    /\ T \notin R
    /\ \E u \in R, v \in 1..n \ R : cap[u][v] > 0
    /\ R' = R \cup {v \in 1..n : \E u \in R : cap[u][v] > 0}
    /\ UNCHANGED <<n, cap0, cap, flow, pc>>

\* one augmenting path, then back to the reachable set of S
Augment ==
    /\ pc = "reach"
    /\ T \in R
    /\ \E path \in Paths(S, {S}) :
         LET push == MinTo(path, Len(path))
         IN /\ cap' = Pushed(path, push)
            /\ flow' = flow + push
    /\ R' = {S}
    /\ UNCHANGED <<n, cap0, pc>>

\* R closed without T: the cut is tight, nothing more to push
Finish ==
    /\ pc = "reach"
    /\ T \notin R
    /\ \A u \in R, v \in 1..n \ R : cap[u][v] = 0
    /\ pc' = "done"
    /\ UNCHANGED <<n, cap0, cap, flow, R>>

Done == pc = "done" /\ UNCHANGED vars

Next == Grow \/ Augment \/ Finish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Grow \/ Augment \/ Finish)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 2..MaxN
    /\ cap0 \in [1..n -> [1..n -> 0..MaxC]]
    /\ cap \in [1..n -> [1..n -> 0..(2 * MaxC)]]
    /\ flow \in 0..(MaxN * MaxC)
    /\ R \subseteq 1..n
    /\ pc \in {"reach", "done"}

\* residual pairs are conserved and never negative
ResidualOK ==
    \A u, v \in 1..n :
        /\ cap[u][v] >= 0
        /\ cap[u][v] + cap[v][u] = cap0[u][v] + cap0[v][u]

\* a valid flow: the value is the net outflow of S, and every other node
\* (but T) neither gains nor loses
FlowOK ==
    /\ flow = NetOut(S, n)
    /\ \A w \in 2..(n - 1) : NetOut(w, n) = 0

\* weak duality: no cut is smaller than the flow
FlowLeCut == \A x \in Cuts : flow <= CutCap(x)

\* at the end the residual cut R is tight: flow = its capacity
CutTight == IF pc = "done" THEN flow = CutCap(R) ELSE TRUE

FinalCorrect == IF pc = "done" THEN flow = MinCut ELSE TRUE

Terminates == <>(pc = "done")
===============================================================================
