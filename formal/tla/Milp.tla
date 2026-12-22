------------------------------- MODULE Milp ---------------------------------
(***************************************************************************)
(* The branch-and-bound machine of milp_bnb as a state machine, checked     *)
(* against the milp specification (the best c.x over the feasible binary    *)
(* points) for every small binary program.                                 *)
(*                                                                         *)
(*   frontier = {all free};  best = NONE                                    *)
(*   while frontier not empty:                                             *)
(*       take a node (one entry per variable: FREE, 0 or 1)                *)
(*       if bound(node) <= best: drop it                                   *)
(*       elif every variable is fixed:                                     *)
(*           if feasible and better: best = c.x                            *)
(*           drop it                                                       *)
(*       else: branch on one free variable into its two fixings            *)
(*                                                                         *)
(* Bound(node) is the value of the fixed 1s plus the positive objective of *)
(* the free variables: an upper bound on every completion of the node. The *)
(* LP relaxation of the code is another such bound (weak duality); the     *)
(* model uses this one so that every step is exact integer arithmetic.     *)
(*                                                                         *)
(* The invariants are the textbook proof: the incumbent is a feasible      *)
(* point, the frontier still represents every point better than it, and at *)
(* the end it equals the optimum.                                          *)
(*                                                                         *)
(* DropFixed = 1 drops the fixed part from the bound: TLC should report a  *)
(* violation (Milp_decoy.cfg), the node holding the optimum is pruned.     *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxVars, MaxRows, MaxCoef, DropFixed

FREE == -1

\* no incumbent yet: below every possible objective value
NONE == -(MaxVars * MaxCoef) - 1

Vars(n) == 1..n

\* a search node: one entry per variable
Nodes(n) == [Vars(n) -> {-1, 0, 1}]

\* a binary point
Binaries(n) == [Vars(n) -> 0..1]

Max(a, b) == IF a >= b THEN a ELSE b

\* sum of f[1], ..., f[k] (f a sequence or a function on 1..k)
RECURSIVE Sum(_, _)
Sum(f, k) == IF k = 0 THEN 0 ELSE Sum(f, k - 1) + f[k]

VARIABLES n, m, c, A, b, frontier, best, pc
vars == <<n, m, c, A, b, frontier, best, pc>>

Objective(x) == Sum([j \in Vars(n) |-> c[j] * x[j]], n)

Row(i, x) == Sum([j \in Vars(n) |-> A[i][j] * x[j]], n)

Feasible(x) == \A i \in 1..m : Row(i, x) <= b[i]

\* the best feasible value, or NONE when no binary point is feasible
Optimum ==
    LET values == {Objective(x) : x \in {y \in Binaries(n) : Feasible(y)}}
    IN IF values = {} THEN NONE
       ELSE CHOOSE v \in values : \A w \in values : v >= w

\* bound of a node: fixed 1s count, a free variable at most its positive value
FixedPart(node) == Sum([j \in Vars(n) |-> IF node[j] = 1 THEN c[j] ELSE 0], n)

FreePart(node) ==
    Sum([j \in Vars(n) |-> IF node[j] = FREE THEN Max(0, c[j]) ELSE 0], n)

Bound(node) == IF DropFixed = 1 THEN FreePart(node) ELSE FixedPart(node) + FreePart(node)

\* comparisons that never touch best when it is still NONE
AtMost(node) == IF best = NONE THEN FALSE ELSE Bound(node) <= best

Above(node) == IF best = NONE THEN TRUE ELSE Bound(node) > best

Better(v) == IF best = NONE THEN TRUE ELSE v > best

Init ==
    /\ n \in 1..MaxVars
    /\ m \in 0..MaxRows
    /\ c \in [Vars(n) -> -MaxCoef..MaxCoef]
    /\ A \in [1..m -> [Vars(n) -> -MaxCoef..MaxCoef]]
    /\ b \in [1..m -> -MaxCoef..MaxCoef]
    /\ frontier = {[j \in Vars(n) |-> FREE]}
    /\ best = NONE
    /\ pc = "search"

\* one move: prune, settle a leaf, or branch on one free variable
Step ==
    /\ pc = "search"
    /\ frontier # {}
    /\ UNCHANGED <<n, m, c, A, b>>
    /\ (
        \/ \E node \in frontier :
              /\ AtMost(node)
              /\ frontier' = frontier \ {node}
              /\ best' = best
        \/ \E node \in frontier :
              /\ Above(node)
              /\ \A j \in Vars(n) : node[j] # FREE
              /\ frontier' = frontier \ {node}
              /\ best' = IF Feasible(node) /\ Better(Objective(node))
                          THEN Objective(node)
                          ELSE best
        \/ \E node \in frontier, j \in Vars(n) :
              /\ Above(node)
              /\ node[j] = FREE
              /\ frontier' = (frontier \ {node})
                              \cup {[node EXCEPT ![j] = 0], [node EXCEPT ![j] = 1]}
              /\ best' = best
       )
    /\ pc' = IF frontier' = {} THEN "done" ELSE "search"

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 1..MaxVars
    /\ m \in 0..MaxRows
    /\ c \in [Vars(n) -> -MaxCoef..MaxCoef]
    /\ A \in [1..m -> [Vars(n) -> -MaxCoef..MaxCoef]]
    /\ b \in [1..m -> -MaxCoef..MaxCoef]
    /\ frontier \subseteq Nodes(n)
    /\ best \in {NONE} \cup (-(MaxVars * MaxCoef))..(MaxVars * MaxCoef)
    /\ pc \in {"search", "done"}

\* the incumbent is the value of a feasible binary point
IncumbentFeasible ==
    best = NONE \/ \E x \in Binaries(n) : Feasible(x) /\ Objective(x) = best

\* no feasible point better than the incumbent was lost: every one of them
\* still extends some node of the frontier
FrontierCovers ==
    \A x \in Binaries(n) :
        Feasible(x) /\ Better(Objective(x))
            => \E node \in frontier : \A j \in Vars(n) : node[j] = FREE \/ node[j] = x[j]

FinalCorrect == pc = "done" => best = Optimum

Terminates == <>(pc = "done")
===============================================================================
