----------------------------- MODULE DistSymmetric -----------------------------
(***************************************************************************)
(* dist_symmetric from library.toml (the n >= 16, numeric path) as a state *)
(* machine, checked against the `distance_matrix` specification on every   *)
(* list of up to MaxPts points of a small grid. One cell per step.         *)
(*                                                                         *)
(*   for i in range(n):                                                    *)
(*       for j in range(i, n):                                             *)
(*           d = (x[i] - x[j]) ** 2 + (y[i] - y[j]) ** 2                   *)
(*           D[i][j] = d; D[j][i] = d                                      *)
(*                                                                         *)
(* The cutoff below 16 points keeps the full loop and is a speed rule, not *)
(* a behaviour: it is not modelled.                                        *)
(*                                                                         *)
(* Sym = TRUE is dist_symmetric. Sym = FALSE is dist_upper_decoy: the      *)
(* mirror cell is never written (DistSymmetric_decoy.cfg). The unrooted    *)
(* decoy has no model loop; it is checked in Python.                       *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxPts, Sym

Grid == { <<x, y>> : x \in 0..2, y \in 0..2 }

Inputs == UNION { [1..k -> Grid] : k \in 0..MaxPts }

Sq(x) == x * x
Dist(P, p, q) == Sq(P[p][1] - P[q][1]) + Sq(P[p][2] - P[q][2])

\* oracle_distance_matrix
Oracle(P) == [p \in 1..Len(P) |-> [q \in 1..Len(P) |-> Dist(P, p, q)]]

VARIABLES P, i, j, D
vars == <<P, i, j, D>>

Init ==
    /\ P \in Inputs
    /\ i = 1
    /\ j = 1
    /\ D = [p \in 1..Len(P) |-> [q \in 1..Len(P) |-> 0]]

Step ==
    /\ i <= Len(P)
    /\ LET d == Dist(P, i, j)
           upper == [D EXCEPT ![i][j] = d]
       IN D' = IF Sym THEN [upper EXCEPT ![j][i] = d] ELSE upper
    /\ IF j < Len(P) THEN /\ j' = j + 1 /\ i' = i
       ELSE /\ i' = i + 1 /\ j' = i + 1
    /\ UNCHANGED P

Done == i > Len(P) /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ P \in Inputs
    /\ i \in 1..(MaxPts + 1)

\* every cell the loop has passed holds the oracle's distance, and so does its mirror
CellsAreOracle ==
    \A p \in 1..Len(P) : \A q \in p..Len(P) :
        (p < i \/ (p = i /\ q < j)) => (D[p][q] = Dist(P, p, q) /\ D[q][p] = Dist(P, p, q))

FinalCorrect == i > Len(P) => D = Oracle(P)

Terminates == <>(i > Len(P))
=============================================================================
