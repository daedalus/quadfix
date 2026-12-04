-------------------------------- MODULE Pareto --------------------------------
(***************************************************************************)
(* pareto_sweep from library.toml as a state machine, checked against the  *)
(* `pareto_front` specification on every list of at most MaxLen points     *)
(* over Coords x Coords, and for every order sorted() may produce.         *)
(*                                                                         *)
(*   order = sorted(range(n), key=lambda i: (-x[i], -y[i]))                *)
(*   best_y = best_x = None                                                *)
(*   for i in order:                                                       *)
(*       if best_y is None or y > best_y: best_y, best_x = y, x            *)
(*       elif y < best_y or best_x > x: continue                           *)
(*       result.append(i)                                                  *)
(*   result.sort()                                                         *)
(*                                                                         *)
(* Ties in the key are equal points; Init picks any order with the key     *)
(* non-increasing, so the result cannot depend on how ties fall. Strict =  *)
(* TRUE is pareto_strict_decoy: it keeps a point only when y > best_y     *)
(* (Pareto_decoy.cfg). Index v here is Python index v - 1. Coordinates    *)
(* are integers: the NaN guard (pairwise fallback) is tested in Python.    *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS Coords, MaxLen, Strict

Inputs == UNION { [1..n -> Coords \X Coords] : n \in 0..MaxLen }
X(p, v) == p[v][1]
Y(p, v) == p[v][2]

\* oracle_pareto_front: no other point is >= in both and > in one.
Dominates(p, u, v) ==
    X(p, u) >= X(p, v) /\ Y(p, u) >= Y(p, v) /\ (X(p, u) > X(p, v) \/ Y(p, u) > Y(p, v))
Front(p) == { v \in DOMAIN p : ~\E u \in DOMAIN p : Dominates(p, u, v) }

\* orders sorted() may return: a permutation with (-x, -y) non-decreasing
KeyLeq(p, u, v) == X(p, u) > X(p, v) \/ (X(p, u) = X(p, v) /\ Y(p, u) >= Y(p, v))
Orders(p) ==
    { o \in [1..Len(p) -> 1..Len(p)] :
        /\ \A a, b \in 1..Len(p) : a # b => o[a] # o[b]
        /\ \A a \in 1..(Len(p) - 1) : KeyLeq(p, o[a], o[a + 1]) }

VARIABLES p, order, k, have, bestx, besty, kept
vars == <<p, order, k, have, bestx, besty, kept>>

Init ==
    /\ p \in Inputs
    /\ order \in Orders(p)
    /\ k = 1
    /\ have = FALSE /\ bestx = 0 /\ besty = 0
    /\ kept = {}

Step ==
    /\ k <= Len(p)
    /\ LET v == order[k]
           x == X(p, v)
           y == Y(p, v)
       IN IF ~have \/ y > besty
          THEN /\ have' = TRUE /\ besty' = y /\ bestx' = x
               /\ kept' = kept \cup {v}
          ELSE /\ kept' = IF Strict \/ y < besty \/ bestx > x THEN kept ELSE kept \cup {v}
               /\ UNCHANGED <<have, bestx, besty>>
    /\ k' = k + 1
    /\ UNCHANGED <<p, order>>

Done == k > Len(p) /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
Scanned == { order[a] : a \in 1..(k - 1) }

TypeOK ==
    /\ p \in Inputs
    /\ k \in 1..(MaxLen + 1)
    /\ kept \subseteq DOMAIN p

\* Every dominator of a point sorts before it, so a point is decided when
\* scanned: it is kept iff it is on the front.
ScannedCorrect == \A v \in Scanned : (v \in kept) <=> (v \in Front(p))

\* best_y is the largest y so far; best_x the largest x among points with it.
BestIsMax ==
    have =>
        /\ \A v \in Scanned : Y(p, v) <= besty
        /\ \E v \in Scanned : Y(p, v) = besty /\ X(p, v) = bestx
        /\ \A v \in Scanned : Y(p, v) = besty => X(p, v) <= bestx

FinalCorrect == k > Len(p) => kept = Front(p)

Terminates == <>(k > Len(p))
=============================================================================
