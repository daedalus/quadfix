-------------------------------- MODULE KnapRow --------------------------------
(***************************************************************************)
(* knap_row from library.toml (exact non-negative int path) as a state     *)
(* machine, checked against the `knapsack` specification on every item     *)
(* list of up to MaxItems items over Wts and Vals and every capacity in    *)
(* 0..MaxCap. One item per step.                                           *)
(*                                                                         *)
(*   row = [0] * (capacity + 1)                                            *)
(*   for w, v in zip(weights, values):                                     *)
(*       if w > capacity: continue                                         *)
(*       row[w:] = [x if x >= y + v else y + v for x, y in zip(row[w:], row)] *)
(*   return row[capacity]                                                  *)
(*                                                                         *)
(* The right-hand side reads the old row, so an item is taken at most once.*)
(*                                                                         *)
(* InPlace = FALSE is knap_row. InPlace = TRUE is knap_unbounded_decoy:    *)
(* cells are updated low to high in the same row, so an item can be taken  *)
(* again (KnapRow_decoy.cfg). The strict-capacity decoy has no model loop; *)
(* it is checked in Python.                                                *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxItems, MaxCap, InPlace

\* the cfg parser rejects negative literals, so the values are fixed here
Wts == 0..2
Vals == -1..2

Max2(x, y) == IF x >= y THEN x ELSE y

RECURSIVE SumOver(_, _)
SumOver(S, f) == IF S = {} THEN 0 ELSE LET x == CHOOSE y \in S : TRUE IN f[x] + SumOver(S \ {x}, f)

\* oracle_knapsack over the first k items and capacity c: the best subset value
Oracle(w, v, k, c) ==
    LET Fits == { S \in SUBSET (1..k) : SumOver(S, w) <= c }
        Vs == { SumOver(S, v) : S \in Fits }
    IN CHOOSE x \in Vs : \A y \in Vs : y <= x

VARIABLES w, v, cap, k, row
vars == <<w, v, cap, k, row>>

Init ==
    /\ w \in UNION { [1..m -> Wts] : m \in 0..MaxItems }
    /\ v \in [1..Len(w) -> Vals]
    /\ cap \in 0..MaxCap
    /\ k = 0
    /\ row = [c \in 0..cap |-> 0]

\* the new row: the old one, or the old one shifted by the weight plus the value; in place
\* a cell reads the new value of the cell a weight below it (a zero weight reads itself once)
RECURSIVE Fresh(_, _, _)
Fresh(c, wt, val) ==
    IF c < wt THEN row[c]
    ELSE Max2(row[c], (IF InPlace /\ wt > 0 THEN Fresh(c - wt, wt, val) ELSE row[c - wt]) + val)

Step ==
    /\ k < Len(w)
    /\ row' = IF w[k + 1] > cap THEN row
              ELSE [c \in 0..cap |-> Fresh(c, w[k + 1], v[k + 1])]
    /\ k' = k + 1
    /\ UNCHANGED <<w, v, cap>>

Done == k >= Len(w) /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ w \in Seq(Wts)
    /\ k \in 0..MaxItems
    /\ cap \in 0..MaxCap

\* after k items, every cell is the best value for that capacity
RowIsOracle == \A c \in 0..cap : row[c] = Oracle(w, v, k, c)

FinalCorrect == k >= Len(w) => row[cap] = Oracle(w, v, Len(w), cap)

Terminates == <>(k >= Len(w))
=============================================================================
