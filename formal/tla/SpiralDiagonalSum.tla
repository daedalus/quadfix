------------------------- MODULE SpiralDiagonalSum -------------------------
(***************************************************************************)
(* spiral_ring_sum as a state machine, checked against the diagonal sum of  *)
(* the n x n number spiral for every n <= MaxN. Value(n, x, y) is the spiral *)
(* cell at row x, column y, written declaratively ring by ring: depth        *)
(* d = min(x, y, n-1-x, n-1-y) leaves a ring of side n - 2d whose top-left    *)
(* is side^2 and whose cells are side^2 - o, o the clockwise offset from it  *)
(* (down the left column, right along the bottom row, up the right column,   *)
(* left along the top row). The machine walks the rings from the outside in *)
(* (m = n, n-2, ...), adding 4m^2 - 6m + 6 per ring, then the centre once    *)
(* when m = 1. ShortRing = TRUE drops the +6 (the short decoy); WrongCenter *)
(* = TRUE removes one whether or not the diagonals shared a cell (the       *)
(* centre decoy, wrong for every even n).                                   *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxN, ShortRing, WrongCenter

Min4(a, b, c, e) ==
    IF a <= b /\ a <= c /\ a <= e THEN a
    ELSE IF b <= c /\ b <= e THEN b
    ELSE IF c <= e THEN c
    ELSE e

RECURSIVE Value(_, _, _)
Value(n, x, y) ==
    LET d == Min4(x, y, n - 1 - x, n - 1 - y)
        side == n - 2 * d
        o == IF y = d THEN x - d
             ELSE IF x = n - 1 - d THEN (side - 1) + (y - d)
             ELSE IF y = n - 1 - d THEN 2 * (side - 1) + (n - 1 - d - x)
             ELSE 3 * (side - 1) + (n - 1 - d - y)
    IN side * side - o

RECURSIVE SumSeq(_)
SumSeq(s) == IF Len(s) = 0 THEN 0 ELSE s[1] + SumSeq(Tail(s))

Diag(n) == [i \in 1..n |-> Value(n, i - 1, i - 1) + Value(n, i - 1, n - i)]

Oracle(n) ==
    SumSeq(Diag(n)) - (IF n % 2 = 1 THEN Value(n, n \div 2, n \div 2) ELSE 0)

Ring(m) == 4 * m * m - 6 * m + (IF ShortRing THEN 0 ELSE 6)

VARIABLES n, m, total, result, pc
vars == <<n, m, total, result, pc>>

Init ==
    /\ n \in 0..MaxN
    /\ m = n
    /\ total = 0
    /\ result = 0
    /\ pc = IF n > 1 THEN "ring" ELSE "finish"

RingStep ==
    /\ pc = "ring"
    /\ total' = total + Ring(m)
    /\ m' = m - 2
    /\ pc' = IF m' > 1 THEN "ring" ELSE "finish"
    /\ UNCHANGED <<n, result>>

Finish ==
    /\ pc = "finish"
    /\ result' = total + (IF m = 1 THEN 1 ELSE 0) - (IF WrongCenter THEN 1 ELSE 0)
    /\ pc' = "done"
    /\ UNCHANGED <<n, m, total>>

Done == pc = "done" /\ UNCHANGED vars

Next == RingStep \/ Finish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(RingStep \/ Finish)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxN
    /\ m \in 0..MaxN
    /\ pc \in {"ring", "finish", "done"}

\* after processing the rings down to (but not including) m, total is the
\* oracle of n minus the oracle of the remaining m x m spiral
RingCorrect == pc = "ring" => total = Oracle(n) - Oracle(m)

FinalCorrect == pc = "done" => result = Oracle(n)

Terminates == <>(pc = "done")
=============================================================================
