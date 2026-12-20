----------------------- MODULE ClosestPairPoints -----------------------
(***************************************************************************)
(* cpp_dc as a state machine: an explicit stack of frames walks the       *)
(* divide and conquer. A sort step orders the points by x; a base frame    *)
(* (at most 3 points) compares its pairs; a split frame pushes its two     *)
(* halves and a strip frame; a strip frame scans the points within d of    *)
(* the split line (all pairs there: the y-sorted 7-neighbour scan of the   *)
(* code answers the same). Checked against the oracle: every pair.         *)
(* Mode = "halves" is cpp_halves_decoy (no strip frames pushed: the        *)
(* duplicate pair of a split-straddling set is missed) and Mode =         *)
(* "adjacent" is cpp_adjacent_decoy (a strip frame compares only entries   *)
(* adjacent in (y, x) order): both should violate FinalCorrect.            *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets, TLC

CONSTANTS GridX, GridY, Mode

Grid == (1..GridX) \X (1..GridY)

Min(a, b) == IF a <= b THEN a ELSE b
Infinity == 1000000  \* above every squared distance on the grid

\* lexicographic order on points, by x then y
LexLE(p, q) == \/ p[1] < q[1]
              \/ (p[1] = q[1] /\ p[2] <= q[2])
Sets == {S \in SUBSET Grid : Cardinality(S) \in 4..5}

\* the points as one sequence sorted lexicographically by (x, y)
RECURSIVE SortPoints(_)
SortPoints(S) ==
    IF S = {} THEN <<>>
    ELSE LET m == CHOOSE e \in S : \A f \in S : LexLE(e, f)
         IN <<m>> \o SortPoints(S \ {m})

Dist(p, q) == (p[1] - q[1]) * (p[1] - q[1]) + (p[2] - q[2]) * (p[2] - q[2])

\* min over every pair of pts[lo..hi], sweeping (i, j) by index
RECURSIVE RangeMin(_, _, _, _, _, _)
RangeMin(pts, lo, hi, i, j, best) ==
    IF i > hi THEN best
    ELSE IF j > hi THEN RangeMin(pts, lo, hi, i + 1, i + 2, best)
    ELSE RangeMin(pts, lo, hi, i, j + 1, Min(best, Dist(pts[i], pts[j])))

Oracle(pts) == RangeMin(pts, 1, Len(pts), 1, 2, Infinity)

\* strip membership: index within best of the split line x = midx
InStrip(pts, midx, best, i) == (pts[i][1] - midx) * (pts[i][1] - midx) < best

\* the correct strip scan: every strip pair (answer-equal to the y-sorted
\* early-break scan: a pair at dy >= d cannot improve d)
RECURSIVE StripAll(_, _, _, _, _, _, _)
StripAll(pts, lo, hi, midx, i, j, best) ==
    IF i > hi THEN best
    ELSE IF j > hi THEN StripAll(pts, lo, hi, midx, i + 1, i + 2, best)
    ELSE StripAll(pts, lo, hi, midx, i, j + 1,
             Min(best, IF InStrip(pts, midx, best, i) /\ InStrip(pts, midx, best, j)
                       THEN Dist(pts[i], pts[j]) ELSE Infinity))

\* the adjacent decoy's scan: strip pairs adjacent in (y, x) order only
Ord(pts, i) == <<pts[i][2], pts[i][1]>>

RECURSIVE StripAdjacent(_, _, _, _, _, _, _)
StripAdjacent(pts, lo, hi, midx, i, j, best) ==
    IF i > hi THEN best
    ELSE IF j > hi THEN StripAdjacent(pts, lo, hi, midx, i + 1, i + 2, best)
    ELSE StripAdjacent(pts, lo, hi, midx, i, j + 1,
             Min(best,
               IF InStrip(pts, midx, best, i) /\ InStrip(pts, midx, best, j)
                  /\ \A k \in lo..hi :
                       InStrip(pts, midx, best, k) =>
                           \/ LexLE(Ord(pts, k), Ord(pts, i))
                           \/ LexLE(Ord(pts, j), Ord(pts, k))
               THEN Dist(pts[i], pts[j]) ELSE Infinity))

\* frames: <<kind, lo, hi, midx>> with kind 0 = compare, 1 = strip
VARIABLES pointset, pts, todo, best, pc
vars == <<pointset, pts, todo, best, pc>>

Init ==
    /\ pointset \in Sets
    /\ pts = << >>
    /\ todo = << >>
    /\ best = Infinity
    /\ pc = "sort"

SortStep ==
    /\ pc = "sort"
    /\ pts' = SortPoints(pointset)
    /\ todo' = <<<<0, 1, Cardinality(pointset), 0>>>>
    /\ pc' = "work"
    /\ UNCHANGED <<pointset, best>>

PopStep ==
    /\ pc = "work"
    /\ Len(todo) > 0
    /\ LET f == Head(todo)
           rest == Tail(todo)
           lo == f[2]
           hi == f[3]
           midx == f[4]
           mid == lo + (hi - lo) \div 2
           frames == IF Mode = "halves"
                     THEN <<<<0, lo, mid, 0>>, <<0, mid + 1, hi, 0>>>>
                     ELSE <<<<0, lo, mid, 0>>, <<0, mid + 1, hi, 0>>,
                            <<1, lo, hi, pts[mid + 1][1]>>>>
       IN /\ todo' = IF f[1] = 1 \/ hi - lo + 1 <= 3 THEN rest ELSE frames \o rest
          /\ best' = IF f[1] = 1
                     THEN IF Mode = "adjacent"
                          THEN StripAdjacent(pts, lo, hi, midx, lo, lo + 1, best)
                          ELSE StripAll(pts, lo, hi, midx, lo, lo + 1, best)
                     ELSE IF hi - lo + 1 <= 3
                     THEN RangeMin(pts, lo, hi, lo, lo + 1, best)
                     ELSE best
          /\ UNCHANGED <<pointset, pts, pc>>

DoneStep == pc = "work" /\ Len(todo) = 0 /\ pc' = "done" /\ UNCHANGED <<pointset, pts, todo, best>>
Finish == pc = "done" /\ UNCHANGED vars

Next == SortStep \/ PopStep \/ DoneStep \/ Finish
Spec == Init /\ [][Next]_vars /\ WF_vars(SortStep \/ PopStep \/ DoneStep)

TypeOK ==
    /\ pc \in {"sort", "work", "done"}
    /\ Len(pts) \in 0..5
    /\ \A i \in 1..Len(pts) : pts[i] \in Grid

FinalCorrect == pc = "done" => best = Oracle(pts)
Terminates == <>(pc = "done")
=============================================================================
