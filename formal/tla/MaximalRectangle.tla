-------------------------- MODULE MaximalRectangle --------------------------
(***************************************************************************)
(* rect_histogram: each row turns the grid into column heights of ones; a  *)
(* stack of increasing heights, closed by a sentinel of height 0, finds    *)
(* the largest rectangle under them. Checked against every rectangle for   *)
(* every 0/1 grid of Rows x Cols.                                          *)
(* NoReset = TRUE is the decoy where a zero cell keeps its column's height *)
(* (TLC should report a violation of FinalCorrect).                        *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS Rows, Cols, NoReset

Grids == [1..Rows -> [1..Cols -> {0, 1}]]

Max(x, y) == IF x >= y THEN x ELSE y

AllOnes(g, t, b, l, r) == \A i \in t..b : \A j \in l..r : g[i][j] = 1
Areas(g) == {(b - t + 1) * (r - l + 1) :
                <<t, b, l, r>> \in {x \in (1..Rows) \X (1..Rows) \X (1..Cols) \X (1..Cols) :
                    x[1] <= x[2] /\ x[3] <= x[4] /\ AllOnes(g, x[1], x[2], x[3], x[4])}}
Oracle(g) == LET S == Areas(g) IN IF S = {} THEN 0 ELSE CHOOSE m \in S : \A x \in S : x <= m

\* consecutive ones ending at row i in column j
RECURSIVE Run(_, _, _)
Run(g, i, j) == IF i = 0 \/ g[i][j] = 0 THEN 0 ELSE 1 + Run(g, i - 1, j)

\* the best rectangle whose bottom row is <= i
BestUpTo(g, i) ==
    LET S == {(b - t + 1) * (r - l + 1) :
                <<t, b, l, r>> \in {x \in (1..i) \X (1..i) \X (1..Cols) \X (1..Cols) :
                    x[1] <= x[2] /\ x[3] <= x[4] /\ AllOnes(g, x[1], x[2], x[3], x[4])}}
    IN IF S = {} THEN 0 ELSE CHOOSE m \in S : \A x \in S : x <= m

VARIABLES g, row, j, heights, stack, best, pc
vars == <<g, row, j, heights, stack, best, pc>>

Init ==
    /\ g \in Grids
    /\ row = 0
    /\ j = 0
    /\ heights = [c \in 1..Cols |-> 0]
    /\ stack = <<>>
    /\ best = 0
    /\ pc = "row"

\* start the next row: update every height, empty the stack
NextRow ==
    /\ pc = "row"
    /\ IF row < Rows
       THEN /\ heights' = [c \in 1..Cols |->
                    IF g[row + 1][c] = 1 THEN heights[c] + 1
                    ELSE IF NoReset THEN heights[c] ELSE 0]
            /\ row' = row + 1
            /\ j' = 0
            /\ stack' = <<>>
            /\ pc' = "scan"
       ELSE /\ pc' = "done"
            /\ UNCHANGED <<heights, row, j, stack>>
    /\ UNCHANGED <<g, best>>

\* one column (0-based j; j = Cols is the sentinel): pop one, or push j
Scan ==
    /\ pc = "scan"
    /\ LET h == IF j < Cols THEN heights[j + 1] ELSE 0
       IN IF stack /= <<>> /\ heights[stack[Len(stack)] + 1] >= h
          THEN LET top == stack[Len(stack)]
                   rest == SubSeq(stack, 1, Len(stack) - 1)
                   width == IF rest /= <<>> THEN j - rest[Len(rest)] - 1 ELSE j
               IN /\ stack' = rest
                  /\ best' = Max(best, heights[top + 1] * width)
                  /\ UNCHANGED <<j, pc>>
          ELSE /\ stack' = Append(stack, j)
               /\ j' = j + 1
               /\ pc' = IF j = Cols THEN "row" ELSE "scan"
               /\ UNCHANGED best
    /\ UNCHANGED <<g, row, heights>>

Done == pc = "done" /\ UNCHANGED vars

Next == NextRow \/ Scan \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(NextRow \/ Scan)

-----------------------------------------------------------------------------
TypeOK ==
    /\ g \in Grids
    /\ row \in 0..Rows
    /\ j \in 0..Cols + 1
    /\ best \in 0..Rows * Cols
    /\ pc \in {"row", "scan", "done"}

HeightsCorrect == pc = "scan" => \A c \in 1..Cols : heights[c] = Run(g, row, c)

\* the stack holds increasing columns of non-decreasing heights
StackMonotone ==
    \A k \in 1..Len(stack) - 1 :
        stack[k] < stack[k + 1] /\ heights[stack[k] + 1] <= heights[stack[k + 1] + 1]

BestSound == best <= Oracle(g)

\* after a row the best rectangle with its bottom at or above that row is known
RowCorrect == pc = "row" => best = BestUpTo(g, row)

FinalCorrect == pc = "done" => best = Oracle(g)

Terminates == <>(pc = "done")
=============================================================================
