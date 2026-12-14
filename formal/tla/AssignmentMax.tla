-------------------------- MODULE AssignmentMax --------------------------------
(***************************************************************************)
(* assignment_max_dp from library.toml as a bitmask DP, checked against the *)
(* assignment_max specification (the every-injection oracle below) for every *)
(* matrix of at most MaxDim rows and columns over 0..MaxVal with rows <=    *)
(* columns.                                                                 *)
(*                                                                         *)
(*   dp[mask] = the best total assigning rows 1..popcount(mask) to exactly  *)
(*   the columns of mask (-1 when those rows do not exist); masks filled in *)
(*   increasing order, each entry the max over dropping one set bit         *)
(*   dp' = [dp EXCEPT ![nxt] = max(dp[nxt - 2^b] + grid[popcount][b+1])]    *)
(*                                                                         *)
(* Greedy = 1 runs the greedy-by-row machine instead (each row keeps its own*)
(* best free column) - assignment_max_greedy_decoy. TLC should report a     *)
(* violation (AssignmentMax_decoy.cfg): [[0, 0], [2, 1]] gives 1, not 2.    *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxDim, MaxVal, Greedy

VARIABLES grid, m, k, cur, dp, row, used, total, pc
vars == <<grid, m, k, cur, dp, row, used, total, pc>>

Bit(mask, b) == ((mask \div (2^b)) % 2) = 1

PopCount(mask) == Cardinality({b \in 0..(k - 1) : Bit(mask, b)})

\* the max over the injections of rows 1..r into the column set cols
RECURSIVE SumTo(_, _)
SumTo(p, i) == IF i = 0 THEN 0 ELSE SumTo(p, i - 1) + grid[i][p[i]]

MaxTotal(r, cols) ==
    LET inj == {p \in [1..r -> cols] : \A i, j \in 1..r : i = j \/ p[i] # p[j]}
        totals == {SumTo(p, r) : p \in inj}
    IN CHOOSE v \in totals : \A u \in totals : u <= v

\* the oracle: the best injection of all rows into all columns
Injections == {p \in [1..m -> 1..k] : \A i, j \in 1..m : i = j \/ p[i] # p[j]}

OracleMax ==
    LET totals == {SumTo(p, m) : p \in Injections}
    IN CHOOSE v \in totals : \A u \in totals : u <= v

\* the DP entry: the best injection of the first popcount(mask) rows into
\* exactly mask's columns
BestInto(mask) ==
    LET r == PopCount(mask)
        cols == {b + 1 : b \in {b2 \in 0..(k - 1) : Bit(mask, b2)}}
    IN MaxTotal(r, cols)

DPValue(mask) ==
    LET bits == {b \in 0..(k - 1) : Bit(mask, b)}
        avail == {b \in bits : dp[mask - (2^b)] # -1}
        cands == {dp[mask - (2^b)] + grid[PopCount(mask)][b + 1] : b \in avail}
    IN CHOOSE v \in cands : \A u \in cands : u <= v

Init ==
    /\ m \in 1..MaxDim
    /\ k \in m..MaxDim
    /\ grid \in [1..m -> [1..k -> 0..MaxVal]]
    /\ cur = 0
    /\ dp = [i \in 0..((2^k) - 1) |-> IF i = 0 THEN 0 ELSE -1]
    /\ row = 0
    /\ used = {}
    /\ total = 0
    /\ pc = "fill"

\* the DP (Greedy = 0): fill the next mask
DPStep ==
    /\ Greedy = 0
    /\ pc = "fill"
    /\ cur < ((2^k) - 1)
    /\ LET nxt == cur + 1
       IN /\ cur' = nxt
          /\ IF PopCount(nxt) - 1 >= m
             THEN UNCHANGED dp
             ELSE dp' = [dp EXCEPT ![nxt] = DPValue(nxt)]
    /\ UNCHANGED <<grid, m, k, row, used, total, pc>>

DPExit ==
    /\ Greedy = 0
    /\ pc = "fill"
    /\ cur >= ((2^k) - 1)
    /\ pc' = "done"
    /\ UNCHANGED <<grid, m, k, cur, dp, row, used, total>>

\* the decoy (Greedy = 1): each row keeps its own best free column
GreedyStep ==
    /\ Greedy = 1
    /\ pc = "fill"
    /\ row < m
    /\ LET free == {c \in 1..k : c \notin used}
           best == CHOOSE c \in free : \A d \in free : grid[row + 1][d] <= grid[row + 1][c]
       IN /\ used' = used \cup {best}
          /\ total' = total + grid[row + 1][best]
          /\ row' = row + 1
    /\ UNCHANGED <<grid, m, k, cur, dp, pc>>

GreedyExit ==
    /\ Greedy = 1
    /\ pc = "fill"
    /\ row >= m
    /\ pc' = "done"
    /\ UNCHANGED <<grid, m, k, cur, dp, row, used, total>>

Done == pc = "done" /\ UNCHANGED vars

Next == DPStep \/ DPExit \/ GreedyStep \/ GreedyExit \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(DPStep \/ DPExit \/ GreedyStep \/ GreedyExit)

-----------------------------------------------------------------------------
TypeOK ==
    /\ m \in 1..MaxDim
    /\ k \in m..MaxDim
    /\ grid \in [1..m -> [1..k -> 0..MaxVal]]
    /\ cur \in 0..((2^k) - 1)
    /\ dp \in [0..((2^k) - 1) -> -1..(m * MaxVal)]
    /\ row \in 0..m
    /\ used \subseteq 1..k
    /\ Cardinality(used) = row
    /\ total \in 0..(m * MaxVal)
    /\ pc \in {"fill", "done"}

\* every filled entry is the best injection into its own column set, every
\* skipped one stays unset
DPEntryCorrect ==
    Greedy = 0 =>
        \A mask \in 0..cur :
            IF PopCount(mask) > m THEN dp[mask] = -1 ELSE dp[mask] = BestInto(mask)

\* the greedy total never beats the oracle (it can only lose)
TotalBound == total <= OracleMax

\* the DP's answer: the best total over the complete masks (popcount = m)
dpBest ==
    LET complete == {mask \in 0..((2^k) - 1) : PopCount(mask) = m}
        totals == {dp[mask] : mask \in complete}
    IN CHOOSE v \in totals : \A u \in totals : u <= v

\* Same result as the oracle.
FinalCorrect ==
    pc = "done" => IF Greedy = 1 THEN total = OracleMax ELSE dpBest = OracleMax

Terminates == <>(pc = "done")
=============================================================================
