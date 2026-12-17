------------------------ MODULE StockKTransactions --------------------------
(***************************************************************************)
(* stock_rolling as a state machine: one column of the at-most-k table at  *)
(* a time, the best buy held as a running maximum. Checked against the     *)
(* recursive table definition for every price list of length <= MaxLen     *)
(* over Vals and every k <= MaxK.                                          *)
(* Reuse = TRUE is stock_reuse_decoy: the previous column is read at the   *)
(* current day instead of the previous one (TLC should report a           *)
(* violation of CellDone). 1-based: Python prices[i - 1] is p[i] here.    *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, MaxK, Vals, Reuse

MaxOf(S) == CHOOSE m \in S : \A x \in S : x <= m
MinOf(S) == CHOOSE m \in S : \A x \in S : m <= x

Prices == UNION {[1..m -> Vals] : m \in 0..MaxLen}

MaxV == MaxOf(Vals)
Bottom == -MaxV  \* below every -price, the empty maximum

\* the table: best profit over the first i days with at most j transactions
RECURSIVE Table(_, _, _)
Table(p, i, j) ==
    IF i = 0 \/ j = 0 THEN 0
    ELSE MaxOf(
        {Table(p, i - 1, j)}
            \cup {Table(p, b - 1, j - 1) + p[i] - p[b] : b \in 1..i})

VARIABLES p, dp, j, i, best, pc
vars == <<p, dp, j, i, best, pc>>

Init ==
    /\ p \in Prices
    /\ dp = [ii \in 0..MaxLen |-> [jj \in 0..MaxK |-> 0]]
    /\ j = 1
    /\ i = 1
    /\ best = Bottom
    /\ pc = IF Len(p) = 0 \/ MaxK = 0 THEN "done" ELSE "loop"

\* one cell: extend the best-buy maximum, then keep the better of skipping
\* the day and selling into it
Step ==
    /\ pc = "loop"
    /\ i <= Len(p)
    /\ j <= MaxK
    /\ LET b == MaxOf({best, dp[i - 1][j - 1] - p[i]})
           v == IF Reuse
                THEN MaxOf({dp[i - 1][j], dp[i][j - 1] + p[i] - MinOf({p[mm] : mm \in 1..i})})
                ELSE MaxOf({dp[i - 1][j], b + p[i]})
       IN /\ dp' = [dp EXCEPT ![i][j] = v]
          /\ best' = IF i = Len(p) THEN Bottom ELSE b
          /\ i' = IF i = Len(p) THEN 1 ELSE i + 1
          /\ j' = IF i = Len(p) THEN j + 1 ELSE j
          /\ pc' = IF i = Len(p) /\ j = MaxK THEN "done" ELSE "loop"
    /\ UNCHANGED <<p>>

Finish == pc = "done" /\ UNCHANGED vars

Next == Step \/ Finish
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ p \in Prices
    /\ \A ii \in 0..MaxLen, jj \in 0..MaxK : dp[ii][jj] \in Int
    /\ j \in 1..MaxK + 1
    /\ i \in 1..MaxLen + 1
    /\ pc \in {"loop", "done"}

\* every finished cell holds its table entry
CellDone ==
    \A ii \in 0..Len(p), jj \in 0..MaxK :
        (jj < j \/ (jj = j /\ ii < i)) => dp[ii][jj] = Table(p, ii, jj)

FinalCorrect ==
    pc = "done" => dp[Len(p)][MaxK] = Table(p, Len(p), MaxK)

Terminates == <>(pc = "done")
=============================================================================
