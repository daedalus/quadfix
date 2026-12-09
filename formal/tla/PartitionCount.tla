----------------------------- MODULE PartitionCount -----------------------
(***************************************************************************)
(* partition_count_dp from library.toml against the definition: the        *)
(* number of partitions of n into positive parts, order irrelevant.        *)
(* OracleVal counts partitions by their largest part; DpVal is the         *)
(* coin-change recurrence F(k, s) = F(k-1, s) + F(k, s-k) from the          *)
(* library. Decoy = TRUE is partition_count_no_ones_decoy: part sizes      *)
(* from 2 up, forgetting every partition that uses a 1.                    *)
(***************************************************************************)
EXTENDS Integers

CONSTANT Decoy

RECURSIVE OracleCount(_, _), OracleSum(_, _, _)
OracleCount(n, largest) ==
    IF n = 0
    THEN 1
    ELSE OracleSum(n, largest, 1)

OracleSum(n, largest, p) ==
    IF p > largest \/ p > n
    THEN 0
    ELSE OracleCount(n - p, p) + OracleSum(n, largest, p + 1)

OracleVal(n) == OracleCount(n, n)

RECURSIVE DpCount(_, _)
DpCount(k, s) ==
    IF s = 0
    THEN 1
    ELSE IF k = 0
         THEN 0
         ELSE IF s < k
              THEN DpCount(k - 1, s)
              ELSE DpCount(k - 1, s) + DpCount(k, s - k)

DpVal(n) == DpCount(n, n)

RECURSIVE DpCountNoOnes(_, _)
DpCountNoOnes(k, s) ==
    IF s = 0
    THEN 1
    ELSE IF k < 2
         THEN 0
         ELSE IF s < k
              THEN DpCountNoOnes(k - 1, s)
              ELSE DpCountNoOnes(k - 1, s) + DpCountNoOnes(k, s - k)

DecoyVal(n) == DpCountNoOnes(n, n)
Computed(n) == IF Decoy THEN DecoyVal(n) ELSE DpVal(n)

VARIABLES n, result, done
vars == <<n, result, done>>

Init ==
    /\ n \in 0..7
    /\ result = 0
    /\ done = FALSE

Finish ==
    /\ ~done
    /\ result' = Computed(n)
    /\ done' = TRUE
    /\ UNCHANGED n

AllDone == done /\ UNCHANGED vars

Next == Finish \/ AllDone
Spec == Init /\ [][Next]_vars /\ WF_vars(Finish)

TypeOK ==
    /\ n \in 0..7
    /\ result \in 0..64

\* Same count as the largest-part definition; under Decoy n = 5 counts
\* only [5] and [3, 2], giving 2 instead of 7.
FinalCorrect == done => result = OracleVal(n)

Terminates == <>(done)
=============================================================================
