----------------------------- MODULE GasStation -------------------------------
(***************************************************************************)
(* gas_greedy from library.toml (int path) as a state machine, checked     *)
(* against the `gas_station` specification on every pair of equal-length   *)
(* lists of length <= MaxLen over Vals.                                    *)
(*                                                                         *)
(*   total = tank = start = 0                                              *)
(*   for i in range(n):                                                    *)
(*       d = gas[i] - cost[i];  total += d;  tank += d                     *)
(*       if tank < 0: start = i + 1; tank = 0                              *)
(*   return start if total >= 0 and n else -1                              *)
(*                                                                         *)
(* Positions are 1-based; `start` is the 1-based station, 0 when none      *)
(* was reset, so the Python answer is start - 1 and -1 is 0 here.         *)
(*                                                                         *)
(* Decoy = FALSE is gas_greedy. Decoy = TRUE is gas_no_total_decoy: the    *)
(* total test is missing (GasStation_decoy.cfg). The no-reset decoy is     *)
(* checked in Python.                                                      *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxLen, Decoy

Vals == 0..2

Inputs == UNION { [1..n -> Vals] \X [1..n -> Vals] : n \in 0..MaxLen }

RECURSIVE SumTo(_, _)
SumTo(f, m) == IF m = 0 THEN 0 ELSE f[m] + SumTo(f, m - 1)

Diff(g, c) == [j \in 1..Len(g) |-> g[j] - c[j]]

\* oracle_gas_station: a start works if no prefix of the lap, wrapping, goes negative
Pos(n, s, k) == ((s - 1 + k) % n) + 1
Valid(g, c, s) ==
    LET n == Len(g)
    IN \A k \in 1..n : SumTo([x \in 1..k |-> g[Pos(n, s, x - 1)] - c[Pos(n, s, x - 1)]], k) >= 0
Oracle(g, c) ==
    IF \E s \in 1..Len(g) : Valid(g, c, s)
    THEN CHOOSE s \in 1..Len(g) : Valid(g, c, s) /\ \A u \in 1..(s - 1) : ~Valid(g, c, u)
    ELSE 0

VARIABLES g, c, i, total, tank, start
vars == <<g, c, i, total, tank, start>>

Init ==
    /\ g \in { x[1] : x \in Inputs }
    /\ c \in { x[2] : x \in Inputs }
    /\ <<g, c>> \in Inputs
    /\ i = 1
    /\ total = 0
    /\ tank = 0
    /\ start = 1

Step ==
    /\ i <= Len(g)
    /\ LET d == g[i] - c[i]
       IN /\ total' = total + d
          /\ IF tank + d < 0
             THEN tank' = 0 /\ start' = i + 1
             ELSE tank' = tank + d /\ UNCHANGED start
    /\ i' = i + 1
    /\ UNCHANGED <<g, c>>

Done == i > Len(g) /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

\* 1-based answer, 0 for the Python -1
Answer ==
    IF Len(g) = 0 THEN 0
    ELSE IF Decoy THEN start
         ELSE IF total >= 0 THEN start ELSE 0

-----------------------------------------------------------------------------
TypeOK ==
    /\ <<g, c>> \in Inputs
    /\ i \in 1..(MaxLen + 1)

\* tank = the stretch since the last reset, never negative; total = the lap so far
TankIsStretch == /\ tank = SumTo(Diff(g, c), i - 1) - SumTo(Diff(g, c), start - 1)
                 /\ tank >= 0
TotalIsLap == total = SumTo(Diff(g, c), i - 1)

\* every earlier start already failed inside the prefix scanned: none can be valid
NoEarlierStart == \A u \in 1..(start - 1) : ~Valid(g, c, u)

FinalCorrect == i > Len(g) => Answer = Oracle(g, c)

Terminates == <>(i > Len(g))
=============================================================================
