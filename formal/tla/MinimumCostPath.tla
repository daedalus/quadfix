----------------------------- MODULE MinimumCostPath -----------------------
(***************************************************************************)
(* minimum_cost_path_dp from library.toml against the definition: the      *)
(* cheapest sum over right/down paths from the top-left to the             *)
(* bottom-right cell, endpoints counted. OracleVal walks forward from the  *)
(* start trying both moves; DpVal is the backward-looking cell recurrence  *)
(* from the library. Decoy = TRUE is minimum_cost_path_greedy_decoy:       *)
(* always step to the smaller neighbour (down on ties).                    *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANT Decoy

R111 == <<1, 1, 1>>
R223 == <<2, 2, 3>>
R214 == <<2, 1, 4>>
R213 == <<2, 1, 3>>
R321 == <<3, 2, 1>>
R5 == <<5>>
R123 == <<1, 2, 3>>
R1 == <<1>>
R2 == <<2>>
R3 == <<3>>
Rm12 == <<-1, 2>>
R3m4 == <<3, -4>>

Instances ==
    {<<R111, R223, R111>>,
     <<R214, R213, R321>>,
     <<R5>>,
     <<R123>>,
     <<R1, R2, R3>>,
     <<Rm12, R3m4>>}

MinOf(vals) == CHOOSE v \in vals : \A w \in vals : v <= w

RECURSIVE EnumCost(_, _, _)
EnumCost(M, i, j) ==
    LET down == IF i < Len(M) THEN {EnumCost(M, i + 1, j)} ELSE {}
        right == IF j < Len(M[1]) THEN {EnumCost(M, i, j + 1)} ELSE {}
    IN IF i = Len(M) /\ j = Len(M[1])
       THEN M[i][j]
       ELSE M[i][j] + MinOf(down \cup right)

OracleVal(M) == EnumCost(M, 1, 1)

RECURSIVE DpCost(_, _, _)
DpCost(M, i, j) ==
    LET up == IF i > 1 THEN {DpCost(M, i - 1, j)} ELSE {}
        left == IF j > 1 THEN {DpCost(M, i, j - 1)} ELSE {}
    IN IF i = 1 /\ j = 1
       THEN M[1][1]
       ELSE M[i][j] + MinOf(up \cup left)

DpVal(M) == DpCost(M, Len(M), Len(M[1]))

RECURSIVE GreedyCost(_, _, _)
GreedyCost(M, i, j) ==
    IF i = Len(M) /\ j = Len(M[1])
    THEN M[i][j]
    ELSE IF j = Len(M[1])
         THEN M[i][j] + GreedyCost(M, i + 1, j)
         ELSE IF i = Len(M)
              THEN M[i][j] + GreedyCost(M, i, j + 1)
              ELSE IF M[i + 1][j] <= M[i][j + 1]
                   THEN M[i][j] + GreedyCost(M, i + 1, j)
                   ELSE M[i][j] + GreedyCost(M, i, j + 1)

GreedyVal(M) == GreedyCost(M, 1, 1)
Computed(M) == IF Decoy THEN GreedyVal(M) ELSE DpVal(M)

VARIABLES m, result, done
vars == <<m, result, done>>

Init ==
    /\ m \in Instances
    /\ result = 0
    /\ done = FALSE

Finish ==
    /\ ~done
    /\ result' = Computed(m)
    /\ done' = TRUE
    /\ UNCHANGED m

AllDone == done /\ UNCHANGED vars

Next == Finish \/ AllDone
Spec == Init /\ [][Next]_vars /\ WF_vars(Finish)

TypeOK ==
    /\ m \in Instances
    /\ result \in -20..60

\* Same cost as the path definition; under Decoy the greedy walk pays more.
FinalCorrect == done => result = OracleVal(m)

Terminates == <>(done)
=============================================================================
