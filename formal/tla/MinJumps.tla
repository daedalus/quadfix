------------------------------ MODULE MinJumps ------------------------------
(***************************************************************************)
(* jumps_greedy as a level scan, checked against the BFS distance for      *)
(* every jump list of length <= MaxLen over Vals.                          *)
(* Clamp = TRUE is a decoy that keeps the last reach instead of the        *)
(* farthest one (TLC should report a violation of FrontierCorrect).        *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, Vals, Clamp

Inputs == UNION {[1..m -> Vals] : m \in 0..MaxLen}

MaxOf(S) == CHOOSE m \in S : \A x \in S : x <= m

\* positions reachable in at most j jumps
RECURSIVE Reach(_, _)
Reach(a, j) ==
    IF j = 0 THEN {0}
    ELSE LET prev == Reach(a, j - 1)
         IN prev \cup {k \in 1..Len(a) : \E i \in prev : i < k /\ k <= i + a[i + 1]}

Oracle(a) ==
    IF Len(a) <= 1 THEN 0
    ELSE LET R(q) == MaxOf(Reach(a, q))
             IN IF \E q \in 0..Len(a) : R(q) >= Len(a) - 1
                THEN CHOOSE q \in 0..Len(a) :
                         R(q) >= Len(a) - 1 /\ \A z \in 0..q - 1 : R(z) < Len(a) - 1
                ELSE -1

VARIABLES a, i, end, far, jumps, result, pc
vars == <<a, i, end, far, jumps, result, pc>>

Init ==
    /\ a \in Inputs
    /\ i = 0
    /\ end = 0
    /\ far = 0
    /\ jumps = 0
    /\ result = 0
    /\ pc = IF Len(a) <= 1 THEN "done" ELSE "loop"

\* one index: extend the farthest reach, close the level at its end
Step ==
    /\ pc = "loop"
    /\ i < Len(a) - 1
    /\ LET reach == i + a[i + 1]
           far2 == IF Clamp THEN reach ELSE IF reach <= far THEN far ELSE reach
       IN /\ far' = far2
          /\ end' = IF i = end THEN far2 ELSE end
          /\ jumps' = IF i = end THEN jumps + 1 ELSE jumps
          /\ i' = i + 1
          /\ pc' = IF i' = Len(a) - 1 THEN "finish" ELSE "loop"
    /\ UNCHANGED <<a, result>>

Finish ==
    /\ pc = "finish"
    /\ result' = IF end >= Len(a) - 1 THEN jumps ELSE -1
    /\ pc' = "done"
    /\ UNCHANGED <<a, i, end, far, jumps>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Finish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step \/ Finish)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ i \in 0..MaxLen
    /\ end \in 0..MaxLen
    /\ far \in 0..2 * MaxLen
    /\ jumps \in 0..MaxLen
    /\ result \in -1..MaxLen
    /\ pc \in {"loop", "finish", "done"}

\* at every level boundary the end is the BFS frontier
FrontierCorrect == pc /= "done" => end = MaxOf(Reach(a, jumps))

FinalCorrect == pc = "done" => result = Oracle(a)

Terminates == <>(pc = "done")
=============================================================================
