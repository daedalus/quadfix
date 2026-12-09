----------------------- MODULE LargestDivisibleChain -----------------------
(***************************************************************************)
(* largest_divisible_dp from library.toml against the definition: the      *)
(* length of the longest subset whose elements pairwise divide or are      *)
(* divided (inputs here already sorted). The DP recurrence computes the    *)
(* longest chain ending at each position. Decoy = TRUE is                  *)
(* largest_divisible_greedy_decoy: build the chain greedily from the       *)
(* maximum, repeatedly taking the largest remaining divisor.               *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANT Decoy

Instances ==
    {<<2, 3, 4, 8, 9>>, <<1, 4, 7, 8, 16>>, <<3, 5, 7>>, <<1, 2, 4, 8>>,
     <<6, 10, 15>>}

IsChain(s, T) == \A i, j \in T : i < j => s[j] % s[i] = 0

MaxOf(vals) == CHOOSE v \in vals : \A w \in vals : w <= v

OracleVal(s) ==
    LET subs == {T \in SUBSET (1..Len(s)) : IsChain(s, T)}
    IN MaxOf({Cardinality(T) : T \in subs})

RECURSIVE DpLen(_, _)
DpLen(s, i) ==
    LET preds == {j \in 1..(i - 1) : s[i] % s[j] = 0}
    IN IF preds = {}
       THEN 1
       ELSE 1 + MaxOf({DpLen(s, j) : j \in preds})

DpVal(s) == MaxOf({DpLen(s, i) : i \in 1..Len(s)})

RECURSIVE GreedyFrom(_, _, _, _)
GreedyFrom(s, i, last, count) ==
    IF i = 0
    THEN count
    ELSE IF last = -1 \/ last % s[i] = 0
         THEN GreedyFrom(s, i - 1, s[i], count + 1)
         ELSE GreedyFrom(s, i - 1, last, count)

GreedyVal(s) == GreedyFrom(s, Len(s), -1, 0)
Computed(s) == IF Decoy THEN GreedyVal(s) ELSE DpVal(s)

VARIABLES s, result, done
vars == <<s, result, done>>

Init ==
    /\ s \in Instances
    /\ result = 0
    /\ done = FALSE

Finish ==
    /\ ~done
    /\ result' = Computed(s)
    /\ done' = TRUE
    /\ UNCHANGED s

AllDone == done /\ UNCHANGED vars

Next == Finish \/ AllDone
Spec == Init /\ [][Next]_vars /\ WF_vars(Finish)

TypeOK ==
    /\ s \in Instances
    /\ result \in 0..16

\* Same length as the definition; under Decoy the greedy chain is shorter.
FinalCorrect == done => result = OracleVal(s)

Terminates == <>(done)
=============================================================================
