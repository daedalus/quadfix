-------------------------------- MODULE Candy ---------------------------------
(***************************************************************************)
(* candy_two_pass from library.toml as a state machine, checked against    *)
(* the `candy` specification on every rating list of length <= MaxLen      *)
(* over Vals.                                                              *)
(*                                                                         *)
(*   give = [1] * n                                                        *)
(*   for i in range(1, n):        if r[i-1] < r[i]: give[i] = give[i-1] + 1*)
(*   for i in range(n-2, -1, -1): if r[i+1] < r[i] and give[i+1] + 1 >     *)
(*                                    give[i]: give[i] = give[i+1] + 1     *)
(*   return sum(give)                                                      *)
(*                                                                         *)
(* Decoy = FALSE is candy_two_pass. Decoy = TRUE is candy_one_pass_decoy:  *)
(* the right pass is missing (Candy_decoy.cfg). The overwrite decoy drops  *)
(* the `give[i+1] + 1 > give[i]` test; it is checked in Python.            *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, Decoy

Vals == 0..2

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

Max2(x, y) == IF x > y THEN x ELSE y

\* oracle_candy: the strictly rising run reaching i from the left, and from the right
RECURSIVE Lf(_, _)
Lf(r, i) == IF i > 1 /\ r[i - 1] < r[i] THEN 1 + Lf(r, i - 1) ELSE 0
RECURSIVE Rf(_, _)
Rf(r, i) == IF i < Len(r) /\ r[i + 1] < r[i] THEN 1 + Rf(r, i + 1) ELSE 0

Own(r, i) == 1 + Max2(Lf(r, i), Rf(r, i))

RECURSIVE SumTo(_, _)
SumTo(f, m) == IF m = 0 THEN 0 ELSE f[m] + SumTo(f, m - 1)

Oracle(r) == SumTo([i \in 1..Len(r) |-> Own(r, i)], Len(r))

VARIABLES r, give, i, pc
vars == <<r, give, i, pc>>

Init ==
    /\ r \in Inputs
    /\ give = [j \in 1..Len(r) |-> 1]
    /\ i = 2
    /\ pc = "left"

Left ==
    /\ pc = "left"
    /\ IF i <= Len(r)
       THEN /\ give' = IF r[i - 1] < r[i] THEN [give EXCEPT ![i] = give[i - 1] + 1] ELSE give
            /\ i' = i + 1
            /\ pc' = "left"
       ELSE /\ i' = Len(r) - 1
            /\ pc' = IF Decoy THEN "end" ELSE "right"
            /\ UNCHANGED give
    /\ UNCHANGED r

Right ==
    /\ pc = "right"
    /\ IF i >= 1
       THEN /\ give' = IF r[i + 1] < r[i] /\ give[i + 1] + 1 > give[i]
                       THEN [give EXCEPT ![i] = give[i + 1] + 1] ELSE give
            /\ i' = i - 1
            /\ pc' = "right"
       ELSE /\ pc' = "end"
            /\ UNCHANGED <<give, i>>
    /\ UNCHANGED r

Done == pc = "end" /\ UNCHANGED vars

Next == Left \/ Right \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Left \/ Right)

-----------------------------------------------------------------------------
TypeOK ==
    /\ r \in Inputs
    /\ pc \in {"left", "right", "end"}

LeftInv == pc = "left" => \A j \in (1..(i - 1)) \cap (1..Len(r)) : give[j] = 1 + Lf(r, j)

\* the right pass finishes entries from the right: j > i holds its own count
RightInv == pc = "right" =>
    /\ \A j \in ((i + 1)..Len(r)) \cap (1..Len(r)) : give[j] = Own(r, j)
    /\ \A j \in (1..i) \cap (1..Len(r)) : give[j] = 1 + Lf(r, j)

FinalCorrect == pc = "end" => SumTo(give, Len(r)) = Oracle(r)

Terminates == <>(pc = "end")
=============================================================================
