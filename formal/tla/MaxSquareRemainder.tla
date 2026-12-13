------------------------- MODULE MaxSquareRemainder -------------------------
(***************************************************************************)
(* max_square_remainder_formula from library.toml, checked against the     *)
(* largest remainder of (a-1)^n + (a+1)^n mod a^2 (oracle_                 *)
(* max_square_remainder) for every a in 3..MaxA:                           *)
(*                                                                         *)
(*   r = 2 * a * ((a - 1) \div 2)                                          *)
(*                                                                         *)
(* The formula is loopless, so the machine takes a single step per input;  *)
(* the oracle walks n = 1..2a + 1 (one full period of the remainders) via  *)
(* the recursive mod-a^2 powers, staying inside TLC's integers.           *)
(* WrongFloor = 1 takes r = 2 * a * (a \div 2), which is                   *)
(* max_square_remainder_floor_decoy. TLC should report a violation         *)
(* (MaxSquareRemainder_decoy.cfg): a = 4 gives 16, not 8.                  *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxA, WrongFloor

Floor(a) == IF WrongFloor = 1 THEN a \div 2 ELSE (a - 1) \div 2

\* the largest value of a finite set
Max(S) == CHOOSE x \in S : \A y \in S : x >= y

RECURSIVE Up(_, _)
Up(a, n) == IF n = 0 THEN 1 ELSE (Up(a, n - 1) * (a + 1)) % (a * a)
RECURSIVE Down(_, _)
Down(a, n) == IF n = 0 THEN 1 ELSE (Down(a, n - 1) * (a - 1)) % (a * a)

\* (a-1)^n + (a+1)^n mod a^2, from the definition, n = 1..2a + 1
Rem(a, n) == (Up(a, n) + Down(a, n)) % (a * a)

Oracle(a) == Max({Rem(a, n) : n \in 1..(2 * a + 1)})

VARIABLES a, r, pc
vars == <<a, r, pc>>

Init ==
    /\ a \in 3..MaxA
    /\ r = 0
    /\ pc = "loop"

Step ==
    /\ pc = "loop"
    /\ r' = 2 * a * Floor(a)
    /\ pc' = "done"
    /\ UNCHANGED a

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in 3..MaxA
    /\ r \in 0..(2 * MaxA * MaxA)
    /\ pc \in {"loop", "done"}

FinalCorrect == pc = "done" => r = Oracle(a)

Terminates == <>(pc = "done")
=============================================================================
