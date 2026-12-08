------------------------------- MODULE JumpGame -------------------------------
(***************************************************************************)
(* jump_farthest from library.toml (int path) as a state machine, checked  *)
(* against the `jump_game` specification on every list of length <=        *)
(* MaxLen over Vals.                                                       *)
(*                                                                         *)
(*   farthest = 0                                                          *)
(*   for i in range(n):                                                    *)
(*       if i > farthest: return False                                     *)
(*       farthest = max(farthest, i + a[i])                                *)
(*   return True                                                           *)
(*                                                                         *)
(* Positions are 1-based in the model; the Python index is i - 1.          *)
(*                                                                         *)
(* Decoy = FALSE is jump_farthest. Decoy = TRUE is jump_no_stall_decoy:    *)
(* the stall test is missing and the answer is farthest >= n - 1           *)
(* (JumpGame_decoy.cfg). The strict backward greedy is checked in Python.  *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxLen, Decoy

Vals == 0..3

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

Max2(x, y) == IF x > y THEN x ELSE y

\* oracle_jump_game: index j (0-based) is reachable from 0 by jumps of at most a[p + 1]
RECURSIVE Reach(_, _)
Reach(a, j) == j = 0 \/ \E p \in 0..(j - 1) : Reach(a, p) /\ p + a[p + 1] >= j
Oracle(a) == Len(a) = 0 \/ Reach(a, Len(a) - 1)

VARIABLES a, i, far, fin, res
vars == <<a, i, far, fin, res>>

Init ==
    /\ a \in Inputs
    /\ i = 1
    /\ far = 0
    /\ fin = FALSE
    /\ res = FALSE

Step ==
    /\ ~fin
    /\ i <= Len(a)
    /\ IF ~Decoy /\ i - 1 > far
       THEN fin' = TRUE /\ res' = FALSE /\ UNCHANGED <<i, far>>
       ELSE far' = Max2(far, i - 1 + a[i]) /\ i' = i + 1 /\ UNCHANGED <<fin, res>>
    /\ UNCHANGED a

\* leaving the loop: True for the real function, farthest >= n - 1 for the decoy
Finish ==
    /\ ~fin
    /\ i > Len(a)
    /\ fin' = TRUE
    /\ res' = IF Decoy THEN far >= Len(a) - 1 ELSE TRUE
    /\ UNCHANGED <<a, i, far>>

Done == fin /\ UNCHANGED vars

Next == Step \/ Finish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step \/ Finish)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ i \in 1..(MaxLen + 1)
    /\ fin \in BOOLEAN
    /\ res \in BOOLEAN

\* far = the best landing over the prefix, and while running every index up to i - 1 is reachable
FarIsBest == ~fin => far = Max2(0, IF i = 1 THEN 0 ELSE
    CHOOSE v \in { p - 1 + a[p] : p \in 1..(i - 1) } : \A w \in { p - 1 + a[p] : p \in 1..(i - 1) } : w <= v)
PrefixReachable == (~fin /\ ~Decoy) => \A j \in 0..(i - 2) : Reach(a, j)

\* a False answer is a real dead end
FalseIsDeadEnd == (fin /\ ~res /\ ~Decoy) => ~Oracle(a)

FinalCorrect == fin => res = Oracle(a)

Terminates == <>fin
=============================================================================
