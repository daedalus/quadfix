------------------------------- MODULE SubMod --------------------------------
(***************************************************************************)
(* sub_mod_loop from library.toml as a state machine, checked against    *)
(* the `sub_mod` specification (oracle_sub_mod) for every 1 <= a <= MaxA  *)
(* and 0 <= n <= MaxN. The replacement is the builtin n % a, so the      *)
(* model checks the reference loop.                                      *)
(*                                                                        *)
(*   while a <= n:                                                        *)
(*       n -= a                                                           *)
(*   return n                                                             *)
(*                                                                        *)
(* Strict = 1 is sub_mod_strict_decoy (`while a < n`). TLC should report  *)
(* a violation (SubMod_decoy.cfg): sub_mod(1, 1) returns 1.               *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS MaxA, MaxN, Strict

\* oracle_sub_mod: the r in 0..a-1 with a | (n - r)
SubModOracle(a, n) == n % a

VARIABLES a0, n0, n, pc
vars == <<a0, n0, n, pc>>

Init ==
    /\ a0 \in 1..MaxA
    /\ n0 \in 0..MaxN
    /\ n = n0
    /\ pc = "loop"

\* while a <= n: n -= a   (Strict = 1: while a < n)
Loop ==
    /\ pc = "loop"
    /\ IF n >= a0 + Strict
       THEN n' = n - a0 /\ UNCHANGED pc
       ELSE pc' = "done" /\ UNCHANGED n
    /\ UNCHANGED <<a0, n0>>

Done == pc = "done" /\ UNCHANGED vars

Next == Loop \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Loop)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a0 \in 1..MaxA /\ n0 \in 0..MaxN
    /\ n \in 0..MaxN
    /\ pc \in {"loop", "done"}

\* subtracting a keeps the residue of n modulo a
ResidueKept == n % a0 = n0 % a0

\* n only decreases, and it is a valid remainder when the loop ends
StaysBelow == n <= n0
BelowAtDone == pc = "done" => n < a0

\* Same result as the oracle.
FinalCorrect == pc = "done" => n = SubModOracle(a0, n0)

Terminates == <>(pc = "done")
=============================================================================
