------------------------------- MODULE Powmod -------------------------------
(***************************************************************************)
(* powmod_loop from library.toml as a state machine, checked against the  *)
(* `powmod` specification (oracle_powmod) for every 0 <= base <= MaxB,    *)
(* 0 <= exponent <= MaxE and 1 <= modulus <= MaxM. The replacement is    *)
(* the builtin pow(base, exponent, modulus), so the model checks the      *)
(* reference loop.                                                        *)
(*                                                                        *)
(*   if modulus == 1:                                                     *)
(*       return 0                                                         *)
(*   c = 1                                                               *)
(*   e_prime = 0                                                          *)
(*   while e_prime < exponent:                                            *)
(*       c = (c * base) % modulus                                         *)
(*       e_prime += 1                                                     *)
(*   return c                                                             *)
(*                                                                        *)
(* The guard plus c = 1 is the reduced initial value 1 % modulus of the   *)
(* oracle. OneReduced = 0 keeps the 1 unreduced without the guard, which  *)
(* is powmod_unreduced_one_decoy. TLC should report a violation           *)
(* (Powmod_decoy.cfg): powmod(0, 0, 1) returns 1.                         *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS MaxB, MaxE, MaxM, OneReduced

\* oracle_powmod: 1 % modulus, then base multiplied exponent times, reduced at every step
Pow[b \in 0..MaxB, e \in 0..MaxE] == IF e = 0 THEN 1 ELSE b * Pow[b, e - 1]
PowmodOracle(b, e, m) == Pow[b, e] % m

VARIABLES b0, e0, m0, c, e, pc
vars == <<b0, e0, m0, c, e, pc>>

Init ==
    /\ b0 \in 0..MaxB
    /\ e0 \in 0..MaxE
    /\ m0 \in 1..MaxM
    /\ c = IF OneReduced = 1 THEN 1 % m0 ELSE 1
    /\ e = 0
    /\ pc = "loop"

\* while e < exponent: c = (c * base) % modulus; e += 1
Loop ==
    /\ pc = "loop"
    /\ IF e < e0
       THEN c' = (c * b0) % m0 /\ e' = e + 1 /\ UNCHANGED pc
       ELSE pc' = "done" /\ UNCHANGED <<c, e>>
    /\ UNCHANGED <<b0, e0, m0>>

Done == pc = "done" /\ UNCHANGED vars

Next == Loop \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Loop)

-----------------------------------------------------------------------------
TypeOK ==
    /\ b0 \in 0..MaxB /\ e0 \in 0..MaxE /\ m0 \in 1..MaxM
    /\ c \in 0..MaxM
    /\ e \in 0..MaxE
    /\ pc \in {"loop", "done"}

\* c is the base taken e times, reduced at every step
PowerKept == c = PowmodOracle(b0, e, m0)

\* the remainder is below the modulus after the first step
ReducedAfterStep == e >= 1 => c < m0

\* Same result as the oracle.
FinalCorrect == pc = "done" => c = PowmodOracle(b0, e0, m0)

Terminates == <>(pc = "done")
=============================================================================
