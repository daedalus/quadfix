------------------------------- MODULE Mult ---------------------------------
(***************************************************************************)
(* mult_repeat_add from library.toml as a state machine, checked against  *)
(* the `mult` specification (oracle_mult) for every 0 <= x, y <= MaxN.    *)
(* The replacement is the builtin x * y, so the model checks the          *)
(* reference loop.                                                        *)
(*                                                                        *)
(*   z = 0                                                                *)
(*   while y > 0:                                                         *)
(*       z += x                                                           *)
(*       y -= 1                                                           *)
(*   return z                                                             *)
(*                                                                        *)
(* StopBelow = 1 is mult_short_loop_decoy (`while y > 1`). TLC should     *)
(* report a violation (Mult_decoy.cfg): mult(1, 1) returns 0.             *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS MaxN, StopBelow

\* oracle_mult: x added y times
MultOracle(x, y) == x * y

VARIABLES x0, y0, z, y, pc
vars == <<x0, y0, z, y, pc>>

Init ==
    /\ x0 \in 0..MaxN
    /\ y0 \in 0..MaxN
    /\ z = 0
    /\ y = y0
    /\ pc = "loop"

\* while y > StopBelow: z += x; y -= 1
Loop ==
    /\ pc = "loop"
    /\ IF y > StopBelow
       THEN z' = z + x0 /\ y' = y - 1 /\ UNCHANGED pc
       ELSE pc' = "done" /\ UNCHANGED <<z, y>>
    /\ UNCHANGED <<x0, y0>>

Done == pc = "done" /\ UNCHANGED vars

Next == Loop \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Loop)

-----------------------------------------------------------------------------
TypeOK ==
    /\ x0 \in 0..MaxN /\ y0 \in 0..MaxN
    /\ z \in 0..MaxN * MaxN
    /\ y \in 0..MaxN
    /\ pc \in {"loop", "done"}

\* every step moves x from the y-side of x * y0 to the z-side
SumKept == z + x0 * y = x0 * y0

\* Same result as the oracle.
FinalCorrect == pc = "done" => z = MultOracle(x0, y0)

Terminates == <>(pc = "done")
=============================================================================
