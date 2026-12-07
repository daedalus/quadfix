-------------------------------- MODULE Pow10 --------------------------------
(***************************************************************************)
(* pow10_shift_loop from library.toml as a state machine, checked against *)
(* the `pow10` specification (oracle_pow10) for every 0 <= x <= MaxX and  *)
(* 0 <= p <= MaxP. The replacement is the builtin x * 10 ** (p - 1), so   *)
(* the model checks the reference loop.                                   *)
(*                                                                        *)
(*   for _ in range(1, p):                                                *)
(*       x = (x << 3) + (x << 1)                                          *)
(*   return x                                                             *)
(*                                                                        *)
(* A shift by 3 plus a shift by 1 is one multiplication by 10.            *)
(* Extra = 1 also runs the p-th iteration, which is                       *)
(* pow10_off_by_one_decoy (x * 10 ** p). TLC should report a violation    *)
(* (Pow10_decoy.cfg): pow10(1, 1) returns 10.                             *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS MaxX, MaxP, Extra

\* oracle_pow10: x * 10^(p - 1) for p >= 1, x for p <= 1
Ten[k \in 0..MaxP] == IF k = 0 THEN 1 ELSE 10 * Ten[k - 1]
Pow10Oracle(x, p) == IF p >= 1 THEN x * Ten[p - 1] ELSE x

VARIABLES x0, p0, x, i, pc
vars == <<x0, p0, x, i, pc>>

Init ==
    /\ x0 \in 0..MaxX
    /\ p0 \in 0..MaxP
    /\ x = x0
    /\ i = 1
    /\ pc = "loop"

\* for _ in range(1, p): x = (x << 3) + (x << 1)   -- x10 per step
Loop ==
    /\ pc = "loop"
    /\ IF p0 >= 1 /\ i <= p0 - 1 + Extra
       THEN x' = 10 * x /\ i' = i + 1 /\ UNCHANGED pc
       ELSE pc' = "done" /\ UNCHANGED <<x, i>>
    /\ UNCHANGED <<x0, p0>>

Done == pc = "done" /\ UNCHANGED vars

Next == Loop \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Loop)

-----------------------------------------------------------------------------
TypeOK ==
    /\ x0 \in 0..MaxX /\ p0 \in 0..MaxP
    /\ x \in 0..MaxX * Ten[MaxP]
    /\ i \in 1..MaxP + 1
    /\ pc \in {"loop", "done"}

\* x is x0 with i - 1 zeros appended
ScaledKept == x = x0 * Ten[i - 1]

\* Same result as the oracle.
FinalCorrect == pc = "done" => x = Pow10Oracle(x0, p0)

Terminates == <>(pc = "done")
=============================================================================
