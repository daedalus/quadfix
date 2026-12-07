------------------------------- MODULE Gcd ----------------------------------
(***************************************************************************)
(* gcd_euclid from library.toml as a state machine, checked against the    *)
(* `gcd` specification (oracle_gcd) for every 1 <= a, b <= MaxN.           *)
(*                                                                         *)
(*   while b:                                                              *)
(*       a, b = b, a % b                                                   *)
(*   return a                                                              *)
(*                                                                         *)
(* StopBelow = 1 is gcd_early_stop_decoy (`while b > 1`). TLC should       *)
(* report a violation (Gcd_decoy.cfg): gcd(2, 1) returns 2.                *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS MaxN, StopBelow

\* oracle_gcd: the largest d dividing both
Common(x, y) == {d \in 1..MaxN : x % d = 0 /\ y % d = 0}
GcdOracle(x, y) == CHOOSE d \in Common(x, y) : \A e \in Common(x, y) : e <= d

VARIABLES a0, b0, a, b, steps, pc
vars == <<a0, b0, a, b, steps, pc>>

Init ==
    /\ a0 \in 1..MaxN
    /\ b0 \in 1..MaxN
    /\ a = a0
    /\ b = b0
    /\ steps = 0
    /\ pc = "loop"

\* while b > StopBelow: a, b = b, a % b
Loop ==
    /\ pc = "loop"
    /\ IF b > StopBelow
       THEN a' = b /\ b' = a % b /\ steps' = steps + 1 /\ UNCHANGED pc
       ELSE pc' = "done" /\ UNCHANGED <<a, b, steps>>
    /\ UNCHANGED <<a0, b0>>

Done == pc = "done" /\ UNCHANGED vars

Next == Loop \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Loop)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a0 \in 1..MaxN /\ b0 \in 1..MaxN
    /\ a \in 0..MaxN /\ b \in 0..MaxN
    /\ pc \in {"loop", "done"}

\* a % b keeps every common divisor: the pair (a, b) has the divisors of (a0, b0)
CommonKept == Common(a, b) = Common(a0, b0)

\* After the first step the remainder is below the divisor, so b strictly shrinks
RemainderShrinks == steps >= 1 => b < a

\* Same result as the oracle.
FinalCorrect == pc = "done" => a = GcdOracle(a0, b0)

Terminates == <>(pc = "done")
=============================================================================
