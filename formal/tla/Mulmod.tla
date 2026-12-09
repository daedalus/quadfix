------------------------------- MODULE Mulmod -------------------------------
(***************************************************************************)
(* mulmod_double_add from library.toml as a state machine, checked against *)
(* the `mulmod` specification (oracle_mulmod) for every 0 <= a <= MaxA,    *)
(* 0 <= b <= MaxB and 1 <= m <= MaxM. The ranked replacement is the        *)
(* builtin a * b % m, so the model checks the double-and-add form.         *)
(*                                                                         *)
(*   a %= m                                                                *)
(*   result = 0                                                            *)
(*   while b:                                                              *)
(*       if b & 1:                                                         *)
(*           result = (result + a) % m                                     *)
(*       a = a * 2 % m                                                     *)
(*       b >>= 1                                                           *)
(*   return result                                                         *)
(*                                                                         *)
(* SumReduced = 0 drops the reduction of the sum, which is                 *)
(* mulmod_unreduced_sum_decoy. TLC should report a violation               *)
(* (Mulmod_decoy.cfg): mulmod(1, 3, 3) returns 3.                          *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS MaxA, MaxB, MaxM, SumReduced

\* oracle_mulmod: a added b times, reduced at every step
Sum[a \in 0..MaxA, b \in 0..MaxB] == IF b = 0 THEN 0 ELSE a + Sum[a, b - 1]
MulmodOracle(a, b, m) == Sum[a, b] % m

VARIABLES a0, b0, m0, a, b, r, pc
vars == <<a0, b0, m0, a, b, r, pc>>

Init ==
    /\ a0 \in 0..MaxA
    /\ b0 \in 0..MaxB
    /\ m0 \in 1..MaxM
    /\ a = a0 % m0
    /\ b = b0
    /\ r = 0
    /\ pc = "loop"

\* while b: if b & 1: result = (result + a) % m; a = a * 2 % m; b >>= 1
Loop ==
    /\ pc = "loop"
    /\ IF b # 0
       THEN /\ r' = IF b % 2 = 1
                    THEN (IF SumReduced = 1 THEN (r + a) % m0 ELSE r + a)
                    ELSE r
            /\ a' = (a * 2) % m0
            /\ b' = b \div 2
            /\ UNCHANGED pc
       ELSE pc' = "done" /\ UNCHANGED <<a, b, r>>
    /\ UNCHANGED <<a0, b0, m0>>

Done == pc = "done" /\ UNCHANGED vars

Next == Loop \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Loop)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a0 \in 0..MaxA /\ b0 \in 0..MaxB /\ m0 \in 1..MaxM
    /\ a \in 0..(MaxM - 1)
    /\ b \in 0..MaxB
    /\ pc \in {"loop", "done"}

\* the product is split between the sum so far and the bits of b still to read
ProductKept == (r + a * b) % m0 = (a0 * b0) % m0

\* the sum stays below the modulus
ReducedSum == r < m0

\* Same result as the oracle.
FinalCorrect == pc = "done" => r = MulmodOracle(a0, b0, m0)

Terminates == <>(pc = "done")
=============================================================================
