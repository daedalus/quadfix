-------------------------- MODULE DivisorCountsUpto --------------------------
(***************************************************************************)
(* divisor_counts_upto_sieve from library.toml as a state machine, checked  *)
(* against the divisor counts (oracle_divisor_counts_upto) for every n in   *)
(* 0..MaxN.                                                                *)
(*                                                                         *)
(*   counts = [0] * (n + 1)                                                *)
(*   for d in range(1, n + 1):                                             *)
(*       for m in range(d, n + 1, d): counts[m] += 1                       *)
(*                                                                         *)
(* One step per d (its multiples updated at once). Half = 1 stops d at     *)
(* n // 2, which is divisor_counts_upto_half_decoy. TLC should report a    *)
(* violation (DivisorCountsUpto_decoy.cfg): n = 1 gives [0, 0].            *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxN, Half

\* the divisors of k up to e, counted
Count(k, e) == Cardinality({x \in 1..e : x <= k /\ k % x = 0})

Oracle(n) == [k \in 0..n |-> Count(k, k)]

Hi(n) == IF Half = 1 THEN n \div 2 ELSE n

VARIABLES n, counts, d, pc
vars == <<n, counts, d, pc>>

Init ==
    /\ n \in 0..MaxN
    /\ counts = [k \in 0..n |-> 0]
    /\ d = 1
    /\ pc = "sieve"

Sieve ==
    /\ pc = "sieve"
    /\ IF d <= Hi(n)
       THEN /\ counts' = [k \in 0..n |-> IF k >= d /\ k % d = 0 THEN counts[k] + 1
                                         ELSE counts[k]]
            /\ d' = d + 1
            /\ UNCHANGED pc
       ELSE pc' = "done" /\ UNCHANGED <<counts, d>>
    /\ UNCHANGED n

Done == pc = "done" /\ UNCHANGED vars

Next == Sieve \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Sieve)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxN
    /\ d \in 1..(MaxN + 1)
    /\ pc \in {"sieve", "done"}

\* after divisor d - 1 every entry counts its divisors below d
SievePrefix == pc = "sieve" => \A k \in 0..n : counts[k] = Count(k, d - 1)

FinalCorrect == pc = "done" => counts = Oracle(n)

Terminates == <>(pc = "done")
=============================================================================
