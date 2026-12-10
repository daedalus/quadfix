------------------------ MODULE ReciprocalPairCount ------------------------
(***************************************************************************)
(* reciprocal_pair_count_divisors from library.toml as a state machine,     *)
(* checked against the pair count of oracle_reciprocal_pair_count for every *)
(* n in 1..MaxN.                                                           *)
(*                                                                         *)
(*   tau = 1; rest = n; p = 2                                              *)
(*   while p * p <= rest:                                                  *)
(*       e = 0                                                             *)
(*       while rest % p == 0: rest //= p; e += 1                           *)
(*       tau *= 2 * e + 1; p += 1                                          *)
(*   if rest > 1: tau *= 3                                                 *)
(*   return (tau + 1) // 2                                                 *)
(*                                                                         *)
(* One step per outer iteration. Plus = 0 returns tau // 2, which is        *)
(* reciprocal_pair_count_half_decoy. TLC should report a violation          *)
(* (ReciprocalPairCount_decoy.cfg): n = 1 gives 0, not 1.                  *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxN, Plus

\* oracle: x in n+1..2n with y = n x / (x - n) whole, so x <= y
Oracle(n) == Cardinality({x \in (n + 1)..(2 * n) : (n * x) % (x - n) = 0})

Tau(m) == Cardinality({d \in 1..m : m % d = 0})

RECURSIVE Val(_, _)
Val(m, p) == IF m % p = 0 THEN 1 + Val(m \div p, p) ELSE 0

VARIABLES n, tau, rest, p, pc
vars == <<n, tau, rest, p, pc>>

Init ==
    /\ n \in 1..MaxN
    /\ tau = 1
    /\ rest = n
    /\ p = 2
    /\ pc = "loop"

Loop ==
    /\ pc = "loop"
    /\ IF p * p <= rest
       THEN LET e == Val(rest, p) IN
            /\ rest' = rest \div (p ^ e)
            /\ tau' = tau * (2 * e + 1)
            /\ p' = p + 1
            /\ UNCHANGED pc
       ELSE /\ tau' = IF rest > 1 THEN tau * 3 ELSE tau
            /\ pc' = "done"
            /\ UNCHANGED <<rest, p>>
    /\ UNCHANGED n

Done == pc = "done" /\ UNCHANGED vars

Next == Loop \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Loop)

Result == IF Plus = 1 THEN (tau + 1) \div 2 ELSE tau \div 2

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 1..MaxN
    /\ rest \in 1..MaxN
    /\ p \in 2..(MaxN + 1)
    /\ pc \in {"loop", "done"}

\* while running: tau * tau(rest^2) = tau(n^2) and rest has no factor below p
TauSplit == pc = "loop" =>
    /\ tau * Tau(rest * rest) = Tau(n * n)
    /\ \A d \in 2..(p - 1) : rest % d # 0

FinalCorrect == pc = "done" => Result = Oracle(n)

Terminates == <>(pc = "done")
=============================================================================
