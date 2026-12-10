-------------------------- MODULE SmallestFactorUpto --------------------------
(***************************************************************************)
(* smallest_factor_upto_sieve from library.toml as a state machine,        *)
(* checked against the smallest divisor above 1                            *)
(* (oracle_smallest_factor_upto) for every n in 0..MaxN.                   *)
(*                                                                         *)
(*   spf = list(range(n + 1)); p = 2                                       *)
(*   while p * p <= n:                                                     *)
(*       if spf[p] == p:                                                   *)
(*           for m in range(p * p, n + 1, p):                              *)
(*               if spf[m] == m: spf[m] = p                                *)
(*       p += 1                                                            *)
(*                                                                         *)
(* One step per p (its multiples updated at once). Largest = 1 runs p up   *)
(* to n and overwrites every multiple from 2p, which is                    *)
(* smallest_factor_upto_largest_decoy. TLC should report a violation       *)
(* (SmallestFactorUpto_decoy.cfg): n = 6 gives 3.                          *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS MaxN, Largest

Least(k) == IF k < 2 THEN k ELSE CHOOSE d \in 2..k : k % d = 0 /\ \A e \in 2..(d - 1) : k % e # 0

Oracle(n) == [k \in 0..n |-> Least(k)]

Go(p, n) == IF Largest = 1 THEN p <= n ELSE p * p <= n

Claims(m, p, spf) == IF Largest = 1 THEN m >= 2 * p ELSE m >= p * p /\ spf[m] = m

VARIABLES n, spf, p, pc
vars == <<n, spf, p, pc>>

Init ==
    /\ n \in 0..MaxN
    /\ spf = [k \in 0..n |-> k]
    /\ p = 2
    /\ pc = "sieve"

Sieve ==
    /\ pc = "sieve"
    /\ IF Go(p, n)
       THEN /\ spf' = IF spf[p] = p
                      THEN [m \in 0..n |-> IF m % p = 0 /\ Claims(m, p, spf) THEN p ELSE spf[m]]
                      ELSE spf
            /\ p' = p + 1
            /\ UNCHANGED pc
       ELSE pc' = "done" /\ UNCHANGED <<spf, p>>
    /\ UNCHANGED n

Done == pc = "done" /\ UNCHANGED vars

Next == Sieve \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Sieve)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxN
    /\ p \in 2..(MaxN + 1)
    /\ pc \in {"sieve", "done"}

\* a claimed entry is final; an unclaimed one has no prime factor below p
Claimed == pc = "sieve" => \A k \in 2..n : IF spf[k] # k THEN spf[k] = Least(k)
                                             ELSE \A e \in 2..(p - 1) : e < k => k % e # 0

FinalCorrect == pc = "done" => spf = Oracle(n)

Terminates == <>(pc = "done")
=============================================================================
