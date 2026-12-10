--------------------------- MODULE AliquotSumsUpto ---------------------------
(***************************************************************************)
(* aliquot_sums_upto_sieve from library.toml as a state machine, checked    *)
(* against the divisor sums (oracle_aliquot_sums_upto) for every n in       *)
(* 0..MaxN.                                                                *)
(*                                                                         *)
(*   sums = [0] * (n + 1)                                                  *)
(*   for d in range(1, n // 2 + 1):                                        *)
(*       for m in range(2 * d, n + 1, d): sums[m] += d                     *)
(*                                                                         *)
(* One step per d (its multiples updated at once). Self = 1 runs d up to   *)
(* n and starts at d itself, which is aliquot_sums_upto_self_decoy. TLC    *)
(* should report a violation (AliquotSumsUpto_decoy.cfg): n = 1 gives      *)
(* [0, 1].                                                                 *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS MaxN, Self

\* the oracle: the divisors of k below k, summed
RECURSIVE SumBelow(_, _)
SumBelow(k, e) == IF e = 0 THEN 0
                  ELSE SumBelow(k, e - 1) + (IF k % e = 0 /\ e < k THEN e ELSE 0)

Oracle(n) == [k \in 0..n |-> SumBelow(k, k)]

\* the same sum over divisors below d only
Partial(k, d) == SumBelow(k, IF d - 1 < k THEN d - 1 ELSE k)

Hi(n) == IF Self = 1 THEN n ELSE n \div 2
First(d) == IF Self = 1 THEN d ELSE 2 * d

VARIABLES n, sums, d, pc
vars == <<n, sums, d, pc>>

Init ==
    /\ n \in 0..MaxN
    /\ sums = [k \in 0..n |-> 0]
    /\ d = 1
    /\ pc = "sieve"

Sieve ==
    /\ pc = "sieve"
    /\ IF d <= Hi(n)
       THEN /\ sums' = [k \in 0..n |-> IF k >= First(d) /\ k % d = 0 THEN sums[k] + d
                                       ELSE sums[k]]
            /\ d' = d + 1
            /\ UNCHANGED pc
       ELSE pc' = "done" /\ UNCHANGED <<sums, d>>
    /\ UNCHANGED n

Done == pc = "done" /\ UNCHANGED vars

Next == Sieve \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Sieve)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxN
    /\ d \in 1..(MaxN + 1)
    /\ pc \in {"sieve", "done"}

\* after divisor d - 1 every entry holds its proper divisors below d
SievePrefix == pc = "sieve" => \A k \in 0..n : sums[k] = Partial(k, d)

FinalCorrect == pc = "done" => sums = Oracle(n)

Terminates == <>(pc = "done")
=============================================================================
