----------------------- MODULE DivisorPowerSummatory -----------------------
(***************************************************************************)
(* divisor_power_summatory_blocks from library.toml as a state machine,     *)
(* checked against the divisor sum of oracle_divisor_power_summatory for    *)
(* every n in 0..MaxN, k in 0..3 and M in Moduli. The cutoff below n = 48   *)
(* only selects the scan itself, so the model takes every n.               *)
(*                                                                         *)
(*   lo = 1                                                                *)
(*   while lo <= n:                                                        *)
(*       q = n // lo; hi = n // q                                          *)
(*       total += q * (S_k(hi) - S_k(lo - 1)); lo = hi + 1                 *)
(*   return total % M                                                      *)
(*                                                                         *)
(* One step per block. Overreach = 1 ends a block at min(n, n // q + 1),    *)
(* which is divisor_power_summatory_block_end_decoy. TLC should report a    *)
(* violation (DivisorPowerSummatory_decoy.cfg): (2, 0, M) gives 4, not 3.  *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS MaxN, Moduli, Overreach

\* S_k(x) = 1^k + ... + x^k (Faulhaber), k = 0..3
PowerSum(x, k) == CASE k = 0 -> x
                    [] k = 1 -> (x * (x + 1)) \div 2
                    [] k = 2 -> (x * (x + 1) * (2 * x + 1)) \div 6
                    [] k = 3 -> ((x * (x + 1)) \div 2) * ((x * (x + 1)) \div 2)

RECURSIVE SumTo(_, _)
SumTo(f(_), x) == IF x <= 0 THEN 0 ELSE f(x) + SumTo(f, x - 1)

\* sigma_k(i): d^k over the divisors d of i
Sigma(i, k) == LET f(d) == IF i % d = 0 THEN d ^ k ELSE 0 IN SumTo(f, i)

\* oracle: sum of sigma_k(i) for i = 1..n (before the modulus)
Summatory(n, k) == LET g(i) == Sigma(i, k) IN SumTo(g, n)

\* the scan's terms: sum of (n // j) * j^k for j = 1..x
Scan(n, k, x) == LET h(j) == (n \div j) * j ^ k IN SumTo(h, x)

VARIABLES n, k, m, lo, total, pc
vars == <<n, k, m, lo, total, pc>>

Init ==
    /\ n \in 0..MaxN
    /\ k \in 0..3
    /\ m \in Moduli
    /\ lo = 1
    /\ total = 0
    /\ pc = "loop"

Loop ==
    /\ pc = "loop"
    /\ IF lo <= n
       THEN LET q == n \div lo
                hi == IF Overreach = 1
                      THEN (IF n \div q + 1 < n THEN n \div q + 1 ELSE n)
                      ELSE n \div q
            IN /\ total' = total + q * (PowerSum(hi, k) - PowerSum(lo - 1, k))
               /\ lo' = hi + 1
               /\ UNCHANGED pc
       ELSE pc' = "done" /\ UNCHANGED <<lo, total>>
    /\ UNCHANGED <<n, k, m>>

Done == pc = "done" /\ UNCHANGED vars

Next == Loop \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Loop)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxN
    /\ k \in 0..3
    /\ lo \in 1..(MaxN + 1)
    /\ pc \in {"loop", "done"}

\* every j in a block has the same quotient: the blocks sum the scan's terms below lo
BlocksExact == Overreach = 0 => total = Scan(n, k, lo - 1)

FinalCorrect == pc = "done" => total % m = Summatory(n, k) % m

Terminates == <>(pc = "done")
=============================================================================
