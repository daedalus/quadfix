---------------------------- MODULE RangeLcmSum ----------------------------
(***************************************************************************)
(* range_lcm_sum_running from library.toml as a state machine, checked     *)
(* against lcm(s1, ..., s2) summed over 1 <= s1 <= s2 <= N                 *)
(* (oracle_range_lcm_sum) for every N in 0..MaxN.                          *)
(*                                                                         *)
(*   total = 0                                                             *)
(*   for s1 in 1..N:                                                       *)
(*       g = 1                                                             *)
(*       for s2 in s1..N: g = lcm(g, s2); total += g                       *)
(*                                                                         *)
(* One step per (s1, s2). Prod = 1 multiplies instead (g = g * s2), which  *)
(* is range_lcm_sum_product_decoy. TLC should report a violation           *)
(* (RangeLcmSum_decoy.cfg): N = 4 gives 84.                                *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS MaxN, Prod

IsPrime(q) == q >= 2 /\ \A e \in 2..(q - 1) : q % e # 0

\* the largest power of the prime q dividing x
RECURSIVE QPart(_, _)
QPart(x, q) == IF x % q = 0 THEN q * QPart(x \div q, q) ELSE 1

\* the lcm of the run a..b: every prime q <= b to the largest power dividing an item
RECURSIVE PrimeProduct(_, _, _)
PrimeProduct(a, b, q) ==
    IF q > b THEN 1
    ELSE (IF IsPrime(q)
          THEN LET powers == {QPart(x, q) : x \in a..b}
               IN CHOOSE top \in powers : \A other \in powers : other <= top
          ELSE 1) * PrimeProduct(a, b, q + 1)

RunLcm(a, b) == PrimeProduct(a, b, 2)

\* the runs from a with b in a..c
RECURSIVE Row(_, _)
Row(a, c) == IF c < a THEN 0 ELSE RunLcm(a, c) + Row(a, c - 1)

\* every run within 1..N
RECURSIVE Oracle(_, _)
Oracle(N, a) == IF a > N THEN 0 ELSE Row(a, N) + Oracle(N, a + 1)

\* math.lcm on the running value and the next item, through the gcd
Gcd(x, y) == CHOOSE c \in 1..y : x % c = 0 /\ y % c = 0 /\ \A e \in (c + 1)..y : ~(x % e = 0 /\ y % e = 0)
Lcm(x, y) == (x * y) \div Gcd(x, y)

VARIABLES n, s1, s2, g, total, pc
vars == <<n, s1, s2, g, total, pc>>

Init ==
    /\ n \in 0..MaxN
    /\ s1 = 1
    /\ s2 = 1
    /\ g = 1
    /\ total = 0
    /\ pc = IF n < 1 THEN "done" ELSE "loop"

Step ==
    /\ pc = "loop"
    /\ LET g2 == IF Prod = 1 THEN g * s2 ELSE Lcm(g, s2)
       IN IF s2 < n
          THEN /\ g' = g2
               /\ total' = total + g2
               /\ s2' = s2 + 1
               /\ UNCHANGED <<s1, pc>>
          ELSE /\ total' = total + g2
               /\ g' = 1
               /\ s1' = s1 + 1
               /\ s2' = s1 + 1
               /\ pc' = IF s1 = n THEN "done" ELSE "loop"
    /\ UNCHANGED n

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxN
    /\ s1 \in 1..(MaxN + 1)
    /\ s2 \in 1..(MaxN + 1)
    /\ g \in Nat \ {0}
    /\ pc \in {"loop", "done"}

\* the running value is the lcm of the run s1..s2 - 1 (1 for the empty run)
RunningLcm == pc = "loop" => /\ s1 <= s2
                             /\ g = IF s2 = s1 THEN 1 ELSE RunLcm(s1, s2 - 1)

\* the total = every run starting below s1, plus the runs s1..b for b < s2
RunningTotal == pc = "loop" => total = Oracle(n, 1) - Oracle(n, s1) + Row(s1, s2 - 1)

FinalCorrect == pc = "done" => total = Oracle(n, 1)

Terminates == <>(pc = "done")
=============================================================================
