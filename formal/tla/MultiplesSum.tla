----------------------------- MODULE MultiplesSum -----------------------------
(***************************************************************************)
(* multiples_sum_closed from library.toml, checked against the scan of     *)
(* multiples_sum_scan on every n in 0..MaxN.                               *)
(*                                                                         *)
(*   def multiples_sum_closed(n):          (n >= 1; n <= 0 returns 0)      *)
(*       m3, m5, m15 = (n-1)//3, (n-1)//5, (n-1)//15                       *)
(*       return (3*m3*(m3+1) + 5*m5*(m5+1) - 15*m15*(m15+1)) // 2          *)
(*                                                                         *)
(* The machine walks the scan one k at a time; at every step the running   *)
(* total equals the closed form of the prefix 0..k-1, so the identity      *)
(* holds on every prefix, not only at the end.                             *)
(*                                                                         *)
(* Overlap = 1 is multiples_sum_closed.                                    *)
(* Overlap = 0 is multiples_sum_no_overlap_decoy: the multiples of 15 are  *)
(* never subtracted (MultiplesSum_decoy.cfg): n = 16 gives 75, not 60.     *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS MaxN, Overlap

\* d * (1 + 2 + ... + m) for m = (n - 1) // d: the multiples of d below n.
Series(n, d) == LET m == (n - 1) \div d IN (d * m * (m + 1)) \div 2

ClosedForm(n) ==
    IF n < 1 THEN 0
    ELSE Series(n, 3) + Series(n, 5) - (IF Overlap = 1 THEN Series(n, 15) ELSE 0)

\* oracle_multiples_sum: sum of the k < n with 3 | k or 5 | k.
RECURSIVE Oracle(_)
Oracle(n) == IF n <= 0 THEN 0
             ELSE Oracle(n - 1) + (IF (n - 1) % 3 = 0 \/ (n - 1) % 5 = 0 THEN n - 1 ELSE 0)

VARIABLES n, k, total
vars == <<n, k, total>>

Init ==
    /\ n \in 0..MaxN
    /\ k = 0
    /\ total = 0

\* for k in range(n): if k % 3 == 0 or k % 5 == 0: total += k
Step ==
    /\ k < n
    /\ total' = total + (IF k % 3 = 0 \/ k % 5 = 0 THEN k ELSE 0)
    /\ k' = k + 1
    /\ UNCHANGED n

Done == k >= n /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxN
    /\ k \in 0..MaxN
    /\ total \in 0..(MaxN * MaxN)

\* the scan so far is the definition of the prefix
ScanExact == total = Oracle(k)

\* the closed form of the prefix 0..k-1 equals the scan at every step
PrefixClosed == total = ClosedForm(k)

\* the replacement returns the oracle's sum
FinalCorrect == k >= n => ClosedForm(n) = Oracle(n)

Terminates == <>(k >= n)
=============================================================================
