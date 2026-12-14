------------------------- MODULE AbundantSumFree -------------------------
(***************************************************************************)
(* abundant_sum_free_bitset from library.toml as a state machine, checked  *)
(* against how many k in 1..l are not the sum of two abundant numbers    *)
(* (oracle_abundant_sum_free) for every l in 0..MaxL:                    *)
(*                                                                         *)
(*   sums = [0] * (l + 1)                                                  *)
(*   for d in range(1, l \div 2 + 1): for m in range(2d, l+1, d): sums[m] += d *)
(*   mask = {k in 1..l : sums[k] > k}         (the abundant numbers)       *)
(*   covered = union over x in mask of {x + y : y in mask} (the shift-OR)  *)
(*   free = the k in 1..l outside covered, counted one at a time            *)
(*                                                                         *)
(* One step per d (its multiples at once), one per k for the mask, one per  *)
(* x for the OR (its sums at once), one per k for the count.                *)
(* CoveredCount = 1 counts the covered k instead of the free ones, which   *)
(* is abundant_sum_free_covered_decoy. TLC should report a violation       *)
(* (AbundantSumFree_decoy.cfg): l = 1 gives 0, not 1.                       *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxL, CoveredCount

\* the proper divisors of m that are <= e, summed
RECURSIVE Part(_, _)
Part(m, e) ==
    IF e <= 0 THEN 0
    ELSE (IF m % e = 0 /\ e < m THEN e ELSE 0) + Part(m, e - 1)

DivSum(m) == IF m = 0 THEN 0 ELSE Part(m, m - 1)

Abundant(k) == DivSum(k) > k

\* the sums of two abundant numbers that stay <= l
CoveredDef(l) == {s \in 1..l : \E u \in 1..l : \E v \in 1..l : Abundant(u) /\ Abundant(v) /\ u + v = s}

Oracle(l) == Cardinality({j \in 1..l : j \notin CoveredDef(l)})

VARIABLES l, sums, d, k, x, c, mask, covered, free, pc
vars == <<l, sums, d, k, x, c, mask, covered, free, pc>>

Init ==
    /\ l \in 0..MaxL
    /\ sums = [m \in 0..l |-> 0]
    /\ d = 1
    /\ k = 1
    /\ x = 1
    /\ c = 1
    /\ mask = {}
    /\ covered = {}
    /\ free = 0
    /\ pc = "sieve"

Sieve ==
    /\ pc = "sieve"
    /\ IF d <= l \div 2
       THEN /\ sums' = [m \in 0..l |-> IF m >= 2 * d /\ m % d = 0 THEN sums[m] + d ELSE sums[m]]
            /\ d' = d + 1
            /\ UNCHANGED pc
       ELSE pc' = "mask" /\ UNCHANGED <<sums, d>>
    /\ UNCHANGED <<l, k, x, c, mask, covered, free>>

Mask ==
    /\ pc = "mask"
    /\ IF k <= l
       THEN /\ mask' = IF sums[k] > k THEN mask \cup {k} ELSE mask
            /\ k' = k + 1
            /\ UNCHANGED pc
       ELSE pc' = "or" /\ UNCHANGED <<mask, k>>
    /\ UNCHANGED <<l, sums, d, x, c, covered, free>>

Or ==
    /\ pc = "or"
    /\ IF x <= l
       THEN /\ covered' = IF x \in mask THEN covered \cup {s \in 1..l : s - x \in mask} ELSE covered
            /\ x' = x + 1
            /\ UNCHANGED pc
       ELSE pc' = "count" /\ UNCHANGED <<covered, x>>
    /\ UNCHANGED <<l, sums, d, k, c, mask, free>>

Count ==
    /\ pc = "count"
    /\ IF c <= l
       THEN /\ free' = free + IF (IF CoveredCount = 1 THEN c \in covered ELSE c \notin covered)
                                     THEN 1 ELSE 0
            /\ c' = c + 1
            /\ UNCHANGED pc
       ELSE pc' = "done" /\ UNCHANGED <<free, c>>
    /\ UNCHANGED <<l, sums, d, k, x, mask, covered>>

Done == pc = "done" /\ UNCHANGED vars

Next == Sieve \/ Mask \/ Or \/ Count \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Sieve \/ Mask \/ Or \/ Count)

-----------------------------------------------------------------------------
TypeOK ==
    /\ l \in 0..MaxL
    /\ d \in 1..(MaxL \div 2 + 1)
    /\ k \in 1..(MaxL + 1)
    /\ x \in 1..(MaxL + 1)
    /\ c \in 1..(MaxL + 1)
    /\ pc \in {"sieve", "mask", "or", "count", "done"}

\* after divisor d - 1 every entry sums the divisors of m below d
SievePrefix == pc = "sieve" => \A m \in 0..l : sums[m] = Part(m, d - 1)

\* once the sieve ends the entries are the proper divisor sums
SumsExact == pc # "sieve" => \A m \in 0..l : sums[m] = DivSum(m)

\* the mask holds exactly the abundant numbers once its scan ends
MaskExact == pc \in {"or", "count", "done"} => mask = {j \in 1..l : Abundant(j)}

\* the covered set = the sums of two abundant numbers within l
CoveredExact == pc \in {"count", "done"} => covered = CoveredDef(l)

FinalCorrect == pc = "done" => free = Oracle(l)

Terminates == <>(pc = "done")
=============================================================================
