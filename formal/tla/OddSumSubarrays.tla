--------------------------- MODULE OddSumSubarrays --------------------------
(***************************************************************************)
(* odd_sum_subarrays_parity from library.toml (int path) as a state        *)
(* machine, checked against the `odd_sum_subarrays` specification on every *)
(* list of length <= MaxLen over Vals. TLA+ % is non-negative for a        *)
(* positive divisor, as Python's is.                                       *)
(*                                                                         *)
(*   seen = [1, 0]; prefix = 0                                             *)
(*   for x in a: prefix = (prefix + x) % 2                                 *)
(*               count += seen[1 - prefix]; seen[prefix] += 1              *)
(*                                                                         *)
(* Decoy = TRUE is odd_sum_subarrays_items_decoy: counts the odd items     *)
(* (OddSumSubarrays_decoy.cfg).                                            *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, Decoy

Vals == -1..2

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

RECURSIVE Sum(_, _, _)
Sum(a, lo, hi) == IF lo > hi THEN 0 ELSE a[lo] + Sum(a, lo + 1, hi)

\* oracle_odd_sum_subarrays: non-empty runs [lo, hi] with an odd sum
OddRuns(a, hi) == { pr \in (1..hi) \X (1..hi) : pr[1] <= pr[2] /\ Sum(a, pr[1], pr[2]) % 2 = 1 }
Oracle(a) == Cardinality(OddRuns(a, Len(a)))

VARIABLES a, i, seen, prefix, count
vars == <<a, i, seen, prefix, count>>

Init == a \in Inputs /\ i = 1 /\ seen = <<1, 0>> /\ prefix = 0 /\ count = 0

\* seen is 1-based here: seen[p + 1] counts prefixes of parity p
Step ==
    /\ i <= Len(a)
    /\ IF Decoy
       THEN count' = count + (IF a[i] % 2 = 1 THEN 1 ELSE 0) /\ UNCHANGED <<seen, prefix>>
       ELSE LET p == (prefix + a[i]) % 2
            IN /\ prefix' = p
               /\ count' = count + seen[2 - p]
               /\ seen' = [seen EXCEPT ![p + 1] = @ + 1]
    /\ i' = i + 1
    /\ UNCHANGED a

Done == i > Len(a) /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK == a \in Inputs /\ i \in 1..(MaxLen + 1) /\ prefix \in 0..1

\* count is the number of odd runs inside the prefix read so far
PrefixCount == ~Decoy => count = Cardinality(OddRuns(a, i - 1))

\* seen counts the prefixes 0..i-1 by parity
SeenParity == ~Decoy => seen[1] + seen[2] = i /\ prefix = Sum(a, 1, i - 1) % 2

FinalCorrect == i > Len(a) => count = Oracle(a)

Terminates == <>(i > Len(a))
=============================================================================
