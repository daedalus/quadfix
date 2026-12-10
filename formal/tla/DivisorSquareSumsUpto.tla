------------------------ MODULE DivisorSquareSumsUpto ------------------------
(***************************************************************************)
(* divisor_square_sums_upto_sieve from library.toml as a state machine,    *)
(* checked against the divisor square sums                                 *)
(* (oracle_divisor_square_sums_upto) for every n in 0..MaxN.               *)
(*                                                                         *)
(*   sums = [0] * (n + 1)                                                  *)
(*   for d in range(1, n + 1):                                             *)
(*       for m in range(d, n + 1, d): sums[m] += d * d                     *)
(*                                                                         *)
(* One step per d (its multiples updated at once). Skip = 1 starts the     *)
(* multiples at 2d, which is divisor_square_sums_upto_skip_self_decoy. TLC *)
(* should report a violation (DivisorSquareSumsUpto_decoy.cfg): n = 1      *)
(* gives [0, 0].                                                           *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS MaxN, Skip

\* the squares of the divisors of k up to e, summed
RECURSIVE Sq(_, _)
Sq(k, e) == IF e = 0 THEN 0 ELSE Sq(k, e - 1) + (IF e <= k /\ k % e = 0 THEN e * e ELSE 0)

Oracle(n) == [k \in 0..n |-> Sq(k, k)]

First(d) == IF Skip = 1 THEN 2 * d ELSE d

VARIABLES n, sums, d, pc
vars == <<n, sums, d, pc>>

Init ==
    /\ n \in 0..MaxN
    /\ sums = [k \in 0..n |-> 0]
    /\ d = 1
    /\ pc = "sieve"

Sieve ==
    /\ pc = "sieve"
    /\ IF d <= n
       THEN /\ sums' = [k \in 0..n |-> IF k >= First(d) /\ k % d = 0 THEN sums[k] + d * d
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

\* after divisor d - 1 every entry holds the squares of its divisors below d
SievePrefix == pc = "sieve" => \A k \in 0..n : sums[k] = Sq(k, d - 1)

FinalCorrect == pc = "done" => sums = Oracle(n)

Terminates == <>(pc = "done")
=============================================================================
