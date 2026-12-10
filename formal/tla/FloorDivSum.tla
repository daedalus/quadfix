------------------------------- MODULE FloorDivSum -------------------------------
(***************************************************************************)
(* floor_div_sum_hyperbola from library.toml as a state machine, checked    *)
(* against the divisor counts of oracle_floor_div_sum for every n in        *)
(* 1..MaxN (the D(0..4) table entries are the oracle's values; n <= 4 runs  *)
(* the same loop here).                                                    *)
(*                                                                         *)
(*   s = isqrt(n)                                                          *)
(*   return 2 * sum(n // j for j in range(1, s + 1)) - s * s               *)
(*                                                                         *)
(* One step per j. Square = 0 drops `- s * s`, which is                     *)
(* floor_div_sum_no_square_decoy. TLC should report a violation             *)
(* (FloorDivSum_decoy.cfg): n = 1 gives 2, not 1.                          *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxN, Square

Isqrt(x) == CHOOSE r \in 0..x : r * r <= x /\ (r + 1) * (r + 1) > x

Tau(k) == Cardinality({d \in 1..k : k % d = 0})

RECURSIVE Oracle(_)
Oracle(n) == IF n <= 0 THEN 0 ELSE Tau(n) + Oracle(n - 1)

\* lattice points (a, b) with a <= x and a * b <= n
RECURSIVE Strip(_, _)
Strip(n, x) == IF x <= 0 THEN 0 ELSE n \div x + Strip(n, x - 1)

VARIABLES n, s, j, acc, pc
vars == <<n, s, j, acc, pc>>

Init ==
    /\ n \in 1..MaxN
    /\ s = Isqrt(n)
    /\ j = 1
    /\ acc = 0
    /\ pc = "loop"

Loop ==
    /\ pc = "loop"
    /\ IF j <= s
       THEN acc' = acc + n \div j /\ j' = j + 1 /\ UNCHANGED pc
       ELSE pc' = "done" /\ UNCHANGED <<acc, j>>
    /\ UNCHANGED <<n, s>>

Done == pc = "done" /\ UNCHANGED vars

Next == Loop \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Loop)

Result == 2 * acc - (IF Square = 1 THEN s * s ELSE 0)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 1..MaxN
    /\ s \in 1..MaxN
    /\ j \in 1..(s + 1)
    /\ pc \in {"loop", "done"}

\* acc = the lattice points in the columns a < j
StripExact == acc = Strip(n, j - 1)

\* the hyperbola identity on the full strip: sum of n // j for all j = D(n)
Hyperbola == Strip(n, n) = Oracle(n)

FinalCorrect == pc = "done" => Result = Oracle(n)

Terminates == <>(pc = "done")
=============================================================================
