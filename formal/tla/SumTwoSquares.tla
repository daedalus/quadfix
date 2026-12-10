--------------------------- MODULE SumTwoSquares ---------------------------
(***************************************************************************)
(* sum_two_squares_isqrt from library.toml as a state machine, checked     *)
(* against the pairs 0 <= a <= b with a^2 + b^2 = N                        *)
(* (oracle_sum_two_squares) for every N in 0..MaxN.                        *)
(*                                                                         *)
(*   s = 0                                                                 *)
(*   for a in range(isqrt(N // 2) + 1):                                    *)
(*       b = isqrt(N - a * a)                                              *)
(*       if a * a + b * b == N: s += 1                                     *)
(*                                                                         *)
(* One step per a. Prim = 1 starts at a = 1 and keeps only gcd(a, b) = 1,  *)
(* which is sum_two_squares_primitive_decoy (Euler 273's F3). TLC should   *)
(* report a violation (SumTwoSquares_decoy.cfg): N = 0 gives 0.            *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxN, Prim

\* the integer square root: the largest r with r * r <= x
ISqrt(x) == CHOOSE r \in 0..x : r * r <= x /\ (r + 1) * (r + 1) > x

Coprime(a, b) == \A e \in 2..(a + b) : ~(a % e = 0 /\ b % e = 0)

\* the pairs 0 <= a <= b with a^2 + b^2 = N, first item below A
Pairs(N, A) == {<<a, b>> \in (0..(A - 1)) \X (0..N) : a <= b /\ a * a + b * b = N}

Oracle(N) == Cardinality(Pairs(N, N + 1))

VARIABLES n, a, s, pc
vars == <<n, a, s, pc>>

Init ==
    /\ n \in 0..MaxN
    /\ a = Prim
    /\ s = 0
    /\ pc = "loop"

Step ==
    /\ pc = "loop"
    /\ IF 2 * a * a <= n
       THEN LET b == ISqrt(n - a * a)
            IN /\ s' = IF a * a + b * b = n /\ (Prim = 0 \/ Coprime(a, b)) THEN s + 1 ELSE s
               /\ a' = a + 1
               /\ UNCHANGED pc
       ELSE /\ pc' = "done"
            /\ UNCHANGED <<a, s>>
    /\ UNCHANGED n

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxN
    /\ a \in 0..(MaxN + 1)
    /\ s \in 0..(MaxN + 1)
    /\ pc \in {"loop", "done"}

\* b = isqrt(N - a^2) is the only b >= 0 that can pair with a
OneCandidate == pc = "loop" /\ 2 * a * a <= n =>
                    \A b \in 0..n : a * a + b * b = n => b = ISqrt(n - a * a)

\* the running count = the pairs whose first item is below a
Running == pc = "loop" => s = Cardinality(Pairs(n, a))

\* every pair has 2 a^2 <= a^2 + b^2 = N, so the loop bound loses none
Bound == pc = "done" => Pairs(n, a) = Pairs(n, n + 1)

FinalCorrect == pc = "done" => s = Oracle(n)

Terminates == <>(pc = "done")
=============================================================================
