------------------------- MODULE TripleSum -------------------------
(***************************************************************************)
(* triple_with_sum_formula from library.toml as a state machine, checked   *)
(* against the lexicographically smallest integer right triangle a < b < c *)
(* with perimeter n, none if none exists (oracle_triple_with_sum), for    *)
(* every n in 0..MaxN:                                                    *)
(*                                                                         *)
(*   for a in range(1, n \div 3 + 1):                                     *)
(*       num, den = n * (n - 2a), 2 * (n - a)                             *)
(*       if num % den == 0 and num \div den > a:                           *)
(*           record (a, num \div den, n - a - num \div den)               *)
(*                                                                         *)
(* One step per a; <<0, 0, 0>> is "no triple". Last = 1 records every hit  *)
(* and returns the last one, which is triple_with_sum_last_decoy. TLC     *)
(* should report a violation (TripleSum_decoy.cfg): n = 60 gives            *)
(* (15, 20, 25), not (10, 24, 26).                                         *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxN, Last

\* the integer right triangles a < b < c = n - a - b with perimeter n
Tri(n) == {<<a, b>> \in (1..(n - 1)) \X (1..(n - 1)) :
            a < b /\ n - a - b > b /\ a * a + b * b = (n - a - b) * (n - a - b)}

\* <<0, 0, 0>> is "no triple"; the smallest a is the lexicographic minimum
Oracle(n) ==
    IF Tri(n) = {} THEN <<0, 0, 0>>
    ELSE LET As == {t[1] : t \in Tri(n)}
             A == CHOOSE a \in As : \A u \in As : a <= u
             B == CHOOSE b \in 1..(n - 1) : <<A, b>> \in Tri(n)
         IN <<A, B, n - A - B>>

VARIABLES n, a, x, y, z, pc
vars == <<n, a, x, y, z, pc>>

Init ==
    /\ n \in 0..MaxN
    /\ a = 1
    /\ x = 0
    /\ y = 0
    /\ z = 0
    /\ pc = "loop"

Step ==
    /\ pc = "loop"
    /\ IF a <= n \div 3
       THEN LET num == n * (n - 2 * a)
                den == 2 * (n - a)
            IN IF num % den = 0 /\ num \div den > a
               THEN /\ x' = a
                    /\ y' = num \div den
                    /\ z' = n - a - (num \div den)
                    /\ IF Last = 1
                       THEN /\ pc' = "loop"
                            /\ a' = a + 1
                       ELSE /\ pc' = "done"
                            /\ UNCHANGED a
               ELSE /\ a' = a + 1
                    /\ UNCHANGED <<x, y, z, pc>>
       ELSE /\ pc' = "done"
            /\ UNCHANGED <<a, x, y, z>>
    /\ UNCHANGED n

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxN
    /\ a \in 1..(MaxN \div 3 + 1)
    /\ x \in 0..MaxN
    /\ y \in 0..MaxN
    /\ z \in 0..MaxN
    /\ pc \in {"loop", "done"}

\* the formula's b is the only side pairing with a
OneCandidate == pc = "loop" /\ a <= n \div 3 =>
                    \A b \in 1..(n - 1) : <<a, b>> \in Tri(n) =>
                        2 * (n - a) * b = n * (n - 2 * a)

\* the record, once made, is a triangle of n (the decoy overwrites it, so the
\* claim is checked only where the record stops the scan)
Recorded == pc = "done" /\ x > 0 => <<x, y>> \in Tri(n)

FinalCorrect == pc = "done" => <<x, y, z>> = Oracle(n)

Terminates == <>(pc = "done")
=============================================================================
