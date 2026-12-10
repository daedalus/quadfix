------------------------- MODULE RightTriangleCount -------------------------
(***************************************************************************)
(* right_triangle_count_formula from library.toml as a state machine,      *)
(* checked against the integer right triangles a < b < c with perimeter p *)
(* (oracle_right_triangle_count) for every p in 0..MaxP.                   *)
(*                                                                         *)
(*   n = 0                                                                 *)
(*   for a in range(1, p // 3 + 1):                                        *)
(*       num, den = p * (p - 2a), 2 * (p - a)                              *)
(*       if num % den == 0 and num // den > a: n += 1                      *)
(*                                                                         *)
(* One step per a. Unordered = 1 runs a up to p - 1 and keeps any b > 0,   *)
(* which is right_triangle_count_unordered_decoy. TLC should report a      *)
(* violation (RightTriangleCount_decoy.cfg): p = 12 gives 2.               *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxP, Unordered

\* the triangles a < b < c = p - a - b with a^2 + b^2 = c^2, shortest side below A
Tri(p, A) == {<<a, b>> \in (1..(A - 1)) \X (1..p) :
                a < b /\ p - a - b > b /\ a * a + b * b = (p - a - b) * (p - a - b)}

Oracle(p) == Cardinality(Tri(p, p))

Last(p) == IF Unordered = 1 THEN p - 1 ELSE p \div 3

VARIABLES p, a, n, pc
vars == <<p, a, n, pc>>

Init ==
    /\ p \in 0..MaxP
    /\ a = 1
    /\ n = 0
    /\ pc = "loop"

Step ==
    /\ pc = "loop"
    /\ IF a <= Last(p)
       THEN LET num == p * (p - 2 * a)
                den == 2 * (p - a)
            IN /\ n' = IF num % den = 0 /\ num \div den > (IF Unordered = 1 THEN 0 ELSE a)
                       THEN n + 1 ELSE n
               /\ a' = a + 1
               /\ UNCHANGED pc
       ELSE /\ pc' = "done"
            /\ UNCHANGED <<a, n>>
    /\ UNCHANGED p

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ p \in 0..MaxP
    /\ a \in 1..(MaxP + 1)
    /\ n \in 0..MaxP
    /\ pc \in {"loop", "done"}

\* the formula's b is the only second side pairing with a
OneCandidate == pc = "loop" /\ a <= Last(p) =>
                    \A b \in 1..p : <<a, b>> \in Tri(p, a + 1) =>
                        2 * (p - a) * b = p * (p - 2 * a)

\* the running count = the triangles whose shortest side is below a
Running == pc = "loop" => n = Cardinality(Tri(p, a))

\* a < b < c forces 3a < p, so the loop bound loses none
Bound == pc = "done" => Tri(p, a) = Tri(p, p)

FinalCorrect == pc = "done" => n = Oracle(p)

Terminates == <>(pc = "done")
=============================================================================
