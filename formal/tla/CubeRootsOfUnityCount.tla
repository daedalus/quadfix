-------------------- MODULE CubeRootsOfUnityCount --------------------
(***************************************************************************)
(* cru_factor as a state machine: strip 3 (3 roots when 9 | n), strip 2,   *)
(* then one transition per odd trial divisor p >= 5 (3 roots per prime p  *)
(* == 1 mod 3), and the leftover prime. Checked against the oracle (the    *)
(* residues x mod n with x^3 == 1) for every n in 1..MaxN. The non-int     *)
(* scan and the n <= 2 shortcut are not modelled (n <= 2 runs the loop).   *)
(* Mode = "nine" is cru_nine_decoy (9 | n adds nothing), Mode = "three"    *)
(* cru_three_decoy (3 | n gives 3 roots): TLC should report a violation   *)
(* of FinalCorrect.                                                       *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxN, Mode

Roots(k) == Cardinality({x \in 0..(k - 1) : (x * x * x - 1) % k = 0})

RECURSIVE Strip(_, _)
Strip(m, q) == IF m % q = 0 THEN Strip(m \div q, q) ELSE m

VARIABLES n, m, p, count, pc
vars == <<n, m, p, count, pc>>

Init ==
    /\ n \in 1..MaxN
    /\ m = n
    /\ p = 5
    /\ count = 1
    /\ pc = "three"

\* 3 and 2 first: 3 roots mod 3^k only for k >= 2
Three ==
    /\ pc = "three"
    /\ count' = CASE Mode = "nine" -> 1
                  [] Mode = "three" -> (IF n % 3 = 0 THEN 3 ELSE 1)
                  [] OTHER -> (IF n % 9 = 0 THEN 3 ELSE 1)
    /\ m' = Strip(Strip(m, 3), 2)
    /\ pc' = "trial"
    /\ UNCHANGED <<n, p>>

\* one odd trial divisor: strip it, 3 roots when p == 1 (mod 3)
Trial ==
    /\ pc = "trial"
    /\ IF p * p <= m
       THEN /\ count' = IF m % p = 0 /\ p % 3 = 1 THEN count * 3 ELSE count
            /\ m' = Strip(m, p)
            /\ p' = p + 2
            /\ UNCHANGED pc
       ELSE /\ count' = IF m > 1 /\ m % 3 = 1 THEN count * 3 ELSE count
            /\ pc' = "done"
            /\ UNCHANGED <<m, p>>
    /\ UNCHANGED n

Finish == pc = "done" /\ UNCHANGED vars

Next == Three \/ Trial \/ Finish
Spec == Init /\ [][Next]_vars /\ WF_vars(Three \/ Trial)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 1..MaxN
    /\ m \in 1..MaxN
    /\ count \in Nat
    /\ pc \in {"three", "trial", "done"}

\* the stripped part's roots are counted: count * Roots(m) = Roots(n), and m has
\* no prime factor below p
Inv == pc = "trial" =>
    /\ count * Roots(m) = Roots(n)
    /\ \A q \in 2..(p - 1) : m % q # 0

FinalCorrect == pc = "done" => count = Roots(n)

Terminates == <>(pc = "done")
=============================================================================
