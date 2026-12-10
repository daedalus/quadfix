------------------------ MODULE FigurateIntersection ------------------------
(***************************************************************************)
(* figurate_intersection_inverse from library.toml as a state machine,      *)
(* checked against the set intersection of the three figurate sequences     *)
(* (oracle_figurate_intersection) for every n in 0..MaxN.                  *)
(*                                                                         *)
(*   out = []; k = 1; h = 1                                                *)
(*   while h <= n:                                                         *)
(*       disc = 1 + 24 * h; r = isqrt(disc)                                *)
(*       if r * r == disc and r % 6 == 5: out.append(h)                    *)
(*       k += 1; h = k * (2 * k - 1)                                       *)
(*                                                                         *)
(* SquareCheck = 0 drops `r * r == disc`, which is                          *)
(* figurate_intersection_no_square_decoy. TLC should report a violation    *)
(* (FigurateIntersection_decoy.cfg): n = 120 accepts H(8) = 120.           *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxN, SquareCheck

Isqrt(x) == CHOOSE r \in 0..x : r * r <= x /\ (r + 1) * (r + 1) > x

Tri(n) == {(k * (k + 1)) \div 2 : k \in 1..n} \cap 1..n
Pent(n) == {(k * (3 * k - 1)) \div 2 : k \in 1..n} \cap 1..n
Hexa(n) == {k * (2 * k - 1) : k \in 1..n} \cap 1..n

\* oracle_figurate_intersection, as the set of its (ascending) output
Oracle(n) == Tri(n) \cap Pent(n) \cap Hexa(n)

Range(s) == {s[i] : i \in 1..Len(s)}
Ascending(s) == \A i \in 1..(Len(s) - 1) : s[i] < s[i + 1]

Accept(h) ==
    LET disc == 1 + 24 * h
        r == Isqrt(disc)
    IN (SquareCheck = 0 \/ r * r = disc) /\ r % 6 = 5

VARIABLES n, k, h, out, pc
vars == <<n, k, h, out, pc>>

Init ==
    /\ n \in 0..MaxN
    /\ k = 1
    /\ h = 1
    /\ out = <<>>
    /\ pc = "loop"

Loop ==
    /\ pc = "loop"
    /\ IF h <= n
       THEN /\ out' = IF Accept(h) THEN Append(out, h) ELSE out
            /\ k' = k + 1
            /\ h' = (k + 1) * (2 * (k + 1) - 1)
            /\ UNCHANGED pc
       ELSE pc' = "done" /\ UNCHANGED <<k, h, out>>
    /\ UNCHANGED n

Done == pc = "done" /\ UNCHANGED vars

Next == Loop \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Loop)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxN
    /\ k \in 1..(MaxN + 1)
    /\ h = k * (2 * k - 1)
    /\ pc \in {"loop", "done"}

\* every hexagonal number is triangular: H(k) = T(2k - 1)
HexIsTri == h = ((2 * k - 1) * (2 * k)) \div 2

\* out holds exactly the common values below the current hexagonal number
PrefixExact == Range(out) = Oracle(n) \cap 1..(h - 1) /\ Ascending(out)

FinalCorrect == pc = "done" => Range(out) = Oracle(n) /\ Ascending(out)

Terminates == <>(pc = "done")
=============================================================================
