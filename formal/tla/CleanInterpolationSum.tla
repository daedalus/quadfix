------------------------- MODULE CleanInterpolationSum -------------------------
(***************************************************************************)
(* clean_interp_roots from library.toml as a state machine, checked        *)
(* against the `clean_interpolation_sum` specification                     *)
(* (oracle_clean_interpolation_sum) for P = 5, the primitive root 2 and    *)
(* every polynomial c0 + c1 y + c2 y^2 (degree 2 < P - 1), every x and     *)
(* every junk value tau in 0..4.                                           *)
(*                                                                         *)
(*   total = 0, power = 1                                                  *)
(*   for j in 1..P-1: power = 2 * power mod P                              *)
(*                    total = total - p(power * tau + x) mod P             *)
(*   result = total                                                        *)
(*                                                                         *)
(* Mode = "nosign" is clean_interp_nosign_decoy (the minus sign dropped).  *)
(* Mode = "short" is clean_interp_short_decoy (P - 2 terms). TLC should    *)
(* report a TotalExact or FinalCorrect violation                           *)
(* (CleanInterpolationSum_nosign_decoy.cfg, _short_decoy.cfg).             *)
(***************************************************************************)
EXTENDS Integers

CONSTANT Mode

P == 5
Root == 2

Poly(c0, c1, c2, y) == (c0 + c1 * y + c2 * y * y) % P

Terms == IF Mode = "short" THEN P - 2 ELSE P - 1
Sign == IF Mode = "nosign" THEN 1 ELSE P - 1

RECURSIVE PowMod(_, _)
PowMod(b, e) == IF e = 0 THEN 1 ELSE (b * PowMod(b, e - 1)) % P

VARIABLES c0, c1, c2, x, tau, j, total, pc
vars == <<c0, c1, c2, x, tau, j, total, pc>>

Init ==
    /\ c0 \in 0..4 /\ c1 \in 0..4 /\ c2 \in 0..4
    /\ x \in 0..4 /\ tau \in 0..4
    /\ j = 0
    /\ total = 0
    /\ pc = "run"

Step ==
    /\ pc = "run"
    /\ IF j < Terms
       THEN /\ j' = j + 1
            /\ total' = (total + Sign * Poly(c0, c1, c2, (PowMod(Root, j + 1) * tau + x) % P)) % P
            /\ UNCHANGED <<c0, c1, c2, x, tau, pc>>
       ELSE /\ pc' = "done"
            /\ UNCHANGED <<c0, c1, c2, x, tau, j, total>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ c0 \in 0..4 /\ c1 \in 0..4 /\ c2 \in 0..4
    /\ x \in 0..4 /\ tau \in 0..4
    /\ j \in 0..P - 1
    /\ total \in 0..4
    /\ pc \in {"run", "done"}

RECURSIVE SumTo(_, _)
\* the first n terms of the (signed) sum, computed from the definition
SumTo(n, s) ==
    IF n = 0 THEN 0
    ELSE (SumTo(n - 1, s) + s * Poly(c0, c1, c2, (PowMod(Root, n) * tau + x) % P)) % P

\* the running total is the signed sum of the terms taken so far
TotalExact == total = SumTo(j, Sign)

\* The result is p(x), whatever tau is.
FinalCorrect == pc = "done" => total = Poly(c0, c1, c2, x)

Terminates == <>(pc = "done")
=============================================================================
