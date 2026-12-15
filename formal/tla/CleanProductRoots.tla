------------------------- MODULE CleanProductRoots -------------------------
(***************************************************************************)
(* clean_product_roots from library.toml as a state machine, checked      *)
(* against the `clean_product_roots` specification                        *)
(* (oracle_clean_product_roots) for P = 5, the primitive root 2 and       *)
(* t = 2 factors (< P - 1): every x1, x2, tau1, tau2 in 0..4.           *)
(*                                                                         *)
(*   total = 0, power = 1                                                *)
(*   for j in 1..P-1: total = total - (2^j*tau1 + x1)(2^j*tau2 + x2)     *)
(*   result = total                                                       *)
(*                                                                         *)
(* Mode = "nosign" is clean_product_nosign_decoy (the minus sign         *)
(* dropped). Mode = "short" is clean_product_short_decoy (P - 2 terms).  *)
(* TLC should report a TotalExact or FinalCorrect violation              *)
(* (CleanProductRoots_nosign_decoy.cfg, _short_decoy.cfg).               *)
(*                                                                         *)
(* Lemma 7 of the Cook-Mertz tree-evaluation algorithm: the junk taus    *)
(* never reach the answer, the product of the two powers of w cancels     *)
(* them out (the clean AND).                                              *)
(***************************************************************************)
EXTENDS Integers

CONSTANT Mode

P == 5
Root == 2

Terms == IF Mode = "short" THEN P - 2 ELSE P - 1
Sign == IF Mode = "nosign" THEN 1 ELSE P - 1

RECURSIVE PowMod(_, _)
PowMod(b, e) == IF e = 0 THEN 1 ELSE (b * PowMod(b, e - 1)) % P

VARIABLES x1, x2, tau1, tau2, j, total, pc
vars == <<x1, x2, tau1, tau2, j, total, pc>>

Init ==
    /\ x1 \in 0..4 /\ x2 \in 0..4
    /\ tau1 \in 0..4 /\ tau2 \in 0..4
    /\ j = 0
    /\ total = 0
    /\ pc = "run"

Step ==
    /\ pc = "run"
    /\ IF j < Terms
       THEN /\ j' = j + 1
            /\ total' = (total
                         + Sign * ((PowMod(Root, j + 1) * tau1 + x1) % P)
                                 * ((PowMod(Root, j + 1) * tau2 + x2) % P)) % P
            /\ UNCHANGED <<x1, x2, tau1, tau2, pc>>
       ELSE /\ pc' = "done"
            /\ UNCHANGED <<x1, x2, tau1, tau2, j, total>>

Done == pc = "done" /\ UNCHANGED vars
Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ x1 \in 0..4 /\ x2 \in 0..4
    /\ tau1 \in 0..4 /\ tau2 \in 0..4
    /\ j \in 0..P - 1
    /\ total \in 0..4
    /\ pc \in {"run", "done"}

RECURSIVE SumTo(_, _)
\* the first n terms of the (signed) sum, computed from the definition
SumTo(n, s) ==
    IF n = 0 THEN 0
    ELSE (SumTo(n - 1, s)
          + s * ((PowMod(Root, n) * tau1 + x1) % P)
                * ((PowMod(Root, n) * tau2 + x2) % P)) % P

\* the running total is the signed sum of the terms taken so far
TotalExact == total = SumTo(j, Sign)

\* The result is prod(x1, x2), whatever the taus are.
FinalCorrect == pc = "done" => total = (x1 * x2) % P

Terminates == <>(pc = "done")
=============================================================================
