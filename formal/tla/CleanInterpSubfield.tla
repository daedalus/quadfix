-------------------------- MODULE CleanInterpSubfield --------------------------
(***************************************************************************)
(* The Lemma 10 register program of the Cook-Mertz tree-evaluation          *)
(* algorithm (the rescaled clean-interpolation loop), as a state machine     *)
(* over the field tower F = GF(3) inside K = GF(9). K is a + b t with       *)
(* t^2 = 2 (2 the smallest non-residue mod 3); an element a + b t is       *)
(* encoded as the integer a + 3 b in 0..8. The primitive root is w = 1 + t *)
(* (order 8 = |K| - 1); the rescaling constants are A = w / (1 - w) and    *)
(* B = 1 - w, so A * B = w and B * (A + 1) = 1.                          *)
(* The register holds the junk tau; one iteration per power of w, three     *)
(* register instructions and the evaluation:                                *)
(*                                                                         *)
(*   for j in 1..8: R <- A * R       (rescale)                              *)
(*                  R <- R + x       (the child program computes, cleanly)  *)
(*                  R <- B * R       (rescale back: now R = w^j (tau-x) + x) *)
(*                  total <- total - p(R)   (evaluate, cleanly)            *)
(*   result: R = tau restored, total = p(x)                                *)
(*                                                                         *)
(* p = c0 + c1 y + c2 y^2 over F (degree 2 < 8 = |K| - 1, Lemma 8's        *)
(* guard), x in F, tau any element of K. The child program is never        *)
(* unrolled: its inverse (the subtract-x step of Lemma 9's loop) is folded  *)
(* into the rescaling, which is the point of Lemma 10.                      *)
(*                                                                         *)
(* Mode = "no_rescale" drops the rescaling and adds x before evaluating    *)
(* and subtracts it after (the plausible rewrite the rescaling exists to    *)
(* defeat): the evaluation happens at tau + x, so the junk reaches the     *)
(* answer. Mode = "short" runs 7 = |K| - 2 iterations. TLC should report a  *)
(* FinalCorrect violation, and for "short" also JunkRestored                *)
(* (CleanInterpSubfield_no_rescale_decoy.cfg, _short_decoy.cfg).            *)
(***************************************************************************)
EXTENDS Integers

CONSTANT Mode

P == 3
\* the non-residue c with t^2 = c
C == 2
\* |K| - 1
M == 8
Terms == IF Mode = "short" THEN M - 1 ELSE M

\* field arithmetic on the encoding a + 3 b
Add(u, v) == (((u % P) + (v % P)) % P) + (P * (((u \div P) + (v \div P)) % P))
Neg(u) == ((P - (u % P)) % P) + (P * ((P - (u \div P)) % P))
Sub(u, v) == Add(u, Neg(v))
Mul(u, v) ==
    LET a1 == u % P
        b1 == u \div P
        a2 == v % P
        b2 == v \div P
    IN ((a1 * a2 + C * b1 * b2) % P) + P * ((a1 * b2 + a2 * b1) % P)
Inv(u) == CHOOSE v \in 1..8 : Mul(u, v) = 1

\* w = 1 + t, of order |K| - 1 = 8
Omega == 4
\* the rescaling constants: B = 1 - w, A = w * B^-1 (A * B = w)
B == Sub(1, Omega)
A == Mul(Omega, Inv(B))

\* p = c0 + c1 y + c2 y^2 over K
Poly(c0, c1, c2, y) == Add(Add(c0, Mul(c1, y)), Mul(c2, Mul(y, y)))

RECURSIVE PowMod(_, _)
PowMod(b, e) == IF e = 0 THEN 1 ELSE Mul(b, PowMod(b, e - 1))

VARIABLES c0, c1, c2, x, tau, j, phase, R, total, pc
vars == <<c0, c1, c2, x, tau, j, phase, R, total, pc>>

Init ==
    /\ c0 \in 0..2 /\ c1 \in 0..2 /\ c2 \in 0..2
    /\ x \in 0..2
    /\ tau \in 0..8
    /\ j = 1
    /\ phase = IF Mode = "no_rescale" THEN "add" ELSE "rescale"
    /\ R = tau
    /\ total = 0
    /\ pc = "run"

\* one register instruction per phase; "no_rescale" runs the unrescaled
\* add-evaluate-subtract loop instead
Step ==
    /\ pc = "run"
    /\ IF Mode = "no_rescale"
       THEN IF phase = "add"
            THEN /\ R' = Add(R, x)
                 /\ phase' = "eval"
                 /\ UNCHANGED <<c0, c1, c2, x, tau, j, total, pc>>
            ELSE IF phase = "eval"
            THEN /\ total' = Sub(total, Poly(c0, c1, c2, R))
                 /\ phase' = "sub"
                 /\ UNCHANGED <<c0, c1, c2, x, tau, j, R, pc>>
            ELSE /\ R' = Sub(R, x)
                 /\ IF j = Terms
                    THEN /\ pc' = "done" /\ phase' = "done" /\ j' = j
                    ELSE /\ pc' = pc /\ j' = j + 1 /\ phase' = "add"
                 /\ UNCHANGED <<c0, c1, c2, x, tau, total>>
       ELSE IF phase = "rescale"
            THEN /\ R' = Mul(A, R)
                 /\ phase' = "add"
                 /\ UNCHANGED <<c0, c1, c2, x, tau, j, total, pc>>
            ELSE IF phase = "add"
            THEN /\ R' = Add(R, x)
                 /\ phase' = "back"
                 /\ UNCHANGED <<c0, c1, c2, x, tau, j, total, pc>>
            ELSE IF phase = "back"
            THEN /\ R' = Mul(B, R)
                 /\ phase' = "eval"
                 /\ UNCHANGED <<c0, c1, c2, x, tau, j, total, pc>>
            ELSE /\ total' = Sub(total, Poly(c0, c1, c2, R))
                 /\ IF j = Terms
                    THEN /\ pc' = "done" /\ phase' = "done" /\ j' = j
                    ELSE /\ pc' = pc /\ j' = j + 1 /\ phase' = "rescale"
                 /\ UNCHANGED <<c0, c1, c2, x, tau, R>>

Done == pc = "done" /\ UNCHANGED vars
Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ c0 \in 0..2 /\ c1 \in 0..2 /\ c2 \in 0..2
    /\ x \in 0..2
    /\ tau \in 0..8
    /\ j \in 1..M
    /\ phase \in {"rescale", "add", "back", "eval", "sub", "done"}
    /\ R \in 0..8
    /\ total \in 0..8
    /\ pc \in {"run", "done"}

RECURSIVE TotalSum(_, _)
\* the signed sum of the polynomial at the first n evaluation points,
\* computed from the definition: iteration k evaluates at w^k (tau - x) + x
TotalSum(n, s) ==
    IF n = 0 THEN 0
    ELSE Add(TotalSum(n - 1, s), Mul(s, Poly(c0, c1, c2,
        Add(Mul(PowMod(Omega, n), Sub(tau, x)), x))))

\* at every loop boundary the register is the scaled-and-shifted junk of the
\* iteration about to run (w^(j-1)(tau - x) + x), or the restored junk once
\* the program is done
LoopInvariant ==
    (phase = "rescale" \/ pc = "done")
    => R = Add(Mul(PowMod(Omega, IF phase = "rescale" THEN j - 1 ELSE M), Sub(tau, x)), x)

\* the running total is the signed sum of the completed iterations (the
\* evaluation step is the last instruction of each iteration)
TotalExact ==
    total = TotalSum(IF pc = "done" THEN Terms ELSE j - 1, P - 1)

\* the junk is restored at the end: the catalytic premise
JunkRestored == pc = "done" => R = tau

\* the program cleanly computes p(x) into the total, whatever tau is
FinalCorrect == pc = "done" => total = Poly(c0, c1, c2, x)

Terminates == <>(pc = "done")
=============================================================================
