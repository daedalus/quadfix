----------------------------- MODULE RegisterTreeEval ----------------------------
(***************************************************************************)
(* The Lemma 9 register program of the Cook-Mertz tree-evaluation           *)
(* algorithm, as a state machine on one internal node of a height-1        *)
(* TreeEval_2 instance over K = GF(5): the leaves xL, xR in {0, 1}, the   *)
(* 2 x 2 table t (entry (a, b) = bit 2a + b of t), and junk gL, gR, gv    *)
(* in 0..4 in the child registers and the output register. One iteration   *)
(* per power of the primitive root w = 2, five phases:                     *)
(*                                                                         *)
(*   for j in 1..4: R_L, R_R <- w^j * R        (scale)                     *)
(*                  R_L <- R_L + xL            (the left child computes)   *)
(*                  R_R <- R_R + xR            (the right child computes)  *)
(*                  R_v <- R_v - Q(R_L, R_R)   (evaluate, cleanly)         *)
(*                  R_L <- R_L - xL, R_R <- R_R - xR  (children undo)      *)
(*                  R_L, R_R <- w^-j * R       (unscale)                  *)
(*   result: R_v = gv + t[xL][xR]                                          *)
(*                                                                         *)
(* Q is the degree-2 interpolation polynomial of the table on the leaf     *)
(* bits, Q(y1, y2) = sum over c1, c2 in {0,1} of t[c1][c2] *              *)
(* (1 - y1 + (2y1 - 1)c1) * (1 - y2 + (2y2 - 1)c2) over GF(5). Its        *)
(* degree 2 < 4 = |K| - 1 (2[log k] with k = 2), so Lemma 8 applies: the   *)
(* four evaluations of Q at (w^j gL + xL, w^j gR + xR) sum to -Q(xL, xR), *)
(* and Q equals the table on binary inputs.                                *)
(*                                                                         *)
(* Mode = "nosign" adds Q instead of subtracting it (clean_interp's        *)
(* nosign decoy shape). Mode = "short" runs P - 2 = 3 iterations. TLC       *)
(* should report a FinalCorrect violation                                   *)
(* (RegisterTreeEval_nosign_decoy.cfg, _short_decoy.cfg).                  *)
(***************************************************************************)
EXTENDS Integers

CONSTANT Mode

P == 5
Root == 2
Terms == IF Mode = "short" THEN P - 2 ELSE P - 1

\* entry (a, b) of the 2 x 2 table encoded as the bitmask t
Entry(t, a, b) == (t \div (2 ^ (2 * a + b))) % 2

\* the binary indicator polynomial: 1 - y + (2y - 1)c is [y = c] on {0, 1}
Phi(y, c) == (1 - y + (2 * y - 1) * c) % P

\* Q: the degree-2 polynomial that extends the table over GF(5)
Q(t, y1, y2) ==
    (Entry(t, 0, 0) * Phi(y1, 0) * Phi(y2, 0)
     + Entry(t, 0, 1) * Phi(y1, 0) * Phi(y2, 1)
     + Entry(t, 1, 0) * Phi(y1, 1) * Phi(y2, 0)
     + Entry(t, 1, 1) * Phi(y1, 1) * Phi(y2, 1)) % P

RECURSIVE PowMod(_, _)
PowMod(b, e) == IF e = 0 THEN 1 ELSE (b * PowMod(b, e - 1)) % P

\* w^j and w^-j in GF(5): w has order P - 1, so w^-j = w^((P - 1 - j) mod (P - 1))
WPow(j) == PowMod(Root, j)
WNeg(j) == PowMod(Root, (P - 1 - j) % (P - 1))

VARIABLES t, xL, xR, gL, gR, gv, j, phase, RL, RR, Rv, pc
vars == <<t, xL, xR, gL, gR, gv, j, phase, RL, RR, Rv, pc>>

Init ==
    /\ t \in 0..15
    /\ xL \in {0, 1} /\ xR \in {0, 1}
    /\ gL \in 0..4 /\ gR \in 0..4 /\ gv \in 0..4
    /\ j = 1
    /\ phase = "scale"
    /\ RL = gL /\ RR = gR /\ Rv = gv
    /\ pc = "run"

\* one register instruction per phase, in the Lemma 9 order
Step ==
    /\ pc = "run"
    /\ IF phase = "scale"
       THEN /\ RL' = (WPow(j) * RL) % P
            /\ RR' = (WPow(j) * RR) % P
            /\ phase' = "add"
            /\ UNCHANGED <<t, xL, xR, gL, gR, gv, j, Rv, pc>>
       ELSE IF phase = "add"
       THEN /\ RL' = (RL + xL) % P
            /\ RR' = (RR + xR) % P
            /\ phase' = "eval"
            /\ UNCHANGED <<t, xL, xR, gL, gR, gv, j, Rv, pc>>
       ELSE IF phase = "eval"
       THEN /\ Rv' = IF Mode = "nosign"
                      THEN (Rv + Q(t, RL, RR)) % P
                      ELSE (Rv - Q(t, RL, RR)) % P
            /\ phase' = "sub"
            /\ UNCHANGED <<t, xL, xR, gL, gR, gv, j, RL, RR, pc>>
       ELSE IF phase = "sub"
       THEN /\ RL' = (RL - xL) % P
            /\ RR' = (RR - xR) % P
            /\ phase' = "unscale"
            /\ UNCHANGED <<t, xL, xR, gL, gR, gv, j, Rv, pc>>
       ELSE /\ RL' = (WNeg(j) * RL) % P
            /\ RR' = (WNeg(j) * RR) % P
            /\ IF j = Terms
               THEN /\ pc' = "done" /\ phase' = "done" /\ j' = j
               ELSE /\ pc' = pc /\ j' = j + 1 /\ phase' = "scale"
            /\ UNCHANGED <<t, xL, xR, gL, gR, gv, Rv>>

Done == pc = "done" /\ UNCHANGED vars
Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ t \in 0..15
    /\ xL \in {0, 1} /\ xR \in {0, 1}
    /\ gL \in 0..4 /\ gR \in 0..4 /\ gv \in 0..4
    /\ j \in 1..P - 1
    /\ phase \in {"scale", "add", "eval", "sub", "unscale", "done"}
    /\ RL \in 0..4 /\ RR \in 0..4 /\ Rv \in 0..4
    /\ pc \in {"run", "done"}

\* the value of the node from the oracle's table lookup
TableVal == Entry(t, xL, xR)

RECURSIVE QSum(_, _)
\* the signed sum of the Q evaluations of the first n completed iterations,
\* computed from the definition (Q at the scaled junk of iteration j)
QSum(n, s) ==
    IF n = 0 THEN 0
    ELSE (QSum(n - 1, s)
          + s * Q(t, (PowMod(Root, n) * gL + xL) % P,
                     (PowMod(Root, n) * gR + xR) % P)) % P

\* at every loop boundary the junk is restored and the output register holds
\* the signed sum of the completed iterations (j - 1 of them when the next
\* iteration is about to start, all Terms of them once the program is done)
JunkRestored == (phase = "scale" \/ pc = "done") => RL = gL /\ RR = gR
OutputExact ==
    (phase = "scale" \/ pc = "done")
    => Rv = (gv + QSum(IF phase = "scale" THEN j - 1 ELSE Terms, P - 1)) % P

\* the program cleanly computes the table's value into the output register
FinalCorrect == pc = "done" => Rv = (gv + TableVal) % P

Terminates == <>(pc = "done")
=============================================================================
