---------------------------- MODULE WalshHadamard ----------------------------
(***************************************************************************)
(* wht_butterfly as a state machine: f of length len <= 2^Bits, padded with *)
(* zeros, one butterfly pass per bit, cut back to len. Checked against the  *)
(* Walsh sum W[a] = sum f[x] * (-1)^popcount(a & x) for every len and every *)
(* f over Vals. Flip = TRUE is wht_sign_decoy (b - a instead of a - b),     *)
(* NoPad = TRUE is wht_no_pad_decoy (a partner past len is skipped). Either *)
(* should make TLC report a violation.                                      *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS Bits, Vals, Flip, NoPad

Size == 2^Bits
Idx == 0..Size - 1

VARIABLES len, f, w, bit, pc
vars == <<len, f, w, bit, pc>>

\* bit b (1-based) of x, and the parity of the common bits 1..k of m and x
B(x, b) == (x \div 2^(b - 1)) % 2
RECURSIVE Par(_, _, _)
Par(m, x, k) == IF k = 0 THEN 0 ELSE (Par(m, x, k - 1) + B(m, k) * B(x, k)) % 2
Sgn(m, x, k) == IF Par(m, x, k) = 0 THEN 1 ELSE -1

Init ==
    /\ len \in 0..Size
    /\ f \in [Idx -> Vals]
    /\ \A x \in Idx : x >= len => f[x] = 0
    /\ w = f
    /\ bit = 1
    /\ pc = "loop"

\* one whole pass of bit b: j (bit clear) gets a + b, j + h gets a - b
Pass(g, b) ==
    LET h == 2^(b - 1) IN
    [m \in Idx |->
        IF B(m, b) = 0
        THEN IF NoPad /\ m + h >= len THEN g[m] ELSE g[m] + g[m + h]
        ELSE IF NoPad /\ m >= len THEN g[m]
             ELSE IF Flip THEN g[m] - g[m - h] ELSE g[m - h] - g[m]]

Step ==
    /\ pc = "loop"
    /\ bit <= Bits
    /\ w' = Pass(w, bit)
    /\ bit' = bit + 1
    /\ UNCHANGED <<len, f, pc>>

Finish ==
    /\ pc = "loop"
    /\ bit = Bits + 1
    /\ pc' = "done"
    /\ UNCHANGED <<len, f, w, bit>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Finish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step) /\ WF_vars(Finish)

-----------------------------------------------------------------------------
TypeOK ==
    /\ len \in 0..Size
    /\ \A m \in Idx : w[m] \in Int
    /\ bit \in 1..Bits + 1
    /\ pc \in {"loop", "done"}

RECURSIVE SumOver(_, _, _)
SumOver(S, m, k) ==
    IF S = {} THEN 0
    ELSE LET x == CHOOSE y \in S : TRUE
         IN Sgn(m, x, k) * f[x] + SumOver(S \ {x}, m, k)

\* after bits 1..k = bit-1: w[m] is the Walsh sum over the processed bits of
\* the x that agree with m on every unprocessed bit (zeros past len)
Partial(m, k) == SumOver({x \in Idx : m \div 2^k = x \div 2^k}, m, k)

Inv == \A m \in 0..len - 1 : w[m] = Partial(m, bit - 1)

FinalCorrect == pc = "done" => \A a \in 0..len - 1 : w[a] = Partial(a, Bits)

Termination == <>(pc = "done")
=============================================================================
