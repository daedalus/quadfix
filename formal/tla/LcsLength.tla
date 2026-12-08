----------------------------- MODULE LcsLength -----------------------------
(***************************************************************************)
(* lcs_bitset from library.toml as a state machine, checked against the    *)
(* `lcs_length` specification on every pair of strings of length <=        *)
(* MaxLen over {0, 1}. One character of b per step.                        *)
(*                                                                         *)
(*   masks = {}; for i, c in enumerate(a): masks[c] |= 1 << i              *)
(*   dp = 0                                                                *)
(*   for c in b:                                                           *)
(*       x = masks.get(c, 0) | dp                                          *)
(*       dp = (dp << 1) | 1                                                *)
(*       dp = x & ~(x - dp)                                                *)
(*   return bin(dp).count("1")                                             *)
(*                                                                         *)
(* Python ints are unbounded, so the bit operations are defined on Nat     *)
(* (after Myers.tla). `x - dp` can be negative in Python; x has only the   *)
(* low Len(a) bits set, so `x & ~(x - dp)` only sees the low Len(a) bits   *)
(* of the difference: the complement of (x - dp) mod 2^Len(a) inside the   *)
(* mask 2^Len(a) - 1.                                                      *)
(*                                                                         *)
(* ShiftOne = TRUE  is lcs_bitset. ShiftOne = FALSE is                     *)
(* lcs_bitset_noshift_decoy: the shift drops the `| 1`                     *)
(* (LcsLength_decoy.cfg).                                                  *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, ShiftOne

Chars == {0, 1}

Strings == UNION { [1..n -> Chars] : n \in 0..MaxLen }

\* Bitwise operations on naturals (after Myers.tla).
RECURSIVE BAnd(_, _)
BAnd(x, y) ==
    IF x = 0 \/ y = 0 THEN 0
    ELSE 2 * BAnd(x \div 2, y \div 2) + (x % 2) * (y % 2)
BOr(x, y) == x + y - BAnd(x, y)
BXor(x, y) == x + y - 2 * BAnd(x, y)

RECURSIVE Pop(_)
Pop(n) == IF n = 0 THEN 0 ELSE (n % 2) + Pop(n \div 2)

Max2(x, y) == IF x >= y THEN x ELSE y

\* The LCS DP, row by row: Row(a, b, j)[i] is the LCS length of a[1..i] and
\* b[1..j]. This is the oracle (oracle_lcs_length).
RECURSIVE Row(_, _, _)
Row(a, b, j) ==
    IF j = 0 THEN [i \in 0..Len(a) |-> 0]
    ELSE LET prev == Row(a, b, j - 1)
             RECURSIVE Cell(_)
             Cell(i) ==
                 IF i = 0 THEN 0
                 ELSE IF a[i] = b[j] THEN prev[i - 1] + 1
                 ELSE Max2(prev[i], Cell(i - 1))
         IN [i \in 0..Len(a) |-> Cell(i)]

Lcs(a, b) == Row(a, b, Len(b))[Len(a)]

VARIABLES a, b, peq, j, dp, done
vars == <<a, b, peq, j, dp, done>>

\* peq[c]: bit i-1 set iff a[i] = c (masks.get(c, 0) for c not in a).
Peq(s) == [c \in Chars |-> LET RECURSIVE Bits(_)
                                 Bits(i) == IF i = 0 THEN 0
                                            ELSE Bits(i - 1)
                                                 + (IF s[i] = c THEN 2 ^ (i - 1) ELSE 0)
                           IN Bits(Len(s))]

Init ==
    /\ a \in Strings
    /\ b \in Strings
    /\ peq = Peq(a)
    /\ j = 1
    /\ dp = 0
    /\ done = (Len(b) = 0)

Step ==
    /\ ~done
    /\ j <= Len(b)
    /\ LET cur == peq[b[j]]
           x == BOr(cur, dp)
           dpe == IF ShiftOne THEN 2 * dp + 1 ELSE 2 * dp
           mask == 2 ^ Len(a) - 1
       IN /\ dp' = BAnd(x, BXor(mask, (x - dpe) % (2 ^ Len(a))))
          /\ j' = j + 1
          /\ done' = (j + 1 > Len(b))
    /\ UNCHANGED <<a, b, peq>>

AllDone == done /\ UNCHANGED vars

Next == Step \/ AllDone
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Strings
    /\ b \in Strings
    /\ peq \in [Chars -> Nat]
    /\ dp \in Nat
    /\ j \in 1..(MaxLen + 1)
    /\ done \in BOOLEAN

\* the popcount so far is the LCS length against the b-prefix read so far
PartialCorrect == Pop(dp) = Row(a, b, j - 1)[Len(a)]

FinalCorrect == done => Pop(dp) = Lcs(a, b)

Terminates == <>(done)
=============================================================================
