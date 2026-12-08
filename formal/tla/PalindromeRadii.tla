-------------------------- MODULE PalindromeRadii --------------------------
(***************************************************************************)
(* radii_manacher from library.toml as a state machine, checked against    *)
(* the `palindrome_radii` specification on every string of length <=       *)
(* MaxLen over {0, 1}. One seed or one character comparison per step.      *)
(*                                                                         *)
(*   d1 = [0] * n; lo = 0; hi = -1                                         *)
(*   for i in range(n):                                                    *)
(*       k = 1 if i > hi else min(d1[lo + hi - i], hi - i + 1)             *)
(*       while i - k >= 0 and i + k < n and s[i - k] == s[i + k]: k += 1   *)
(*       d1[i] = k; if i + k - 1 > hi: lo, hi = i - k + 1, i + k - 1       *)
(*   d2 = [0] * n; lo = 0; hi = -1                                         *)
(*   for i in range(n):                                                    *)
(*       k = 0 if i > hi else min(d2[lo + hi - i + 1], hi - i + 1)         *)
(*       while i - k - 1 >= 0 and i + k < n                                *)
(*               and s[i - k - 1] == s[i + k]: k += 1                      *)
(*       d2[i] = k; if i + k - 1 > hi: lo, hi = i - k, i + k - 1           *)
(*   return (d1, d2)                                                       *)
(*                                                                         *)
(* s[p] in the comments is s[p + 1] below (TLA+ sequences start at 1), so  *)
(* array indices here stay 0-based as in the Python.                       *)
(*                                                                         *)
(* EvenPass = TRUE  is radii_manacher. EvenPass = FALSE is                 *)
(* radii_odd_only_decoy: the even pass is skipped and d2 stays all zeros   *)
(* (PalindromeRadii_decoy.cfg).                                            *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, EvenPass

Chars == {0, 1}

Strings == UNION { [1..n -> Chars] : n \in 0..MaxLen }

Min(x, y) == IF x < y THEN x ELSE y

\* d1[c]: the maximal odd-palindrome radius (centre included) at 0-based c
IsOddPal(s, c, k) == \A d \in 0..(k - 1) : s[c - d + 1] = s[c + d + 1]

OddRadius(s, c) == CHOOSE k \in 1..(Min(c, Len(s) - 1 - c) + 1) :
                     /\ IsOddPal(s, c, k)
                     /\ (c - k < 0 \/ c + k >= Len(s)
                         \/ s[c - k + 1] # s[c + k + 1])

\* d2[i]: the maximal even-palindrome radius at the gap before 0-based i
IsEvenPal(s, i, k) == \A d \in 0..(k - 1) : s[i - d] = s[i + d + 1]

EvenRadius(s, i) == CHOOSE k \in 0..Min(i, Len(s) - i) :
                      /\ IsEvenPal(s, i, k)
                      /\ (i - k = 0 \/ i + k = Len(s) \/ s[i - k] # s[i + k + 1])

VARIABLES s, d1, d2, i, lo, hi, k, pass, phase, cmp, done
vars == <<s, d1, d2, i, lo, hi, k, pass, phase, cmp, done>>

n == Len(s)

Init ==
    /\ s \in Strings
    /\ d1 = [p \in 0..(MaxLen - 1) |-> 0]
    /\ d2 = [p \in 0..(MaxLen - 1) |-> 0]
    /\ i = 0
    /\ lo = 0
    /\ hi = -1
    /\ k = 0
    /\ pass = 1
    /\ phase = "seed"
    /\ cmp = 0
    /\ done = (n = 0)

Seed ==
    /\ ~done /\ phase = "seed"
    /\ k' = IF pass = 1
            THEN (IF i > hi THEN 1 ELSE Min(d1[lo + hi - i], hi - i + 1))
            ELSE (IF i > hi THEN 0 ELSE Min(d2[lo + hi - i + 1], hi - i + 1))
    /\ phase' = "extend"
    /\ UNCHANGED <<s, d1, d2, i, lo, hi, pass, cmp, done>>

CanExtend ==
    IF pass = 1
    THEN i - k >= 0 /\ i + k < n /\ s[i - k + 1] = s[i + k + 1]
    ELSE i - k - 1 >= 0 /\ i + k < n /\ s[i - k] = s[i + k + 1]

Extend ==
    /\ ~done /\ phase = "extend"
    /\ IF CanExtend
       THEN /\ k' = k + 1
            /\ cmp' = cmp + 1
            /\ UNCHANGED <<s, d1, d2, i, lo, hi, pass, phase, done>>
       ELSE LET through == (i + 1 >= n)
                toPass2 == (pass = 1 /\ through /\ EvenPass)
                fin == (through /\ (pass = 2 \/ ~EvenPass))
            IN /\ d1' = IF pass = 1 THEN [d1 EXCEPT ![i] = k] ELSE d1
               /\ d2' = IF pass = 2 THEN [d2 EXCEPT ![i] = k] ELSE d2
               /\ pass' = IF toPass2 THEN 2 ELSE pass
               /\ i' = IF toPass2 THEN 0 ELSE i + 1
               /\ lo' = IF toPass2 THEN 0
                        ELSE IF i + k - 1 > hi
                             THEN IF pass = 1 THEN i - k + 1 ELSE i - k
                             ELSE lo
               /\ hi' = IF toPass2 THEN -1
                        ELSE IF i + k - 1 > hi THEN i + k - 1 ELSE hi
               /\ done' = fin
               /\ phase' = "seed"
               /\ UNCHANGED <<s, k, cmp>>

AllDone == done /\ UNCHANGED vars

Next == Seed \/ Extend \/ AllDone
Spec == Init /\ [][Next]_vars /\ WF_vars(Seed \/ Extend)

-----------------------------------------------------------------------------
TypeOK ==
    /\ s \in Strings
    /\ pass \in {1, 2}
    /\ phase \in {"seed", "extend"}
    /\ lo \in 0..MaxLen
    /\ hi \in -1..MaxLen

\* every d1 stored so far is the true odd radius at its centre
D1IsOracle ==
    \A p \in 0..(n - 1) :
        (p < i \/ pass = 2 \/ done) => d1[p] = OddRadius(s, p)

\* every d2 stored so far is the true even radius at its gap
D2IsOracle ==
    \A p \in 0..(n - 1) : (pass = 2 /\ p < i) => d2[p] = EvenRadius(s, p)

\* amortized O(n): every successful comparison moves the right edge, per pass
CmpBound == cmp <= 2 * n

FinalCorrect ==
    done => \A p \in 0..(n - 1) :
              d1[p] = OddRadius(s, p) /\ d2[p] = EvenRadius(s, p)

Terminates == <>(done)
=============================================================================
