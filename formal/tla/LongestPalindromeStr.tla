--------------------------- MODULE LongestPalindromeStr ------------------------
(***************************************************************************)
(* palstr_manacher from library.toml as a state machine, checked against   *)
(* the `longest_palindrome_str` specification on every string of length <= *)
(* MaxLen over {0, 1}. One seed or one character comparison per step.      *)
(*                                                                         *)
(*   t = "#" + "#".join(s) + "#"; n = len(t); rad = [0] * n                *)
(*   centre = right = 0                                                    *)
(*   for i in range(n):                                                    *)
(*       if i < right: rad[i] = min(right - i, rad[2 * centre - i])        *)
(*       while i - rad[i] - 1 >= 0 and i + rad[i] + 1 < n                  *)
(*               and t[i - rad[i] - 1] == t[i + rad[i] + 1]: rad[i] += 1   *)
(*       if i + rad[i] > right: centre, right = i, i + rad[i]              *)
(*       if rad[i] > widest: widest, at = rad[i], i                        *)
(*   start = (at - widest) // 2; return s[start : start + widest]          *)
(*                                                                         *)
(* The separator is the value 0, which is also a character of s: a '#'     *)
(* inside the string is covered (mirrored positions have the same parity,  *)
(* so a separator is only compared with a separator). t[p] in the         *)
(* comments is T(p) below (TLA+ sequences start at 1).                     *)
(*                                                                         *)
(* Capped = TRUE, Leftmost = TRUE is palstr_manacher. Leftmost = FALSE     *)
(* takes the last widest radius on a tie, the rightmost palindrome         *)
(* (LongestPalindromeStr_decoy.cfg, palstr_last_decoy). The odd-centre     *)
(* decoy has no radius array; it is checked in Python.                     *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, Capped, Leftmost

Chars == {0, 1}
Sep == 0

Strings == UNION { [1..k -> Chars] : k \in 0..MaxLen }

Min(x, y) == IF x < y THEN x ELSE y
Max0(S) == IF S = {} THEN 0 ELSE CHOOSE v \in S : \A w \in S : w <= v

\* the longest substring s[p..q] equal to its reverse: its length
Oracle(s) ==
    Max0({ y[2] - y[1] + 1 : y \in { x \in (1..Len(s)) \X (1..Len(s)) :
                                        x[1] <= x[2]
                                        /\ \A d \in 0..(x[2] - x[1]) : s[x[1] + d] = s[x[2] - d] } })

\* oracle_palindrome_str: the leftmost start among the longest palindromes (s non-empty)
OracleStart(s) ==
    LET L == Oracle(s)
        Starts == { x[1] : x \in { y \in (1..Len(s)) \X (1..Len(s)) :
                                      y[1] <= y[2] /\ y[2] - y[1] + 1 = L
                                      /\ \A d \in 0..(y[2] - y[1]) : s[y[1] + d] = s[y[2] - d] } }
    IN CHOOSE v \in Starts : \A w \in Starts : v <= w

VARIABLES s, rad, i, c, r, k, phase, cmp, widest, at
vars == <<s, rad, i, c, r, k, phase, cmp, widest, at>>

n == 2 * Len(s) + 1

\* t = "#" + "#".join(s) + "#": separators at even positions, s[(p + 1) \div 2] at odd ones
T(p) == IF p % 2 = 0 THEN Sep ELSE s[(p + 1) \div 2]

PalAt(p, w) == p - w >= 0 /\ p + w <= n - 1 /\ \A d \in 1..w : T(p - d) = T(p + d)
TrueRad(p) == CHOOSE w \in 0..n : PalAt(p, w) /\ ~PalAt(p, w + 1)

Init ==
    /\ s \in Strings
    /\ rad = [p \in 0..(2 * Len(s)) |-> 0]
    /\ i = 0
    /\ c = 0
    /\ r = 0
    /\ k = 0
    /\ phase = "seed"
    /\ cmp = 0
    /\ widest = 0
    /\ at = 0

Seed ==
    /\ i < n /\ phase = "seed"
    /\ k' = IF i < r
            THEN (IF Capped THEN Min(r - i, rad[2 * c - i]) ELSE rad[2 * c - i])
            ELSE 0
    /\ phase' = "extend"
    /\ UNCHANGED <<s, rad, i, c, r, cmp, widest, at>>

Extend ==
    /\ i < n /\ phase = "extend"
    /\ IF i - k - 1 >= 0 /\ i + k + 1 < n /\ T(i - k - 1) = T(i + k + 1)
       THEN /\ k' = k + 1
            /\ cmp' = cmp + 1
            /\ UNCHANGED <<rad, i, c, r, phase, widest, at>>
       ELSE /\ rad' = [rad EXCEPT ![i] = k]
            /\ IF i + k > r THEN c' = i /\ r' = i + k ELSE UNCHANGED <<c, r>>
            /\ IF (IF Leftmost THEN k > widest ELSE k >= widest)
               THEN widest' = k /\ at' = i
               ELSE UNCHANGED <<widest, at>>
            /\ i' = i + 1
            /\ phase' = "seed"
            /\ UNCHANGED <<k, cmp>>
    /\ UNCHANGED s

Done == i >= n /\ UNCHANGED vars

Next == Seed \/ Extend \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Seed \/ Extend)

-----------------------------------------------------------------------------
TypeOK ==
    /\ s \in Strings
    /\ phase \in {"seed", "extend"}
    /\ i \in 0..(2 * MaxLen + 1)

\* every radius already stored is the true palindrome radius at that position
RadIsOracle == \A p \in 0..(i - 1) : rad[p] = TrueRad(p)

\* right is the rightmost reach so far and centre is a position that reaches it
RightmostOK ==
    /\ r = Max0({ p + rad[p] : p \in 0..(i - 1) })
    /\ (i > 0 /\ r > 0) => (c < i /\ c + rad[c] = r)

\* amortized O(n): every successful comparison moves right to the right
CmpBound == cmp <= n

\* widest is the longest palindrome and the slice it names is the leftmost one
FinalCorrect ==
    (i >= n) =>
        /\ widest = Oracle(s)
        /\ Len(s) > 0 => (at - widest) \div 2 + 1 = OracleStart(s)

Terminates == <>(i >= n)
=============================================================================
