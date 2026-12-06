--------------------------- MODULE LongestPalindrome ---------------------------
(***************************************************************************)
(* pal_manacher from library.toml as a state machine, checked against the  *)
(* `longest_palindrome` specification on every string of length <= MaxLen  *)
(* over {0, 1}. One seed or one character comparison per step.             *)
(*                                                                         *)
(*   t = "#" + "#".join(s) + "#"; n = len(t); rad = [0] * n                *)
(*   centre = right = 0                                                    *)
(*   for i in range(n):                                                    *)
(*       if i < right: rad[i] = min(right - i, rad[2 * centre - i])        *)
(*       while i - rad[i] - 1 >= 0 and i + rad[i] + 1 < n                  *)
(*               and t[i - rad[i] - 1] == t[i + rad[i] + 1]: rad[i] += 1   *)
(*       if i + rad[i] > right: centre, right = i, i + rad[i]              *)
(*   return max(rad)                                                       *)
(*                                                                         *)
(* The separator is the value 0, which is also a character of s: a '#'     *)
(* inside the string is covered (mirrored positions have the same parity,  *)
(* so a separator is only compared with a separator). t[p] in the         *)
(* comments is T(p) below (TLA+ sequences start at 1).                     *)
(*                                                                         *)
(* Capped = TRUE  is pal_manacher. Capped = FALSE copies the mirror radius *)
(* without the `right - i` cap (LongestPalindrome_decoy.cfg). The odd- and *)
(* even-centre decoys have no radius array; they are checked in Python.    *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, Capped

Chars == {0, 1}
Sep == 0

Strings == UNION { [1..k -> Chars] : k \in 0..MaxLen }

Min(x, y) == IF x < y THEN x ELSE y
Max0(S) == IF S = {} THEN 0 ELSE CHOOSE v \in S : \A w \in S : w <= v

\* oracle_longest_palindrome: the longest substring s[p..q] equal to its reverse.
Oracle(s) ==
    Max0({ y[2] - y[1] + 1 : y \in { x \in (1..Len(s)) \X (1..Len(s)) :
                                        x[1] <= x[2]
                                        /\ \A d \in 0..(x[2] - x[1]) : s[x[1] + d] = s[x[2] - d] } })

VARIABLES s, rad, i, c, r, k, phase, cmp
vars == <<s, rad, i, c, r, k, phase, cmp>>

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

Seed ==
    /\ i < n /\ phase = "seed"
    /\ k' = IF i < r
            THEN (IF Capped THEN Min(r - i, rad[2 * c - i]) ELSE rad[2 * c - i])
            ELSE 0
    /\ phase' = "extend"
    /\ UNCHANGED <<s, rad, i, c, r, cmp>>

Extend ==
    /\ i < n /\ phase = "extend"
    /\ IF i - k - 1 >= 0 /\ i + k + 1 < n /\ T(i - k - 1) = T(i + k + 1)
       THEN /\ k' = k + 1
            /\ cmp' = cmp + 1
            /\ UNCHANGED <<rad, i, c, r, phase>>
       ELSE /\ rad' = [rad EXCEPT ![i] = k]
            /\ IF i + k > r THEN c' = i /\ r' = i + k ELSE UNCHANGED <<c, r>>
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

FinalCorrect == (i >= n) => Max0({ rad[p] : p \in 0..(n - 1) }) = Oracle(s)

Terminates == <>(i >= n)
=============================================================================
