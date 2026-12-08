--------------------------- MODULE PrefixFunction ---------------------------
(***************************************************************************)
(* pi_kmp from library.toml as a state machine, checked against the        *)
(* `prefix_function` specification on every string of length <= MaxLen     *)
(* over {0, 1}. One fallback or one character comparison per step.         *)
(*                                                                         *)
(*   pi = [0] * n; k = 0                                                     *)
(*   for i in range(1, n):                                                   *)
(*       while k > 0 and s[k] != s[i]: k = pi[k - 1]                         *)
(*       if s[k] == s[i]: k += 1                                             *)
(*       pi[i] = k                                                           *)
(*   return pi                                                               *)
(*                                                                         *)
(* s[p] in the comments is s[p + 1] below (TLA+ sequences start at 1), so   *)
(* array indices here stay 0-based as in the Python.                       *)
(*                                                                         *)
(* FollowLinks = TRUE  is pi_kmp. FollowLinks = FALSE is                   *)
(* pi_onejump_decoy: a single fallback step, then the character is tested   *)
(* anyway (PrefixFunction_decoy.cfg).                                      *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, FollowLinks

Chars == {0, 1}

Strings == UNION { [1..n -> Chars] : n \in 0..MaxLen }

Max0(S) == IF S = {} THEN 0 ELSE CHOOSE v \in S : \A w \in S : w <= v

\* the length-k prefix of the length-m prefix is also its suffix
IsBorder(s, m, k) == \A d \in 1..k : s[d] = s[m - k + d]

\* oracle_prefix_function: the longest proper border of each prefix
BorderLen(s, m) == Max0({k \in 0..(m - 1) : IsBorder(s, m, k)})
PiValue(s, p) == BorderLen(s, p + 1)

VARIABLES s, pi, i, k, phase, jumps, cmp
vars == <<s, pi, i, k, phase, jumps, cmp>>

n == Len(s)

Init ==
    /\ s \in Strings
    /\ pi = [p \in 0..(MaxLen - 1) |-> 0]
    /\ i = 1
    /\ k = 0
    /\ phase = "link"
    /\ jumps = 0
    /\ cmp = 0

Link ==
    /\ i < n /\ phase = "link"
    /\ IF k > 0 /\ s[k + 1] # s[i + 1]
       THEN /\ cmp' = cmp + 1
            /\ k' = pi[k - 1]
            /\ jumps' = jumps + 1
            /\ phase' = IF FollowLinks THEN "link" ELSE "extend"
            /\ UNCHANGED <<s, pi, i>>
       ELSE /\ phase' = "extend"
            /\ cmp' = IF k > 0 THEN cmp + 1 ELSE cmp
            /\ UNCHANGED <<s, pi, i, k, jumps>>

Extend ==
    /\ i < n /\ phase = "extend"
    /\ LET nk == IF s[k + 1] = s[i + 1] THEN k + 1 ELSE k
       IN /\ k' = nk
          /\ pi' = [pi EXCEPT ![i] = nk]
    /\ cmp' = cmp + 1
    /\ i' = i + 1
    /\ jumps' = 0
    /\ phase' = "link"
    /\ UNCHANGED s

Done == i >= n /\ UNCHANGED vars

Next == Link \/ Extend \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Link \/ Extend)

-----------------------------------------------------------------------------
TypeOK ==
    /\ s \in Strings
    /\ phase \in {"link", "extend"}
    /\ i \in 1..(MaxLen + 1)
    /\ k \in 0..MaxLen

\* every pi already stored is the longest proper border of its prefix
PiIsOracle == \A p \in 0..(i - 1) : pi[p] = PiValue(s, p)

\* k is the border length of the previous prefix, so it stays below i
KBound == k <= i - 1

\* amortized O(n): every fallback drops k, k rises at most n times in all
CmpBound == cmp <= 3 * n

FinalCorrect ==
    (i >= n) => \A p \in 0..(n - 1) : pi[p] = PiValue(s, p)

Terminates == <>(i >= n)
=============================================================================
