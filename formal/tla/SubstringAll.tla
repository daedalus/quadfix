----------------------------- MODULE SubstringAll -----------------------------
(***************************************************************************)
(* substr_zfunc from library.toml (str path) as a state machine, checked   *)
(* against the `substring_all` specification on every text of length <=    *)
(* MaxText and every pattern of length <= MaxPat over {"a", "b"}. One      *)
(* seed or one character comparison per step.                              *)
(*                                                                         *)
(*   s = [*pat, None, *text]; n = len(s); z = [0] * n; lo = hi = 0         *)
(*   for i in range(1, n):                                                 *)
(*       if i < hi: z[i] = min(hi - i, z[i - lo])                          *)
(*       while i + z[i] < n and s[z[i]] == s[i + z[i]]: z[i] += 1          *)
(*       if i + z[i] > hi: lo, hi = i, i + z[i]                            *)
(*       if z[i] == m: result.append(i - m - 1)                            *)
(*                                                                         *)
(* s[p] in the comments is s[p + 1] below (TLA+ sequences start at 1). The *)
(* empty pattern returns every position before the loop and is modelled by *)
(* its initial state.                                                      *)
(*                                                                         *)
(* Sentinel = "$"  is None: equal to no character of the text.             *)
(* Sentinel = "a"  is the Z-function without a sentinel (SubstringAll_     *)
(* decoy.cfg): a match can run across the boundary into the pattern's own  *)
(* characters. The disjoint and empty-pattern decoys have no Z loop; they  *)
(* are checked in Python.                                                  *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxText, MaxPat, Sentinel

Chars == {"a", "b"}

Texts == UNION { [1..n -> Chars] : n \in 0..MaxText }
Pats == UNION { [1..n -> Chars] : n \in 0..MaxPat }

Min(x, y) == IF x < y THEN x ELSE y

\* oracle_substring_all: the starts q (0-based) with text[q..q + m - 1] = pat.
Match(text, pat, q) == \A d \in 1..Len(pat) : text[q + d] = pat[d]
RECURSIVE Starts(_, _, _, _)
Starts(text, pat, q, last) ==
    IF q > last THEN <<>>
    ELSE IF Match(text, pat, q) THEN <<q>> \o Starts(text, pat, q + 1, last)
         ELSE Starts(text, pat, q + 1, last)
Oracle(text, pat) == Starts(text, pat, 0, Len(text) - Len(pat))

\* longest common prefix of s and s[p..], by definition
S(s, p) == s[p + 1]
Lcp(s, p) == CHOOSE k \in 0..(Len(s) - p) :
                /\ \A d \in 0..(k - 1) : S(s, d) = S(s, p + d)
                /\ (p + k = Len(s) \/ S(s, k) # S(s, p + k))

VARIABLES text, pat, s, z, i, lo, hi, zi, phase, res, cmp
vars == <<text, pat, s, z, i, lo, hi, zi, phase, res, cmp>>

m == Len(pat)
n == Len(s)

Init ==
    /\ text \in Texts
    /\ pat \in Pats
    /\ s = pat \o <<Sentinel>> \o text
    /\ z = [p \in 0..(Len(pat) + Len(text)) |-> 0]
    /\ i = IF Len(pat) = 0 THEN Len(pat) + 1 + Len(text) ELSE 1
    /\ lo = 0
    /\ hi = 0
    /\ zi = 0
    /\ phase = "seed"
    /\ res = IF Len(pat) = 0 THEN [k \in 1..(Len(text) + 1) |-> k - 1] ELSE <<>>
    /\ cmp = 0

Seed ==
    /\ i < n /\ phase = "seed"
    /\ zi' = IF i < hi THEN Min(hi - i, z[i - lo]) ELSE 0
    /\ phase' = "extend"
    /\ UNCHANGED <<text, pat, s, z, i, lo, hi, res, cmp>>

Extend ==
    /\ i < n /\ phase = "extend"
    /\ IF i + zi < n /\ S(s, zi) = S(s, i + zi)
       THEN /\ zi' = zi + 1
            /\ cmp' = cmp + 1
            /\ UNCHANGED <<z, i, lo, hi, res, phase>>
       ELSE /\ z' = [z EXCEPT ![i] = zi]
            /\ IF i + zi > hi THEN lo' = i /\ hi' = i + zi ELSE UNCHANGED <<lo, hi>>
            /\ res' = IF zi = m THEN Append(res, i - m - 1) ELSE res
            /\ i' = i + 1
            /\ phase' = "seed"
            /\ UNCHANGED <<zi, cmp>>
    /\ UNCHANGED <<text, pat, s>>

Done == i >= n /\ UNCHANGED vars

Next == Seed \/ Extend \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Seed \/ Extend)

-----------------------------------------------------------------------------
TypeOK ==
    /\ text \in Texts
    /\ pat \in Pats
    /\ phase \in {"seed", "extend"}
    /\ res \in Seq(0..MaxText)

\* every z already stored is the true longest common prefix with s
ZIsOracle == (m > 0) => \A p \in 1..(i - 1) : z[p] = Lcp(s, p)

\* matches found so far = the oracle's starts that end before i, in order
ResIsOracle ==
    (m > 0) =>
        res = SelectSeq(Oracle(text, pat), LAMBDA q : q + m + 1 < i)

\* amortized O(n): every successful comparison moves hi right
CmpBound == cmp <= n

FinalCorrect == (i >= n) => res = Oracle(text, pat)

Terminates == <>(i >= n)
=============================================================================
