-------------------------- MODULE LongestRepeating ---------------------------
(***************************************************************************)
(* longest_repeating_sa_lcp from library.toml as a state machine, checked  *)
(* against the longest_repeating_substring specification (the definitional *)
(* oracle below) for every binary string of length <= MaxLen.              *)
(*                                                                         *)
(*   sa = the suffix array, rank = its inverse                             *)
(*   h = 0                                                                 *)
(*   for i in 1..n:                                                        *)
(*       if rank[i] > 1:                                                   *)
(*           j = sa[rank[i] - 1]                                           *)
(*           h = the walk from h (as in LcpArray)                           *)
(*           lcp[rank[i] - 1] = h;  h = max(h - 1, 0)                      *)
(*       else: h = 0                                                       *)
(*   result = the substring at the FIRST position p with lcp[p] maximal    *)
(*            (the prefixes of suffix order are non-decreasing, so the     *)
(*            first maximum is the lexicographically smallest of the       *)
(*            longest repeats)                                             *)
(*                                                                         *)
(* LastMax = 1 keeps every tied maximum (>= instead of >), so the last one *)
(* wins, which is longest_repeating_lastmax_decoy. TLC should report a     *)
(* violation (LongestRepeating_decoy.cfg): s = "0011" gives "1", not "0".    *)
(***************************************************************************)
EXTENDS Integers, FiniteSets, Sequences

CONSTANTS MaxLen, LastMax

VARIABLES s, n, i, h, lcp, pc
vars == <<s, n, i, h, lcp, pc>>

Max2(x, y) == IF x > y THEN x ELSE y

\* character of suffix p at 0-based offset u; -1 past the end of the string
Chr(p, u) == IF p + u <= n THEN s[p + u] ELSE -1

\* suffix a sorts before suffix b by their first L characters
PrefixLess(a, b, L) ==
    \E t \in 0..(L - 1) :
        /\ \A u \in 0..(t - 1) : Chr(a, u) = Chr(b, u)
        /\ Chr(a, t) < Chr(b, t)

\* the suffix array (as in the SuffixArray module's oracle)
SA == [p \in 1..n |-> CHOOSE a \in 1..n :
    Cardinality({b \in 1..n : PrefixLess(b, a, n)}) = p - 1]

Rank == [a \in 1..n |-> CHOOSE p \in 1..n : SA[p] = a]

\* the true common-prefix length of the suffixes at a and b
TrueLCP(a, b) ==
    CHOOSE t \in 0..(n - a + 1) :
        /\ \A u \in 0..(t - 1) : Chr(a, u) = Chr(b, u)
        /\ (a + t > n \/ b + t > n \/ s[a + t] # s[b + t])

WalkLen(a, b, entry) ==
    CHOOSE t \in entry..(n - a + 1) :
        /\ \A u \in entry..(t - 1) : Chr(a, u) = Chr(b, u)
        /\ (a + t > n \/ b + t > n \/ s[a + t] # s[b + t])

\* ---- the definitional oracle: longest repeated substring, lex-smallest ----
\* the substring at i of length k as a sequence
Sub(q, k) == [u \in 1..k |-> s[q + u - 1]]

\* it occurs at another position too (overlaps allowed)
RepeatAt(q, k) ==
    \E j \in 1..(n - k + 1) : j # q /\ \A u \in 1..k : s[q + u - 1] = s[j + u - 1]

MaxRepLen ==
    CHOOSE L \in 0..n :
        /\ (L = 0 \/ \E q \in 1..(n - L + 1) : RepeatAt(q, L))
        /\ (L = n \/ \A q \in 1..(n - L) : ~RepeatAt(q, L + 1))

RepSubs == {Sub(q, MaxRepLen) : q \in {j \in 1..(n - MaxRepLen + 1) : RepeatAt(j, MaxRepLen)}}

LexLess(x, y) ==
    \E t \in 1..(Len(x)) : (\A u \in 1..(t - 1) : x[u] = y[u]) /\ x[t] < y[t]

OracleSub ==
    IF MaxRepLen = 0 THEN << >>
    ELSE CHOOSE x \in RepSubs : \A y \in RepSubs : ~LexLess(y, x)

\* ---- the algorithm's result: the first (or last, LastMax) maximum lcp ----
Max2ofLcp == CHOOSE v \in 0..n : (\E p \in 1..(n - 1) : lcp[p] = v) /\ (\A p \in 1..(n - 1) : lcp[p] <= v)

MaxLcp == IF n < 2 THEN 0 ELSE Max2ofLcp

FirstMaxP == CHOOSE p \in 1..(n - 1) : lcp[p] = MaxLcp /\ \A q \in 1..(p - 1) : lcp[q] < MaxLcp

LastMaxP == CHOOSE p \in 1..(n - 1) : lcp[p] = MaxLcp /\ \A q \in (p + 1)..(n - 1) : lcp[q] < MaxLcp

Result ==
    IF MaxLcp = 0 THEN << >>
    ELSE IF LastMax = 1 THEN Sub(SA[LastMaxP], MaxLcp)
    ELSE Sub(SA[FirstMaxP], MaxLcp)

Init ==
    /\ n \in 0..MaxLen
    /\ s \in [1..n -> 0..1]
    /\ i = 1
    /\ h = 0
    /\ lcp = [p \in 1..n |-> 0]
    /\ pc = "loop"

\* process suffix i: walk from the carried h, store it, carry h - 1 forward
Step ==
    /\ pc = "loop"
    /\ i <= n
    /\ IF Rank[i] > 1
       THEN /\ LET j == SA[Rank[i] - 1]
                    walked == WalkLen(i, j, h)
                IN /\ lcp' = [lcp EXCEPT ![Rank[i] - 1] = walked]
                   /\ h' = Max2(walked - 1, 0)
       ELSE /\ h' = 0
            /\ UNCHANGED lcp
    /\ i' = i + 1
    /\ pc' = IF i + 1 > n THEN "done" ELSE "loop"
    /\ UNCHANGED <<s, n>>

Finish ==
    /\ pc = "loop"
    /\ i > n
    /\ pc' = "done"
    /\ UNCHANGED <<s, n, i, h, lcp>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Finish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step \/ Finish)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxLen
    /\ s \in [1..n -> 0..1]
    /\ i \in 1..(MaxLen + 1)
    /\ h \in 0..MaxLen
    /\ lcp \in [1..n -> 0..n]
    /\ pc \in {"loop", "done"}

\* the carried h never starts past the end of the suffix about to be walked
EntryBound == pc = "loop" /\ i <= n => h <= n - i + 1

\* every stored value is zero (not yet written) or the true adjacent LCP —
\* Kasai's rank lemma, as in LcpArray
FilledCorrect ==
    \A p \in 1..(n - 1) : lcp[p] = 0 \/ lcp[p] = TrueLCP(SA[p], SA[p + 1])

\* Same result as the definitional oracle.
FinalCorrect == pc = "done" => Result = OracleSub

Terminates == <>(pc = "done")
=============================================================================
