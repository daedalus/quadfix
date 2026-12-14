------------------------------ MODULE LcpArray -------------------------------
(***************************************************************************)
(* lcp_array_kasai from library.toml as a state machine, checked against   *)
(* the lcp_array specification (oracle_lcp_array) for every binary string  *)
(* of length <= MaxLen.                                                    *)
(*                                                                         *)
(*   sa = the suffix array, rank = its inverse                             *)
(*   h = 0                                                                 *)
(*   for i in 1..n:                                                        *)
(*       if rank[i] > 1:                                                   *)
(*           j = sa[rank[i] - 1]                                           *)
(*           h = the walk from h: the maximal t with s[i+u] = s[j+u] for   *)
(*               u in h..t-1, stopping at the first mismatch or the end    *)
(*               (the prefix below h is shared with the previous pair by   *)
(*               the rank lemma — FilledCorrect verifies that assumption)  *)
(*           lcp[rank[i] - 1] = h;  h = max(h - 1, 0)                      *)
(*       else: h = 0                                                       *)
(*   result = lcp[1..n-1]                                                  *)
(*                                                                         *)
(* MisSlot = 1 stores each h at the text position i instead of the sorted  *)
(* position rank[i] - 1, which is lcp_array_slot_decoy. TLC should report  *)
(* a violation (LcpArray_decoy.cfg): s = "111" gives [2, 1], not [1, 2].   *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxLen, MisSlot

VARIABLES s, n, i, h, lcp, pc
vars == <<s, n, i, h, lcp, pc>>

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

\* the true common-prefix length of the suffixes at a and b (the walk from 0)
TrueLCP(a, b) ==
    CHOOSE t \in 0..(n - a + 1) :
        /\ \A u \in 0..(t - 1) : Chr(a, u) = Chr(b, u)
        /\ (a + t > n \/ b + t > n \/ s[a + t] # s[b + t])

\* the walk from entry: only the characters from entry on are compared,
\* exactly what the carried h of Kasai does
WalkLen(a, b, entry) ==
    CHOOSE t \in entry..(n - a + 1) :
        /\ \A u \in entry..(t - 1) : Chr(a, u) = Chr(b, u)
        /\ (a + t > n \/ b + t > n \/ s[a + t] # s[b + t])

OracleLCP == [p \in 1..(n - 1) |-> TrueLCP(SA[p], SA[p + 1])]

Max2(x, y) == IF x > y THEN x ELSE y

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
                IN /\ lcp' = [lcp EXCEPT
                    ![IF MisSlot = 1 THEN i ELSE Rank[i] - 1] = walked]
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
\* this is Kasai's rank lemma: walking from the carried h cannot overshoot
\* a mismatch, and never stops short of the true common prefix
FilledCorrect ==
    \A p \in 1..(n - 1) : lcp[p] = 0 \/ lcp[p] = OracleLCP[p]

\* Same result as the oracle.
FinalCorrect == pc = "done" => [p \in 1..(n - 1) |-> lcp[p]] = OracleLCP

Terminates == <>(pc = "done")
=============================================================================
