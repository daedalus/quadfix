------------------------ MODULE LongestCommonSubstring -----------------------
(***************************************************************************)
(* lcs_substr_automaton from library.toml as a state machine, checked     *)
(* against the longest_common_substring specification (the definitional   *)
(* oracle below) for every pair of binary strings of length <= MaxA and   *)
(* MaxB. Phase 1 builds the suffix automaton of a exactly as in the       *)
(* DistinctSubstrings module; phase 2 streams b through it:               *)
(*                                                                         *)
(*   v = 0, l = 0, best = << >>                                           *)
(*   for c in b:                                                          *)
(*       while v # 0 and c not in trans[v]: v = link[v]; l = length[v]    *)
(*       if c in trans[v]: v = trans[v][c]; l = l + 1                     *)
(*       else: v = 0; l = 0                                               *)
(*       run = the l characters of b ending here                          *)
(*       best = run when longer, or equal-length and lexicographically   *)
(*              smaller                                                   *)
(*                                                                         *)
(* NoFallback = 1 restarts the feed at the root on every mismatch (the    *)
(* suffix-link walk dropped), which is lcs_substr_nofallback_decoy. TLC   *)
(* should report a violation (LongestCommonSubstring_decoy.cfg):          *)
(* a = "010", b = "101" gives "10", not "01".                             *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxA, MaxB, NoFallback

Min2(x, y) == IF x < y THEN x ELSE y

Chars == {0, 1}

State == 0..(2 * MaxA)

AStrings == UNION { [1..n -> Chars] : n \in 0..MaxA }
BStrings == UNION { [1..n -> Chars] : n \in 0..MaxB }

\* first state on x's suffix-link chain that already has a c-transition
RECURSIVE FindP(_, _, _, _)
FindP(t, lnk, x, c) ==
    IF x = -1 THEN -1
    ELSE IF t[x][c] # -1 THEN x
    ELSE FindP(t, lnk, lnk[x], c)

\* the phase-1 walk: point every c-less state on the chain at cur
RECURSIVE AddPath(_, _, _, _, _)
AddPath(t, lnk, x, c, cur) ==
    IF x = -1 \/ t[x][c] # -1 THEN t
    ELSE AddPath([t EXCEPT ![x] = [t[x] EXCEPT ![c] = cur]], lnk, lnk[x], c, cur)

\* the clone walk: point every c-transition to q on the chain at the clone
RECURSIVE Redirect(_, _, _, _, _, _)
Redirect(t, lnk, x, c, q, clone) ==
    IF x = -1 \/ t[x][c] # q THEN t
    ELSE Redirect([t EXCEPT ![x] = [t[x] EXCEPT ![c] = clone]],
                  lnk, lnk[x], c, q, clone)

\* the phase-2 walk: the first state on the chain from x down to (and
\* including) the root that has a c-transition
RECURSIVE FindV(_, _, _, _)
FindV(t, lnk, x, c) ==
    IF t[x][c] # -1 THEN x
    ELSE IF x = 0 THEN -1
    ELSE FindV(t, lnk, lnk[x], c)

VARIABLES a, b, trans, length, link, last, sz, j, k, v, l, best, phase
vars == <<a, b, trans, length, link, last, sz, j, k, v, l, best, phase>>

\* ---- the definitional oracle ----
LexLess(x, y) ==
    \E t \in 1..(Len(x)) : (\A u \in 1..(t - 1) : x[u] = y[u]) /\ x[t] < y[t]


SubOf(t, q, len) == [d \in 1..len |-> t[q + d - 1]]

IsSub(t, w) ==
    \E q \in 1..(Len(t) - Len(w) + 1) : \A d \in 1..Len(w) : t[q + d - 1] = w[d]

\* the longest common substring length of a and t
MaxCommon(t) ==
    CHOOSE L \in 0..Min2(Len(a), Len(t)) :
        /\ (L = 0 \/ \E q \in 1..(Len(a) - L + 1) : IsSub(t, SubOf(a, q, L)))
        /\ (L = Min2(Len(a), Len(t))
            \/ \A q \in 1..(Len(a) - L) : ~IsSub(t, SubOf(a, q, L + 1)))

CommonSubs(t) == {SubOf(a, q, MaxCommon(t)) :
    q \in {r \in 1..(Len(a) - MaxCommon(t) + 1) : IsSub(t, SubOf(a, r, MaxCommon(t)))}}

OracleLCS(t) ==
    IF MaxCommon(t) = 0 THEN << >>
    ELSE CHOOSE x \in CommonSubs(t) : \A y \in CommonSubs(t) : ~LexLess(y, x)


Init ==
    /\ a \in AStrings /\ b \in BStrings
    /\ trans = [x \in State |-> [c \in Chars |-> -1]]
    /\ length = [x \in State |-> 0]
    /\ link = [x \in State |-> IF x = 0 THEN -1 ELSE 0]
    /\ last = 0
    /\ sz = 1
    /\ j = 1
    /\ k = 1
    /\ v = 0
    /\ l = 0
    /\ best = << >>
    /\ phase = "build"

\* ---- phase 1: extend the automaton of a by one character (as DistinctSubstrings)
Extend ==
    /\ phase = "build"
    /\ j <= Len(a)
    /\ LET c == a[j]
           cur == sz
           p == FindP(trans, link, last, c)
           t1 == AddPath([trans EXCEPT ![cur] = [x \in Chars |-> -1]],
                         link, last, c, cur)
       IN /\ IF p = -1
             THEN /\ trans' = t1
                  /\ length' = [length EXCEPT ![cur] = length[last] + 1]
                  /\ link' = [link EXCEPT ![cur] = 0]
                  /\ sz' = sz + 1
             ELSE LET q == trans[p][c]
                  IN IF length[p] + 1 = length[q]
                     THEN /\ trans' = t1
                          /\ length' = [length EXCEPT ![cur] = length[last] + 1]
                          /\ link' = [link EXCEPT ![cur] = q]
                          /\ sz' = sz + 1
                     ELSE LET clone == sz + 1
                              t2 == Redirect(t1, link, p, c, q, clone)
                              t3 == [t2 EXCEPT ![clone] = t1[q]]
                          IN /\ trans' = t3
                             /\ length' = [length EXCEPT
                                              ![cur] = length[last] + 1,
                                              ![clone] = length[p] + 1]
                             /\ link' = [link EXCEPT ![clone] = link[q],
                                                   ![q] = clone, ![cur] = clone]
                             /\ sz' = sz + 2
          /\ last' = cur
          /\ j' = j + 1
          /\ phase' = IF j + 1 > Len(a) THEN "feed" ELSE "build"
          /\ UNCHANGED <<a, b, k, v, l, best>>

\* an empty a goes straight to the feed
BuildDone ==
    /\ phase = "build"
    /\ j > Len(a)
    /\ phase' = "feed"
    /\ UNCHANGED <<a, b, trans, length, link, last, sz, j, k, v, l, best>>

\* ---- phase 2: stream one character of b through the automaton ----
\* the l characters of b ending at k - 1
RunB(len) == [d \in 1..len |-> b[k - len + d]]

Feed ==
    /\ phase = "feed"
    /\ k <= Len(b)
    /\ LET c == b[k]
           target == IF NoFallback = 1
                        THEN IF trans[v][c] # -1 THEN v
                             ELSE IF trans[0][c] # -1 THEN 0 ELSE -1
                        ELSE FindV(trans, link, v, c)
           nv == IF target = -1 THEN 0 ELSE trans[target][c]
           nl == IF target = -1 THEN 0
                 ELSE (IF target = v THEN l ELSE length[target]) + 1
           run == RunB(nl)
           smaller == nl = Len(best) /\ nl > 0 /\ LexLess(run, best)
       IN /\ v' = nv
          /\ l' = nl
          /\ best' = IF nl > Len(best) \/ smaller THEN run ELSE best
          /\ k' = k + 1
          /\ phase' = IF k + 1 > Len(b) THEN "done" ELSE "feed"
          /\ UNCHANGED <<a, b, trans, length, link, last, sz, j>>

\* an empty b finishes the feed immediately
FeedDone ==
    /\ phase = "feed"
    /\ k > Len(b)
    /\ phase' = "done"
    /\ UNCHANGED <<a, b, trans, length, link, last, sz, j, k, v, l, best>>

AllDone == phase = "done" /\ UNCHANGED vars

Next == Extend \/ BuildDone \/ Feed \/ FeedDone \/ AllDone
Spec == Init /\ [][Next]_vars /\ WF_vars(Extend \/ BuildDone \/ Feed \/ FeedDone)

-----------------------------------------------------------------------------
\* ---- invariants ----
TypeOK ==
    /\ a \in AStrings /\ b \in BStrings
    /\ trans \in [State -> [Chars -> -1..(2 * MaxA)]]
    /\ length \in [State -> Nat]
    /\ link \in [State -> -1..(2 * MaxA)]
    /\ last \in State
    /\ sz \in 1..(2 * MaxA + 1)
    /\ j \in 1..(MaxA + 1)
    /\ k \in 1..(MaxB + 1)
    /\ v \in State
    /\ l \in 0..MaxA
    /\ best \in UNION { [1..n -> Chars] : n \in 0..MaxA }
    /\ phase \in {"build", "feed", "done"}

\* during the feed, l is the longest suffix of the b prefix read so far that
\* is a substring of a, and v is the automaton state for it
PrefixB == [d \in 1..(k - 1) |-> b[d]]

\* the m-character suffix of the b prefix read so far (m <= its length)
BSuf(m) == [d \in 1..m |-> PrefixB[Len(PrefixB) - m + d]]

MatchMax ==
    CHOOSE L \in 0..Min2(Len(PrefixB), Len(a)) :
        /\ (L = 0 \/ IsSub(a, BSuf(L)))
        /\ (L = Min2(Len(PrefixB), Len(a)) \/ ~IsSub(a, BSuf(L + 1)))

FeedCorrect == phase = "feed" => l = MatchMax /\ l <= length[v]

\* the running best is the oracle's answer for the b prefix read so far
PartialCorrect == phase \in {"feed", "done"} => best = OracleLCS(PrefixB)

FinalCorrect == phase = "done" => best = OracleLCS(b)

Terminates == <>(phase = "done")
=============================================================================
