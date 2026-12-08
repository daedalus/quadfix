------------------------- MODULE DistinctSubstrings -------------------------
(***************************************************************************)
(* distinct_sam from library.toml as a state machine, checked against the  *)
(* `distinct_substrings` specification on every string of length <=        *)
(* MaxLen over {0, 1}. One character extension per step; the suffix-link   *)
(* walks of an extension are folded into the recursive helpers below.      *)
(*                                                                         *)
(*   link = [-1]; length = [0]; nxt = [{}]; last = 0                       *)
(*   for c in s:                                                           *)
(*       cur = new state, length[cur] = length[last] + 1                   *)
(*       p = last; while p != -1 and c not in nxt[p]:                      *)
(*           nxt[p][c] = cur; p = link[p]                                  *)
(*       if p == -1: link[cur] = 0                                         *)
(*       elif length[p] + 1 == length[nxt[p][c]]: link[cur] = nxt[p][c]    *)
(*       else: clone the target q = nxt[p][c] (length[p] + 1, q's table    *)
(*           and link), redirect every transition to q onto the clone,     *)
(*           link[q] = link[cur] = clone                                   *)
(*       last = cur                                                        *)
(*   return sum(length[v] - length[link[v]] for v != root)                 *)
(*                                                                         *)
(* States are numbered from 0 (the root); absent transitions are -1.       *)
(*                                                                         *)
(* LinkSub = TRUE  is distinct_sam. LinkSub = FALSE is                     *)
(* distinct_sam_nolink_decoy: the total sums the lengths without           *)
(* subtracting the suffix-link lengths (DistinctSubstrings_decoy.cfg).     *)
(* The other decoy, distinct_suffixes_decoy, is a plain scan checked in    *)
(* Python.                                                                 *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, LinkSub

Chars == {0, 1}

State == 0..(2 * MaxLen)

Strings == UNION { [1..n -> Chars] : n \in 0..MaxLen }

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

VARIABLES s, trans, length, link, last, sz, j, done
vars == <<s, trans, length, link, last, sz, j, done>>

Init ==
    /\ s \in Strings
    /\ trans = [x \in State |-> [c \in Chars |-> -1]]
    /\ length = [x \in State |-> 0]
    /\ link = [x \in State |-> IF x = 0 THEN -1 ELSE 0]
    /\ last = 0
    /\ sz = 1
    /\ j = 1
    /\ done = (Len(s) = 0)

Extend ==
    /\ ~done /\ j <= Len(s)
    /\ LET c == s[j]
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
          /\ done' = (j + 1 > Len(s))
    /\ UNCHANGED s

AllDone == done /\ UNCHANGED vars

Next == Extend \/ AllDone
Spec == Init /\ [][Next]_vars /\ WF_vars(Extend)

-----------------------------------------------------------------------------
RECURSIVE SumTo(_, _, _)
SumTo(len, lnk, n) ==
    IF n <= 1 THEN 0
    ELSE (len[n - 1] - (IF LinkSub THEN len[lnk[n - 1]] ELSE 0)) + SumTo(len, lnk, n - 1)

Total == SumTo(length, link, sz)

Prefix == [d \in 1..(j - 1) |-> s[d]]

\* the oracle (oracle_distinct_substrings): the set of all substrings
Subs(t) == { w \in UNION { [1..k -> Chars] : k \in 0..Len(t) } :
               \E i \in 1..Len(t) : \E jj \in i..Len(t) :
                   w = [d \in 1..(jj - i + 1) |-> t[i + d - 1]] }

DistinctCount(t) == Cardinality(Subs(t))

TypeOK ==
    /\ s \in Strings
    /\ trans \in [State -> [Chars -> -1..(2 * MaxLen)]]
    /\ length \in [State -> Nat]
    /\ link \in [State -> -1..(2 * MaxLen)]
    /\ last \in State
    /\ sz \in 1..(2 * MaxLen + 1)
    /\ j \in 1..(MaxLen + 1)
    /\ done \in BOOLEAN

\* the running total is the distinct-substring count of the prefix read so far
TotalCorrect == Total = DistinctCount(Prefix)

FinalCorrect == done => Total = DistinctCount(s)

Terminates == <>(done)
=============================================================================
