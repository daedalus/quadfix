----------------------- MODULE StableMatching -----------------------
(***************************************************************************)
(* gs_rankdict as a state machine: one transition per proposal. A free    *)
(* donor proposes to the next recipient on his list; she keeps the better *)
(* donor by her own ranking (or engages the first), and the displaced      *)
(* donor goes back to the free stack. The oracle scans every permutation,  *)
(* drops the unstable matchings and keeps the donor-lexicographically best  *)
(* stable one (Gale-Shapley with the donors proposing computes exactly it). *)
(* Mode = "firstfit" is gs_firstfit_decoy (no displacement: the donor goes   *)
(* back for the next choice instead) and Mode = "flipped" is               *)
(* gs_flipped_decoy (the recipient keeps the donor she likes less): on the *)
(* donors [[0,1],[0,1]] and recipients [[1,0],[0,1]] both answer [0,1],     *)
(* not [1,0].                                                               *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets, TLC

CONSTANTS MaxN, Mode

\* all vertex orders as sequences
RECURSIVE PermSeqs(_)
PermSeqs(S) ==
    IF S = {} THEN {<< >>}
    ELSE UNION { {Append(p, e) : p \in PermSeqs(S \ {e})} : e \in S }

Min(a, b) == IF a <= b THEN a ELSE b

\* profiles: n rows, each a permutation of 1..n
Profiles(n) == [1..n -> PermSeqs(1..n)]

VARIABLES n, donors, recips, next_prop, matched, out, free, pc
vars == <<n, donors, recips, next_prop, matched, out, free, pc>>

Init ==
    /\ n \in 0..MaxN
    /\ donors \in Profiles(n)
    /\ recips \in Profiles(n)
    /\ next_prop = [d \in 1..n |-> 1]
    /\ matched = [r \in 1..n |-> -1]
    /\ out = [d \in 1..n |-> -1]
    /\ free = << >>
    /\ pc = "seed"

RECURSIVE PushAll(_, _)
PushAll(q, s) ==
    IF s = {} THEN q
    ELSE LET v == CHOOSE e \in s : TRUE IN PushAll(Append(q, v), s \ {v})

ReverseSeq(s) == PushAll(<< >>, s)

\* every donor starts free
SeedStep ==
    /\ pc = "seed"
    /\ free' = ReverseSeq(1..n)
    /\ pc' = "propose"
    /\ UNCHANGED <<n, donors, recips, next_prop, matched, out>>

\* the rank of x in row r of the profile `row`
RankOf(row, r, x) == CHOOSE k \in 1..n : row[r][k] = x

\* one proposal: the donor at the top of the free stack proposes
ProposeStep ==
    /\ pc = "propose"
    /\ Len(free) > 0
    /\ LET d == Head(free)
           r == donors[d][next_prop[d]]
           cur == matched[r]
           accept == IF cur = -1 THEN TRUE
                     ELSE IF Mode = "firstfit" THEN FALSE
                     ELSE IF Mode = "flipped"
                          THEN RankOf(recips, r, cur) < RankOf(recips, r, d)
                          ELSE RankOf(recips, r, d) < RankOf(recips, r, cur)
       IN /\ next_prop' = [x \in 1..n |-> IF x = d THEN next_prop[d] + 1 ELSE next_prop[x]]
          /\ matched' = IF accept THEN [matched EXCEPT ![r] = d] ELSE matched
          /\ out' = IF accept
                    THEN IF cur = -1
                         THEN [out EXCEPT ![d] = r]
                         ELSE [out EXCEPT ![d] = r, ![cur] = -1]
                    ELSE out
          /\ free' = IF accept
                      THEN IF cur = -1 THEN Tail(free) ELSE Append(Tail(free), cur)
                      ELSE Append(Tail(free), d)
          /\ UNCHANGED <<n, donors, recips, pc>>

DoneStep ==
    /\ pc = "propose"
    /\ Len(free) = 0
    /\ pc' = "done"
    /\ UNCHANGED <<n, donors, recips, next_prop, matched, out, free>>

Finish == pc = "done" /\ UNCHANGED vars

Next == SeedStep \/ ProposeStep \/ DoneStep \/ Finish
Spec == Init /\ [][Next]_vars /\ WF_vars(SeedStep \/ ProposeStep \/ DoneStep)

\* ---- the oracle: the permutation scan -------------------------------
PartOf(perm, r) == CHOOSE x \in 1..n : perm[x] = r

Stable(perm) ==
    \A d \in 1..n :
        \A r \in 1..n :
            (RankOf(donors, d, r) < RankOf(donors, d, perm[d])) =>
                ~(RankOf(recips, r, d) < RankOf(recips, r, PartOf(perm, r)))

Key(perm) == [d \in 1..n |-> RankOf(donors, d, perm[d])]

RECURSIVE KeyLess(_, _)
KeyLess(a, b) ==
    IF Len(a) = 0 THEN FALSE
    ELSE IF a[1] < b[1] THEN TRUE
    ELSE IF a[1] > b[1] THEN FALSE
    ELSE KeyLess(Tail(a), Tail(b))

StablePerms == {p \in PermSeqs(1..n) : Stable(p)}

OracleOut ==
    IF StablePerms = {} THEN "none"
    ELSE CHOOSE p \in StablePerms :
             \A q \in StablePerms : ~KeyLess(Key(q), Key(p))

FinalCorrect ==
    pc = "done" =>
        \A d \in 1..n : out[d] = OracleOut[d]

Terminates == <>(pc = "done")
=============================================================================
