---------------------------- MODULE LikeMatch ----------------------------
(***************************************************************************)
(* like_match_greedy from library.toml as a state machine, checked against  *)
(* the `like_match` specification (oracle_like_match) for every binary text *)
(* of length <= MaxS and every pattern of length <= MaxP over {0, 1}       *)
(* (literals), 3 ("%") and 4 ("_"). 2 is the upper-case variant of 1: the *)
(* definition matches case-insensitively.                                  *)
(*                                                                         *)
(*   i = j = 1, star = -1, mark = 1                                        *)
(*   while i <= Len(s):                                                    *)
(*       if j <= Len(p) and (p[j] = "_" or lower(p[j]) = lower(s[i])):      *)
(*           i++, j++                                                     *)
(*       elif j <= Len(p) and p[j] = "%": star = j, mark = i, j++          *)
(*       elif star # -1: j = star + 1, mark++, i = mark                    *)
(*       else: reject                                                      *)
(*   skip the trailing % characters, accept iff the pattern is exhausted    *)
(*                                                                         *)
(* The invariants are the greedy argument: without a remembered % the      *)
(* consumed prefixes matched exactly (NoStarHolds); with one, the original *)
(* answer survives in the current position plus every retry the % can still *)
(* make (StarHolds).                                                      *)
(*                                                                         *)
(* CaseSensitive = TRUE is like_match_case_decoy: it compares characters  *)
(* without folding case, so ("A", "a") is rejected (LikeMatch_decoy.cfg).  *)
(* TLC should report a violation of FinalCorrect.                          *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxS, MaxP, CaseSensitive

Texts == UNION { [1..n -> {1, 2}] : n \in 0..MaxS }
Patterns == UNION { [1..m -> {1, 2, 3, 4}] : m \in 0..MaxP }

Lower(x) == IF x = 2 THEN 1 ELSE x

Compare(pj, si) == IF CaseSensitive THEN pj = si ELSE Lower(pj) = Lower(si)

VARIABLES s, p, i, j, star, mark, pc
vars == <<s, p, i, j, star, mark, pc>>

\* oracle_like_match: does p[jj..] match s[ii..]?
RECURSIVE M(_, _)
M(ii, jj) ==
    IF jj > Len(p)
    THEN ii > Len(s)
    ELSE IF p[jj] = 3
    THEN M(ii, jj + 1) \/ (ii <= Len(s) /\ M(ii + 1, jj))
    ELSE (ii <= Len(s) /\ (p[jj] = 4 \/ Lower(p[jj]) = Lower(s[ii]))
          /\ M(ii + 1, jj + 1))

Init ==
    /\ s \in Texts
    /\ p \in Patterns
    /\ i = 1
    /\ j = 1
    /\ star = -1
    /\ mark = 1
    /\ pc = "loop"

\* one iteration of the main loop
Step ==
    /\ pc = "loop"
    /\ i <= Len(s)
    /\ IF j <= Len(p) /\ (p[j] = 4 \/ Compare(p[j], s[i]))
       THEN /\ i' = i + 1
            /\ j' = j + 1
            /\ pc' = "loop"
            /\ UNCHANGED <<star, mark>>
       ELSE IF j <= Len(p) /\ p[j] = 3
       THEN /\ star' = j
            /\ mark' = i
            /\ j' = j + 1
            /\ pc' = "loop"
            /\ UNCHANGED i
       ELSE IF star # -1
       THEN /\ j' = star + 1
            /\ mark' = mark + 1
            /\ i' = mark + 1
            /\ pc' = "loop"
            /\ UNCHANGED star
       ELSE /\ pc' = "reject"
            /\ UNCHANGED <<i, j, star, mark>>
    /\ UNCHANGED <<s, p>>

\* the text is consumed: go to the tail
ToTail ==
    /\ pc = "loop"
    /\ i > Len(s)
    /\ pc' = "tail"
    /\ UNCHANGED <<s, p, i, j, star, mark>>

\* skip one trailing %
TailStep ==
    /\ pc = "tail"
    /\ j <= Len(p)
    /\ p[j] = 3
    /\ j' = j + 1
    /\ UNCHANGED <<s, p, i, star, mark, pc>>

\* no trailing % left: accept iff the pattern is exhausted
Finish ==
    /\ pc = "tail"
    /\ (IF j <= Len(p) THEN p[j] # 3 ELSE TRUE)
    /\ pc' = IF j > Len(p) THEN "accept" ELSE "reject"
    /\ UNCHANGED <<s, p, i, j, star, mark>>

AllDone == pc \in {"accept", "reject"} /\ UNCHANGED vars

Next == Step \/ ToTail \/ TailStep \/ Finish \/ AllDone
Spec == Init /\ [][Next]_vars /\ WF_vars(Step \/ ToTail \/ TailStep \/ Finish)

-----------------------------------------------------------------------------
TypeOK ==
    /\ s \in Texts
    /\ p \in Patterns
    /\ i \in 1..(MaxS + 1)
    /\ j \in 1..(MaxP + 1)
    /\ star \in (-1)..(MaxP + 1)
    /\ mark \in 1..(MaxS + 1)
    /\ pc \in {"loop", "tail", "accept", "reject"}

\* no % remembered: the consumed prefixes matched exactly
NoStarHolds ==
    pc = "loop" /\ star = -1 => M(1, 1) = M(i, j)

\* with a remembered %: the original answer survives here or in a retry
StarHolds ==
    pc = "loop" /\ star # -1 =>
        M(1, 1) = (M(i, j) \/ \E t \in (mark + 1)..(Len(s) + 1) : M(t, star + 1))

\* in the tail only % characters may remain, and they match the empty rest
TailHolds == pc = "tail" => M(1, 1) = M(Len(s) + 1, j)

FinalCorrect == pc \in {"accept", "reject"} => (pc = "accept") = M(1, 1)

Terminates == <>(pc \in {"accept", "reject"})
=============================================================================
