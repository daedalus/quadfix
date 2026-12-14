----------------------------- MODULE WildcardMatch ----------------------------
(***************************************************************************)
(* wildcard_match_greedy from library.toml as a state machine, checked     *)
(* against the wildcard_match specification (the recursive definition M    *)
(* below) for every binary s of length <= MaxS and every pattern p of      *)
(* length <= MaxP over {0, 1} (literals), 2 ("?") and 3 ("*").            *)
(*                                                                         *)
(*   i = j = 1, star = -1, mark = 1                                        *)
(*   while i <= Len(s):                                                    *)
(*       if j <= Len(p) and (p[j] = "?" or p[j] = s[i]): i++, j++          *)
(*       elif j <= Len(p) and p[j] = "*": star = j, mark = i, j++          *)
(*       elif star # -1: j = star + 1, mark++, i = mark                    *)
(*       else: reject                                                      *)
(*   skip the trailing stars, accept iff the pattern is exhausted          *)
(*                                                                         *)
(* The invariants are the classic greedy argument: without a remembered    *)
(* star the consumed prefixes matched exactly (NoStarHolds); with one,     *)
(* the original answer survives in the current position plus every         *)
(* retry the star can still make (StarHolds).                              *)
(*                                                                         *)
(* NoTail = 1 decides on entering the tail without skipping the trailing   *)
(* stars, so a trailing star can no longer match the empty rest: the pair  *)
(* (s = "", p = "*") is rejected. This is the tail half of the empty-star  *)
(* mistake; TLC should report a violation (WildcardMatch_decoy.cfg).       *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxS, MaxP, NoTail

Texts == UNION { [1..n -> {0, 1}] : n \in 0..MaxS }
Patterns == UNION { [1..m -> {0, 1, 2, 3}] : m \in 0..MaxP }

VARIABLES s, p, i, j, star, mark, pc
vars == <<s, p, i, j, star, mark, pc>>

\* the definitional match: does p[jj..] match s[ii..]?
RECURSIVE M(_, _)
M(ii, jj) ==
    IF jj > Len(p) THEN ii > Len(s)
    ELSE IF p[jj] = 3 THEN M(ii, jj + 1) \/ (ii <= Len(s) /\ M(ii + 1, jj))
    ELSE (ii <= Len(s) /\ (p[jj] = 2 \/ p[jj] = s[ii]) /\ M(ii + 1, jj + 1))


Init ==
    /\ s \in Texts
    /\ p \in Patterns
    /\ i = 1 /\ j = 1
    /\ star = -1
    /\ mark = 1
    /\ pc = "loop"

\* one iteration of the main loop
Step ==
    /\ pc = "loop"
    /\ i <= Len(s)
    /\ IF j <= Len(p) /\ (p[j] = 2 \/ p[j] = s[i])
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

\* the text is consumed: the pattern must be exhausted (after its stars)
ToTail ==
    /\ pc = "loop"
    /\ i > Len(s)
    /\ IF NoTail = 1
       THEN pc' = IF j > Len(p) THEN "accept" ELSE "reject"
       ELSE pc' = "tail"
    /\ UNCHANGED <<s, p, i, j, star, mark>>

\* skip one trailing star
TailStep ==
    /\ pc = "tail"
    /\ IF j <= Len(p) THEN p[j] = 3 ELSE FALSE
    /\ j' = j + 1
    /\ UNCHANGED <<s, p, i, star, mark, pc>>

\* no trailing star left: accept iff the pattern is exhausted
Finish ==
    /\ pc = "tail"
    /\ IF j <= Len(p) THEN p[j] # 3 ELSE TRUE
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

\* no star remembered: the consumed prefixes matched exactly, so the
\* remaining question is the original question
NoStarHolds == pc = "loop" /\ star = -1 => M(1, 1) = M(i, j)

\* one star remembered: the original answer survives in the current position
\* plus every retry the star can still make (eater of one more character)
StarHolds ==
    pc = "loop" /\ star # -1 =>
        M(1, 1) = (M(i, j) \/ \E t \in (mark + 1)..(Len(s) + 1) : M(t, star + 1))

\* in the tail only stars may remain, and they match the empty rest
TailHolds == pc = "tail" => M(1, 1) = M(Len(s) + 1, j)

\* the machine's verdict equals the definition.
FinalCorrect == pc \in {"accept", "reject"} => (pc = "accept") = M(1, 1)

Terminates == <>(pc \in {"accept", "reject"})
=============================================================================
