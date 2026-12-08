------------------------------ MODULE MinWindow -------------------------------
(***************************************************************************)
(* window_sliding from library.toml as a state machine, checked against    *)
(* the `min_window` specification on every s over {1, 2} of length <=      *)
(* MaxS and every non-empty t of length <= MaxT (the empty t returns ""    *)
(* before the loop).                                                       *)
(*                                                                         *)
(*   for right, c in enumerate(s):                                         *)
(*       if need[c] > 0: missing -= 1;   need[c] -= 1                      *)
(*       while missing == 0:                                               *)
(*           record s[left..right] if shorter;  need[s[left]] += 1;        *)
(*           if need[s[left]] > 0: missing += 1;  left += 1                *)
(*                                                                         *)
(* need is total over the alphabet; Python skips characters outside t, the *)
(* model lets them dip below 0 and back, which never changes `missing`.    *)
(*                                                                         *)
(* Decoy = FALSE is window_sliding. Decoy = TRUE is window_noshrink_decoy: *)
(* the first covering prefix is returned (MinWindow_decoy.cfg).            *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxS, MaxT, Decoy

Alpha == 1..2

Ss == UNION { [1..n -> Alpha] : n \in 0..MaxS }
Ts == UNION { [1..n -> Alpha] : n \in 1..MaxT }

Count(w, c) == Cardinality({ j \in 1..Len(w) : w[j] = c })
Max2(x, y) == IF x > y THEN x ELSE y

\* oracle_min_window: the shortest covering window, leftmost on a tie
Covers(s, t, p, q) == \A c \in Alpha : Count(SubSeq(s, p, q), c) >= Count(t, c)
Windows(s, t) == { <<p, q>> \in (1..Len(s)) \X (1..Len(s)) : p <= q /\ Covers(s, t, p, q) }
Better(x, w) == \/ x[2] - x[1] > w[2] - w[1]
                \/ (x[2] - x[1] = w[2] - w[1] /\ x[1] >= w[1])
Oracle(s, t) == CHOOSE w \in Windows(s, t) : \A x \in Windows(s, t) : Better(x, w)

VARIABLES s, t, i, left, need, missing, bstart, blen, pc
vars == <<s, t, i, left, need, missing, bstart, blen, pc>>

Init ==
    /\ s \in Ss
    /\ t \in Ts
    /\ i = 1
    /\ left = 1
    /\ need = [c \in Alpha |-> Count(t, c)]
    /\ missing = Len(t)
    /\ bstart = 1
    /\ blen = Len(s) + 1
    /\ pc = "grow"

Grow ==
    /\ pc = "grow"
    /\ i <= Len(s)
    /\ need' = [need EXCEPT ![s[i]] = @ - 1]
    /\ missing' = IF need[s[i]] > 0 THEN missing - 1 ELSE missing
    /\ i' = i + 1
    /\ pc' = "shrink"
    /\ UNCHANGED <<s, t, left, bstart, blen>>

\* one iteration of the inner while; missing = 0 means the window s[left..i-1] covers t
Shrink ==
    /\ pc = "shrink"
    /\ IF missing > 0
       THEN /\ pc' = "grow"
            /\ UNCHANGED <<s, t, i, left, need, missing, bstart, blen>>
       ELSE IF Decoy
            THEN /\ bstart' = 1 /\ blen' = i - 1 /\ pc' = "stop"
                 /\ UNCHANGED <<s, t, i, left, need, missing>>
            ELSE /\ IF i - left < blen
                    THEN bstart' = left /\ blen' = i - left
                    ELSE UNCHANGED <<bstart, blen>>
                 /\ need' = [need EXCEPT ![s[left]] = @ + 1]
                 /\ missing' = IF need[s[left]] + 1 > 0 THEN missing + 1 ELSE missing
                 /\ left' = left + 1
                 /\ UNCHANGED <<s, t, i, pc>>

Done == (pc = "stop" \/ (pc = "grow" /\ i > Len(s))) /\ UNCHANGED vars

Next == Grow \/ Shrink \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Grow \/ Shrink)

-----------------------------------------------------------------------------
TypeOK ==
    /\ s \in Ss /\ t \in Ts
    /\ i \in 1..(MaxS + 1)
    /\ left \in 1..(MaxS + 2)
    /\ pc \in {"grow", "shrink", "stop"}

\* need = what t still lacks of the window s[left..i-1]; missing = the positive part, summed
NeedIsLack == pc # "stop" =>
    need = [c \in Alpha |-> Count(t, c) - Count(SubSeq(s, left, i - 1), c)]
MissingIsLack == pc # "stop" =>
    missing = (Max2(need[1], 0) + Max2(need[2], 0))

\* between rounds the window no longer covers t unless it is the recorded minimum
WindowSound == pc = "grow" /\ left <= i - 1 => ~Covers(s, t, left, i - 1)

\* the recorded window is a covering window, or nothing has been recorded
RecordedCovers == blen <= Len(s) => Covers(s, t, bstart, bstart + blen - 1)

FinalCorrect == (pc = "stop" \/ (pc = "grow" /\ i > Len(s))) =>
    IF Windows(s, t) = {}
    THEN blen > Len(s)
    ELSE LET w == Oracle(s, t) IN bstart = w[1] /\ blen = w[2] - w[1] + 1

Terminates == <>(pc = "stop" \/ (pc = "grow" /\ i > Len(s)))
=============================================================================
