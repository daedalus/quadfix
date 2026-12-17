--------------------------- MODULE MaxPointsOnLine --------------------------
(***************************************************************************)
(* The anchor scan of maxpts_slopes (its duplicate rule), checked against  *)
(* the points-on-a-line oracle for every point sequence of length <= MaxPts*)
(* over the grid Xs x Ys.                                                  *)
(* SkipDistinct = TRUE is maxpts_no_overlap_decoy's cousin: a pair of      *)
(* equal points is treated as a line through every point (TLC should       *)
(* report a violation of NoOvercount).                                     *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS Xs, Ys, MaxPts, SkipDistinct

Points == Xs \X Ys

Inputs == UNION {[1..k -> Points] : k \in 0..MaxPts}

VARIABLES pts, i, j, best, pc
vars == <<pts, i, j, best, pc>>

Init ==
    /\ pts \in Inputs
    /\ i = 1
    /\ j = 2
    /\ best = IF Len(pts) = 0 THEN 0 ELSE 1
    /\ pc = IF Len(pts) < 2 THEN "done" ELSE "scan"

\* how many positions lie on the line through positions a and b (or on any
\* line through them when they are equal)
Count(seq, p) == Cardinality({k \in 1..Len(seq) : seq[k] = p})

OnLine(seq, a, b) ==
    LET x1 == seq[a][1] y1 == seq[a][2] x2 == seq[b][1] y2 == seq[b][2]
    IN {k \in 1..Len(seq) : (x2 - x1) * (seq[k][2] - y1) = (y2 - y1) * (seq[k][1] - x1)}

\* skip = TRUE counts an equal pair as a line through every point (the decoy);
\* the oracle always uses the correct rule
Score(seq, a, b, skip) ==
    IF seq[a] = seq[b]
    THEN IF skip THEN Len(seq) ELSE Count(seq, seq[a])
    ELSE Cardinality(OnLine(seq, a, b))

\* one pair per step
Step ==
    /\ pc = "scan"
    /\ i < Len(pts)
    /\ j <= Len(pts)
    /\ best' = IF Score(pts, i, j, SkipDistinct) > best THEN Score(pts, i, j, SkipDistinct) ELSE best
    /\ j' = IF j < Len(pts) THEN j + 1 ELSE i + 2
    /\ i' = IF j < Len(pts) THEN i ELSE i + 1
    /\ pc' = IF i' < Len(pts) THEN "scan" ELSE "done"
    /\ UNCHANGED <<pts>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ pts \in Inputs
    /\ 0 <= best /\ best <= Len(pts)
    /\ pc \in {"scan", "done"}

Max(S) == CHOOSE m \in S : \A x \in S : x <= m

Oracle(seq) ==
    IF Len(seq) = 0 THEN 0
    ELSE Max(
        {Score(seq, ab[1], ab[2], FALSE) : ab \in {t \in (1..Len(seq)) \X (1..Len(seq)) : t[1] < t[2]}}
            \cup {Count(seq, seq[a]) : a \in 1..Len(seq)})

\* the running best never exceeds the answer: every score it maxed is one line
NoOvercount == best <= Oracle(pts)

FinalCorrect == pc = "done" => best = Oracle(pts)

Terminates == <>(pc = "done")
=============================================================================
