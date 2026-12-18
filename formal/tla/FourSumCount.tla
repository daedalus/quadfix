----------------------------- MODULE FourSumCount -----------------------------
(***************************************************************************)
(* foursum_pairs: a table counting the (a, b) pair sums, then each (c, d)  *)
(* pair adds the count of the sum that cancels it. Checked against every   *)
(* quadruple for four lists of length <= MaxLen over Vals.                 *)
(* Distinct = TRUE is the decoy that keeps a set of pair sums, so equal    *)
(* sums count once (TLC should report a violation of FinalCorrect).        *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, Distinct

\* negative items: the cfg grammar has no negative literals
Vals == {-1, 0, 1}
Lists == UNION {[1..m -> Vals] : m \in 0..MaxLen}
Sums == -2..2

Pairs(x, y) == (1..Len(x)) \X (1..Len(y))

Oracle(a, b, c, d) ==
    Cardinality({q \in Pairs(a, b) \X Pairs(c, d) :
        a[q[1][1]] + b[q[1][2]] + c[q[2][1]] + d[q[2][2]] = 0})

\* pairs are visited row by row: (i, j) before (i, j + 1) before (i + 1, 1)
Before(p, i, j) == p[1] < i \/ (p[1] = i /\ p[2] < j)

VARIABLES a, b, c, d, i, j, sums, count, pc
vars == <<a, b, c, d, i, j, sums, count, pc>>

Init ==
    /\ a \in Lists /\ b \in Lists /\ c \in Lists /\ d \in Lists
    /\ i = 1
    /\ j = 1
    /\ sums = [s \in Sums |-> 0]
    /\ count = 0
    /\ pc = "build"

\* one (a, b) pair into the table (the decoy: a set, so 0 or 1)
Build ==
    /\ pc = "build"
    /\ IF i > Len(a) \/ Len(b) = 0
       THEN /\ pc' = "probe" /\ i' = 1 /\ j' = 1 /\ UNCHANGED sums
       ELSE /\ LET s == a[i] + b[j]
               IN sums' = [sums EXCEPT ![s] = IF Distinct THEN 1 ELSE @ + 1]
            /\ IF j < Len(b) THEN j' = j + 1 /\ UNCHANGED i
               ELSE i' = i + 1 /\ j' = 1
            /\ UNCHANGED pc
    /\ UNCHANGED <<a, b, c, d, count>>

\* one (c, d) pair looks up the sum that cancels it
Probe ==
    /\ pc = "probe"
    /\ IF i > Len(c) \/ Len(d) = 0
       THEN /\ pc' = "done" /\ UNCHANGED <<i, j, count>>
       ELSE /\ count' = count + sums[-(c[i] + d[j])]
            /\ IF j < Len(d) THEN j' = j + 1 /\ UNCHANGED i
               ELSE i' = i + 1 /\ j' = 1
            /\ UNCHANGED pc
    /\ UNCHANGED <<a, b, c, d, sums>>

Done == pc = "done" /\ UNCHANGED vars

Next == Build \/ Probe \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Build \/ Probe)

-----------------------------------------------------------------------------
TypeOK ==
    /\ i \in 1..MaxLen + 1
    /\ j \in 1..MaxLen
    /\ count \in 0..MaxLen * MaxLen * MaxLen * MaxLen
    /\ pc \in {"build", "probe", "done"}

\* while building, sums[s] counts the visited (a, b) pairs summing to s;
\* afterwards it counts all of them
TableCorrect ==
    \A s \in Sums :
        sums[s] = Cardinality({p \in Pairs(a, b) :
                    (pc /= "build" \/ Before(p, i, j)) /\ a[p[1]] + b[p[2]] = s})

\* while probing, count is the number of zero quadruples whose (c, d) pair was visited
CountCorrect ==
    pc = "probe" =>
        count = Cardinality({q \in Pairs(a, b) \X Pairs(c, d) :
                    Before(q[2], i, j) /\ a[q[1][1]] + b[q[1][2]] + c[q[2][1]] + d[q[2][2]] = 0})

FinalCorrect == pc = "done" => count = Oracle(a, b, c, d)

Terminates == <>(pc = "done")
=============================================================================
