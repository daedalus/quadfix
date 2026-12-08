---------------------------- MODULE MergeIntervals ----------------------------
(***************************************************************************)
(* intervals_sort_scan from library.toml as a state machine, checked       *)
(* against the `merge_intervals` specification on every list of <= MaxLen  *)
(* closed intervals [s, e] with 0 <= s <= e <= MaxV.                       *)
(*                                                                         *)
(*   for start, end in sorted(iv):                                         *)
(*       if out and start <= out[-1][1]:                                   *)
(*           if end > out[-1][1]: out[-1][1] = end                         *)
(*       else: out.append([start, end])                                    *)
(*                                                                         *)
(* `sorted` is modelled as any ordering by (start, end), the order Python  *)
(* returns. The spec is stated by properties that fix the answer: the      *)
(* output is ordered and pairwise disjoint, every input lies inside one    *)
(* output interval, and every output interval is covered, point by point,  *)
(* by the inputs (points are doubled so the gaps between integers count).  *)
(*                                                                         *)
(* Variant "ok" is intervals_sort_scan. "open" is intervals_open_decoy     *)
(* (< for <=, MergeIntervals_decoy.cfg). "lastend" is                      *)
(* intervals_last_end_decoy (the end is overwritten, not maximised,        *)
(* MergeIntervals_lastend_decoy.cfg).                                      *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, MaxV, Variant

Ivs == { <<s, e>> \in (0..MaxV) \X (0..MaxV) : s <= e }

Inputs == UNION { [1..n -> Ivs] : n \in 0..MaxLen }

Le(x, y) == x[1] < y[1] \/ (x[1] = y[1] /\ x[2] <= y[2])

SortedOf(a) ==
    CHOOSE p \in [1..Len(a) -> 1..Len(a)] :
        /\ \A x, y \in 1..Len(a) : x # y => p[x] # p[y]
        /\ \A x \in 1..(Len(a) - 1) : Le(a[p[x]], a[p[x + 1]])

Max2(x, y) == IF x > y THEN x ELSE y

\* the three properties that fix the merged list of a set of closed intervals
Merged(iv, o) ==
    /\ \A x \in 1..(Len(o) - 1) : o[x][2] < o[x + 1][1]
    /\ \A j \in 1..Len(iv) : \E x \in 1..Len(o) : o[x][1] <= iv[j][1] /\ iv[j][2] <= o[x][2]
    /\ \A x \in 1..Len(o) : \A p2 \in (2 * o[x][1])..(2 * o[x][2]) :
           \E j \in 1..Len(iv) : 2 * iv[j][1] <= p2 /\ p2 <= 2 * iv[j][2]

VARIABLES a, s, i, out
vars == <<a, s, i, out>>

Init ==
    /\ a \in Inputs
    /\ LET p == SortedOf(a) IN s = [j \in 1..Len(a) |-> a[p[j]]]
    /\ i = 1
    /\ out = <<>>

Joins(st) == Len(out) > 0 /\ IF Variant = "open" THEN st < out[Len(out)][2]
                                                  ELSE st <= out[Len(out)][2]

Step ==
    /\ i <= Len(s)
    /\ LET st == s[i][1]  en == s[i][2]
       IN IF Joins(st)
          THEN LET top == out[Len(out)]
                   newEnd == IF Variant = "lastend" THEN en ELSE Max2(top[2], en)
               IN out' = [out EXCEPT ![Len(out)] = <<top[1], newEnd>>]
          ELSE out' = Append(out, <<st, en>>)
    /\ i' = i + 1
    /\ UNCHANGED <<a, s>>

Done == i > Len(s) /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ i \in 1..(MaxLen + 1)

\* after each interval the output is the merge of the prefix scanned so far
PrefixMerged == Merged(SubSeq(s, 1, i - 1), out)

FinalCorrect == i > Len(s) => Merged(a, out)

Terminates == <>(i > Len(s))
=============================================================================
