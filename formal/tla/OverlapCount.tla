----------------------------- MODULE OverlapCount -----------------------------
(***************************************************************************)
(* overlap_bisect from library.toml as a state machine, checked against    *)
(* the `overlap_count` specification on every list of at most MaxLen       *)
(* windows (start, width), start in Starts, width in 1..MaxWidth.          *)
(*                                                                         *)
(*   starts = sorted(s for s, _ in windows)                                *)
(*   ends = sorted(s + w for s, w in windows)                              *)
(*   return [bisect_left(starts, s + w) - bisect_right(ends, s) - 1        *)
(*           for s, w in windows]                                          *)
(*                                                                         *)
(* bisect_left(starts, e) counts starts < e; bisect_right(ends, s) counts  *)
(* ends <= s: the model counts those sets directly (bisect on a sorted     *)
(* list returns exactly that count). One step per window.                  *)
(* Touching = TRUE is overlap_touching_decoy: starts <= e minus ends < s   *)
(* (OverlapCount_decoy.cfg).                                               *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS Starts, MaxWidth, MaxLen, Touching

Inputs == UNION { [1..n -> Starts \X (1..MaxWidth)] : n \in 0..MaxLen }
S(w, k) == w[k][1]
E(w, k) == w[k][1] + w[k][2]

\* oracle_overlap_count: other windows sharing a point with window k.
Meets(w, k, m) == /\ S(w, k) < E(w, m) /\ S(w, m) < E(w, k)
Oracle(w, k) == Cardinality({ m \in 1..Len(w) : m # k /\ Meets(w, m, k) })

VARIABLES w, k, out
vars == <<w, k, out>>

Init == w \in Inputs /\ k = 1 /\ out = << >>

\* out.append(bisect_left(starts, e) - bisect_right(ends, s) - 1)
Step ==
    /\ k <= Len(w)
    /\ LET before == IF Touching
                     THEN Cardinality({ m \in 1..Len(w) : S(w, m) <= E(w, k) })
                     ELSE Cardinality({ m \in 1..Len(w) : S(w, m) < E(w, k) })
           ended == IF Touching
                    THEN Cardinality({ m \in 1..Len(w) : E(w, m) < S(w, k) })
                    ELSE Cardinality({ m \in 1..Len(w) : E(w, m) <= S(w, k) })
       IN out' = Append(out, before - ended - 1)
    /\ k' = k + 1
    /\ UNCHANGED w

Done == k > Len(w) /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK == w \in Inputs /\ k \in 1..(MaxLen + 1) /\ out \in Seq(Int)

\* A window that ended by my start also started before my end (widths >= 1),
\* so `ended` is a subset of `before` and the difference counts exactly the
\* windows that meet me, plus myself.
EndedInBefore ==
    \A a, b \in 1..Len(w) : E(w, b) <= S(w, a) => S(w, b) < E(w, a)

ResultCorrect == \A m \in 1..Len(out) : out[m] = Oracle(w, m)

FinalCorrect == k > Len(w) => Len(out) = Len(w) /\ ResultCorrect

Terminates == <>(k > Len(w))
=============================================================================
