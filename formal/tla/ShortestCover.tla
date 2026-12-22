---------------------------- MODULE ShortestCover ----------------------------
(***************************************************************************)
(* cover_online from library.toml as a state machine, checked against the   *)
(* `shortest_cover_length` specification on every string of length <=       *)
(* MaxLen over Letters. One step is one prefix length i; its longest border *)
(* k is taken by definition (the failure loop is modelled in                *)
(* PrefixFunction).                                                         *)
(*                                                                          *)
(*       q = cover[k]                                                       *)
(*       if q == 0 or reach[q] < i - q:                                     *)
(*           q = i                                                          *)
(*       cover[i] = q                                                       *)
(*       reach[q] = i                                                       *)
(*                                                                          *)
(* Check = FALSE drops the reach test (cover_unchecked_decoy): "aba" gives  *)
(* 1, not 3 (ShortestCover_decoy.cfg).                                      *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Letters, MaxLen, Check

Inputs == UNION { [1..n -> Letters] : n \in 0..MaxLen }

Min(S) == CHOOSE x \in S : \A y \in S : x <= y
Max(S) == CHOOSE x \in S : \A y \in S : x >= y

\* the prefix of length c occurs at (0-based) offset o
Occurs(s, c, o) == \A p \in 1..c : s[o + p] = s[p]

\* the prefix of length c covers the prefix of length m
Covers(s, c, m) ==
    \A p \in 1..m : \E o \in 0..(m - c) : o < p /\ p <= o + c /\ Occurs(s, c, o)

Oracle(s, m) == IF m = 0 THEN 0 ELSE Min({c \in 1..m : Covers(s, c, m)})

Border(s, m) == Max({k \in 0..(m - 1) : Occurs(s, k, m - k)})

VARIABLES s, i, cover, reach, pc
vars == <<s, i, cover, reach, pc>>

Init ==
    /\ s \in Inputs
    /\ i = 1
    /\ cover = [m \in 0..Len(s) |-> 0]
    /\ reach = [m \in 0..Len(s) |-> 0]
    /\ pc = "scan"

Step ==
    /\ pc = "scan" /\ i <= Len(s)
    /\ LET b == cover[Border(s, i)]
           q == IF b = 0 \/ (Check /\ reach[b] < i - b) THEN i ELSE b
       IN /\ cover' = [cover EXCEPT ![i] = q]
          /\ reach' = [reach EXCEPT ![q] = i]
    /\ i' = i + 1
    /\ UNCHANGED <<s, pc>>

Finish ==
    /\ pc = "scan" /\ i > Len(s)
    /\ pc' = "done"
    /\ UNCHANGED <<s, i, cover, reach>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Finish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step \/ Finish)

-----------------------------------------------------------------------------
TypeOK ==
    /\ i \in 1..(Len(s) + 1)
    /\ cover \in [0..Len(s) -> 0..Len(s)]
    /\ reach \in [0..Len(s) -> 0..Len(s)]
    /\ pc \in {"scan", "done"}

\* every finished prefix has its shortest cover
PrefixesCorrect == \A m \in 0..(i - 1) : cover[m] = Oracle(s, m)

\* reach[q] is the longest finished prefix q covers, for each q that is a cover
ReachCorrect == \A q \in 1..(i - 1) :
    reach[q] # 0 => reach[q] = Max({m \in q..(i - 1) : Covers(s, q, m)})

FinalCorrect == pc = "done" => cover[Len(s)] = Oracle(s, Len(s))

Terminates == <>(pc = "done")
=============================================================================
