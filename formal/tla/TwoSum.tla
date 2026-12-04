------------------------------- MODULE TwoSum -------------------------------
(***************************************************************************)
(* two_sum_guarded (int path) from library.py as a state machine, checked  *)
(* against the `two_sum` specification (oracle_two_sum) on every input of  *)
(* length <= MaxLen over Vals and every target in Targets.                 *)
(*                                                                         *)
(*   last = {}                                                             *)
(*   for j, x in enumerate(nums): last[x] = j                              *)
(*   for i, x in enumerate(nums):                                          *)
(*       if last.get(target - x, -1) > i:                                  *)
(*           return i, nums.index(target - x, i + 1)                       *)
(*   return None                                                           *)
(*                                                                         *)
(* OnePass = TRUE is two_sum_onepass_decoy (seen[x] = j after the lookup): *)
(* it returns the pair with the smallest j. TLC should report a            *)
(* counterexample for it (TwoSum_decoy.cfg).                               *)
(*                                                                         *)
(* 1-based indices; "absent" is 0 and None is <<0, 0>>.                    *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Vals, Targets, MaxLen, OnePass

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }
None == <<0, 0>>

\* oracle_two_sum: the lexicographically first pair i < j with a[i] + a[j] = t.
Pairs(a, t) == { p \in (1..Len(a)) \X (1..Len(a)) : p[1] < p[2] /\ a[p[1]] + a[p[2]] = t }
Oracle(a, t) ==
    IF Pairs(a, t) = {} THEN None
    ELSE CHOOSE p \in Pairs(a, t) :
            \A q \in Pairs(a, t) : p[1] < q[1] \/ (p[1] = q[1] /\ p[2] <= q[2])

VARIABLES a, t, i, last, result, pc
vars == <<a, t, i, last, result, pc>>

Get(v) == IF v \in Vals THEN last[v] ELSE 0
\* nums.index(v, i + 1), 1-based
FirstAfter(p, v) == CHOOSE j \in (p+1)..Len(a) : a[j] = v /\ \A m \in (p+1)..(j-1) : a[m] # v

Init ==
    /\ a \in Inputs
    /\ t \in Targets
    /\ i = 1
    /\ last = [v \in Vals |-> 0]
    /\ result = None
    /\ pc = IF OnePass THEN "one" ELSE "build"

\* First pass: last[x] = j.
Build ==
    /\ pc = "build"
    /\ IF i > Len(a)
       THEN pc' = "scan" /\ i' = 1 /\ UNCHANGED last
       ELSE last' = [last EXCEPT ![a[i]] = i] /\ i' = i + 1 /\ UNCHANGED pc
    /\ UNCHANGED <<a, t, result>>

\* Second pass: the first i whose complement occurs after it.
Scan ==
    /\ pc = "scan"
    /\ IF i > Len(a)
       THEN pc' = "done" /\ UNCHANGED <<i, result>>
       ELSE IF Get(t - a[i]) > i
            THEN result' = <<i, FirstAfter(i, t - a[i])>> /\ pc' = "done" /\ UNCHANGED i
            ELSE i' = i + 1 /\ UNCHANGED <<result, pc>>
    /\ UNCHANGED <<a, t, last>>

\* The decoy: one pass, look up the complement among earlier elements.
One ==
    /\ pc = "one"
    /\ IF i > Len(a)
       THEN pc' = "done" /\ UNCHANGED <<i, last, result>>
       ELSE IF Get(t - a[i]) > 0
            THEN result' = <<Get(t - a[i]), i>> /\ pc' = "done" /\ UNCHANGED <<i, last>>
            ELSE /\ last' = [last EXCEPT ![a[i]] = i]
                 /\ i' = i + 1
                 /\ UNCHANGED <<result, pc>>
    /\ UNCHANGED <<a, t>>

Done == pc = "done" /\ UNCHANGED vars

Next == Build \/ Scan \/ One \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Build \/ Scan \/ One)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ i \in 1..(MaxLen + 1)
    /\ last \in [Vals -> 0..MaxLen]
    /\ pc \in {"build", "scan", "one", "done"}

\* After the first pass last[v] is the last index of v (0 if absent).
LastCorrect ==
    pc = "scan" =>
        \A v \in Vals : last[v] = IF \E j \in 1..Len(a) : a[j] = v
                                  THEN CHOOSE j \in 1..Len(a) : a[j] = v /\ \A m \in (j+1)..Len(a) : a[m] # v
                                  ELSE 0

\* No pair starts before the scan position.
ScanInv == pc = "scan" => \A p \in Pairs(a, t) : p[1] >= i

FinalCorrect == pc = "done" => result = Oracle(a, t)

\* Linear: each pass advances i by one per step.
Bounded == i <= Len(a) + 1

Terminates == <>(pc = "done")
=============================================================================
