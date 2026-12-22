------------------------------ MODULE VanEck ------------------------------
(***************************************************************************)
(* vaneck_last from library.toml as a state machine, checked against the    *)
(* `van_eck` specification on the first n terms for every n <= MaxN.        *)
(* `last[v]` is the 0-based index of v's latest occurrence, -1 if absent.   *)
(*                                                                          *)
(*   seq = [0]                                                              *)
(*   while len(seq) < n:                                                    *)
(*       i = len(seq) - 1                                                   *)
(*       x = seq[i]                                                         *)
(*       j = last.get(x, -1)                                                 *)
(*       last[x] = i                                                        *)
(*       seq.append(i - j if j >= 0 else 0)                                  *)
(*                                                                          *)
(* First = TRUE keeps the first occurrence instead (vaneck_first_decoy):    *)
(* n = 5 gives <<0, 0, 1, 0, 3>>, not <<0, 0, 1, 0, 2>> (VanEck_decoy.cfg).  *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxN, First

Inputs == 0..MaxN

VARIABLES n, seq, last, out, pc
vars == <<n, seq, last, out, pc>>

Init ==
    /\ n \in Inputs
    /\ seq = IF n = 0 THEN <<>> ELSE <<0>>
    /\ last = [v \in 0..MaxN |-> -1]
    /\ out = <<>>
    /\ pc = "step"

\* the previous occurrence of the last term, scanning back from one before it
RECURSIVE LastOcc(_, _, _)
LastOcc(s, i, j) == IF j < 1 THEN 0
                    ELSE IF s[j] = s[i] THEN j
                    ELSE LastOcc(s, i, j - 1)

\* one more term: 0 after the empty sequence, else the gap (0 if the value is new)
RECURSIVE Extend(_)
Extend(s) == IF Len(s) = 0
             THEN <<0>>
             ELSE LET i == Len(s)
                      j == LastOcc(s, i, i - 1)
                  IN Append(s, IF j = 0 THEN 0 ELSE i - j)

RECURSIVE Build(_, _)
Build(s, m) == IF Len(s) >= m THEN s ELSE Build(Extend(s), m)

\* the definitional oracle: the backward scan, from the sequence built so far
Oracle(k) == IF k = 0 THEN <<>> ELSE Build(<<0>>, k)

Step ==
    /\ pc = "step" /\ Len(seq) < n
    /\ LET i == Len(seq) - 1
           x == seq[i + 1]
           j == last[x]
       IN /\ seq' = Append(seq, IF j >= 0 THEN i - j ELSE 0)
          /\ last' = [last EXCEPT ![x] = IF First /\ j >= 0 THEN j ELSE i]
    /\ UNCHANGED <<n, out, pc>>

Finish ==
    /\ pc = "step" /\ Len(seq) >= n
    /\ out' = seq
    /\ pc' = "done"
    /\ UNCHANGED <<n, seq, last>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Finish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step \/ Finish)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in Inputs
    /\ seq \in Seq(0..MaxN)
    /\ last \in [0..MaxN -> -1..MaxN]
    /\ out \in Seq(0..MaxN)
    /\ pc \in {"step", "done"}

\* at the top of each step last holds each value's latest index below the
\* last term (or -1), never an earlier one: the last term is recorded by Step
LastCorrect == \A v \in 0..MaxN :
    /\ last[v] >= -1
    /\ (last[v] >= 0 => last[v] <= Len(seq) - 2 /\ seq[last[v] + 1] = v)
    /\ \A k \in last[v] + 1..Len(seq) - 2 : seq[k + 1] # v

\* the terms written so far are the oracle's
PrefixCorrect == Len(seq) <= n /\ seq = [r \in 1..Len(seq) |-> Oracle(n)[r]]

FinalCorrect == pc = "done" => out = Oracle(n)

Terminates == <>(pc = "done")
=============================================================================
