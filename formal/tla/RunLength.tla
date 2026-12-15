----------------------------- MODULE RunLength -------------------------------
(***************************************************************************)
(* rle_onepass from library.toml as a state machine, checked against the    *)
(* run_length_encode specification (the run oracle below) for every list    *)
(* over 0..2 of length <= MaxLen.                                           *)
(*                                                                         *)
(*   i = 0; out = []; cur = <<>> (no open run)                                           *)
(*   while i < n:                                                          *)
(*       x = a[i]                                                          *)
(*       if cur is a run and cur.value == x: cur.count += 1               *)
(*       else: flush cur into out; cur = [1, x]                            *)
(*       i += 1                                                            *)
(*   flush cur                                                             *)
(*                                                                         *)
(* DropLast = 1 is rle_drop_last_decoy (the final run is never flushed).   *)
(* TLC should report a violation (RunLength_decoy.cfg): a = <<0>> gives    *)
(* <<>> instead of <<<<1, 0>>>>.                                            *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, DropLast

VARIABLES a, n, i, cur, out, pc
vars == <<a, n, i, cur, out, pc>>

\* the runs of the first m elements: <<<<run length, value>>, ...>>
RECURSIVE RLE(_, _)
RLE(seq, m) ==
    IF m = 0
    THEN <<>>
    ELSE LET run == CHOOSE k \in 1..m :
                         /\ \A j \in m - k + 1..m - 1 : seq[j] = seq[m]
                         /\ (k = m \/ seq[m - k] /= seq[m])
         IN RLE(seq, m - run) \o <<<<run, seq[m]>>>>

Init ==
    /\ n \in 0..MaxLen
    /\ a \in [1..n -> 0..2]
    /\ i = 0
    /\ cur = <<>>
    /\ out = <<>>
    /\ pc = "loop"

\* one element: grow the open run or flush it and start a new one
Step ==
    /\ pc = "loop"
    /\ i < n
    /\ IF cur /= <<>> /\ cur[2] = a[i + 1]
       THEN /\ cur' = <<cur[1] + 1, cur[2]>>
            /\ out' = out
       ELSE /\ out' = IF cur = <<>> THEN out ELSE out \o <<cur>>
            /\ cur' = <<1, a[i + 1]>>
    /\ i' = i + 1
    /\ UNCHANGED <<a, n, pc>>

\* past the end: flush the open run (the decoy drops it) and stop
Finish ==
    /\ pc = "loop"
    /\ i = n
    /\ out' = IF DropLast = 1 \/ cur = <<>> THEN out ELSE out \o <<cur>>
    /\ pc' = "done"
    /\ UNCHANGED <<a, n, i, cur>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Finish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step \/ Finish)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxLen
    /\ a \in [1..n -> 0..2]
    /\ i \in 0..n
    /\ cur \in {<<>>} \cup {<<c, v>> : c \in 1..MaxLen + 1, v \in 0..2}
    /\ pc \in {"loop", "done"}

\* the flushed runs plus the open one are exactly the runs of the prefix read
\* so far: the invariant that makes the final flush necessary
PrefixRuns ==
    IF pc = "done"
    THEN out = RLE(a, n)
    ELSE out \o (IF cur = <<>> THEN <<>> ELSE <<cur>>) = RLE(a, i)

\* Same result as the oracle.
FinalCorrect == pc = "done" => out = RLE(a, n)

Terminates == <>(pc = "done")
=============================================================================
