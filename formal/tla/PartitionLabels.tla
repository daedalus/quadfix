--------------------------- MODULE PartitionLabels --------------------------
(***************************************************************************)
(* partition_labels_last from library.toml as a state machine, checked     *)
(* against the `partition_labels` specification on every string of length  *)
(* <= MaxLen over Vals. Positions are 1-based.                             *)
(*                                                                         *)
(*   last = {c: i for i, c in enumerate(s)}                                *)
(*   for i, c in enumerate(s):                                             *)
(*       end = max(end, last[c])                                           *)
(*       if i == end: out.append(i - start + 1); start = i + 1             *)
(*                                                                         *)
(* Decoy = TRUE is partition_labels_first_decoy: the table keeps the first *)
(* position (PartitionLabels_decoy.cfg).                                   *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxLen, Decoy

Vals == 0..2

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

Chars(s, lo, hi) == { s[p] : p \in lo..hi }

\* oracle_partition_labels: a cut after c is allowed iff s[1..c] and s[c+1..n] share no character
Cuts(s) == { c \in 1..Len(s) : Chars(s, 1, c) \cap Chars(s, c + 1, Len(s)) = {} }

RECURSIVE Sum(_, _, _)
Sum(a, lo, hi) == IF lo > hi THEN 0 ELSE a[lo] + Sum(a, lo + 1, hi)

\* the pieces end where the running sums of their sizes land
Ends(out) == { Sum(out, 1, k) : k \in 1..Len(out) }

\* the table: last (or, for the decoy, first) position of each character
Table(s) == [c \in Vals |->
    IF \E p \in 1..Len(s) : s[p] = c
    THEN CHOOSE p \in 1..Len(s) :
            s[p] = c /\ \A r \in 1..Len(s) : s[r] = c => (IF Decoy THEN p <= r ELSE r <= p)
    ELSE 0]

VARIABLES s, i, start, end, out
vars == <<s, i, start, end, out>>

Init ==
    /\ s \in Inputs
    /\ i = 1
    /\ start = 1
    /\ end = 0
    /\ out = <<>>

Step ==
    /\ i <= Len(s)
    /\ LET e == IF Table(s)[s[i]] > end THEN Table(s)[s[i]] ELSE end
       IN /\ end' = e
          /\ IF i = e
             THEN out' = Append(out, i - start + 1) /\ start' = i + 1
             ELSE UNCHANGED <<out, start>>
    /\ i' = i + 1
    /\ UNCHANGED s

Done == i > Len(s) /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK == s \in Inputs /\ i \in 1..(MaxLen + 1) /\ start \in 1..(MaxLen + 1)

\* every piece closed so far ends at an allowed cut, and the pieces tile s[1..start-1]
ClosedAtCuts == ~Decoy => Ends(out) = Cuts(s) \cap 1..(start - 1)

FinalCorrect == i > Len(s) => Ends(out) = Cuts(s) /\ Sum(out, 1, Len(out)) = Len(s)

Terminates == <>(i > Len(s))
=============================================================================
