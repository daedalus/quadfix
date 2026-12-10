---------------------------- MODULE FirstPositions --------------------------
(***************************************************************************)
(* first_positions_dict from library.toml (exact int/str path) as a state  *)
(* machine, checked against the `first_positions` specification on every  *)
(* list of length <= MaxLen over Vals and every query list of length       *)
(* <= MaxQ over Queries. Positions are 1-based, 0 for absent (Python: the  *)
(* index, or -1). The size cutoff (24 items and queries) is the reference  *)
(* loop and is not modelled.                                               *)
(*                                                                         *)
(*   first = dict(zip(reversed(a), range(len(a) - 1, -1, -1)))             *)
(*   return [first.get(q, -1) for q in queries]                            *)
(*                                                                         *)
(* The dict is filled last position first, so the first position is       *)
(* written last. Decoy = TRUE is first_positions_last_decoy: filled first  *)
(* position first, the last one wins (FirstPositions_decoy.cfg).           *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxLen, MaxQ, Decoy

Vals == 0..2
Queries == 0..3

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }
QueryLists == UNION { [1..n -> Queries] : n \in 0..MaxQ }

\* oracle_first_positions: smallest position holding q, 0 if none
First(a, q) == IF \E p \in 1..Len(a) : a[p] = q
               THEN CHOOSE p \in 1..Len(a) : a[p] = q /\ \A r \in 1..(p - 1) : a[r] # q
               ELSE 0

Oracle(a, qs) == [k \in 1..Len(qs) |-> First(a, qs[k])]

VARIABLES a, qs, i, first, out
vars == <<a, qs, i, first, out>>

\* the replacement walks a from the end (i counts down to 0), the decoy from the start
Start(s) == IF Decoy THEN 1 ELSE Len(s)
Walked(s, k) == IF Decoy THEN k > Len(s) ELSE k = 0

Init ==
    /\ a \in Inputs
    /\ qs \in QueryLists
    /\ i = Start(a)
    /\ first = [v \in Queries |-> 0]
    /\ out = <<>>

\* dict construction: each pair overwrites, so the position written last wins
Record ==
    /\ ~Walked(a, i)
    /\ first' = [first EXCEPT ![a[i]] = i]
    /\ i' = IF Decoy THEN i + 1 ELSE i - 1
    /\ UNCHANGED <<a, qs, out>>

Answer ==
    /\ Walked(a, i)
    /\ Len(out) < Len(qs)
    /\ out' = Append(out, first[qs[Len(out) + 1]])
    /\ UNCHANGED <<a, qs, i, first>>

Finished == Walked(a, i) /\ Len(out) = Len(qs)

Done == Finished /\ UNCHANGED vars

Next == Record \/ Answer \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Record \/ Answer)

-----------------------------------------------------------------------------
TypeOK == a \in Inputs /\ qs \in QueryLists /\ i \in 0..(MaxLen + 1)

\* the table holds, for every item of the suffix walked so far, its first position there
TableFirst == ~Decoy => \A v \in Queries :
    first[v] = IF \E p \in (i + 1)..Len(a) : a[p] = v
               THEN CHOOSE p \in (i + 1)..Len(a) : a[p] = v /\ \A r \in (i + 1)..(p - 1) : a[r] # v
               ELSE 0

FinalCorrect == Finished => out = Oracle(a, qs)

Terminates == <>Finished
=============================================================================
