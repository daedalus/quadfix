------------------------------ MODULE Majority ------------------------------
(***************************************************************************)
(* majority_boyer (Boyer-Moore vote) from library.toml as a state machine, *)
(* checked against the `majority_vote` specification on every input of    *)
(* length <= MaxLen over Vals.                                             *)
(*                                                                         *)
(*   def majority_boyer(a):                                                *)
(*       candidate = None; count = 0                                       *)
(*       for x in a:                                                       *)
(*           if count == 0: candidate = x; count = 1                       *)
(*           elif x == candidate: count += 1                               *)
(*           else: count -= 1                                              *)
(*       return candidate if sum(1 for x in a if x == candidate)           *)
(*                             > len(a) // 2 else None                     *)
(*                                                                         *)
(* None is -1 (Vals are >= 0). Pass 2 (the sum) is a second loop.          *)
(*                                                                         *)
(* FirstOnly = FALSE is majority_boyer.                                    *)
(* FirstOnly = TRUE  is majority_first_decoy (a[0] if a else None):       *)
(* no vote and no check (Majority_decoy.cfg).                              *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS Vals, MaxLen, FirstOnly

None == -1
Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

Count(s, lo, hi, v) == Cardinality({ p \in lo..hi : s[p] = v })

\* oracle_majority_vote: the value occurring more than len(a) // 2 times.
Oracle(a) ==
    IF \E v \in Vals : Count(a, 1, Len(a), v) > Len(a) \div 2
    THEN CHOOSE v \in Vals : Count(a, 1, Len(a), v) > Len(a) \div 2
    ELSE None

VARIABLES a, i, candidate, count, hits, result, pc
vars == <<a, i, candidate, count, hits, result, pc>>

Init ==
    /\ a \in Inputs
    /\ i = 1
    /\ candidate = None
    /\ count = 0
    /\ hits = 0
    /\ result = None
    /\ pc = IF FirstOnly THEN "first" ELSE "vote"

\* The decoy: a[0] if a else None.
First ==
    /\ pc = "first"
    /\ result' = IF Len(a) = 0 THEN None ELSE a[1]
    /\ pc' = "done"
    /\ UNCHANGED <<a, i, candidate, count, hits>>

\* Pass 1: one vote.
Vote ==
    /\ pc = "vote"
    /\ IF i <= Len(a)
       THEN /\ IF count = 0
               THEN candidate' = a[i] /\ count' = 1
               ELSE /\ count' = IF a[i] = candidate THEN count + 1 ELSE count - 1
                    /\ UNCHANGED candidate
            /\ i' = i + 1
            /\ UNCHANGED pc
       ELSE /\ i' = 1
            /\ pc' = "check"
            /\ UNCHANGED <<candidate, count>>
    /\ UNCHANGED <<a, hits, result>>

\* Pass 2: count the candidate, then decide.
Check ==
    /\ pc = "check"
    /\ IF i <= Len(a)
       THEN /\ hits' = IF a[i] = candidate THEN hits + 1 ELSE hits
            /\ i' = i + 1
            /\ UNCHANGED <<result, pc>>
       ELSE /\ result' = IF hits > Len(a) \div 2 THEN candidate ELSE None
            /\ pc' = "done"
            /\ UNCHANGED <<i, hits>>
    /\ UNCHANGED <<a, candidate, count>>

Done == pc = "done" /\ UNCHANGED vars

Next == First \/ Vote \/ Check \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(First \/ Vote \/ Check)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ i \in 1..(MaxLen + 1)
    /\ candidate \in Vals \cup {None}
    /\ count \in 0..MaxLen
    /\ hits \in 0..MaxLen
    /\ result \in Vals \cup {None}
    /\ pc \in {"first", "vote", "check", "done"}

FinalCorrect == pc = "done" => result = Oracle(a)

\* The vote invariant: the scanned prefix splits into pairs of distinct values
\* plus `count` copies of the candidate. Hence any other value fills at most
\* half of the rest, and a majority of the prefix is the candidate.
VoteInvariant ==
    pc = "vote" =>
        LET seen == i - 1 IN
        /\ count <= seen
        /\ (count > 0 => candidate \in Vals)
        /\ \A v \in Vals :
              v # candidate \/ count = 0 => 2 * Count(a, 1, seen, v) <= seen - count
        /\ (count > 0 => 2 * Count(a, 1, seen, candidate) <= seen + count)

\* After pass 1, a majority (if any) is the candidate.
CandidateIsMajority ==
    pc = "check" => (Oracle(a) # None => candidate = Oracle(a))

\* Pass 2 counts the candidate in the prefix scanned so far.
HitsCount == pc = "check" => hits = Count(a, 1, i - 1, candidate)

Terminates == <>(pc = "done")
=============================================================================
