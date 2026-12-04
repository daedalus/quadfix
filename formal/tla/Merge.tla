-------------------------------- MODULE Merge --------------------------------
(***************************************************************************)
(* merge_two from library.toml as a state machine, checked against the     *)
(* `merge_two_sorted_lists` specification on every pair of sorted inputs  *)
(* of length <= MaxLen over Vals.                                          *)
(*                                                                         *)
(*   def merge_two(a, b):                                                  *)
(*       out = []; i = j = 0                                               *)
(*       while i < len(a) and j < len(b):                                  *)
(*           if a[i] <= b[j]: out.append(a[i]); i += 1                     *)
(*           else:            out.append(b[j]); j += 1                     *)
(*       out.extend(a[i:])                     # missing in the decoy      *)
(*       out.extend(b[j:])                                                 *)
(*       return out                                                        *)
(*                                                                         *)
(* Indices are 1-based. Ints are indistinguishable when equal, so the      *)
(* oracle sorted(a + b) is "out is sorted and a permutation of a \o b".   *)
(*                                                                         *)
(* TailA = TRUE  is merge_two.                                             *)
(* TailA = FALSE is merge_b_tail_decoy (Merge_decoy.cfg).                  *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS Vals, MaxLen, TailA

Sorted(s) == \A p \in 1..(Len(s) - 1) : s[p] <= s[p+1]
SortedInputs ==
    { s \in UNION { [1..n -> Vals] : n \in 0..MaxLen } : Sorted(s) }

Count(s, v) == Cardinality({ p \in 1..Len(s) : s[p] = v })
SameBag(s, t) == \A v \in Vals : Count(s, v) = Count(t, v)

\* oracle_merge_two_sorted_lists: sorted(a + b).
IsOracle(s, a, b) == Len(s) = Len(a) + Len(b) /\ Sorted(s) /\ SameBag(s, a \o b)

VARIABLES a, b, i, j, out, pc
vars == <<a, b, i, j, out, pc>>

Init ==
    /\ a \in SortedInputs
    /\ b \in SortedInputs
    /\ i = 1
    /\ j = 1
    /\ out = << >>
    /\ pc = "loop"

\* One iteration of the while loop, or its exit.
Loop ==
    /\ pc = "loop"
    /\ IF i <= Len(a) /\ j <= Len(b)
       THEN /\ IF a[i] <= b[j]
               THEN out' = Append(out, a[i]) /\ i' = i + 1 /\ UNCHANGED j
               ELSE out' = Append(out, b[j]) /\ j' = j + 1 /\ UNCHANGED i
            /\ UNCHANGED pc
       ELSE /\ pc' = "tails"
            /\ UNCHANGED <<i, j, out>>
    /\ UNCHANGED <<a, b>>

\* out.extend(a[i:]); out.extend(b[j:])
Tails ==
    /\ pc = "tails"
    /\ out' = out \o (IF TailA THEN SubSeq(a, i, Len(a)) ELSE << >>)
                  \o SubSeq(b, j, Len(b))
    /\ pc' = "done"
    /\ UNCHANGED <<a, b, i, j>>

Done == pc = "done" /\ UNCHANGED vars

Next == Loop \/ Tails \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Loop \/ Tails)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in SortedInputs
    /\ b \in SortedInputs
    /\ i \in 1..(MaxLen + 1)
    /\ j \in 1..(MaxLen + 1)
    /\ out \in Seq(Vals)
    /\ pc \in {"loop", "tails", "done"}

FinalCorrect == pc = "done" => IsOracle(out, a, b)

\* While merging, out is the merge of the consumed prefixes, and nothing left
\* in either input is smaller than what was emitted.
PrefixCorrect ==
    pc # "done" =>
        /\ IsOracle(out, SubSeq(a, 1, i - 1), SubSeq(b, 1, j - 1))
        /\ \A p \in 1..Len(out) :
              /\ \A q \in i..Len(a) : out[p] <= a[q]
              /\ \A q \in j..Len(b) : out[p] <= b[q]

\* One element per loop step: Len(a) + Len(b) iterations at most.
Linear == Len(out) = (i - 1) + (j - 1) \/ pc = "done"

Terminates == <>(pc = "done")
=============================================================================
