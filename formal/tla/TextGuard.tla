------------------------------ MODULE TextGuard ------------------------------
(***************************************************************************)
(* quadfix's guard on a string argument (specs.widened_cases, analysis.    *)
(* queue_whole_edit) on suffix_array. The spec's cases are strings only;   *)
(* an original made of slices and `<` also works on a list, while the      *)
(* replacement calls ord() and raises there. Both are run on the cases     *)
(* mapped to lists (widened); a difference puts the replacement behind     *)
(*                                                                         *)
(*   if s.__class__ is str:                                                *)
(*       return _quadfix_f(s)           # the verified replacement         *)
(*   <original body>                                                       *)
(*                                                                         *)
(* Without a difference it replaces the whole body. What each side does on *)
(* a list is any outcome, one per input length: the widened cases reach    *)
(* every length here, so agreement on them is agreement on every list.     *)
(* Widened = FALSE is quadfix before the fix: strings were never mapped,   *)
(* so no difference was seen (TextGuard_decoy.cfg). 1-based indexes.       *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Vals, MaxLen, Widened

Seqs == UNION { [1..n -> Vals] : n \in 0..MaxLen }
Kinds == {"str", "list"}

\* suffix i of s is before suffix j: lexicographic, a proper prefix first
Before(s, i, j) ==
    \E k \in 0..(Len(s) - i + 1) :
        /\ \A m \in 0..(k - 1) : j + m <= Len(s) /\ s[i + m] = s[j + m]
        /\ \/ i + k = Len(s) + 1 /\ j + k <= Len(s)
           \/ i + k <= Len(s) /\ j + k <= Len(s) /\ s[i + k] < s[j + k]

\* an outcome: a returned array, or a raise (records: TLC compares like with like)
Ok(r) == [kind |-> "ok", val |-> r]
Raised == [kind |-> "raise", val |-> << >>]

Oracle(s) ==
    Ok(CHOOSE p \in [1..Len(s) -> 1..Len(s)] :
           \A x, y \in 1..Len(s) : x < y => Before(s, p[x], p[y]))

\* what a side does on a list of one length: raise, or answer as on the string
Outcomes == {"raise", "answer"}
OnList == [0..MaxLen -> Outcomes]

VARIABLES kind, s, slowList, fastList
vars == <<kind, s, slowList, fastList>>

Run(k, x, onList) ==
    IF k = "list" /\ onList[Len(x)] = "raise" THEN Raised ELSE Oracle(x)

Original(k, x) == Run(k, x, slowList)
Fast(k, x) == Run(k, x, fastList)

\* widened_difference: some case mapped to a list tells the two apart
Differs == Widened /\ \E x \in Seqs : Original("list", x) /= Fast("list", x)

Spliced(k, x) == IF Differs /\ k /= "str" THEN Original(k, x) ELSE Fast(k, x)

Init ==
    /\ kind \in Kinds
    /\ s \in Seqs
    /\ slowList \in OnList
    /\ fastList \in OnList

Next == UNCHANGED vars
Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------
TypeOK ==
    /\ kind \in Kinds
    /\ s \in Seqs
    /\ slowList \in OnList
    /\ fastList \in OnList

\* the rewritten function behaves as the original on strings and on lists
AgreesWithOriginal == Spliced(kind, s) = Original(kind, s)

\* the replacement runs on every string: the guard costs no verified input
FastOnText == kind = "str" => Spliced(kind, s) = Fast(kind, s)
=============================================================================
