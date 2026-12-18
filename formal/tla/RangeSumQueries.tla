--------------------------- MODULE RangeSumQueries ---------------------------
(***************************************************************************)
(* rsq_prefix, prefix-table branch: bounds normalised as slice.indices     *)
(* does, one prefix table, one difference per query. Checked against       *)
(* sum(a[l:r]) under Python's slice rules, for every list of length        *)
(* <= MaxLen over Vals and every query list of length <= MaxQ over Bounds. *)
(* The slice branch the hybrid keeps for small work is the definition.     *)
(* Raw = TRUE is the decoy that indexes the table with the raw bounds,     *)
(* Python's negative indexing included (TLC should report a violation of   *)
(* FinalCorrect).                                                          *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, MaxQ, Raw

\* negative items and bounds: the cfg grammar has no negative literals
Vals == {-1, 0, 2}
Bounds == {-4, -1, 0, 1, 2, 4}

Inputs == UNION {[1..m -> Vals] : m \in 0..MaxLen}
Queries == UNION {[1..m -> Bounds \X Bounds] : m \in 0..MaxQ}

Max(x, y) == IF x >= y THEN x ELSE y
Min(x, y) == IF x <= y THEN x ELSE y

\* slice(b, ...).indices(n) for one bound, step 1
Norm(b, n) == IF b < 0 THEN Max(0, b + n) ELSE Min(b, n)

RECURSIVE SumRange(_, _, _)
SumRange(a, lo, hi) == IF lo >= hi THEN 0 ELSE a[lo + 1] + SumRange(a, lo + 1, hi)

Oracle(a, q) ==
    [k \in 1..Len(q) |-> SumRange(a, Norm(q[k][1], Len(a)), Norm(q[k][2], Len(a)))]

\* Python indexing of the n + 1 entry table: -1 is the last; out of range is None
Missing == -100
At(t, b) == IF b >= 0 /\ b < Len(t) THEN t[b + 1]
            ELSE IF b < 0 /\ b >= -Len(t) THEN t[Len(t) + b + 1]
            ELSE Missing

VARIABLES a, q, i, prefix, out, pc
vars == <<a, q, i, prefix, out, pc>>

Init ==
    /\ a \in Inputs
    /\ q \in Queries
    /\ i = 0
    /\ prefix = <<0>>
    /\ out = <<>>
    /\ pc = "build"

\* prefix[i + 1] = sum(a[:i])
Build ==
    /\ pc = "build"
    /\ IF i < Len(a)
       THEN /\ prefix' = Append(prefix, prefix[i + 1] + a[i + 1])
            /\ i' = i + 1
            /\ UNCHANGED pc
       ELSE /\ pc' = "answer"
            /\ i' = 0
            /\ UNCHANGED prefix
    /\ UNCHANGED <<a, q, out>>

Answer ==
    /\ pc = "answer"
    /\ IF i < Len(q)
       THEN LET lo == q[i + 1][1]
                hi == q[i + 1][2]
                start == Norm(lo, Len(a))
                stop == Norm(hi, Len(a))
                val == IF Raw
                       THEN IF At(prefix, hi) = Missing \/ At(prefix, lo) = Missing
                            THEN Missing ELSE At(prefix, hi) - At(prefix, lo)
                       ELSE IF stop > start THEN prefix[stop + 1] - prefix[start + 1] ELSE 0
            IN /\ out' = Append(out, val)
               /\ i' = i + 1
               /\ UNCHANGED pc
       ELSE /\ pc' = "done"
            /\ UNCHANGED <<out, i>>
    /\ UNCHANGED <<a, q, prefix>>

Done == pc = "done" /\ UNCHANGED vars

Next == Build \/ Answer \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Build \/ Answer)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ q \in Queries
    /\ i \in 0..Max(MaxLen, MaxQ)
    /\ pc \in {"build", "answer", "done"}

\* every table entry is the sum of the prefix it stands for
PrefixCorrect == \A k \in 1..Len(prefix) : prefix[k] = SumRange(a, 0, k - 1)

\* the answers so far are the oracle's
AnswersCorrect == \A k \in 1..Len(out) : out[k] = Oracle(a, q)[k]

FinalCorrect == pc = "done" => out = Oracle(a, q)

Terminates == <>(pc = "done")
=============================================================================
