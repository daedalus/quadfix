------------------------------ MODULE FloorGuard ------------------------------
(***************************************************************************)
(* quadfix's scalar floor guard (specs.scalar_floors, analysis.            *)
(* guarded_edits) on window_sum. A rewrite is verified on the spec's cases *)
(* only, k in 1..n+1; below the smallest verified k the user's original    *)
(* may raise, return [] or anything else. The spliced function must still  *)
(* agree with it there:                                                    *)
(*                                                                         *)
(*   if k.__class__ in (int, bool) and k >= <floor>:                       *)
(*       return _quadfix_f(a, k)        # the verified replacement         *)
(*   <original body>                                                       *)
(*                                                                         *)
(* Floor is derived like scalar_floors: the smallest k the cases verify.   *)
(* The replacement's value below the floor is unrelated to the original's  *)
(* ("fast"). Guarded = FALSE is quadfix before the fix (a whole splice).   *)
(* TLC should report a violation (FloorGuard_decoy.cfg). 1-based indexes.  *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Vals, MaxLen, Depth, Guarded

\* the smallest k checked: Depth values below 1, never verified (0, -1, ...)
MinK == 1 - Depth

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

RECURSIVE Sum(_)
Sum(s) == IF s = << >> THEN 0 ELSE Head(s) + Sum(Tail(s))

\* an outcome: a returned list, or a raise (records: TLC compares like with like)
Ok(s) == [kind |-> "ok", val |-> s]
Raised == [kind |-> "raise", val |-> << >>]

\* oracle_window_sum: sum of a[p..p+k-1] for every start p (k >= 1).
Oracle(a, k) == Ok([p \in 1..(Len(a) - k + 1) |-> Sum(SubSeq(a, p, p + k - 1))])

\* the spec's cases: k in 1..n+1, so no k below 1 is ever verified
Verified(a) == 1..(Len(a) + 1)
VerifiedKs == UNION { Verified(a) : a \in Inputs }

\* scalar_floors: the smallest verified k
Floor == CHOOSE f \in VerifiedKs : \A v \in VerifiedKs : f <= v

\* what an original may do below the floor: raise, return [], or another value
Below == {Raised, Ok(<< >>), Ok(<<7>>)}

\* the verified replacement: the oracle on its domain, unrelated below it
Fast(a, k) == IF k >= 1 THEN Oracle(a, k) ELSE [kind |-> "fast", val |-> << >>]

VARIABLES a, k, below
vars == <<a, k, below>>

Original(x, w) == IF w >= 1 THEN Oracle(x, w) ELSE below

Spliced(x, w) == IF Guarded /\ ~(w >= Floor) THEN Original(x, w) ELSE Fast(x, w)

Init ==
    /\ a \in Inputs
    /\ k \in MinK..(Len(a) + 1)
    /\ below \in Below

Next == UNCHANGED vars
Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ k \in MinK..(MaxLen + 1)
    /\ below \in Below

\* scalar_floors derives window_sum's floor as 1
FloorIsVerified == Floor = 1

\* the rewritten function behaves as the original on every k, verified or not
AgreesWithOriginal == Spliced(a, k) = Original(a, k)

\* above the floor the replacement runs: the guard costs no verified input
FastAboveFloor == k >= Floor => Spliced(a, k) = Fast(a, k)
=============================================================================
