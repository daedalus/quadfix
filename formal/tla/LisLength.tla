------------------------------ MODULE LisLength ------------------------------
(***************************************************************************)
(* lis_patience from library.toml (numeric path) as a state machine,       *)
(* checked against the `lis_length` specification on every input of        *)
(* length <= MaxLen over Vals.                                             *)
(*                                                                         *)
(*   tails = []                                                            *)
(*   for x in a:                                                           *)
(*       k = bisect_left(tails, x)                                         *)
(*       if k == len(tails): tails.append(x)                               *)
(*       else: tails[k] = x                                                *)
(*   return len(tails)                                                     *)
(*                                                                         *)
(* tails is strictly increasing, so bisect_left x = the number of tails    *)
(* below x (0-based position k; TLA+ sequences start at 1).                *)
(*                                                                         *)
(* Strict = TRUE  is bisect_left. Strict = FALSE is lis_nonstrict_decoy:   *)
(* bisect_right counts the tails <= x, so an equal value extends a run     *)
(* (LisLength_decoy.cfg). The append-only decoy has no bisect; it is       *)
(* checked in Python.                                                      *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, Strict

\* the cfg parser rejects negative literals, so the values are fixed here
Vals == -1..2

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

Max0(S) == IF S = {} THEN 0 ELSE CHOOSE v \in S : \A w \in S : w <= v
Min0(S) == CHOOSE v \in S : \A w \in S : v <= w

\* oracle_lis_length: the DP on the end index.
RECURSIVE EndLen(_, _)
EndLen(a, j) == 1 + Max0({ EndLen(a, p) : p \in { q \in 1..(j - 1) : a[q] < a[j] } })
Oracle(a, m) == Max0({ EndLen(a, j) : j \in 1..m })

\* smallest end value of a strictly increasing subsequence of length k in a[1..m]
MinEnd(a, m, k) == Min0({ a[j] : j \in { q \in 1..m : EndLen(a, q) >= k } })

VARIABLES a, i, tails
vars == <<a, i, tails>>

Init ==
    /\ a \in Inputs
    /\ i = 1
    /\ tails = <<>>

Step ==
    /\ i <= Len(a)
    /\ LET x == a[i]
           k == Cardinality({ t \in 1..Len(tails) :
                                IF Strict THEN tails[t] < x ELSE tails[t] <= x })
       IN tails' = IF k = Len(tails) THEN Append(tails, x) ELSE [tails EXCEPT ![k + 1] = x]
    /\ i' = i + 1
    /\ UNCHANGED a

Done == i > Len(a) /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ i \in 1..(MaxLen + 1)
    /\ tails \in Seq(Vals)

\* the tails are strictly increasing (what makes bisect valid)
TailsIncrease == \A p, q \in 1..Len(tails) : p < q => tails[p] < tails[q]

\* tails[k] is the smallest end of an increasing run of length k in the prefix
TailsAreMinEnds == \A k \in 1..Len(tails) : tails[k] = MinEnd(a, i - 1, k)

\* the answer so far is the oracle on the prefix scanned
LenIsOracle == Len(tails) = Oracle(a, i - 1)

FinalCorrect == i > Len(a) => Len(tails) = Oracle(a, Len(a))

Terminates == <>(i > Len(a))
=============================================================================
