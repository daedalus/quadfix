-------------------------- MODULE MaxWindowProduct --------------------------
(***************************************************************************)
(* max_window_product_running from library.toml as a state machine,       *)
(* checked against the largest product of k consecutive items, 0 with no   *)
(* window (oracle_max_window_product), for every list over Items of        *)
(* length <= MaxLen and every k in 1..MaxLen + 1.                          *)
(*                                                                         *)
(*   best = 0; prod = 1; zeros = 0                                         *)
(*   for i, x in enumerate(a):                                             *)
(*       if x == 0: zeros += 1  else: prod *= x                            *)
(*       if i >= k:                                                        *)
(*           y = a[i - k]                                                  *)
(*           if y == 0: zeros -= 1  else: prod //= y                       *)
(*       if i >= k - 1 and zeros == 0 and prod > best: best = prod         *)
(*                                                                         *)
(* One step per item (indices from 1 here). Sticky = 1 keeps no zero      *)
(* count: the zero multiplies in and is never divided out, which is        *)
(* max_window_product_sticky_zero_decoy. TLC should report a violation     *)
(* (MaxWindowProduct_decoy.cfg): <<0, 1>> with k = 1 gives 0.              *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS Items, MaxLen, Sticky

RECURSIVE Prod(_, _, _)
\* the product of a[lo..hi]
Prod(a, lo, hi) == IF hi < lo THEN 1 ELSE a[hi] * Prod(a, lo, hi - 1)

RECURSIVE NonzeroProd(_, _, _)
NonzeroProd(a, lo, hi) == IF hi < lo THEN 1
                          ELSE (IF a[hi] = 0 THEN 1 ELSE a[hi]) * NonzeroProd(a, lo, hi - 1)

Zeros(a, lo, hi) == Cardinality({j \in lo..hi : a[j] = 0})

Max(S) == CHOOSE m \in S : \A o \in S : o <= m

\* the largest product of the windows a[s..s + k - 1] ending at or before position e
BestUpTo(a, k, e) == Max({0} \cup {Prod(a, s, s + k - 1) : s \in 1..(e - k + 1)})

Oracle(a, k) == BestUpTo(a, k, Len(a))

Lists == UNION {[1..L -> Items] : L \in 0..MaxLen}

VARIABLES a, k, i, prod, zeros, best, pc
vars == <<a, k, i, prod, zeros, best, pc>>

Init ==
    /\ a \in Lists
    /\ k \in 1..(MaxLen + 1)
    /\ i = 1
    /\ prod = 1
    /\ zeros = 0
    /\ best = 0
    /\ pc = "loop"

Step ==
    /\ pc = "loop"
    /\ IF i <= Len(a)
       THEN LET x == a[i]
                p1 == IF x = 0 /\ Sticky = 0 THEN prod ELSE prod * x
                z1 == IF x = 0 /\ Sticky = 0 THEN zeros + 1 ELSE zeros
                y == IF i > k THEN a[i - k] ELSE 1
                p2 == IF i > k /\ y # 0 THEN p1 \div y ELSE p1
                z2 == IF i > k /\ y = 0 /\ Sticky = 0 THEN z1 - 1 ELSE z1
            IN /\ prod' = p2
               /\ zeros' = z2
               /\ best' = IF i >= k /\ z2 = 0 /\ p2 > best THEN p2 ELSE best
               /\ i' = i + 1
               /\ UNCHANGED pc
       ELSE /\ pc' = "done"
            /\ UNCHANGED <<i, prod, zeros, best>>
    /\ UNCHANGED <<a, k>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Lists
    /\ k \in 1..(MaxLen + 1)
    /\ i \in 1..(MaxLen + 1)
    /\ zeros \in 0..MaxLen
    /\ pc \in {"loop", "done"}

\* the window so far is a[max(1, i - k)..i - 1]
Lo == IF i - k > 1 THEN i - k ELSE 1

\* the running product holds the window's nonzero items, the count its zeros
Window == pc = "loop" => /\ prod = NonzeroProd(a, Lo, i - 1)
                         /\ zeros = Zeros(a, Lo, i - 1)

\* best = the largest finished window
Running == pc = "loop" => best = BestUpTo(a, k, i - 1)

FinalCorrect == pc = "done" => best = Oracle(a, k)

Terminates == <>(pc = "done")
=============================================================================
