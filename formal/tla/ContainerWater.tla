---------------------------- MODULE ContainerWater ----------------------------
(***************************************************************************)
(* container_two_pointer from library.toml (int path) as a state machine,  *)
(* checked against the `container_water` specification on every list of    *)
(* length <= MaxLen over Vals.                                             *)
(*                                                                         *)
(*   left, right = 0, n - 1;  best = 0                                     *)
(*   while left < right:                                                   *)
(*       best = max(best, min(h[left], h[right]) * (right - left))         *)
(*       if h[left] < h[right]: left += 1 else: right -= 1                 *)
(*   return best                                                           *)
(*                                                                         *)
(* Variant "ok" is container_two_pointer. "taller" is                      *)
(* container_move_taller_decoy (ContainerWater_decoy.cfg). "width" is      *)
(* container_width_decoy, the width right - left + 1                       *)
(* (ContainerWater_width_decoy.cfg).                                       *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxLen, Variant

Vals == 0..3

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

Max2(x, y) == IF x > y THEN x ELSE y
Min2(x, y) == IF x < y THEN x ELSE y

Area(a, i, j) == Min2(a[i], a[j]) * (j - i)

\* oracle_container_water: the best pair, 0 without one
Pairs(a) == { <<i, j>> \in (1..Len(a)) \X (1..Len(a)) : i < j }
Oracle(a) ==
    IF Pairs(a) = {} THEN 0
    ELSE LET S == { Area(a, p[1], p[2]) : p \in Pairs(a) } IN CHOOSE v \in S : \A w \in S : w <= v

VARIABLES a, l, r, best
vars == <<a, l, r, best>>

Init ==
    /\ a \in Inputs
    /\ l = 1
    /\ r = Len(a)
    /\ best = 0

Width == IF Variant = "width" THEN r - l + 1 ELSE r - l

MoveLeft == IF Variant = "taller" THEN a[l] > a[r] ELSE a[l] < a[r]

Step ==
    /\ l < r
    /\ best' = Max2(best, Min2(a[l], a[r]) * Width)
    /\ IF MoveLeft THEN l' = l + 1 /\ UNCHANGED r ELSE r' = r - 1 /\ UNCHANGED l
    /\ UNCHANGED a

Done == l >= r /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ l \in 1..(MaxLen + 1)
    /\ r \in 0..MaxLen

\* every pair with an end outside [l, r] is already no better than best
Dominated == \A p \in Pairs(a) : (p[1] < l \/ p[2] > r) => Area(a, p[1], p[2]) <= best

\* best is the area of a pair, or 0
Achieved == best = 0 \/ \E p \in Pairs(a) : Area(a, p[1], p[2]) = best

FinalCorrect == l >= r => best = Oracle(a)

Terminates == <>(l >= r)
=============================================================================
