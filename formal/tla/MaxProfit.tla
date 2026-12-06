------------------------------ MODULE MaxProfit ------------------------------
(***************************************************************************)
(* profit_running from library.toml (int path) as a state machine, checked *)
(* against the `max_profit` specification on every input of length <=      *)
(* MaxLen over Vals.                                                       *)
(*                                                                         *)
(*   best = 0; low = None                                                  *)
(*   for x in a:                                                           *)
(*       if low is not None and x - low > best: best = x - low             *)
(*       if low is None or x < low: low = x                                *)
(*   return best                                                           *)
(*                                                                         *)
(* None is modelled by i = 1 (low is valid once i > 1).                    *)
(*                                                                         *)
(* Floor = TRUE  is profit_running: best starts at 0.                      *)
(* Floor = FALSE is profit_nofloor_decoy: best is the first difference, so *)
(* a falling list gives a negative number (MaxProfit_decoy.cfg). The       *)
(* order-blind max - min decoy has no loop; it is checked in Python.       *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxLen, Floor

\* the cfg parser rejects negative literals, so the values are fixed here
Vals == -1..2

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

\* oracle_max_profit over a[1..m]: max(0, a[q] - a[p]) for p < q <= m.
Diffs(a, m) == UNION { { a[q] - a[p] : q \in (p + 1)..m } : p \in 1..m }
Oracle(a, m) ==
    LET S == Diffs(a, m) \cup {0}
    IN CHOOSE v \in S : \A w \in S : w <= v

VARIABLES a, i, low, best, hasbest
vars == <<a, i, low, best, hasbest>>

Init ==
    /\ a \in Inputs
    /\ i = 1
    /\ low = 0
    /\ best = 0
    /\ hasbest = Floor

\* One loop iteration. Without the floor, the first difference seeds best.
Step ==
    /\ i <= Len(a)
    /\ LET x == a[i]
       IN /\ IF i > 1
             THEN IF ~hasbest \/ x - low > best
                  THEN best' = x - low /\ hasbest' = TRUE
                  ELSE UNCHANGED <<best, hasbest>>
             ELSE UNCHANGED <<best, hasbest>>
          /\ low' = IF i = 1 \/ x < low THEN x ELSE low
    /\ i' = i + 1
    /\ UNCHANGED a

Done == i > Len(a) /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
Mins(m) == { a[j] : j \in 1..m }

TypeOK ==
    /\ a \in Inputs
    /\ i \in 1..(MaxLen + 1)
    /\ hasbest \in BOOLEAN

\* best is the best trade within the prefix scanned so far.
BestIsOracle == best = Oracle(a, i - 1)

\* low is the minimum of the prefix scanned so far.
LowIsMin == i > 1 => (low \in Mins(i - 1) /\ \A v \in Mins(i - 1) : low <= v)

FinalCorrect == i > Len(a) => best = Oracle(a, Len(a))

Terminates == <>(i > Len(a))
=============================================================================
