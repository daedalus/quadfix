----------------------------- MODULE MaxWidthRamp ---------------------------
(***************************************************************************)
(* max_width_ramp_stack from library.toml (int path) as a state machine,   *)
(* checked against the `max_width_ramp` specification on every list of     *)
(* length <= MaxLen over Vals. Positions are 1-based.                      *)
(*                                                                         *)
(*   for i in range(n):                                                    *)
(*       if not starts or a[i] < a[starts[-1]]: starts.append(i)           *)
(*   for j in range(n - 1, -1, -1):                                        *)
(*       while starts and a[starts[-1]] <= a[j]:                           *)
(*           best = max(best, j - starts.pop())                            *)
(*                                                                         *)
(* Decoy = TRUE is max_width_ramp_argmin_decoy: one pass measuring from    *)
(* the running minimum only (MaxWidthRamp_decoy.cfg).                      *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxLen, Decoy

Vals == -1..2

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

Max(S) == CHOOSE v \in S : \A w \in S : w <= v

Ramps(a) == { pr \in (1..Len(a)) \X (1..Len(a)) : pr[1] <= pr[2] /\ a[pr[1]] <= a[pr[2]] }

\* oracle_max_width_ramp: largest j - i with i <= j and a[i] <= a[j], 0 if empty
Oracle(a) == Max({0} \cup { pr[2] - pr[1] : pr \in Ramps(a) })

VARIABLES a, phase, i, j, starts, best, low
vars == <<a, phase, i, j, starts, best, low>>

Init ==
    /\ a \in Inputs
    /\ phase = IF Decoy THEN "greedy" ELSE "starts"
    /\ i = 1
    /\ j = Len(a)
    /\ starts = <<>>
    /\ best = 0
    /\ low = 1

\* phase 1: stack the strict prefix minima
Push ==
    /\ phase = "starts" /\ i <= Len(a)
    /\ starts' = IF starts = <<>> \/ a[i] < a[starts[Len(starts)]] THEN Append(starts, i) ELSE starts
    /\ i' = i + 1
    /\ UNCHANGED <<a, phase, j, best, low>>

ToScan == phase = "starts" /\ i > Len(a) /\ phase' = "scan" /\ UNCHANGED <<a, i, j, starts, best, low>>

\* phase 2: one pop while the top start is covered by a[j], else move j left
Scan ==
    /\ phase = "scan" /\ j >= 1
    /\ IF starts # <<>> /\ a[starts[Len(starts)]] <= a[j]
       THEN /\ best' = IF j - starts[Len(starts)] > best THEN j - starts[Len(starts)] ELSE best
            /\ starts' = SubSeq(starts, 1, Len(starts) - 1)
            /\ UNCHANGED j
       ELSE j' = j - 1 /\ UNCHANGED <<starts, best>>
    /\ UNCHANGED <<a, phase, i, low>>

\* the decoy: a running minimum position, widths measured from it only
Greedy ==
    /\ phase = "greedy" /\ i <= Len(a)
    /\ IF a[i] < a[low] THEN low' = i /\ UNCHANGED best
       ELSE (best' = IF i - low > best THEN i - low ELSE best) /\ UNCHANGED low
    /\ i' = i + 1
    /\ UNCHANGED <<a, phase, j, starts>>

Finished == (phase = "scan" /\ j = 0) \/ (phase = "greedy" /\ i > Len(a))

Done == Finished /\ UNCHANGED vars

Next == Push \/ ToScan \/ Scan \/ Greedy \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Push \/ ToScan \/ Scan \/ Greedy)

-----------------------------------------------------------------------------
TypeOK == a \in Inputs /\ i \in 1..(MaxLen + 1) /\ j \in 0..MaxLen /\ best \in 0..MaxLen

\* the stacked starts have strictly falling values
StartsFall == \A p \in 1..(Len(starts) - 1) : a[starts[p]] > a[starts[p + 1]]

\* best is the widest ramp found so far, never wider than the oracle's
BestBounded == best <= Oracle(a)

FinalCorrect == Finished => best = Oracle(a)

Terminates == <>Finished
=============================================================================
