----------------------- MODULE RestrictedStringsCount -----------------------
(***************************************************************************)
(* rs_state_dp as a state machine: ways[l][a] counts the records so far    *)
(* with l lates and a trailing absences, one day per step. Checked against *)
(* the oracle (every record over O, A, L with at most MaxLate lates and no *)
(* run of more than MaxRun absences) for every days <= MaxDays.            *)
(* MaxLate = 1, MaxRun = 2 is rs_state_dp. MaxRun = 3 is                  *)
(* rs_run_offbyone_decoy (AAA allowed), MaxLate = 2 is rs_twolate_decoy:   *)
(* the total then counts forbidden records, and TLC should report a        *)
(* violation of Inv.                                                       *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxDays, MaxLate, MaxRun

Lates == 0..MaxLate
Runs == 0..MaxRun

\* records of length d obeying the limits
Lates_(r) == Cardinality({t \in DOMAIN r : r[t] = "L"})
NoRun(r, m) == ~\E t \in DOMAIN r : t + m <= Len(r) /\ \A q \in t..t + m : r[q] = "A"
Good(d) == {r \in [1..d -> {"O", "A", "L"}] : Lates_(r) <= 1 /\ NoRun(r, 2)}
\* records ending with exactly l lates and a trailing absences, under the cfg's limits
Ending(d, l, a) ==
    {r \in [1..d -> {"O", "A", "L"}] :
        /\ Lates_(r) = l /\ NoRun(r, MaxRun) /\ a <= d
        /\ (\A q \in d - a + 1..d : r[q] = "A")
        /\ (a < d => r[d - a] # "A")}

VARIABLES days, day, ways, pc
vars == <<days, day, ways, pc>>

Init ==
    /\ days \in 0..MaxDays
    /\ day = 0
    /\ ways = [p \in Lates \X Runs |-> IF p = <<0, 0>> THEN 1 ELSE 0]
    /\ pc = "loop"

Sum(f, S) == LET RECURSIVE Go(_) Go(T) == IF T = {} THEN 0 ELSE LET x == CHOOSE x \in T : TRUE IN f[x] + Go(T \ {x}) IN Go(S)

\* one day: O resets the run, A extends it, L uses a late
Step ==
    /\ pc = "loop"
    /\ day < days
    /\ ways' = [p \in Lates \X Runs |->
                  LET l == p[1] a == p[2]
                  IN IF a = 0
                     THEN Sum(ways, {l} \X Runs)
                          + (IF l > 0 THEN Sum(ways, {l - 1} \X Runs) ELSE 0)
                     ELSE ways[<<l, a - 1>>]]
    /\ day' = day + 1
    /\ UNCHANGED <<days, pc>>

Done ==
    /\ pc = "loop"
    /\ day = days
    /\ pc' = "done"
    /\ UNCHANGED <<days, day, ways>>

Finish == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done \/ Finish
Spec == Init /\ [][Next]_vars /\ WF_vars(Step \/ Done)

-----------------------------------------------------------------------------
TypeOK ==
    /\ days \in 0..MaxDays
    /\ day \in 0..days
    /\ pc \in {"loop", "done"}

\* every state counts exactly its records, and all states add up to the
\* oracle (at most one late, runs of at most two)
Inv ==
    /\ \A p \in Lates \X Runs : ways[p] = Cardinality(Ending(day, p[1], p[2]))
    /\ Sum(ways, Lates \X Runs) = Cardinality(Good(day))

FinalCorrect == pc = "done" => Sum(ways, Lates \X Runs) = Cardinality(Good(days))

Terminates == <>(pc = "done")
=============================================================================
