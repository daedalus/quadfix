--------------------------- MODULE CollatzLongest ---------------------------
(***************************************************************************)
(* collatz_table as a state machine: for each start s in 2..ub - 1, one    *)
(* Collatz step per transition while x >= s, then terms[s] = steps +       *)
(* terms[x] and the best start updated on a strictly longer chain.         *)
(* Checked against the oracle (the smallest start below ub with the most   *)
(* terms) for every ub in 0..MaxUb. The ub <= 4 shortcut (ub - 1) is a     *)
(* speed rule: Shortcut = TRUE models it.                                  *)
(* Mode = "cap" is collatz_cap_decoy (a value >= ub ends the walk),        *)
(* Mode = "lasttie" collatz_lasttie_decoy (>= keeps the later start): TLC  *)
(* should report a violation of FinalCorrect.                              *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS MaxUb, Mode, Shortcut

Next1(x) == IF x % 2 = 0 THEN x \div 2 ELSE 3 * x + 1

\* the number of terms from x down to 1, both counted
RECURSIVE Terms(_)
Terms(x) == IF x = 1 THEN 1 ELSE 1 + Terms(Next1(x))

Oracle(ub) ==
    IF ub <= 1 THEN 0
    ELSE CHOOSE s \in 1..(ub - 1) :
        /\ \A t \in 1..(ub - 1) : Terms(t) <= Terms(s)
        /\ \A t \in 1..(s - 1) : Terms(t) < Terms(s)

VARIABLES ub, terms, s, x, steps, best, bestTerms, out, pc
vars == <<ub, terms, s, x, steps, best, bestTerms, out, pc>>

Init ==
    /\ ub \in 0..MaxUb
    /\ terms = [k \in 1..MaxUb |-> IF k = 1 THEN 1 ELSE 0]
    /\ s = 2 /\ x = 2 /\ steps = 0
    /\ best = 1 /\ bestTerms = 1
    /\ out = 0
    /\ pc = "start"

Start ==
    /\ pc = "start"
    /\ IF ub <= 1 \/ (Shortcut /\ ub <= 4)
       THEN out' = (IF ub <= 1 THEN 0 ELSE ub - 1) /\ pc' = "done"
       ELSE out' = out /\ pc' = "walk"
    /\ UNCHANGED <<ub, terms, s, x, steps, best, bestTerms>>

\* one step of s's walk while x >= s (cap: stop when x >= ub); then record s
Walk ==
    /\ pc = "walk"
    /\ IF s >= ub
       THEN out' = best /\ pc' = "done" /\ UNCHANGED <<terms, s, x, steps, best, bestTerms>>
       ELSE IF x >= s /\ ~(Mode = "cap" /\ steps > 0 /\ x >= ub)
            THEN x' = Next1(x) /\ steps' = steps + 1
                 /\ UNCHANGED <<terms, s, best, bestTerms, out, pc>>
            ELSE LET t == steps + (IF x < ub THEN terms[x] ELSE 0)
                     better == IF Mode = "lasttie" THEN t >= bestTerms ELSE t > bestTerms
                 IN /\ terms' = [terms EXCEPT ![s] = t]
                    /\ best' = IF better THEN s ELSE best
                    /\ bestTerms' = IF better THEN t ELSE bestTerms
                    /\ s' = s + 1 /\ x' = s + 1 /\ steps' = 0
                    /\ UNCHANGED <<out, pc>>
    /\ UNCHANGED ub

Finish == pc = "done" /\ UNCHANGED vars

Next == Start \/ Walk \/ Finish
Spec == Init /\ [][Next]_vars /\ WF_vars(Start \/ Walk)

-----------------------------------------------------------------------------
TypeOK ==
    /\ ub \in 0..MaxUb
    /\ s \in 2..(MaxUb + 1)
    /\ pc \in {"start", "walk", "done"}

\* every recorded start holds its true term count, and best is the oracle so far
Inv == pc = "walk" =>
    /\ \A k \in 1..(s - 1) : k < ub => terms[k] = Terms(k)
    /\ best = Oracle(s)
    /\ bestTerms = Terms(best)

FinalCorrect == pc = "done" => out = Oracle(ub)

Terminates == <>(pc = "done")
=============================================================================
