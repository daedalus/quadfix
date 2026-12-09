------------------------- MODULE DailyTemperatures -------------------------
(***************************************************************************)
(* daily_stack from library.toml as a state machine, checked against the   *)
(* `daily_temperatures` specification on every list of length <= MaxLen    *)
(* over Vals.                                                              *)
(*                                                                         *)
(*   for i in range(n - 1, -1, -1):                                        *)
(*       while stack and a[stack[-1]] <= a[i]: stack.pop()                 *)
(*       if stack: out[i] = stack[-1] - i                                  *)
(*       stack.append(i)                                                   *)
(*                                                                         *)
(* Positions are 1-based; distances are the same.                          *)
(*                                                                         *)
(* Decoy = TRUE is daily_equal_decoy: the pop test is `<`, so an equal     *)
(* value counts as greater (DailyTemperatures_decoy.cfg). The left-looking *)
(* decoy is checked in Python.                                             *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxLen, Decoy

Vals == 0..2

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

\* oracle_daily_temperatures: steps to the nearest strictly greater value to the right, else 0
Oracle(a) == [k \in 1..Len(a) |->
    IF \E j \in (k + 1)..Len(a) : a[j] > a[k]
    THEN (CHOOSE j \in (k + 1)..Len(a) :
            a[j] > a[k] /\ \A m \in (k + 1)..(j - 1) : a[m] <= a[k]) - k
    ELSE 0]

VARIABLES a, i, stack, out, fin
vars == <<a, i, stack, out, fin>>

Init ==
    /\ a \in Inputs
    /\ i = Len(a)
    /\ stack = <<>>
    /\ out = [k \in 1..Len(a) |-> 0]
    /\ fin = FALSE

Pops(s, x) == IF Decoy THEN a[s] < x ELSE a[s] <= x

\* one pop, or (when nothing pops) record and push, then move left
Step ==
    /\ ~fin
    /\ i >= 1
    /\ IF stack # <<>> /\ Pops(Head(stack), a[i])
       THEN stack' = Tail(stack) /\ UNCHANGED <<i, out>>
       ELSE /\ out' = IF stack # <<>> THEN [out EXCEPT ![i] = Head(stack) - i] ELSE out
            /\ stack' = <<i>> \o stack
            /\ i' = i - 1
    /\ UNCHANGED <<a, fin>>

Finish == ~fin /\ i = 0 /\ fin' = TRUE /\ UNCHANGED <<a, i, stack, out>>

Done == fin /\ UNCHANGED vars

Next == Step \/ Finish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step \/ Finish)

-----------------------------------------------------------------------------
TypeOK == a \in Inputs /\ i \in 0..MaxLen /\ fin \in BOOLEAN

\* the stack holds positions right of i, values strictly rising from the top down
StackRises == ~Decoy => \A p \in 1..(Len(stack) - 1) : a[stack[p]] < a[stack[p + 1]]

\* every position right of i is already answered
Answered == ~Decoy => \A k \in (i + 1)..Len(a) : out[k] = Oracle(a)[k]

FinalCorrect == fin => out = Oracle(a)

Terminates == <>fin
=============================================================================
