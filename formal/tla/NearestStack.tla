---------------------------- MODULE NearestStack ----------------------------
(***************************************************************************)
(* nearest_stack from acl.py as a state machine, checked against the       *)
(* `nearest` specification (oracle_nearest) on every input sequence of     *)
(* length <= MaxLen over Vals.                                             *)
(*                                                                         *)
(*   def nearest_stack(a):                                                 *)
(*       stack = []; result = []                                           *)
(*       for i, x in enumerate(a):                                         *)
(*           while stack and a[stack[-1]] >= x:   # `>` in the decoy       *)
(*               stack.pop()                                               *)
(*           result.append(stack[-1] if stack else -1)                     *)
(*           stack.append(i)                                               *)
(*       return result                                                     *)
(*                                                                         *)
(* TLA+ sequences are 1-based, so index i here is Python index i-1 and     *)
(* "no such element" is 0 instead of -1.                                   *)
(*                                                                         *)
(* PopOnEqual = TRUE  is nearest_stack (pop on >=).                        *)
(* PopOnEqual = FALSE is nearest_leq_decoy (pop on >). TLC should report a *)
(* counterexample for it (NearestStack_decoy.cfg).                         *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Vals, MaxLen, PopOnEqual

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

\* oracle_nearest: the largest j < i with a[j] < a[i], or 0 if there is none.
Oracle(a, i) ==
    IF \E j \in 1..(i-1) : a[j] < a[i]
    THEN CHOOSE j \in 1..(i-1) :
            a[j] < a[i] /\ \A m \in (j+1)..(i-1) : ~(a[m] < a[i])
    ELSE 0

VARIABLES a, i, stack, result, pops, pc
vars == <<a, i, stack, result, pops, pc>>

Top == stack[Len(stack)]
ShouldPop == IF PopOnEqual THEN a[Top] >= a[i] ELSE a[Top] > a[i]

Init ==
    /\ a \in Inputs
    /\ i = 1
    /\ stack = << >>
    /\ result = << >>
    /\ pops = 0
    /\ pc = IF Len(a) = 0 THEN "done" ELSE "pop"

\* One iteration of the inner while loop, or its exit.
Pop ==
    /\ pc = "pop"
    /\ IF stack # << >> /\ ShouldPop
       THEN /\ stack' = SubSeq(stack, 1, Len(stack) - 1)
            /\ pops' = pops + 1
            /\ UNCHANGED pc
       ELSE /\ pc' = "emit"
            /\ UNCHANGED <<stack, pops>>
    /\ UNCHANGED <<a, i, result>>

\* result.append(...); stack.append(i); move to the next i.
Emit ==
    /\ pc = "emit"
    /\ result' = Append(result, IF stack = << >> THEN 0 ELSE Top)
    /\ stack' = Append(stack, i)
    /\ i' = i + 1
    /\ pc' = IF i = Len(a) THEN "done" ELSE "pop"
    /\ UNCHANGED <<a, pops>>

Done == pc = "done" /\ UNCHANGED vars

Next == Pop \/ Emit \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Pop \/ Emit)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ i \in 1..(MaxLen + 1)
    /\ stack \in Seq(1..MaxLen)
    /\ result \in Seq(0..MaxLen)
    /\ pops \in 0..MaxLen
    /\ pc \in {"pop", "emit", "done"}

\* Every answer emitted so far equals the oracle.
ResultCorrect == \A j \in 1..Len(result) : result[j] = Oracle(a, j)

\* At the end the output has one answer per element, each equal to the oracle.
FinalCorrect == pc = "done" => Len(result) = Len(a) /\ ResultCorrect

\* The monotonic stack: earlier indices, increasing, with strictly increasing
\* values.
StackMonotone ==
    /\ \A p \in 1..Len(stack) : stack[p] < i
    /\ \A p \in 1..(Len(stack) - 1) :
          stack[p] < stack[p+1] /\ a[stack[p]] < a[stack[p+1]]

\* The key inductive fact (the Lean proof uses a stronger form): once the pops
\* are done, the top of the stack is exactly the oracle's answer for i.
TopIsAnswer ==
    pc = "emit" => (IF stack = << >> THEN 0 ELSE Top) = Oracle(a, i)

\* Amortization (the AIR rule): pops + live entries = pushes = i - 1, so the
\* inner loop runs at most Len(a) times in total, whatever the input.
Amortized ==
    /\ pops + Len(stack) = i - 1
    /\ pops <= Len(a)

Terminates == <>(pc = "done")
=============================================================================
