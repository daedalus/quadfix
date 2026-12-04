----------------------------- MODULE NextGreater -----------------------------
(***************************************************************************)
(* nge_stack from library.toml as a state machine, checked against the     *)
(* `next_greater_element` specification on every input of length <=       *)
(* MaxLen over Vals.                                                       *)
(*                                                                         *)
(*   def nge_stack(a):                                                     *)
(*       out = [-1] * len(a); stack = []                                   *)
(*       for i in range(len(a) - 1, -1, -1):   # forwards in the decoy     *)
(*           while stack and a[stack[-1]] <= a[i]:                         *)
(*               stack.pop()                                               *)
(*           if stack:                                                     *)
(*               out[i] = a[stack[-1]]                                     *)
(*           stack.append(i)                                               *)
(*       return out                                                        *)
(*                                                                         *)
(* Indices are 1-based; the "none" value stays -1 (Vals are >= 0).        *)
(*                                                                         *)
(* Backward = TRUE  is nge_stack.                                          *)
(* Backward = FALSE is nge_left_decoy (NextGreater_decoy.cfg).             *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Vals, MaxLen, Backward

None == -1
Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

\* oracle_next_greater_element: a[j] for the smallest j > i with a[j] > a[i].
Oracle(a, i) ==
    IF \E j \in (i+1)..Len(a) : a[j] > a[i]
    THEN a[CHOOSE j \in (i+1)..Len(a) :
              a[j] > a[i] /\ \A m \in (i+1)..(j-1) : a[m] <= a[i]]
    ELSE None

VARIABLES a, step, stack, out, pops, pc
vars == <<a, step, stack, out, pops, pc>>

\* The index visited at step s (1-based): right to left, or left to right.
Idx(s) == IF Backward THEN Len(a) + 1 - s ELSE s
i == Idx(step)
Top == stack[Len(stack)]

Init ==
    /\ a \in Inputs
    /\ step = 1
    /\ stack = << >>
    /\ out = [j \in 1..Len(a) |-> None]
    /\ pops = 0
    /\ pc = IF Len(a) = 0 THEN "done" ELSE "pop"

\* while stack and a[stack[-1]] <= a[i]: stack.pop()
Pop ==
    /\ pc = "pop"
    /\ IF stack # << >> /\ a[Top] <= a[i]
       THEN /\ stack' = SubSeq(stack, 1, Len(stack) - 1)
            /\ pops' = pops + 1
            /\ UNCHANGED pc
       ELSE /\ pc' = "emit"
            /\ UNCHANGED <<stack, pops>>
    /\ UNCHANGED <<a, step, out>>

\* if stack: out[i] = a[stack[-1]]; stack.append(i)
Emit ==
    /\ pc = "emit"
    /\ out' = IF stack = << >> THEN out ELSE [out EXCEPT ![i] = a[Top]]
    /\ stack' = Append(stack, i)
    /\ step' = step + 1
    /\ pc' = IF step = Len(a) THEN "done" ELSE "pop"
    /\ UNCHANGED <<a, pops>>

Done == pc = "done" /\ UNCHANGED vars

Next == Pop \/ Emit \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Pop \/ Emit)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ step \in 1..(MaxLen + 1)
    /\ stack \in Seq(1..MaxLen)
    /\ out \in [1..Len(a) -> Vals \cup {None}]
    /\ pops \in 0..MaxLen
    /\ pc \in {"pop", "emit", "done"}

\* Every index already visited holds the oracle's answer.
Visited == { Idx(s) : s \in 1..(step - 1) }
ResultCorrect == \A j \in Visited : out[j] = Oracle(a, j)

FinalCorrect == pc = "done" => \A j \in 1..Len(a) : out[j] = Oracle(a, j)

\* Backward scan: the stack holds visited indices, decreasing from bottom to
\* top, with strictly decreasing values from bottom to top.
StackMonotone ==
    Backward =>
        /\ \A p \in 1..Len(stack) : stack[p] \in Visited
        /\ \A p \in 1..(Len(stack) - 1) :
              stack[p] > stack[p+1] /\ a[stack[p]] > a[stack[p+1]]

\* Once the pops are done, the top of the stack is the answer for i.
TopIsAnswer ==
    (Backward /\ pc = "emit") =>
        (IF stack = << >> THEN None ELSE a[Top]) = Oracle(a, i)

\* pops + live entries = pushes, so the inner loop runs <= Len(a) times.
Amortized ==
    /\ pops + Len(stack) = step - 1
    /\ pops <= Len(a)

Terminates == <>(pc = "done")
=============================================================================
