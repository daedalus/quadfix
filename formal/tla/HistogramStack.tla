--------------------------- MODULE HistogramStack ---------------------------
(***************************************************************************)
(* hist_stack from acl.py (also the program CEGIS synthesizes) as a state  *)
(* machine, checked against the `histogram` specification                 *)
(* (oracle_histogram) for every height sequence of length <= MaxLen.       *)
(*                                                                         *)
(*   def hist_stack(h):                                                    *)
(*       stack = []; best = 0; n = len(h)                                  *)
(*       for i in range(n + 1):                                            *)
(*           current = h[i] if i < n else 0                                *)
(*           while stack and h[stack[-1]] > current:                       *)
(*               j = stack.pop()                                           *)
(*               left = stack[-1] if stack else -1                         *)
(*               best = max(best, h[j] * (i - left - 1))  # decoy: i-left  *)
(*           stack.append(i)                                               *)
(*       return best                                                       *)
(*                                                                         *)
(* Indices are 1-based and "no left neighbour" is 0. The width            *)
(* i - left - 1 is the same in both conventions.                           *)
(*                                                                         *)
(* WidthDecoy = FALSE is hist_stack.                                       *)
(* WidthDecoy = TRUE  is hist_width_decoy (HistogramStack_decoy.cfg).      *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Heights, MaxLen, WidthDecoy

Inputs == UNION { [1..n -> Heights] : n \in 0..MaxLen }

Max(x, y) == IF x >= y THEN x ELSE y
SetMax(S) == CHOOSE v \in S : \A s \in S : s <= v
MinH(h, l, r) == CHOOSE v \in {h[j] : j \in l..r} : \A j \in l..r : v <= h[j]

\* oracle_histogram: max over intervals [l, r], l <= r, of
\* min(h[l..r]) * (r - l + 1); 0 for an empty histogram.
Intervals(h) == { <<l, r>> \in (1..Len(h)) \X (1..Len(h)) : l <= r }
Oracle(h) ==
    IF Len(h) = 0 THEN 0
    ELSE SetMax({ MinH(h, iv[1], iv[2]) * (iv[2] - iv[1] + 1) : iv \in Intervals(h) })

VARIABLES h, i, stack, best, pops, pc
vars == <<h, i, stack, best, pops, pc>>

n == Len(h)
Top == stack[Len(stack)]
Current == IF i <= n THEN h[i] ELSE 0

Init ==
    /\ h \in Inputs
    /\ i = 1
    /\ stack = << >>
    /\ best = 0
    /\ pops = 0
    /\ pc = "pop"

\* One iteration of the while loop: pop j and score the rectangle it spans.
Pop ==
    /\ pc = "pop"
    /\ IF stack # << >> /\ h[Top] > Current
       THEN LET j    == Top
                rest == SubSeq(stack, 1, Len(stack) - 1)
                left == IF rest = << >> THEN 0 ELSE rest[Len(rest)]
                w    == IF WidthDecoy THEN i - left ELSE i - left - 1
            IN /\ stack' = rest
               /\ best' = Max(best, h[j] * w)
               /\ pops' = pops + 1
               /\ UNCHANGED pc
       ELSE /\ pc' = "push"
            /\ UNCHANGED <<stack, best, pops>>
    /\ UNCHANGED <<h, i>>

\* stack.append(i); the sentinel step i = n + 1 ends the loop.
Push ==
    /\ pc = "push"
    /\ stack' = Append(stack, i)
    /\ i' = i + 1
    /\ pc' = IF i = n + 1 THEN "done" ELSE "pop"
    /\ UNCHANGED <<h, best, pops>>

Done == pc = "done" /\ UNCHANGED vars

Next == Pop \/ Push \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Pop \/ Push)

-----------------------------------------------------------------------------
TypeOK ==
    /\ h \in Inputs
    /\ i \in 1..(MaxLen + 2)
    /\ stack \in Seq(1..(MaxLen + 1))
    /\ best \in Nat
    /\ pops \in 0..(MaxLen + 1)
    /\ pc \in {"pop", "push", "done"}

\* Heights along the stack never decrease (pop on >).
StackMonotone ==
    \A p \in 1..(Len(stack) - 1) :
        stack[p] < stack[p+1] /\ (stack[p+1] <= n => h[stack[p]] <= h[stack[p+1]])

\* Every scored rectangle really fits under the histogram.
BestSound == best <= Oracle(h)

\* At the end the best rectangle found is the largest one.
FinalCorrect == pc = "done" => best = Oracle(h)

\* Each of the n + 1 pushed indices is popped at most once.
Amortized ==
    /\ pops + Len(stack) = i - 1
    /\ pops <= n + 1

Terminates == <>(pc = "done")
=============================================================================
