------------------------------ MODULE Interleave ------------------------------
(***************************************************************************)
(* interleave_stack from library.py (Bader, Moret, Yan 2001, Figure 2) as  *)
(* a state machine, checked against the `interleave` specification         *)
(* (oracle_interleave) on every label sequence of length <= MaxLen over    *)
(* Vals.                                                                   *)
(*                                                                         *)
(*   for i, x in enumerate(keys):                                          *)
(*       b = first[x]                                                      *)
(*       if i == b: stack.append([b, last[x]])                             *)
(*       end = last[x]                                                     *)
(*       while stack[-1][0] > b:                                           *)
(*           top = stack.pop(); end = max(end, top[1]); parent[top[0]] = b *)
(*       stack[-1][1] = max(stack[-1][1], end)                             *)
(*       if i == stack[-1][1]: stack.pop()                                 *)
(*   root[i] = root[parent[i]] if i in parent else i   (ascending i)       *)
(*   return [root[first[x]] for x in keys]                                 *)
(*                                                                         *)
(* MergeEnd = FALSE is interleave_ownend_decoy: no end is widened, the top *)
(* tree pops early and stack[-1] meets an empty stack (IndexError, pc =    *)
(* "raise"). TLC should report a violation (Interleave_decoy.cfg).         *)
(* 1-based: Python position p is p + 1 here; parent 0 means "no parent".   *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS Vals, MaxLen, MergeEnd

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }
Max(x, y) == IF x >= y THEN x ELSE y
Min(S) == CHOOSE m \in S : \A s \in S : m <= s

\* oracle_interleave: p ~ r when a[p] = a[r]; p ~ q when p < q < r < s with
\* a[p] = a[r] and a[q] = a[s]. Each position maps to the smallest position
\* of its component (reflexive-transitive closure of ~).
Linked(a, p, q) ==
    \/ a[p] = a[q]
    \/ \E r, s \in 1..Len(a) : p < q /\ q < r /\ r < s /\ a[p] = a[r] /\ a[q] = a[s]
    \/ \E r, s \in 1..Len(a) : q < p /\ p < r /\ r < s /\ a[q] = a[r] /\ a[p] = a[s]
RECURSIVE Reach(_, _, _)
Reach(a, S, n) ==
    IF n = 0 THEN S
    ELSE Reach(a, S \cup { q \in 1..Len(a) : \E p \in S : Linked(a, p, q) }, n - 1)
Oracle(a) == [p \in 1..Len(a) |-> Min(Reach(a, {p}, Len(a)))]

\* First scan: first and last position of every label.
First(a, x) == Min({ j \in 1..Len(a) : a[j] = x })
Last(a, x) == CHOOSE j \in 1..Len(a) : a[j] = x /\ \A m \in (j+1)..Len(a) : a[m] # x

VARIABLES a, i, stack, parent, end, pops, pc
vars == <<a, i, stack, parent, end, pops, pc>>

B == First(a, a[i])
Top == stack[Len(stack)]
Front == SubSeq(stack, 1, Len(stack) - 1)

Init ==
    /\ a \in Inputs
    /\ i = 1
    /\ stack = << >>
    /\ parent = [p \in 1..Len(a) |-> 0]
    /\ end = 0
    /\ pops = 0
    /\ pc = IF Len(a) = 0 THEN "done" ELSE "push"

\* if i == b: push [b, last]; end = last[x]
Push ==
    /\ pc = "push"
    /\ stack' = IF i = B THEN Append(stack, <<B, Last(a, a[i])>>) ELSE stack
    /\ end' = IF MergeEnd THEN Last(a, a[i]) ELSE 0
    /\ pc' = "pop"
    /\ UNCHANGED <<a, i, parent, pops>>

\* while stack[-1][0] > b: pop, widen end, link to b
Pop ==
    /\ pc = "pop"
    /\ IF stack = << >>
       THEN pc' = "raise" /\ UNCHANGED <<stack, parent, end, pops>>
       ELSE IF Top[1] > B
            THEN /\ stack' = Front
                 /\ end' = IF MergeEnd THEN Max(end, Top[2]) ELSE end
                 /\ parent' = [parent EXCEPT ![Top[1]] = B]
                 /\ pops' = pops + 1
                 /\ UNCHANGED pc
            ELSE pc' = "merge" /\ UNCHANGED <<stack, parent, end, pops>>
    /\ UNCHANGED <<a, i>>

\* stack[-1][1] = max(stack[-1][1], end); if i == stack[-1][1]: pop
Merge ==
    /\ pc = "merge"
    /\ LET top == <<Top[1], Max(Top[2], end)>>
       IN stack' = IF i = top[2] THEN Front ELSE Front \o <<top>>
    /\ i' = i + 1
    /\ pc' = IF i = Len(a) THEN "done" ELSE "push"
    /\ UNCHANGED <<a, parent, end, pops>>

Done == pc \in {"done", "raise"} /\ UNCHANGED vars

Next == Push \/ Pop \/ Merge \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Push \/ Pop \/ Merge)

\* The final labelling: follow parents to the root (parents point left).
RECURSIVE Root(_)
Root(p) == IF parent[p] = 0 THEN p ELSE Root(parent[p])
Result == [p \in 1..Len(a) |-> Root(First(a, a[p]))]

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ i \in 1..(MaxLen + 1)
    /\ stack \in Seq((1..MaxLen) \X (1..MaxLen))
    /\ parent \in [1..Len(a) -> 0..MaxLen]
    /\ pc \in {"push", "pop", "merge", "done", "raise"}

NoRaise == pc # "raise"

\* Parents point to earlier positions, so the root sweep is one left-to-right pass.
ParentsLeft == \A p \in 1..Len(a) : parent[p] < p

\* Active extents: begins strictly increasing, each extent still open.
StackSorted ==
    /\ \A p \in 1..(Len(stack) - 1) : stack[p][1] < stack[p+1][1]
    /\ \A p \in 1..Len(stack) : stack[p][1] <= stack[p][2]

\* Theorem 1: the forest's trees are exactly the components.
FinalCorrect == pc = "done" => Result = Oracle(a)

\* Amortization: every pop removes an entry pushed once, so pops <= n.
Amortized == pops + Len(stack) <= Len(a)

Terminates == <>(pc \in {"done", "raise"})
=============================================================================
