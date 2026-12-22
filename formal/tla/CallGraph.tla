----------------------------- MODULE CallGraph -----------------------------
(***************************************************************************)
(* CallGraph from air.py: how the cost of a called function reaches its   *)
(* callers. `_groups` is Tarjan's walk on an explicit stack, one action   *)
(* per call followed or function left; `resolve` counts the costs of each *)
(* group as the walk yields it, callees before callers.                   *)
(*                                                                        *)
(* Every graph on N functions is an initial state: a call is absent,      *)
(* plain, or inside a loop (one more factor n); a function may call       *)
(* itself; at most one is free (decorated or suppressed, so its callers   *)
(* count no cost). Every function has one loop of its own. The targets    *)
(* are asked for in any order, and the results of earlier ones are kept,  *)
(* as in one CallGraph per file. The callees of a function are taken in   *)
(* any order; the code takes them in source order.                        *)
(*                                                                        *)
(* The expected values do not come from a walk: the cycles come from      *)
(* reachability, the costs from every simple path of calls that leaves a  *)
(* cycle at each step.                                                    *)
(*                                                                        *)
(* Decoys: "again" does not skip the callees an earlier walk resolved,    *)
(* "nolow" does not pass `low` on to the caller, "early" counts a         *)
(* function's costs when it is reached, before its callees are done.      *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS N, Mode  \* Mode: "ok", "again", "nolow" or "early"

Fns == 1..N
None == -1

VARIABLES
    calls,     \* <<f, g>> -> 0 no call, 1 a plain call, 2 a call inside a loop
    selfCall,  \* the functions that call themselves
    free,      \* the functions whose cost their callers do not count
    want,      \* the expected group, cost and recursion caveat of each function
    work,      \* the explicit stack: [fn, todo], todo = callees not yet followed
    order,     \* discovery number in the current walk, None before
    low,
    open,      \* functions whose group is not out yet, a stack
    resolved,
    group,     \* the group each resolved function came out in
    cost,      \* factors of n
    cyclic,    \* `reaches_cycle`
    counted,   \* how often each function's calls were counted
    followed   \* calls followed over all walks

vars == <<calls, selfCall, free, want, work, order, low, open, resolved,
          group, cost, cyclic, counted, followed>>
input == <<calls, selfCall, free, want>>

Pairs == {p \in Fns \X Fns : p[1] # p[2]}
Max(S) == CHOOSE x \in S : \A y \in S : y <= x
Min(a, b) == IF a <= b THEN a ELSE b
Last(s) == s[Len(s)]
Front(s) == SubSeq(s, 1, Len(s) - 1)

(* ---- expected values, from paths ------------------------------------- *)
Simple == {p \in UNION {[1..k -> Fns] : k \in 1..N} :
              \A i, j \in DOMAIN p : i # j => p[i] # p[j]}

Expected(c, s, fr) ==
    LET paths == {p \in Simple : \A i \in 1..(Len(p) - 1) : c[<<p[i], p[i + 1]>>] > 0}
        reach == [f \in Fns |-> {Last(p) : p \in {q \in paths : q[1] = f}}]
        cycle == [f \in Fns |-> {g \in reach[f] : f \in reach[g]}]
        paid == {p \in paths : \A i \in 1..(Len(p) - 1) :
                    p[i + 1] \notin cycle[p[i]] /\ p[i + 1] \notin fr}
        loops(p) == Cardinality({i \in 1..(Len(p) - 1) : c[<<p[i], p[i + 1]>>] = 2})
        recursive == {f \in Fns : f \in s \/ cycle[f] # {f}}
    IN [group |-> cycle,
        cost |-> [f \in Fns |-> 1 + Max({loops(p) : p \in {q \in paid : q[1] = f}})],
        cyclic |-> [f \in Fns |-> reach[f] \cap recursive # {}]]

(* ---- the walk --------------------------------------------------------- *)
Callees(f) == {g \in Fns \ {f} : calls[<<f, g>>] > 0}

Init ==
    /\ calls \in [Pairs -> 0..2]
    /\ selfCall \in SUBSET Fns
    /\ free \in {{}} \cup {{f} : f \in Fns}
    /\ want = Expected(calls, selfCall, free)
    /\ work = <<>>
    /\ order = [f \in Fns |-> None]
    /\ low = [f \in Fns |-> None]
    /\ open = <<>>
    /\ resolved = {}
    /\ group = [f \in Fns |-> {}]
    /\ cost = [f \in Fns |-> 1]
    /\ cyclic = [f \in Fns |-> FALSE]
    /\ counted = [f \in Fns |-> 0]
    /\ followed = 0

(* `add_calls` for every member of a group, from what the callees hold now *)
Counted(members) ==
    /\ cost' = [f \in Fns |-> IF f \notin members THEN cost[f] ELSE
                  Max({1} \cup {cost[g] + calls[<<f, g>>] - 1 :
                                g \in Callees(f) \ (members \cup free)})]
    /\ cyclic' = [f \in Fns |-> IF f \notin members THEN cyclic[f] ELSE
                    \/ Cardinality(members) > 1
                    \/ f \in selfCall
                    \/ \E g \in Callees(f) : cyclic[g]]
    /\ counted' = [f \in Fns |-> counted[f] + IF f \in members THEN 1 ELSE 0]

NotCounted == UNCHANGED <<cost, cyclic, counted>>

(* first sight of a function: number it, open it, put it on the stack *)
Enter(f, number, stack) ==
    /\ order' = [number EXCEPT ![f] = Cardinality({g \in Fns : number[g] # None})]
    /\ low' = [(IF number = order THEN low ELSE number) EXCEPT ![f] = order'[f]]
    /\ open' = Append(open, f)
    /\ work' = Append(stack, [fn |-> f, todo |-> IF Mode = "again" THEN Callees(f)
                                           ELSE Callees(f) \ resolved])
    /\ IF Mode = "early" THEN Counted({f}) ELSE NotCounted

Ask ==  \* `resolve` of a target not resolved yet: a new walk
    /\ work = <<>>
    /\ \E f \in Fns \ resolved : Enter(f, [g \in Fns |-> None], <<>>)
    /\ UNCHANGED <<input, resolved, group, followed>>

IsOpen(f) == \E i \in DOMAIN open : open[i] = f

Follow ==  \* the next call of the function on top
    /\ work # <<>>
    /\ \E g \in Last(work).todo :
        LET f == Last(work).fn
            rest == Append(Front(work), [fn |-> f, todo |-> Last(work).todo \ {g}])
        IN IF order[g] = None
           THEN Enter(g, order, rest)
           ELSE /\ work' = rest
                /\ low' = IF IsOpen(g)
                          THEN [low EXCEPT ![f] = Min(@, order[g])]
                          ELSE low
                /\ UNCHANGED <<order, open>>
                /\ NotCounted
    /\ followed' = followed + 1
    /\ UNCHANGED <<input, resolved, group>>

Leave ==  \* no calls left: pass `low` on, and yield the group this function heads
    /\ work # <<>>
    /\ Last(work).todo = {}
    /\ LET f == Last(work).fn
           stack == Front(work)
           at == CHOOSE i \in DOMAIN open : open[i] = f
           members == {open[i] : i \in at..Len(open)}
       IN /\ work' = stack
          /\ low' = IF stack = <<>> \/ Mode = "nolow" THEN low
                    ELSE [low EXCEPT ![Last(stack).fn] = Min(@, low[f])]
          /\ IF low[f] = order[f]
             THEN /\ open' = SubSeq(open, 1, at - 1)
                  /\ resolved' = resolved \cup members
                  /\ group' = [g \in Fns |-> IF g \in members THEN members ELSE group[g]]
                  /\ IF Mode = "early" THEN NotCounted ELSE Counted(members)
             ELSE /\ UNCHANGED <<open, resolved, group>>
                  /\ NotCounted
    /\ UNCHANGED <<input, order, followed>>

Done == work = <<>> /\ resolved = Fns

Next == Ask \/ Follow \/ Leave \/ (Done /\ UNCHANGED vars)

Spec == Init /\ [][Next]_vars /\ WF_vars(Ask \/ Follow \/ Leave)

(* ---- properties ------------------------------------------------------- *)
GroupsAreCycles == \A f \in resolved : group[f] = want.group[f]

CostsAreExact == \A f \in resolved : cost[f] = want.cost[f]

CaveatIsExact == \A f \in resolved : cyclic[f] = want.cyclic[f]

CalleesFirst == \A f \in resolved : Callees(f) \subseteq resolved

CountedOnce == \A f \in Fns : counted[f] = IF f \in resolved THEN 1 ELSE 0

CallsFollowedOnce == followed <= Cardinality({p \in Pairs : calls[p] > 0})

NothingLeftOpen == work = <<>> => open = <<>>

Termination == <>Done
=============================================================================
