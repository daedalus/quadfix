-------------------------------- MODULE Cycle --------------------------------
(***************************************************************************)
(* The cycle_detection replacements from library.toml as state machines,   *)
(* checked against the specification on every input of length <= MaxLen   *)
(* with values in -1..MaxLen (in and out of range for every length).       *)
(*                                                                         *)
(*   def cycle_visited(a):               def cycle_floyd(a):               *)
(*       n = len(a)                          n = len(a)                    *)
(*       if n == 0: return -1                if n == 0: return -1          *)
(*       seen = set(); x = 0                 if not all(0 <= x < n         *)
(*       while 0 <= x < n:                              for x in a):       *)
(*           if x in seen: return x              <the visited walk>        *)
(*           seen.add(x); x = a[x]           slow = fast = 0               *)
(*       return -1                           while True:                   *)
(*                                               slow = a[slow]            *)
(*                                               fast = a[a[fast]]         *)
(*                                               if slow == fast: break    *)
(*                                           slow2 = 0                     *)
(*                                           while slow2 != slow:          *)
(*                                               slow2 = a[slow2]          *)
(*                                               slow = a[slow]            *)
(*                                           return slow                   *)
(*                                                                         *)
(* cycle_meeting_decoy is Floyd phase 1 alone, returning the meeting       *)
(* point, with no range guard: a[-1] wraps to the last element and an      *)
(* index >= n raises IndexError (pc = "raise").                            *)
(*                                                                         *)
(* Nodes are Python indices (0-based); a[x] is a[x + 1] here.              *)
(* Algo = "visited" | "floyd" (Cycle.cfg, Cycle_floyd.cfg);               *)
(* Algo = "meeting" is the decoy (Cycle_decoy.cfg).                        *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, Algo

Vals == -1..MaxLen
Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

InRange(a, x) == 0 <= x /\ x < Len(a)
At(a, x) == a[x + 1]

\* Python a[x] for x in -Len(a)..Len(a)-1.
PyAt(a, x) == IF x < 0 THEN a[Len(a) + x + 1] ELSE a[x + 1]
PyOk(a, x) == -Len(a) <= x /\ x < Len(a)

\* The walk 0, a[0], a[a[0]], ... ; it stays put once it leaves the range.
RECURSIVE Walk(_, _)
Walk(a, t) ==
    IF t = 0 THEN 0
    ELSE LET x == Walk(a, t - 1) IN IF InRange(a, x) THEN At(a, x) ELSE x

\* oracle_cycle_detection: the first node of the walk that the walk visits
\* again; -1 if the walk leaves the range (or there is no node). After
\* Len(a) + 1 nodes in range some node repeats, so 0..Len(a) suffices.
Leaves(a) == \E t \in 0..Len(a) : ~InRange(a, Walk(a, t))
Repeats(a, t) == \E s \in (t+1)..(t+Len(a)) : Walk(a, s) = Walk(a, t)
Oracle(a) ==
    IF Len(a) = 0 \/ Leaves(a) THEN -1
    ELSE Walk(a, CHOOSE t \in 0..Len(a) :
                     Repeats(a, t) /\ \A u \in 0..(t-1) : ~Repeats(a, u))

AllInRange(a) == \A p \in 1..Len(a) : InRange(a, a[p])

VARIABLES a, x, seen, slow, fast, slow2, steps, result, pc
vars == <<a, x, seen, slow, fast, slow2, steps, result, pc>>

Init ==
    /\ a \in Inputs
    /\ x = 0
    /\ seen = {}
    /\ slow = 0
    /\ fast = 0
    /\ slow2 = 0
    /\ steps = 0
    /\ result = -1
    /\ pc = CASE Len(a) = 0 -> "done"
              [] Algo = "visited" -> "walk"
              [] Algo = "floyd" -> IF AllInRange(a) THEN "meet" ELSE "walk"
              [] Algo = "meeting" -> "meet"

\* while 0 <= x < n: if x in seen: return x; seen.add(x); x = a[x]
WalkStep ==
    /\ pc = "walk"
    /\ IF ~InRange(a, x)
       THEN result' = -1 /\ pc' = "done" /\ UNCHANGED <<x, seen, steps>>
       ELSE IF x \in seen
            THEN result' = x /\ pc' = "done" /\ UNCHANGED <<x, seen, steps>>
            ELSE /\ seen' = seen \cup {x}
                 /\ x' = At(a, x)
                 /\ steps' = steps + 1
                 /\ UNCHANGED <<result, pc>>
    /\ UNCHANGED <<a, slow, fast, slow2>>

\* Phase 1: slow = a[slow]; fast = a[a[fast]]; break when they meet. The
\* decoy indexes like Python and returns the meeting point.
Meet ==
    /\ pc = "meet"
    /\ IF ~(PyOk(a, slow) /\ PyOk(a, fast) /\ PyOk(a, PyAt(a, fast)))
       THEN pc' = "raise" /\ UNCHANGED <<slow, fast, steps, result>>
       ELSE LET s == PyAt(a, slow)
                f == PyAt(a, PyAt(a, fast))
            IN /\ slow' = s
               /\ fast' = f
               /\ steps' = steps + 1
               /\ IF s # f THEN UNCHANGED <<pc, result>>
                  ELSE IF Algo = "meeting"
                       THEN result' = s /\ pc' = "done"
                       ELSE pc' = "start" /\ UNCHANGED result
    /\ UNCHANGED <<a, x, seen, slow2>>

\* Phase 2: walk slow2 from 0 and slow from the meeting point in lockstep.
Start ==
    /\ pc = "start"
    /\ IF slow2 = slow
       THEN result' = slow /\ pc' = "done" /\ UNCHANGED <<slow, slow2, steps>>
       ELSE /\ slow2' = At(a, slow2)
            /\ slow' = At(a, slow)
            /\ steps' = steps + 1
            /\ UNCHANGED <<result, pc>>
    /\ UNCHANGED <<a, x, seen, fast>>

Done == pc \in {"done", "raise"} /\ UNCHANGED vars

Next == WalkStep \/ Meet \/ Start \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(WalkStep \/ Meet \/ Start)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ seen \subseteq 0..(MaxLen - 1)
    /\ steps \in Nat
    /\ pc \in {"walk", "meet", "start", "done", "raise"}

NoRaise == pc # "raise"

FinalCorrect == pc = "done" => result = Oracle(a)

\* The visited walk: seen is exactly the walk's first `steps` nodes, all
\* distinct, and x is the next node.
WalkInvariant ==
    pc = "walk" =>
        /\ x = Walk(a, steps)
        /\ seen = { Walk(a, t) : t \in 0..(steps - 1) }
        /\ Cardinality(seen) = steps

\* Floyd phase 1: after t steps slow = node t and fast = node 2t.
MeetInvariant ==
    (pc = "meet" /\ Algo = "floyd") =>
        slow = Walk(a, steps) /\ fast = Walk(a, 2 * steps)

\* Linear: every algorithm takes at most 3 * Len(a) loop steps.
Linear == steps <= 3 * Len(a)

Terminates == <>(pc \in {"done", "raise"})
=============================================================================
