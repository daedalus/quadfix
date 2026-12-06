--------------------------- MODULE ConvexHullMonotone ---------------------------
(***************************************************************************)
(* hull_monotone from library.toml (exact int pairs, >= 2 distinct points) *)
(* as a state machine, checked against the `convex_hull` specification on  *)
(* every set of 2..MaxPts points of a 4 x 4 grid with no three collinear.  *)
(*                                                                         *)
(*   pts.sort()                                                            *)
(*   for order in (pts, pts[::-1]):                                        *)
(*       chain = []                                                        *)
(*       for r in order:                                                   *)
(*           while len(chain) >= 2 and cross(chain[-2], chain[-1], r) <= 0:*)
(*               chain.pop()                                               *)
(*           chain.append(r)                                               *)
(*       chains.append(chain[:-1])                                         *)
(*   return chains[0] + chains[1]                                          *)
(*                                                                         *)
(* One point per step; the while loop is the one recursive Pop. Points are *)
(* pairs <<x, y>>, sorted by x then y. Collinear sets are outside the      *)
(* spec: the gift wrap that defines the original behaviour stops early or  *)
(* never stops on them.                                                    *)
(*                                                                         *)
(* Upper = TRUE is hull_monotone. Upper = FALSE is hull_lower_decoy: the   *)
(* reversed pass is skipped, so the upper hull is lost                     *)
(* (ConvexHullMonotone_decoy.cfg). The clockwise decoy has no model loop;  *)
(* it is checked in Python.                                                *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxPts, Upper

Grid == { <<x, y>> : x \in 0..3, y \in 0..3 }

Cross(o, p, q) == (p[1] - o[1]) * (q[2] - o[2]) - (p[2] - o[2]) * (q[1] - o[1])

NoThreeCollinear(S) ==
    \A p, q, r \in S : (p # q /\ q # r /\ p # r) => Cross(p, q, r) # 0

Less(p, q) == p[1] < q[1] \/ (p[1] = q[1] /\ p[2] < q[2])

MinPt(S) == CHOOSE p \in S : \A q \in S : p = q \/ Less(p, q)

RECURSIVE SortSet(_)
SortSet(S) == IF S = {} THEN <<>> ELSE LET m == MinPt(S) IN <<m>> \o SortSet(S \ {m})

RECURSIVE Rev(_)
Rev(t) == IF t = <<>> THEN <<>> ELSE Rev(Tail(t)) \o <<Head(t)>>

\* oracle_convex_hull: an edge p -> q has every other point strictly on its left
RECURSIVE Walk(_, _, _, _)
Walk(S, p0, p, acc) ==
    LET nxt == CHOOSE q \in S : q # p /\ \A r \in S \ {p, q} : Cross(p, q, r) > 0
    IN IF nxt = p0 THEN Append(acc, p) ELSE Walk(S, p0, nxt, Append(acc, p))

Oracle(S) == Walk(S, MinPt(S), MinPt(S), <<>>)

\* the while loop: pop until the last two points and r turn strictly left
RECURSIVE Pop(_, _)
Pop(ch, r) ==
    IF Len(ch) >= 2 /\ Cross(ch[Len(ch) - 1], ch[Len(ch)], r) <= 0
    THEN Pop(SubSeq(ch, 1, Len(ch) - 1), r)
    ELSE ch

VARIABLES S, pts, pass, idx, chain, lower
vars == <<S, pts, pass, idx, chain, lower>>

Init ==
    /\ S \in { T \in SUBSET Grid : Cardinality(T) \in 2..MaxPts /\ NoThreeCollinear(T) }
    /\ pts = SortSet(S)
    /\ pass = 1
    /\ idx = 1
    /\ chain = <<>>
    /\ lower = <<>>

Order(ps) == IF ps = 1 THEN pts ELSE Rev(pts)

Step ==
    /\ pass \in 1..2 /\ idx <= Len(pts)
    /\ chain' = Append(Pop(chain, Order(pass)[idx]), Order(pass)[idx])
    /\ idx' = idx + 1
    /\ UNCHANGED <<S, pts, pass, lower>>

\* end of a pass: drop the last point of the chain (the first of the next one)
NextPass ==
    /\ pass = 1 /\ idx > Len(pts)
    /\ lower' = SubSeq(chain, 1, Len(chain) - 1)
    /\ pass' = IF Upper THEN 2 ELSE 3
    /\ idx' = 1
    /\ chain' = <<>>
    /\ UNCHANGED <<S, pts>>

Finish ==
    /\ pass = 2 /\ idx > Len(pts)
    /\ lower' = lower \o SubSeq(chain, 1, Len(chain) - 1)
    /\ pass' = 3
    /\ UNCHANGED <<S, pts, idx, chain>>

Done == pass = 3 /\ UNCHANGED vars

Next == Step \/ NextPass \/ Finish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step \/ NextPass \/ Finish)

-----------------------------------------------------------------------------
TypeOK ==
    /\ S \subseteq Grid
    /\ pass \in 1..3
    /\ idx \in 1..(MaxPts + 1)

\* the chain is a subset of the points scanned so far, in scan order, strictly left turns
ChainConvex ==
    \A t \in 1..(Len(chain) - 2) : Cross(chain[t], chain[t + 1], chain[t + 2]) > 0

\* the whole answer is the oracle's hull
FinalCorrect == pass = 3 => lower = Oracle(S)

Terminates == <>(pass = 3)
=============================================================================
