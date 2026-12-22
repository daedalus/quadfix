--------------------------- MODULE IntervalColoring ---------------------------
(***************************************************************************)
(* color_heap from library.toml as a state machine, checked against the     *)
(* `interval_coloring` specification on every list of <= MaxSpans spans     *)
(* [start, end) with 0 <= start < end <= MaxEnd. The two heaps are sets:    *)
(* only their minimum is read.                                              *)
(*                                                                          *)
(*   for i in sorted(range(len(spans)), key=lambda i: spans[i][0]):         *)
(*       start, end = spans[i]                                              *)
(*       while busy and busy[0][0] <= start:                                *)
(*           heapq.heappush(free, heapq.heappop(busy)[1])                   *)
(*       c = heapq.heappop(free) if free else len(busy)                     *)
(*       colors[i] = c                                                      *)
(*       heapq.heappush(busy, (end, c))                                     *)
(*                                                                          *)
(* Touching = TRUE releases only spans ending before the start              *)
(* (color_touching_decoy): [0, 1) and [1, 2) get two colors                 *)
(* (IntervalColoring_decoy.cfg).                                            *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxSpans, MaxEnd, Touching

Spans == {p \in (0..MaxEnd) \X (0..MaxEnd) : p[1] < p[2]}
Inputs == UNION { [1..n -> Spans] : n \in 0..MaxSpans }

Min(S) == CHOOSE x \in S : \A y \in S : x <= y

\* spans before p in the stable start order
Before(w, p) == {q \in 1..Len(w) : w[q][1] < w[p][1] \/ (w[q][1] = w[p][1] /\ q < p)}
At(w, r) == CHOOSE p \in 1..Len(w) : Cardinality(Before(w, p)) = r - 1

RECURSIVE Oracle(_, _)
Oracle(w, p) == Min(0..Len(w) \ {Oracle(w, q) : q \in {q \in Before(w, p) : w[q][2] > w[p][1]}})

VARIABLES w, r, busy, free, colors, pc
vars == <<w, r, busy, free, colors, pc>>

Init ==
    /\ w \in Inputs
    /\ r = 1
    /\ busy = {}
    /\ free = {}
    /\ colors = [p \in 1..Len(w) |-> -1]
    /\ pc = "place"

Start == w[At(w, r)][1]
Ended == {b \in busy : IF Touching THEN b[1] < Start ELSE b[1] <= Start}

Release ==
    /\ pc = "place" /\ r <= Len(w) /\ Ended # {}
    /\ LET b == CHOOSE b \in Ended : \A d \in Ended : b[1] < d[1] \/ (b[1] = d[1] /\ b[2] <= d[2])
       IN busy' = busy \ {b} /\ free' = free \cup {b[2]}
    /\ UNCHANGED <<w, r, colors, pc>>

Place ==
    /\ pc = "place" /\ r <= Len(w) /\ Ended = {}
    /\ LET p == At(w, r)
           c == IF free # {} THEN Min(free) ELSE Cardinality(busy)
       IN /\ colors' = [colors EXCEPT ![p] = c]
          /\ busy' = busy \cup {<<w[p][2], c>>}
          /\ free' = free \ {c}
    /\ r' = r + 1
    /\ UNCHANGED <<w, pc>>

Finish ==
    /\ pc = "place" /\ r > Len(w)
    /\ pc' = "done"
    /\ UNCHANGED <<w, r, busy, free, colors>>

Done == pc = "done" /\ UNCHANGED vars

Next == Release \/ Place \/ Finish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Release \/ Place \/ Finish)

-----------------------------------------------------------------------------
TypeOK ==
    /\ r \in 1..(Len(w) + 1)
    /\ colors \in [1..Len(w) -> -1..MaxSpans]
    /\ pc \in {"place", "done"}

\* every color handed out is held by one open span or free, never both
HeapsPartition ==
    LET held == {b[2] : b \in busy}
    IN /\ Cardinality(held) = Cardinality(busy)
       /\ held \cap free = {}
       /\ held \cup free = 0..(Cardinality(busy) + Cardinality(free) - 1)

Proper == \A p, q \in 1..Len(w) :
    (p # q /\ colors[p] >= 0 /\ colors[p] = colors[q]) => (w[p][2] <= w[q][1] \/ w[q][2] <= w[p][1])

FinalCorrect == pc = "done" => \A p \in 1..Len(w) : colors[p] = Oracle(w, p)

Terminates == <>(pc = "done")
=============================================================================
