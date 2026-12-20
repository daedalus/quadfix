------------------------------ MODULE Cache ------------------------------
(***************************************************************************)
(* ResultCache from cache.py (--cache) as a state machine: a bounded      *)
(* store of key -> value, least recently used first, replayed over every  *)
(* script of at most MaxOps get and put operations.                        *)
(*                                                                        *)
(*   def get(key):                                                        *)
(*       if key not in entries: return None                                *)
(*       value = entries.pop(key)                                          *)
(*       entries[key] = value      # most recently used last              *)
(*       return value                                                     *)
(*                                                                        *)
(*   def put(key, value):                                                 *)
(*       entries.pop(key, None)                                            *)
(*       entries[key] = value                                             *)
(*       while len(entries) > MAX_ENTRIES:                                 *)
(*           del entries[next(iter(entries))]  # the least recently used  *)
(*                                                                        *)
(* None (a miss) is modelled by MISS. Each get appends its answer to      *)
(* `answers`, in order.                                                   *)
(*                                                                        *)
(* Collide = TRUE answers a get from the first entry without checking the *)
(* key, as a hash collision returns another function's result:            *)
(* Cache_collide_decoy.cfg.                                               *)
(* NoRemove = TRUE leaves the old entry in place on a put, so a get finds *)
(* the stale one: Cache_noremove_decoy.cfg.                                *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS Keys, Vals, MaxEntries, MaxOps, Collide, NoRemove

MISS == -1  \* a get on an absent key (Python's None); the cfgs keep Vals above it
NONE == -2  \* no put of the key yet; likewise outside Vals

Get(k) == [kind |-> "get", key |-> k]
Put(k, v) == [kind |-> "put", key |-> k, value |-> v]
Operations == {Get(k) : k \in Keys} \cup {Put(k, v) : k \in Keys, v \in Vals}
Scripts == UNION {[1..n -> Operations] : n \in 0..MaxOps}

VARIABLES ops, i, store, answers
vars == <<ops, i, store, answers>>

Init ==
    /\ ops \in Scripts
    /\ i = 1
    /\ store = <<>>
    /\ answers = <<>>

\* 1-based position of k in the store, 0 when absent (in a decoy, the first)
Position(k) ==
    CHOOSE p \in 0..Len(store) :
        \/ /\ p = 0
           /\ \A j \in 1..Len(store) : store[j].key /= k
        \/ /\ p > 0
           /\ store[p].key = k

RemoveAt(s, p) ==
    LET before == IF p > 1 THEN SubSeq(s, 1, p - 1) ELSE <<>>
        after == IF p < Len(s) THEN SubSeq(s, p + 1, Len(s)) ELSE <<>>
    IN before \o after

\* One operation: a get answers and moves a hit to the end, a put stores at
\* the end and drops the front past MaxEntries.
Step ==
    /\ i <= Len(ops)
    /\ LET op == ops[i]
           p == Position(op.key)
       IN IF op.kind = "get"
          THEN LET answer == IF Collide
                             THEN IF Len(store) > 0 THEN store[1].value ELSE MISS
                             ELSE IF p > 0 THEN store[p].value ELSE MISS
                   hit == p > 0 /\ ~Collide
               IN /\ answers' = Append(answers, answer)
                  /\ store' = IF hit
                              THEN Append(
                                       RemoveAt(store, p),
                                       [key |-> op.key, value |-> store[p].value]
                                   )
                              ELSE store
          ELSE LET added == IF NoRemove THEN store ELSE RemoveAt(store, p)
                   grown == Append(added, [key |-> op.key, value |-> op.value])
               IN /\ answers' = answers
                  /\ store' = IF Len(grown) > MaxEntries THEN Tail(grown) ELSE grown
    /\ i' = i + 1
    /\ UNCHANGED ops

Done == i > Len(ops) /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ ops \in Scripts
    /\ i \in 1..(MaxOps + 1)
    /\ store \in Seq([key : Keys, value : Vals])
    /\ answers \in Seq(Vals \cup {MISS})

Bounded == Len(store) <= MaxEntries

GetCount(j) == Cardinality({m \in 1..j : ops[m].kind = "get"})

\* one answer per get so far
AnswersCount == Len(answers) = GetCount(i - 1)

\* the value of the last put of k before operation j, NONE if there was none
LastPut(k, j) ==
    CHOOSE v \in Vals \cup {NONE} :
        \/ /\ v = NONE
           /\ \A m \in 1..(j - 1) : ~(ops[m].kind = "put" /\ ops[m].key = k)
        \/ /\ v \in Vals
           /\ \E m \in 1..(j - 1) :
                /\ ops[m].kind = "put"
                /\ ops[m].key = k
                /\ ops[m].value = v
                /\ \A r \in (m + 1)..(j - 1) : ~(ops[r].kind = "put" /\ ops[r].key = k)

\* the safety property: a hit is the latest put of its key, never a stale one
\* (a miss is always allowed)
NoStaleAnswer ==
    \A m \in 1..(i - 1) :
        ops[m].kind = "get" =>
            \/ answers[GetCount(m)] = MISS
            \/ answers[GetCount(m)] = LastPut(ops[m].key, m)

\* the position of k's last use before operation j, 0 if never used
LastUse(k, j) ==
    CHOOSE m \in 0..(j - 1) :
        \/ /\ m = 0
           /\ \A r \in 1..(j - 1) : ops[r].key /= k
        \/ /\ m > 0
           /\ ops[m].key = k
           /\ \A r \in (m + 1)..(j - 1) : ops[r].key /= k

DistinctKeys == \A p, q \in 1..Len(store) : p < q => store[p].key /= store[q].key

ValuesAreLastPut == \A j \in 1..Len(store) : store[j].value = LastPut(store[j].key, i)

\* least recently used first
OrderedByRecency ==
    \A j \in 1..(Len(store) - 1) : LastUse(store[j].key, i) < LastUse(store[j + 1].key, i)

Terminates == <>(i > Len(ops))
=============================================================================
