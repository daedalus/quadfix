---------------------------- MODULE RunningMedian ----------------------------
(***************************************************************************)
(* median_heaps: a lower half (max-heap) and an upper half (min-heap),     *)
(* balanced so the lower half holds the middle item. The heaps are         *)
(* modelled as bags (value -> count): heapq only decides which equal item  *)
(* sits on top, never its value. Medians are doubled to stay integers.     *)
(* Upper = TRUE is the decoy that reports the upper middle item on even    *)
(* prefixes (TLC should report a violation of FinalCorrect).               *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, Vals, Upper

Inputs == UNION {[1..m -> Vals] : m \in 0..MaxLen}

EmptyBag == [v \in Vals |-> 0]
Size(b) == LET RECURSIVE S(_) S(T) == IF T = {} THEN 0
                                     ELSE LET v == CHOOSE x \in T : TRUE IN b[v] + S(T \ {v})
           IN S(Vals)
Max(b) == CHOOSE v \in Vals : b[v] > 0 /\ \A w \in Vals : b[w] > 0 => w <= v
Min(b) == CHOOSE v \in Vals : b[v] > 0 /\ \A w \in Vals : b[w] > 0 => v <= w
Add(b, v) == [b EXCEPT ![v] = @ + 1]
Del(b, v) == [b EXCEPT ![v] = @ - 1]

\* the items of a[1..i] as a bag
Prefix(a, i) == [v \in Vals |-> Cardinality({j \in 1..i : a[j] = v})]

\* the k-th smallest item of a[1..i] (k from 1)
Kth(a, i, k) == CHOOSE v \in Vals :
    /\ Cardinality({j \in 1..i : a[j] < v}) < k
    /\ Cardinality({j \in 1..i : a[j] <= v}) >= k

\* twice the median of a[1..i]
Doubled(a, i) == IF i % 2 = 1 THEN 2 * Kth(a, i, (i + 1) \div 2)
                 ELSE Kth(a, i, i \div 2) + Kth(a, i, i \div 2 + 1)

Oracle(a) == [i \in 1..Len(a) |-> Doubled(a, i)]

VARIABLES a, i, low, high, out, pc
vars == <<a, i, low, high, out, pc>>

Init ==
    /\ a \in Inputs
    /\ i = 0
    /\ low = EmptyBag
    /\ high = EmptyBag
    /\ out = <<>>
    /\ pc = IF Len(a) = 0 THEN "done" ELSE "push"

\* push into the upper half only above the lower half's top
Push ==
    /\ pc = "push"
    /\ LET x == a[i + 1]
       IN IF Size(low) > 0 /\ x > Max(low)
          THEN /\ high' = Add(high, x) /\ UNCHANGED low
          ELSE /\ low' = Add(low, x) /\ UNCHANGED high
    /\ i' = i + 1
    /\ pc' = "balance"
    /\ UNCHANGED <<a, out>>

Balance ==
    /\ pc = "balance"
    /\ IF Size(low) > Size(high) + 1
       THEN /\ low' = Del(low, Max(low)) /\ high' = Add(high, Max(low))
       ELSE IF Size(high) > Size(low)
            THEN /\ high' = Del(high, Min(high)) /\ low' = Add(low, Min(high))
            ELSE UNCHANGED <<low, high>>
    /\ pc' = "emit"
    /\ UNCHANGED <<a, i, out>>

Emit ==
    /\ pc = "emit"
    /\ out' = Append(out, IF Size(low) > Size(high) THEN 2 * Max(low)
                          ELSE IF Upper THEN 2 * Min(high)
                          ELSE Max(low) + Min(high))
    /\ pc' = IF i = Len(a) THEN "done" ELSE "push"
    /\ UNCHANGED <<a, i, low, high>>

Done == pc = "done" /\ UNCHANGED vars

Next == Push \/ Balance \/ Emit \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Push \/ Balance \/ Emit)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ i \in 0..MaxLen
    /\ pc \in {"push", "balance", "emit", "done"}

\* after the rebalance: the halves split the prefix, low below high, sizes balanced
Halves ==
    pc \in {"emit", "push", "done"} =>
        /\ [v \in Vals |-> low[v] + high[v]] = Prefix(a, i)
        /\ Size(low) - Size(high) \in {0, 1}
        /\ Size(high) > 0 => Max(low) <= Min(high)

FinalCorrect == pc = "done" => out = Oracle(a)

Terminates == <>(pc = "done")
=============================================================================
