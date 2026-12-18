---------------------------- MODULE CountingSort ----------------------------
(***************************************************************************)
(* csort_counting from library.toml as a state machine, checked against    *)
(* the `counting_sort` specification on every input of length <= MaxLen   *)
(* with values in -Span..Span.                                             *)
(*                                                                         *)
(*   def csort_counting(a):                                                *)
(*       if not a: return []                                               *)
(*       lo = min(a); hi = max(a)          # lo = 0 in the decoy           *)
(*       if hi - lo > 2 * len(a): return sorted(a)   # not in the decoy    *)
(*       counts = [0] * (hi - lo + 1)                                      *)
(*       for x in a: counts[x - lo] += 1                                   *)
(*       out = []                                                          *)
(*       for c, k in enumerate(counts): out.extend([lo + c] * k)           *)
(*       return out                                                        *)
(*                                                                         *)
(* Offset = TRUE  is csort_counting.                                       *)
(* Offset = FALSE is csort_nooffset_decoy: counts = [0] * (hi + 1),        *)
(* indexed by x like Python (a negative x wraps from the end, an index     *)
(* out of range raises: pc = "raise") (CountingSort_decoy.cfg).            *)
(* The wide-range fallback is sorted(a), the oracle itself (SortSeq).      *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS Span, MaxLen, Offset

Vals == -Span..Span
Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

Min(s) == CHOOSE v \in {s[p] : p \in 1..Len(s)} : \A p \in 1..Len(s) : v <= s[p]
Max(s) == CHOOSE v \in {s[p] : p \in 1..Len(s)} : \A p \in 1..Len(s) : s[p] <= v

Count(s, v) == Cardinality({ p \in 1..Len(s) : s[p] = v })
Sorted(s) == \A p \in 1..(Len(s) - 1) : s[p] <= s[p+1]

\* oracle_counting_sort: sorted(a), i.e. sorted and with the same counts.
IsSortedOf(s, a, vs) ==
    /\ Sorted(s)
    /\ \A v \in Vals : Count(s, v) = IF v \in vs THEN Count(a, v) ELSE 0

\* `[c] * k` as a sequence.
Rep(c, k) == [p \in 1..k |-> c]

\* sorted(s): each value of Vals, ascending, repeated as often as in s.
RECURSIVE EmitFrom(_, _)
EmitFrom(v, s) == IF v > Span THEN << >> ELSE Rep(v, Count(s, v)) \o EmitFrom(v + 1, s)
SortSeq(s) == EmitFrom(-Span, s)

\* hi - lo > 2 * len(a): counters would outnumber the items (csort_counting only).
Wide(s) == Offset /\ Len(s) > 0 /\ Max(s) - Min(s) > 2 * Len(s)

VARIABLES a, lo, size, counts, i, c, out, pc
vars == <<a, lo, size, counts, i, c, out, pc>>

\* Python index of counts for x, or -1 if it raises.
Slot(x) ==
    IF Offset THEN x - lo
    ELSE IF 0 <= x /\ x < size THEN x
    ELSE IF -size <= x /\ x < 0 THEN size + x
    ELSE -1

Init ==
    /\ a \in Inputs
    /\ lo = IF Offset /\ Len(a) > 0 THEN Min(a) ELSE 0
    /\ size = IF Len(a) = 0 \/ Wide(a) THEN 0
              ELSE LET n == Max(a) - lo + 1 IN IF n > 0 THEN n ELSE 0
    /\ counts = [s \in 0..(size - 1) |-> 0]
    /\ i = 1
    /\ c = 0
    /\ out = IF Wide(a) THEN SortSeq(a) ELSE << >>
    /\ pc = IF Len(a) = 0 \/ Wide(a) THEN "done" ELSE "count"

\* for x in a: counts[x - lo] += 1
CountStep ==
    /\ pc = "count"
    /\ IF i > Len(a)
       THEN pc' = "emit" /\ UNCHANGED <<counts, i>>
       ELSE IF Slot(a[i]) = -1
            THEN pc' = "raise" /\ UNCHANGED <<counts, i>>
            ELSE /\ counts' = [counts EXCEPT ![Slot(a[i])] = @ + 1]
                 /\ i' = i + 1
                 /\ UNCHANGED pc
    /\ UNCHANGED <<a, lo, size, c, out>>

\* for c, k in enumerate(counts): out.extend([lo + c] * k)
EmitStep ==
    /\ pc = "emit"
    /\ IF c >= size
       THEN pc' = "done" /\ UNCHANGED <<c, out>>
       ELSE out' = out \o Rep(lo + c, counts[c]) /\ c' = c + 1 /\ UNCHANGED pc
    /\ UNCHANGED <<a, lo, size, counts, i>>

Done == pc \in {"done", "raise"} /\ UNCHANGED vars

Next == CountStep \/ EmitStep \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(CountStep \/ EmitStep)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ size \in 0..(2 * Span + 1)
    /\ counts \in [0..(size - 1) -> 0..MaxLen]
    /\ i \in 1..(MaxLen + 1)
    /\ c \in 0..(2 * Span + 1)
    /\ pc \in {"count", "emit", "done", "raise"}

NoRaise == pc # "raise"

FinalCorrect == pc = "done" => Len(out) = Len(a) /\ IsSortedOf(out, a, Vals)

\* Counting: counts[v - lo] is the number of v in the scanned prefix.
CountInvariant ==
    (Offset /\ pc = "count") =>
        \A s \in 0..(size - 1) : counts[s] = Count(SubSeq(a, 1, i - 1), lo + s)

\* Emitting: out is sorted(a) restricted to values below lo + c.
EmitInvariant ==
    (Offset /\ pc = "emit") => IsSortedOf(out, a, lo..(lo + c - 1))

\* O(n + range): one step per element, then one per value in lo..hi.
\* With the fallback the counters stay O(n): size <= 2 * len(a) + 1.
Bounded == size <= 2 * Span + 1 /\ c <= size

MemoryBounded == Offset => size <= 2 * Len(a) + 1

Terminates == <>(pc \in {"done", "raise"})
=============================================================================
