---------------------------- MODULE CountInversions ----------------------------
(***************************************************************************)
(* inversions_merge from library.toml (numeric path) as a state machine,   *)
(* checked against the `count_inversions` specification on every input of  *)
(* length <= MaxLen over Vals. Bottom-up merge sort, one comparison or one *)
(* tail flush per step.                                                    *)
(*                                                                         *)
(*   width = 1                                                             *)
(*   while width < n:                                                      *)
(*       for lo in range(0, n, 2 * width):                                 *)
(*           merge src[lo:mid] and src[mid:hi] into dst:                   *)
(*               if src[j] < src[i]: total += mid - i; take src[j]        *)
(*               else: take src[i]                                         *)
(*       src = dst; width *= 2                                             *)
(*                                                                         *)
(* Positions are 0-based in the comments and in lo, mid, hi; src[p] is     *)
(* written src[p + 1] below (TLA+ sequences start at 1).                   *)
(*                                                                         *)
(* Strict = TRUE  is `<` on the jump test. Strict = FALSE is               *)
(* inversions_ties_decoy: `<=` counts equal values (CountInversions_decoy  *)
(* .cfg). The adjacent-only decoy has no merge; it is checked in Python.   *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, Strict

Vals == 0..3

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

Min(x, y) == IF x < y THEN x ELSE y

\* oracle_count_inversions: pairs p < q with a[p] > a[q].
Pairs(a) == { pq \in (1..Len(a)) \X (1..Len(a)) : pq[1] < pq[2] /\ a[pq[1]] > a[pq[2]] }

\* the pairs that lie inside one block of w positions (0-based p \div w = q \div w)
SameBlock(a, w) == { pq \in Pairs(a) : (pq[1] - 1) \div w = (pq[2] - 1) \div w }

Count(s, v) == Cardinality({ p \in 1..Len(s) : s[p] = v })

VARIABLES a, src, dst, width, lo, i, j, total, steps
vars == <<a, src, dst, width, lo, i, j, total, steps>>

n == Len(a)
mid == Min(lo + width, n)
hi == Min(lo + 2 * width, n)

Init ==
    /\ a \in Inputs
    /\ src = a
    /\ dst = <<>>
    /\ width = 1
    /\ lo = 0
    /\ i = 0
    /\ j = Min(1, Len(a))
    /\ total = 0
    /\ steps = 0

\* the block at lo starts: its two cursors sit at lo and mid
Cursors(l, w) == i' = l /\ j' = Min(l + w, n)

Compare ==
    /\ width < n
    /\ i < mid /\ j < hi
    /\ IF IF Strict THEN src[j + 1] < src[i + 1] ELSE src[j + 1] <= src[i + 1]
       THEN /\ total' = total + (mid - i)
            /\ dst' = Append(dst, src[j + 1])
            /\ j' = j + 1
            /\ i' = i
       ELSE /\ dst' = Append(dst, src[i + 1])
            /\ i' = i + 1
            /\ j' = j
            /\ total' = total
    /\ steps' = steps + 1
    /\ UNCHANGED <<a, src, width, lo>>

\* one run is used up: copy the rest of the other, then move to the next block
\* (or to the next level)
Flush ==
    /\ width < n
    /\ ~(i < mid /\ j < hi)
    /\ LET d == dst \o SubSeq(src, i + 1, mid) \o SubSeq(src, j + 1, hi)
           nlo == lo + 2 * width
       IN IF nlo < n
          THEN /\ dst' = d
               /\ lo' = nlo
               /\ i' = nlo
               /\ j' = Min(nlo + width, n)
               /\ UNCHANGED <<src, width>>
          ELSE /\ src' = d
               /\ dst' = <<>>
               /\ width' = 2 * width
               /\ lo' = 0
               /\ i' = 0
               /\ j' = Min(2 * width, n)
    /\ UNCHANGED <<a, total, steps>>

Done == width >= n /\ UNCHANGED vars

Next == Compare \/ Flush \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Compare \/ Flush)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ src \in Seq(Vals)
    /\ dst \in Seq(Vals)
    /\ total \in 0..(MaxLen * MaxLen)

\* At the start of every level, src is the input cut into blocks of `width`,
\* each block sorted with the same values, and total counts exactly the
\* inversions inside one block.
AtLevelStart == lo = 0 /\ dst = <<>> /\ i = 0
LevelInvariant ==
    AtLevelStart =>
        /\ Len(src) = n
        /\ total = Cardinality(SameBlock(a, width))
        /\ \A p, q \in 1..n :
              (p < q /\ (p - 1) \div width = (q - 1) \div width) => src[p] <= src[q]
        /\ \A b \in 0..((n - 1) \div width) :
              \A v \in Vals :
                  Cardinality({ p \in 1..n : (p - 1) \div width = b /\ src[p] = v })
                = Cardinality({ p \in 1..n : (p - 1) \div width = b /\ a[p] = v })

\* the output of the merge in progress (dst from position lo on) is non-decreasing
DstSorted == \A p, q \in (lo + 1)..Len(dst) : p < q => dst[p] <= dst[q]

FinalCorrect == (width >= n) => total = Cardinality(Pairs(a))

Terminates == <>(width >= n)
=============================================================================
