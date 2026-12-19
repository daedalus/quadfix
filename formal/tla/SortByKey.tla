------------------------------ MODULE SortByKey -----------------------------
(***************************************************************************)
(* sbk_merge from library.toml as a state machine, checked against the     *)
(* `sort_by_key` specification on every input of length <= MaxLen with     *)
(* keys in -Span..Span. A row is <<key, tag>>, tag its input position, so  *)
(* stability is visible: equal keys must keep increasing tags.             *)
(*                                                                         *)
(*   def sbk_merge(rows, k):                                               *)
(*       src = list(rows); n = len(src); width = 1                         *)
(*       while width < n:                                                  *)
(*           dst = []                                                      *)
(*           for lo in range(0, n, 2 * width):                             *)
(*               mid = min(lo + width, n); hi = min(lo + 2 * width, n)     *)
(*               i = lo; j = mid                                           *)
(*               while i < mid and j < hi:                                 *)
(*                   if src[j][k] < src[i][k]:     # <= in the decoy       *)
(*                       dst.append(src[j]); j += 1                        *)
(*                   else: dst.append(src[i]); i += 1                      *)
(*               dst.extend(src[i:mid])                                    *)
(*               dst.extend(src[j:hi])                                     *)
(*           src = dst; width *= 2                                         *)
(*       return src                                                        *)
(*                                                                         *)
(* TieRight = FALSE is sbk_merge.                                          *)
(* TieRight = TRUE  is sbk_merge_tie_decoy: a tie takes the right row,     *)
(* keys <<0, 0>> come out with tags <<1, 0>> (SortByKey_decoy.cfg).        *)
(* Python index k is TLA+ index k + 1; src[i:mid] is SubSeq(src, i+1, mid).*)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS Span, MaxLen, TieRight

Vals == -Span..Span
Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }
Rows(keys) == [p \in 1..Len(keys) |-> <<keys[p], p - 1>>]
Key(r) == r[1]
Tag(r) == r[2]

Min2(x, y) == IF x < y THEN x ELSE y
Tags(s) == { Tag(s[p]) : p \in 1..Len(s) }
\* sorted by key; on equal keys, input order (tags increase)
StableSorted(s) ==
    \A p \in 1..(Len(s) - 1) :
        \/ Key(s[p]) < Key(s[p+1])
        \/ Key(s[p]) = Key(s[p+1]) /\ Tag(s[p]) < Tag(s[p+1])
KeysSorted(s) == \A p \in 1..(Len(s) - 1) : Key(s[p]) <= Key(s[p+1])
\* a permutation of the rows: tags are distinct, so the same tags suffice
SameRows(s, t) == Len(s) = Len(t) /\ Tags(s) = Tags(t) /\ \A p \in 1..Len(s) : s[p] = t[Tag(s[p]) + 1]

\* oracle_sort_by_key: sorted(rows, key=lambda r: r[k]), which is stable.
IsStableSortOf(s, t) == SameRows(s, t) /\ StableSorted(s)

VARIABLES a, src, dst, width, lo, mid, hi, i, j, pc
vars == <<a, src, dst, width, lo, mid, hi, i, j, pc>>

n == Len(a)

Init ==
    /\ a \in { Rows(keys) : keys \in Inputs }
    /\ src = a
    /\ dst = << >>
    /\ width = 1
    /\ lo = 0 /\ mid = 0 /\ hi = 0 /\ i = 0 /\ j = 0
    /\ pc = "outer"

\* while width < n: dst = []
OuterStep ==
    /\ pc = "outer"
    /\ IF width >= n
       THEN pc' = "done" /\ UNCHANGED <<dst, lo>>
       ELSE dst' = << >> /\ lo' = 0 /\ pc' = "block"
    /\ UNCHANGED <<a, src, width, mid, hi, i, j>>

\* for lo in range(0, n, 2 * width): set up one pair of runs
BlockStep ==
    /\ pc = "block"
    /\ IF lo >= n
       THEN /\ src' = dst /\ width' = 2 * width /\ pc' = "outer"
            /\ UNCHANGED <<mid, hi, i, j>>
       ELSE /\ mid' = Min2(lo + width, n)
            /\ hi' = Min2(lo + 2 * width, n)
            /\ i' = lo
            /\ j' = Min2(lo + width, n)
            /\ pc' = "merge"
            /\ UNCHANGED <<src, width>>
    /\ UNCHANGED <<a, dst, lo>>

\* one comparison, or the tails once a run is used up
MergeStep ==
    /\ pc = "merge"
    /\ IF i < mid /\ j < hi
       THEN IF IF TieRight THEN Key(src[j + 1]) <= Key(src[i + 1])
                            ELSE Key(src[j + 1]) < Key(src[i + 1])
            THEN dst' = Append(dst, src[j + 1]) /\ j' = j + 1 /\ UNCHANGED <<i, lo, pc>>
            ELSE dst' = Append(dst, src[i + 1]) /\ i' = i + 1 /\ UNCHANGED <<j, lo, pc>>
       ELSE /\ dst' = dst \o SubSeq(src, i + 1, mid)
                          \o SubSeq(src, j + 1, hi)
            /\ lo' = lo + 2 * width
            /\ pc' = "block"
            /\ UNCHANGED <<i, j>>
    /\ UNCHANGED <<a, src, width, mid, hi>>

Done == pc = "done" /\ UNCHANGED vars

Next == OuterStep \/ BlockStep \/ MergeStep \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(OuterStep \/ BlockStep \/ MergeStep)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in { Rows(keys) : keys \in Inputs }
    /\ width \in {1, 2, 4, 8, 16}
    /\ pc \in {"outer", "block", "merge", "done"}

FinalCorrect == pc = "done" => IsStableSortOf(src, a)

\* Between passes src is a permutation of a, stably sorted in runs of `width`.
RunsSorted ==
    (~TieRight /\ pc = "outer") =>
        /\ SameRows(src, a)
        /\ \A k \in 0..((n - 1) \div width) :
             StableSorted(SubSeq(src, k * width + 1, Min2((k + 1) * width, n)))

\* Merging: dst is the sorted runs before lo, then a stably sorted prefix of
\* the current pair, every key of it <= the keys still to take.
MergeInvariant ==
    (~TieRight /\ pc = "merge") =>
        LET part == SubSeq(dst, lo + 1, Len(dst))
            rest == SubSeq(src, i + 1, mid) \o SubSeq(src, j + 1, hi)
        IN  /\ Len(dst) = lo + (i - lo) + (j - mid)
            /\ StableSorted(part)
            /\ \A p \in 1..Len(part), q \in 1..Len(rest) : Key(part[p]) <= Key(rest[q])

\* O(n log n): each pass appends n items, and there are ceil(log2 n) passes.
Bounded == Len(dst) <= n /\ width <= 2 * MaxLen

Terminates == <>(pc = "done")
=============================================================================
