------------------------ MODULE MedianPairwiseProduct --------------------------
(***************************************************************************)
(* median_pairwise_product_search from library.toml as a value binary      *)
(* search, checked against the median_pairwise_product specification (the  *)
(* sorted-products oracle below) for every sorted list of length 1..MaxLen *)
(* over 0..MaxVal (the sort itself is trivial and checked in Python).      *)
(*                                                                         *)
(*   rank = n^2 \div 2 + 1 (the upper middle when n^2 is even)             *)
(*   Count(v) = #{(i, j) : a[i] * a[j] <= v}   (the two-pointer sweep)     *)
(*   lo = 0, hi = a[n]^2; while lo < hi: mid = (lo + hi) \div 2;           *)
(*       Count(mid) >= rank ? hi = mid : lo = mid + 1                      *)
(*                                                                         *)
(* LowerMedian = 1 takes the lower middle instead (rank (n^2 + 1) \div 2), *)
(* which is median_pairwise_product_lower_decoy. TLC should report a       *)
(* violation (MedianPairwiseProduct_decoy.cfg): a = "0122" gives 1, not 2. *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxLen, MaxVal, LowerMedian

VARIABLES a, n, lo, hi, pc
vars == <<a, n, lo, hi, pc>>

\* the machine's rank: the upper middle, or the decoy's lower middle
Rank == IF LowerMedian = 1 THEN ((n * n) + 1) \div 2 ELSE (n * n) \div 2 + 1

\* the number of ordered pairs whose product is at most v
Count(v) == Cardinality({p \in ((1..n) \X (1..n)) : a[p[1]] * a[p[2]] <= v})

Products == {a[i] * a[j] : i \in 1..n, j \in 1..n}

\* the oracle: the upper middle of the sorted products (the unique product v
\* with Count(v - 1) < n^2 \div 2 + 1 <= Count(v))
OracleMedian ==
    CHOOSE v \in {p \in Products :
        Count(p - 1) < (n * n) \div 2 + 1 /\ Count(p) >= (n * n) \div 2 + 1} :
    TRUE

Init ==
    /\ n \in 1..MaxLen
    /\ a \in [1..n -> 0..MaxVal]
    /\ \A i \in 1..(n - 1) : a[i] <= a[i + 1]
    /\ lo = 0
    /\ hi = a[n] * a[n]
    /\ pc = "search"

Step ==
    /\ pc = "search"
    /\ lo < hi
    /\ IF Count((lo + hi) \div 2) >= Rank
       THEN hi' = (lo + hi) \div 2
            /\ UNCHANGED lo
       ELSE lo' = (lo + hi) \div 2 + 1
            /\ UNCHANGED hi
    /\ pc' = "search"
    /\ UNCHANGED <<a, n>>

Exit ==
    /\ pc = "search"
    /\ lo = hi
    /\ pc' = "done"
    /\ UNCHANGED <<a, n, lo, hi>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Exit \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step \/ Exit)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 1..MaxLen
    /\ a \in [1..n -> 0..MaxVal]
    /\ \A i \in 1..(n - 1) : a[i] <= a[i + 1]
    /\ lo \in 0..(a[n] * a[n])
    /\ hi \in 0..(a[n] * a[n])
    /\ lo <= hi
    /\ pc \in {"search", "done"}

\* the bracket: the rank-th smallest product stays inside (lo, hi]
Bracket ==
    /\ Count(hi) >= Rank
    /\ lo > 0 => Count(lo - 1) < Rank

\* Same result as the oracle.
FinalCorrect == pc = "done" => lo = OracleMedian

Terminates == <>(pc = "done")
=============================================================================
