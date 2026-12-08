------------------------------ MODULE PowerSwap ------------------------------
(***************************************************************************)
(* power_swap_pairs_rolling and power_swap_ordered_rolling from            *)
(* library.toml as a state machine, checked against the `power_swap_pairs` *)
(* and `power_swap_ordered` specifications (oracle_power_swap_pairs and    *)
(* oracle_power_swap_ordered, exact integer powers) for every n <= MaxN.   *)
(*                                                                         *)
(*   above = [1] * n                      # above[y] = y ** 0              *)
(*   for x in range(1, n):                                                 *)
(*       above = [p * y % n for p, y in zip(above[1:], range(x + 1, n+1))] *)
(*       row = accumulate(repeat(x, n - x), step, initial=pow(x, x, n))    *)
(*       next(row)                        # drop x ** x                    *)
(*       count += sum(map(eq, row, above))                                 *)
(*   pairs: count      ordered: n + 2 * count                              *)
(*                                                                         *)
(* The slice above[1:] is the dropped entry y = x; here above is indexed   *)
(* by y and only the entries y > x are read. The list comprehension is one *)
(* step (Pre), the row walk is one step per y (Walk), and sum(map(eq, ...)) *)
(* is the running count, so a step is one multiplication.                  *)
(*                                                                         *)
(* TLC integers are 32 bits: MaxN = 9 keeps y ** x below 2^31.            *)
(*                                                                         *)
(* Lag = TRUE is power_swap_pairs_stale_decoy (the list advances after the *)
(* row is counted); DiagTerm = FALSE is power_swap_ordered_no_diagonal_decoy; *)
(* Copies = 1 is power_swap_ordered_once_decoy. TLC should report a        *)
(* violation for each (the _decoy cfgs).                                   *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxN, Lag, DiagTerm, Copies

\* exact y ** x, as in the oracles
RECURSIVE Pow(_, _)
Pow(b, e) == IF e = 0 THEN 1 ELSE b * Pow(b, e - 1)

VARIABLES n, x, y, c, above, count, pc
vars == <<n, x, y, c, above, count, pc>>

Swap(a, b) == Pow(a, b) % n = Pow(b, a) % n

\* above = [p * y % n for ...]: one more power of every entry above x
Advance == [k \in 1..n |-> IF k > x THEN (above[k] * k) % n ELSE above[k]]

Init ==
    /\ n \in 1..MaxN
    /\ x = 1
    /\ y = 1
    /\ c = 1
    /\ above = [k \in 1..n |-> 1]
    /\ count = 0
    /\ pc = IF n = 1 THEN "done" ELSE "pre"

\* above = advance (the decoy advances after the row); row starts at pow(x, x, n)
Pre ==
    /\ pc = "pre"
    /\ above' = IF Lag THEN above ELSE Advance
    /\ y' = x
    /\ c' = Pow(x, x) % n
    /\ pc' = "walk"
    /\ UNCHANGED <<n, x, count>>

\* one accumulate step c * x % n, compared with above[y]
Walk ==
    /\ pc = "walk"
    /\ IF y < n
       THEN /\ y' = y + 1
            /\ c' = (c * x) % n
            /\ count' = count + IF (c * x) % n = above[y + 1] THEN 1 ELSE 0
            /\ UNCHANGED pc
       ELSE /\ pc' = "post"
            /\ UNCHANGED <<y, c, count>>
    /\ UNCHANGED <<n, x, above>>

\* end of the loop body: next x while x + 1 <= n - 1
Post ==
    /\ pc = "post"
    /\ above' = IF Lag THEN Advance ELSE above
    /\ IF x + 1 < n
       THEN x' = x + 1 /\ pc' = "pre"
       ELSE x' = x /\ pc' = "done"
    /\ UNCHANGED <<n, y, c, count>>

Done == pc = "done" /\ UNCHANGED vars

Next == Pre \/ Walk \/ Post \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Pre \/ Walk \/ Post)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 1..MaxN
    /\ x \in 1..MaxN
    /\ y \in 1..MaxN
    /\ c \in 0..(MaxN - 1)
    /\ count \in Nat
    /\ pc \in {"pre", "walk", "post", "done"}

\* While a row is walked, above[k] = k ** x (mod n) for every k above x.
AboveCorrect ==
    pc = "walk" => \A k \in (x + 1)..n : above[k] = Pow(k, x) % n

\* The running product is x ** y (mod n).
RowCorrect == pc = "walk" => c = Pow(x, y) % n

\* Pairs a < b already visited: all rows below x, the row x up to y while it is walked.
Visited(a, b) ==
    /\ a < b
    /\ \/ a < x
       \/ pc = "post" /\ a = x
       \/ pc = "walk" /\ a = x /\ b <= y

\* The count is the number of swapping pairs visited so far.
CountSoFar ==
    pc # "done" =>
        count = Cardinality({p \in (1..n) \X (1..n) : Visited(p[1], p[2]) /\ Swap(p[1], p[2])})

\* power_swap_pairs: the count is the oracle's.
FinalPairs ==
    pc = "done" =>
        count = Cardinality({p \in (1..n) \X (1..n) : p[1] < p[2] /\ Swap(p[1], p[2])})

\* power_swap_ordered: n + 2 * count is the oracle's, diagonal included.
FinalOrdered ==
    pc = "done" =>
        (IF DiagTerm THEN n ELSE 0) + Copies * count
            = Cardinality({p \in (1..n) \X (1..n) : Swap(p[1], p[2])})

Terminates == <>(pc = "done")
=============================================================================
