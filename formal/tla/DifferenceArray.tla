------------------------- MODULE DifferenceArray -------------------------
(***************************************************************************)
(* ranges_prefix as a state machine, checked against the range-increment   *)
(* oracle for every n <= MaxN and every update list of length <= MaxU over *)
(* the triples <<l, r, v>> with 0 <= l <= r <= n and v in Vals.             *)
(* The machine applies each update to the difference array (diff[l + 1]    *)
(* += v, diff[r + 1] -= v), then runs the prefix pass that materialises the *)
(* result. WrongEnd = TRUE is ranges_end_sign_decoy: the end marker is     *)
(* added instead of subtracted (TLC should report a violation).            *)
(* 1-based: Python diff[i] is diff[i + 1] here.                             *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxN, MaxU, Vals, WrongEnd

Triples(n) ==
    { t \in {<<l, r, v>> : l \in 0..n, r \in 0..n, v \in Vals} : t[1] <= t[2] }

UpdateLists(n) == UNION { [1..m -> Triples(n)] : m \in 0..MaxU }

VARIABLES n, ups, j, diff, i, out, pc
vars == <<n, ups, j, diff, i, out, pc>>

Init ==
    /\ n \in 0..MaxN
    /\ ups \in UpdateLists(n)
    /\ j = 1
    /\ diff = [p \in 1..n + 1 |-> 0]
    /\ i = 0
    /\ out = <<>>
    /\ pc = IF Len(ups) = 0 THEN "prefix" ELSE "apply"

\* one update: the start marker added, the end marker added or (correctly) subtracted
Apply ==
    /\ pc = "apply"
    /\ j <= Len(ups)
    /\ LET u == ups[j]
       IN /\ diff' = [p \in 1..n + 1 |->
                         diff[p]
                             + (IF p = u[1] + 1 THEN u[3] ELSE 0)
                             + (IF p = u[2] + 1 THEN (IF WrongEnd THEN u[3] ELSE -u[3]) ELSE 0)]
          /\ j' = j + 1
          /\ pc' = IF j' > Len(ups) THEN "prefix" ELSE "apply"
          /\ UNCHANGED <<n, ups, i, out>>

\* the prefix pass: out[k] is the running total of diff[1..k]
Prefix ==
    /\ pc = "prefix"
    /\ i < n
    /\ i' = i + 1
    /\ out' = Append(out, (IF i = 0 THEN 0 ELSE out[Len(out)]) + diff[i + 1])
    /\ pc' = IF i' = n THEN "done" ELSE "prefix"
    /\ UNCHANGED <<n, ups, j, diff>>

\* past the end of the prefix pass
Finish ==
    /\ pc = "prefix"
    /\ i = n
    /\ pc' = "done"
    /\ UNCHANGED <<n, ups, j, diff, i, out>>

Done == pc = "done" /\ UNCHANGED vars

Next == Apply \/ Prefix \/ Finish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Apply \/ Prefix \/ Finish)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxN
    /\ ups \in UpdateLists(n)
    /\ j \in 1..Len(ups) + 1
    /\ DOMAIN diff = 1..n + 1
    /\ i \in 0..n
    /\ Len(out) = i
    /\ pc \in {"apply", "prefix", "done"}

\* the array after the first m updates: position p (1-based) holds the sum of
\* the v with l < p <= r
RECURSIVE Applied(_, _, _)
Applied(nn, seq, m) ==
    IF m = 0
    THEN [p \in 1..nn |-> 0]
    ELSE LET prev == Applied(nn, seq, m - 1)
             u == seq[m]
         IN [p \in 1..nn |-> prev[p] + (IF u[1] < p /\ p <= u[2] THEN u[3] ELSE 0)]

\* the difference sequence of an array: prefix sums give the array back
Diff(arr, nn) ==
    [p \in 1..nn + 1 |->
        IF nn = 0 THEN 0
        ELSE IF p = 1 THEN arr[1]
        ELSE IF p = nn + 1 THEN -arr[nn]
        ELSE arr[p] - arr[p - 1]]

\* during the applies, diff is exactly the difference sequence of what they built
ApplyCorrect ==
    pc = "apply" => diff = Diff(Applied(n, ups, j - 1), n)

\* the prefix pass, so far, is the materialised array
PrefixCorrect ==
    pc /= "apply" =>
        out = [p \in 1..Len(out) |-> Applied(n, ups, Len(ups))[p]]

FinalCorrect == pc = "done" => out = Applied(n, ups, Len(ups))

Terminates == <>(pc = "done")
=============================================================================
