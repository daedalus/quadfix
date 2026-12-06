---------------------------- MODULE CongruentBuckets ----------------------------
(***************************************************************************)
(* congruent_buckets from library.toml (exact int path, len >= 2) as a     *)
(* state machine, checked against the `congruent_pairs` specification on   *)
(* every list of length 2..MaxLen over Vals and every modulus in Mods.     *)
(*                                                                         *)
(*   keys = [x % modulus for x in a]                                       *)
(*   for i, key in enumerate(keys):            # build                     *)
(*       bucket = buckets.setdefault(key, []); slot.append(len(bucket))    *)
(*       bucket.append(i)                                                  *)
(*   for i, key in enumerate(keys):            # emit                      *)
(*       for j in buckets[key][slot[i] + 1:]: result.append((i, j))        *)
(*                                                                         *)
(* One index per step. Lists shorter than two return [] before the modulus *)
(* is touched, so they are outside the model. The modulus is positive:     *)
(* TLA+ `%` needs it, and the Python path is the same for a negative one   *)
(* (the residue is taken with Python's floor modulo).                      *)
(*                                                                         *)
(* ByIndex = TRUE is congruent_buckets. ByIndex = FALSE is                 *)
(* congruent_order_decoy: the pairs of one bucket are emitted together, in *)
(* key order (CongruentBuckets_decoy.cfg). The equal-values decoy has no   *)
(* buckets; it is checked in Python.                                       *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, ByIndex

\* the cfg parser rejects negative literals, so the values are fixed here
Vals == -2..3
Mods == 1..3

Inputs == UNION { [1..k -> Vals] : k \in 2..MaxLen }

MinOf(S) == CHOOSE v \in S : \A w \in S : v <= w

\* oracle_congruent_pairs: i < j with the modulus dividing a[i] - a[j], by i then j
RECURSIVE OracleUpTo(_, _, _)
OracleUpTo(a, m, e) ==
    IF e = 0 THEN <<>>
    ELSE LET js == { j \in (e + 1)..Len(a) : (a[e] - a[j]) % m = 0 }
             RECURSIVE Asc(_)
             Asc(S) == IF S = {} THEN <<>> ELSE LET q == MinOf(S) IN <<q>> \o Asc(S \ {q})
             row == Asc(js)
         IN OracleUpTo(a, m, e - 1) \o [t \in 1..Len(row) |-> <<e, row[t]>>]

\* pairs of one bucket in index order, i before j
RECURSIVE BucketPairs(_)
BucketPairs(b) ==
    IF Len(b) <= 1 THEN <<>>
    ELSE [t \in 1..(Len(b) - 1) |-> <<b[1], b[t + 1]>>] \o BucketPairs(Tail(b))

VARIABLES a, m, i, buckets, slot, e, done, result
vars == <<a, m, i, buckets, slot, e, done, result>>

Key(x) == x % m

\* pairs (idx, later) of one bucket entry, later ones in order
LaterOf(idx) == SubSeq(buckets[Key(a[idx])], slot[idx] + 1, Len(buckets[Key(a[idx])]))

Init ==
    /\ a \in Inputs
    /\ m \in Mods
    /\ i = 1
    /\ buckets = [k \in 0..2 |-> <<>>]
    /\ slot = <<>>
    /\ e = 1
    /\ done = {}
    /\ result = <<>>

Build ==
    /\ i <= Len(a)
    /\ buckets' = [buckets EXCEPT ![Key(a[i])] = Append(@, i)]
    /\ slot' = Append(slot, Len(buckets[Key(a[i])]) + 1)
    /\ i' = i + 1
    /\ UNCHANGED <<a, m, e, done, result>>

EmitIndex ==
    /\ ByIndex /\ i > Len(a) /\ e <= Len(a)
    /\ LET later == LaterOf(e)
       IN result' = result \o [t \in 1..Len(later) |-> <<e, later[t]>>]
    /\ e' = e + 1
    /\ UNCHANGED <<a, m, i, buckets, slot, done>>

\* the decoy: the smallest key not yet emitted, all of its pairs at once
EmitBucket ==
    /\ ~ByIndex /\ i > Len(a)
    /\ LET keys == { Key(a[x]) : x \in 1..Len(a) } \ done
       IN /\ keys # {}
          /\ LET k == MinOf(keys)
             IN /\ done' = done \cup { k }
                /\ result' = result \o BucketPairs(buckets[k])
    /\ UNCHANGED <<a, m, i, buckets, slot, e>>

Finished == i > Len(a) /\ (IF ByIndex THEN e > Len(a) ELSE done = { Key(a[x]) : x \in 1..Len(a) })
Done == Finished /\ UNCHANGED vars

Next == Build \/ EmitIndex \/ EmitBucket \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Build \/ EmitIndex \/ EmitBucket)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ m \in Mods
    /\ i \in 1..(MaxLen + 1)

\* bucket k holds, in order, the indices scanned so far whose key is k
BucketsAreIndices ==
    \A k \in 0..2 : buckets[k] = LET S == { x \in 1..(i - 1) : Key(a[x]) = k }
                                        RECURSIVE Asc(_)
                                        Asc(T) == IF T = {} THEN <<>>
                                                  ELSE LET q == MinOf(T) IN <<q>> \o Asc(T \ {q})
                                    IN Asc(S)

\* slot[x] is the position of x in its own bucket
SlotIsPosition == \A x \in 1..(i - 1) : buckets[Key(a[x])][slot[x]] = x

\* the pairs emitted by index so far are the oracle's pairs for indices < e
ResultIsOracle == ByIndex => result = OracleUpTo(a, m, e - 1)

FinalCorrect == Finished => result = OracleUpTo(a, m, Len(a))

Terminates == <>Finished
=============================================================================
