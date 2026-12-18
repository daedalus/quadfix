---------------------------- MODULE SubarrayXorK ----------------------------
(***************************************************************************)
(* sxk_prefix: prefix XORs counted in a dict; a[i:j] XORs to k when       *)
(* prefix[j] ^ prefix[i] = k. Checked against every run for every list of  *)
(* length <= MaxLen over 0..MaxVal and every k in 0..MaxVal.               *)
(* NoSeed = TRUE is the decoy without the {0: 1} seed, so a run starting   *)
(* at index 0 is never counted (TLC should report a violation of           *)
(* FinalCorrect).                                                          *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, MaxVal, NoSeed

Vals == 0..MaxVal
Inputs == UNION {[1..m -> Vals] : m \in 0..MaxLen}

\* bitwise XOR of naturals, one bit at a time
RECURSIVE Xor(_, _)
Xor(x, y) == IF x = 0 THEN y ELSE IF y = 0 THEN x
             ELSE 2 * Xor(x \div 2, y \div 2) + ((x + y) % 2)

\* XOR of a[lo + 1..hi]
RECURSIVE XorRange(_, _, _)
XorRange(a, lo, hi) == IF lo >= hi THEN 0 ELSE Xor(a[lo + 1], XorRange(a, lo + 1, hi))

\* runs ending at or before position i that XOR to k
RunsUpTo(a, i, k) == Cardinality({p \in (0..i) \X (0..i) : p[1] < p[2] /\ XorRange(a, p[1], p[2]) = k})

Oracle(a, k) == RunsUpTo(a, Len(a), k)

\* prefix XORs are < 2^bits: MaxVal = 3 keeps them in 0..3
Keys == 0..MaxVal

VARIABLES a, k, i, total, seen, count, pc
vars == <<a, k, i, total, seen, count, pc>>

Init ==
    /\ a \in Inputs
    /\ k \in Vals
    /\ i = 0
    /\ total = 0
    /\ seen = [v \in Keys |-> IF v = 0 /\ ~NoSeed THEN 1 ELSE 0]
    /\ count = 0
    /\ pc = IF Len(a) = 0 THEN "done" ELSE "loop"

Step ==
    /\ pc = "loop"
    /\ LET t == Xor(total, a[i + 1])
       IN /\ total' = t
          /\ count' = count + seen[Xor(t, k)]
          /\ seen' = [seen EXCEPT ![t] = @ + 1]
    /\ i' = i + 1
    /\ pc' = IF i + 1 = Len(a) THEN "done" ELSE "loop"
    /\ UNCHANGED <<a, k>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ k \in Vals
    /\ i \in 0..MaxLen
    /\ total \in Keys
    /\ count \in 0..MaxLen * MaxLen
    /\ pc \in {"loop", "done"}

\* seen[v] counts the prefixes a[:0..i] whose XOR is v
SeenCorrect == \A v \in Keys : seen[v] = Cardinality({p \in 0..i : XorRange(a, 0, p) = v})

CountCorrect == count = RunsUpTo(a, i, k)

FinalCorrect == pc = "done" => count = Oracle(a, k)

Terminates == <>(pc = "done")
=============================================================================
