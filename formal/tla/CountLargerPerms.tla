-------------------------- MODULE CountLargerPerms --------------------------
(***************************************************************************)
(* clp_multiset_rank as a state machine: at position i, every larger digit *)
(* e still available leaves (k-i)! * count[e] / den arrangements, all      *)
(* larger, with den = prod(count!) kept up to date (den / count[d]).       *)
(* The under-4-digit scan path is the reference and is not modelled.       *)
(* Checked against the oracle (distinct rearrangements of the digits that  *)
(* compare greater; equal length, so greater = lexicographically greater)  *)
(* for every digit sequence of length <= MaxLen over 0..MaxDigit.          *)
(* NoDivide = TRUE drops the division by the repeated digits' factorials   *)
(* (clp_positional_decoy's cousin: positions, not integers); Equal = TRUE  *)
(* counts the number itself (clp_equal_decoy). Either should make TLC      *)
(* report a violation of Inv.                                              *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, MaxDigit, NoDivide, Equal

Digits == 0..MaxDigit
Inputs == UNION {[1..k -> Digits] : k \in 0..MaxLen}

RECURSIVE Fact(_)
Fact(k) == IF k <= 1 THEN 1 ELSE k * Fact(k - 1)

RECURSIVE ProdFact(_, _)
ProdFact(c, x) == IF x < 0 THEN 1 ELSE Fact(c[x]) * ProdFact(c, x - 1)

\* arrangements of the rest after placing an available e: rest! * c[e] / den
Arr(c, e, rest, d) == IF NoDivide THEN Fact(rest) ELSE (Fact(rest) * c[e]) \div d

\* sum over the larger digits e in S still available in c
RECURSIVE AddLarger(_, _, _, _)
AddLarger(S, c, rest, d) ==
    IF S = {} THEN 0
    ELSE LET e == CHOOSE x \in S : TRUE
         IN (IF c[e] > 0 THEN Arr(c, e, rest, d) ELSE 0) + AddLarger(S \ {e}, c, rest, d)

Count(seq, from) == [x \in Digits |-> Cardinality({t \in from..Len(seq) : seq[t] = x})]

\* the oracle: distinct rearrangements, lexicographically greater
Perms(k) == {p \in [1..k -> 1..k] : \A a, b \in 1..k : a # b => p[a] # p[b]}
Rearr(seq) == {[i \in 1..Len(seq) |-> seq[p[i]]] : p \in Perms(Len(seq))}
Greater(t, seq) == \E i \in 1..Len(seq) : t[i] > seq[i] /\ \A j \in 1..i - 1 : t[j] = seq[j]
\* the larger arrangements that first differ from seq before position i
GreaterBefore(seq, i) ==
    {t \in Rearr(seq) : \E j \in 1..i - 1 : t[j] > seq[j] /\ \A q \in 1..j - 1 : t[q] = seq[q]}
Oracle(seq) == Cardinality({t \in Rearr(seq) : Greater(t, seq)})

VARIABLES s, cnt, den, i, total, pc
vars == <<s, cnt, den, i, total, pc>>

Init ==
    /\ s \in Inputs
    /\ cnt = Count(s, 1)
    /\ den = ProdFact(Count(s, 1), MaxDigit)
    /\ i = 1
    /\ total = 0
    /\ pc = "loop"

\* one position: every larger available digit e placed here
Step ==
    /\ pc = "loop"
    /\ i <= Len(s)
    /\ total' = total + AddLarger({e \in Digits : e > s[i]}, cnt, Len(s) - i, den)
    /\ den' = den \div cnt[s[i]]
    /\ cnt' = [cnt EXCEPT ![s[i]] = @ - 1]
    /\ i' = i + 1
    /\ UNCHANGED <<s, pc>>

Done ==
    /\ pc = "loop"
    /\ i = Len(s) + 1
    /\ total' = IF Equal THEN total + 1 ELSE total
    /\ pc' = "done"
    /\ UNCHANGED <<s, cnt, den, i>>

Finish == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done \/ Finish
Spec == Init /\ [][Next]_vars /\ WF_vars(Step \/ Done)

-----------------------------------------------------------------------------
TypeOK ==
    /\ s \in Inputs
    /\ i \in 1..Len(s) + 1
    /\ total \in Nat
    /\ pc \in {"loop", "done"}

\* cnt holds the digits not yet placed; total counts exactly the larger
\* rearrangements that first differ before position i (all of them when done)
Inv ==
    /\ cnt = Count(s, i)
    /\ den = ProdFact(cnt, MaxDigit)
    /\ total = Cardinality(GreaterBefore(s, i))

FinalCorrect == pc = "done" => total = Oracle(s)

Terminates == <>(pc = "done")
=============================================================================
