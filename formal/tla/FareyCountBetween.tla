----------------------- MODULE FareyCountBetween -----------------------
(***************************************************************************)
(* farey_mobius as a state machine: one transition per d in 1..limit adds  *)
(* mu(d) * C(limit \div d), C(m) the closed-form count of the unreduced    *)
(* pairs a/b in (1/3, 1/2) with b <= m. Checked against the oracle (the    *)
(* reduced fractions strictly between 1/3 and 1/2, by gcd) for every limit *)
(* in 0..MaxL. mu is its definition, not the sieve; the table below 40 and *)
(* the non-int scan are not modelled (every limit runs the sum).           *)
(* Mode = "endpoints" is farey_endpoints_decoy (1/3 and 1/2 counted),      *)
(* Mode = "unreduced" farey_unreduced_decoy (no Moebius correction): TLC   *)
(* should report a violation of FinalCorrect.                              *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxL, Mode

RECURSIVE Gcd(_, _)
Gcd(a, b) == IF b = 0 THEN a ELSE Gcd(b, a % b)

Oracle(l) == Cardinality({ab \in (1..l) \X (1..l) :
                ab[2] < 3 * ab[1] /\ 2 * ab[1] < ab[2] /\ Gcd(ab[1], ab[2]) = 1})

IsPrime(p) == p > 1 /\ \A q \in 2..(p - 1) : p % q # 0
Mu(d) == IF \E p \in 2..d : d % (p * p) = 0 THEN 0
         ELSE IF Cardinality({p \in 2..d : IsPrime(p) /\ d % p = 0}) % 2 = 0 THEN 1 ELSE -1

\* per denominator b: strict (the code) or with the endpoints
CountB(b) == IF Mode = "endpoints" THEN b \div 2 - (b + 2) \div 3 + 1
             ELSE (b - 1) \div 2 - b \div 3

RECURSIVE SumB(_)
SumB(m) == IF m = 0 THEN 0 ELSE CountB(m) + SumB(m - 1)

\* the code's closed form: floor((m - 1) / 2) floor(m / 2) - 3 q (q - 1) / 2 - q (m % 3 + 1)
Closed(m) == LET q == m \div 3 IN ((m - 1) \div 2) * (m \div 2) - 3 * ((q * (q - 1)) \div 2) - q * ((m % 3) + 1)
C(m) == IF Mode = "endpoints" THEN SumB(m) ELSE Closed(m)

Weight(d) == IF Mode = "unreduced" THEN (IF d = 1 THEN 1 ELSE 0) ELSE Mu(d)

RECURSIVE Partial(_, _)
Partial(l, d) == IF d = 0 THEN 0 ELSE Weight(d) * C(l \div d) + Partial(l, d - 1)

VARIABLES limit, d, total, pc
vars == <<limit, d, total, pc>>

Init ==
    /\ limit \in 0..MaxL
    /\ d = 1
    /\ total = 0
    /\ pc = "sum"

\* one divisor d: mu(d) times the unreduced count up to limit \div d
Step ==
    /\ pc = "sum"
    /\ IF d <= limit
       THEN /\ total' = total + Weight(d) * C(limit \div d)
            /\ d' = d + 1
            /\ UNCHANGED pc
       ELSE /\ pc' = "done"
            /\ UNCHANGED <<total, d>>
    /\ UNCHANGED limit

Finish == pc = "done" /\ UNCHANGED vars

Next == Step \/ Finish
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ limit \in 0..MaxL
    /\ d \in 1..(MaxL + 1)
    /\ pc \in {"sum", "done"}

\* the closed form is the per-denominator sum, and total sums the first d - 1 terms
Inv ==
    /\ Closed(limit) = SumB(limit)
    /\ total = Partial(limit, d - 1)

FinalCorrect == pc = "done" => total = Oracle(limit)

Terminates == <>(pc = "done")
=============================================================================
