----------------------------- MODULE FirstNPrimes -----------------------------
(***************************************************************************)
(* first_n_primes_sieve from library.toml as a state machine, checked      *)
(* against the first n primes (oracle_first_n_primes) for every n in       *)
(* 0..MaxN.                                                                *)
(*                                                                         *)
(*   limit = int(n * (log(n) + log(log(n))))         # n >= 6              *)
(*   flags = 2..limit                                                      *)
(*   for p in range(2, isqrt(limit) + 1):                                  *)
(*       if flags[p]: strike p * p, p * p + p, ...                         *)
(*   return the first n flagged numbers                                    *)
(*                                                                         *)
(* TLA+ has no logarithm: Bound is the impl's own float expression,        *)
(* evaluated in Python for n = 0..25 (n < 6 returns the table              *)
(* [2, 3, 5, 7, 11][:n], modelled as a sieve to 11, which yields it). One  *)
(* step per p (its multiples struck at once). Small = 1 takes Rosser's     *)
(* bound below n = 6 too (and 2 for n = 1), which is                       *)
(* first_n_primes_small_bound_decoy. TLC should report a violation         *)
(* (FirstNPrimes_decoy.cfg): n = 2 sieves to 0 and gives [].               *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxN, Small

\* int(n * (log(n) + log(log(n)))) for n = 6..25, from Python
Rosser == <<0, 0, 0, 0, 0, 14, 18, 22, 26, 31, 35, 40, 45, 50, 55, 60, 65, 71, 76, 81,
            87, 92, 98, 104, 109>>
\* the decoy's bound for n = 1..5: 2 for n = 1, then the formula (int of a value below 1 is 0)
Low == <<2, 0, 3, 6, 10>>

Bound(n) == IF n = 0 THEN IF Small = 1 THEN 0 ELSE 11
            ELSE IF n < 6 THEN IF Small = 1 THEN Low[n] ELSE 11
            ELSE Rosser[n]

IsPrime(q) == q >= 2 /\ \A e \in 2..(q - 1) : q % e # 0

Top == 120

\* the first n elements of a set of integers, by rank
First(S, n) == {q \in S : Cardinality({r \in S : r <= q}) <= n}

Oracle(n) == First({q \in 2..Top : IsPrime(q)}, n)

VARIABLES n, limit, flags, p, pc
vars == <<n, limit, flags, p, pc>>

Init ==
    /\ n \in 0..MaxN
    /\ limit = Bound(n)
    /\ flags = 2..limit
    /\ p = 2
    /\ pc = "sieve"

Sieve ==
    /\ pc = "sieve"
    /\ IF p * p <= limit
       THEN /\ flags' = IF p \in flags
                        THEN flags \ {m \in (p * p)..limit : m % p = 0}
                        ELSE flags
            /\ p' = p + 1
            /\ UNCHANGED pc
       ELSE pc' = "done" /\ UNCHANGED <<flags, p>>
    /\ UNCHANGED <<n, limit>>

Done == pc = "done" /\ UNCHANGED vars

Next == Sieve \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Sieve)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxN
    /\ limit \in 0..Top
    /\ flags \subseteq 2..Top
    /\ pc \in {"sieve", "done"}

\* a prime is never struck; a struck number is composite
PrimesKept == \A q \in 2..limit : IsPrime(q) => q \in flags
StruckComposite == \A q \in (2..limit) \ flags : ~IsPrime(q)

\* the sieve leaves exactly the primes, at least n of them
Enough == pc = "done" => flags = {q \in 2..limit : IsPrime(q)} /\ Cardinality(flags) >= n

FinalCorrect == pc = "done" => First(flags, n) = Oracle(n)

Terminates == <>(pc = "done")
=============================================================================
