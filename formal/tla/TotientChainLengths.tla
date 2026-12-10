------------------------ MODULE TotientChainLengths ------------------------
(***************************************************************************)
(* totient_chain_lengths_sieve from library.toml as a state machine,        *)
(* checked against the chain walk (oracle_totient_chain_lengths) for every  *)
(* L in 0..MaxL.                                                           *)
(*                                                                         *)
(*   phi = list(range(L + 1))                                              *)
(*   for p in range(2, L + 1):                                             *)
(*       if phi[p] == p:                                                   *)
(*           for q in range(p, L + 1, p): phi[q] -= phi[q] // p            *)
(*   lengths = [0, 1] + [0] * (L - 1)                                      *)
(*   for i in range(2, L + 1): lengths[i] = lengths[phi[i]] + 1            *)
(*                                                                         *)
(* One step per p (the multiples updated at once), then one per i.         *)
(* Seed = 0 starts lengths[1] at 0, which is                               *)
(* totient_chain_lengths_seed_decoy. TLC should report a violation          *)
(* (TotientChainLengths_decoy.cfg): L = 1 gives [0, 0].                    *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxL, Seed

Gcd(a, b) == CHOOSE d \in 1..b : a % d = 0 /\ b % d = 0 /\
                                 \A e \in 1..b : (a % e = 0 /\ b % e = 0) => e <= d

Phi(m) == Cardinality({k \in 1..m : Gcd(k, m) = 1})

\* the walk of the oracle: terms of n, phi(n), ..., 1
RECURSIVE Chain(_)
Chain(n) == IF n <= 1 THEN 1 ELSE 1 + Chain(Phi(n))

Oracle(L) == [n \in 0..L |-> IF n = 0 THEN 0 ELSE Chain(n)]

VARIABLES L, phi, len, p, i, pc
vars == <<L, phi, len, p, i, pc>>

Init ==
    /\ L \in 0..MaxL
    /\ phi = [n \in 0..L |-> n]
    /\ len = [n \in 0..L |-> IF n = 1 /\ Seed = 1 THEN 1 ELSE 0]
    /\ p = 2
    /\ i = 2
    /\ pc = "sieve"

Sieve ==
    /\ pc = "sieve"
    /\ IF p <= L
       THEN /\ phi' = IF phi[p] = p
                      THEN [n \in 0..L |-> IF n >= p /\ n % p = 0 THEN phi[n] - phi[n] \div p
                                           ELSE phi[n]]
                      ELSE phi
            /\ p' = p + 1
            /\ UNCHANGED pc
       ELSE pc' = "chain" /\ UNCHANGED <<phi, p>>
    /\ UNCHANGED <<L, len, i>>

Lengths ==
    /\ pc = "chain"
    /\ IF i <= L
       THEN /\ len' = [len EXCEPT ![i] = len[phi[i]] + 1]
            /\ i' = i + 1
            /\ UNCHANGED pc
       ELSE pc' = "done" /\ UNCHANGED <<len, i>>
    /\ UNCHANGED <<L, phi, p>>

Done == pc = "done" /\ UNCHANGED vars

Next == Sieve \/ Lengths \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Sieve \/ Lengths)

-----------------------------------------------------------------------------
TypeOK ==
    /\ L \in 0..MaxL
    /\ p \in 2..(MaxL + 2)
    /\ i \in 2..(MaxL + 2)
    /\ pc \in {"sieve", "chain", "done"}

\* after the sieve every entry is the totient, below its index from 2 on
SieveExact == pc # "sieve" => \A n \in 1..L : phi[n] = Phi(n) /\ (n >= 2 => phi[n] < n)

\* the lengths filled so far are the chain lengths
ChainPrefix == pc = "chain" => \A n \in 0..(i - 1) : n <= L => len[n] = Oracle(L)[n]

FinalCorrect == pc = "done" => len = Oracle(L)

Terminates == <>(pc = "done")
=============================================================================
