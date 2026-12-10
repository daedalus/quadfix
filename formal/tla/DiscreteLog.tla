---------------------------- MODULE DiscreteLog ----------------------------
(***************************************************************************)
(* discrete_log_bsgs from library.toml as a state machine, checked against *)
(* the `discrete_log` specification (oracle_discrete_log) for every       *)
(* 2 <= p <= MaxP, every unit 1 <= g < p and every 0 <= h < p. Inputs     *)
(* outside that domain take the reference scan, which is not modelled.    *)
(*                                                                         *)
(*   m = isqrt(p - 1) + 1                                                  *)
(*   for j in 0..m-1: table.setdefault(value, j); value = value * g % p    *)
(*   factor = g^(-m) mod p; gamma = h                                      *)
(*   for i in 0..m:                                                        *)
(*       if gamma in table: return i * m + table[gamma]                    *)
(*       gamma = gamma * factor % p                                        *)
(*   return None                                                           *)
(*                                                                         *)
(* The table maps a residue to -1 when absent; None is -1.                 *)
(*                                                                         *)
(* Overwrite = TRUE is discrete_log_overwrite_decoy (table[value] = j):    *)
(* a repeated g^j keeps the largest j. TLC should report a violation      *)
(* (DiscreteLog_decoy.cfg): p = 2, g = 1, h = 1 returns 1, oracle 0.      *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS MaxP, Overwrite

RECURSIVE PowM(_, _, _)
PowM(g, x, p) == IF x = 0 THEN 1 % p ELSE (g * PowM(g, x - 1, p)) % p

Isqrt(n) == CHOOSE r \in 0..n : r * r <= n /\ (r + 1) * (r + 1) > n

Gcd(a, b) == CHOOSE d \in 1..b :
    /\ a % d = 0 /\ b % d = 0
    /\ \A e \in 1..b : (a % e = 0 /\ b % e = 0) => e <= d

\* oracle_discrete_log: smallest x in [0, p) with g^x mod p = h, -1 if none
Oracle(g, h, p) ==
    IF \E x \in 0..p - 1 : PowM(g, x, p) = h
    THEN CHOOSE x \in 0..p - 1 :
            /\ PowM(g, x, p) = h
            /\ \A y \in 0..x - 1 : PowM(g, y, p) # h
    ELSE -1

VARIABLES p0, g0, h0, table, value, j, gamma, i, result, pc
vars == <<p0, g0, h0, table, value, j, gamma, i, result, pc>>

M == Isqrt(p0 - 1) + 1

\* g^(-m) mod p: the inverse of g^m, a unit since g is
Factor == CHOOSE f \in 0..p0 - 1 : (f * PowM(g0, M, p0)) % p0 = 1

Init ==
    /\ p0 \in 2..MaxP
    /\ g0 \in {g \in 1..p0 - 1 : Gcd(g, p0) = 1}
    /\ h0 \in 0..p0 - 1
    /\ table = [v \in 0..MaxP - 1 |-> -1]
    /\ value = 1
    /\ j = 0
    /\ gamma = h0
    /\ i = 0
    /\ result = -1
    /\ pc = "baby"

\* baby steps: g^j -> smallest j (setdefault), or largest j under Overwrite
Baby ==
    /\ pc = "baby"
    /\ IF j < M
       THEN /\ table' = IF Overwrite \/ table[value] = -1
                        THEN [table EXCEPT ![value] = j]
                        ELSE table
            /\ value' = (value * g0) % p0
            /\ j' = j + 1
            /\ UNCHANGED pc
       ELSE /\ pc' = "giant"
            /\ UNCHANGED <<table, value, j>>
    /\ UNCHANGED <<p0, g0, h0, gamma, i, result>>

\* giant steps: gamma = h * g^(-i m) for i = 0..m
Giant ==
    /\ pc = "giant"
    /\ IF i <= M
       THEN IF table[gamma] # -1
            THEN /\ result' = i * M + table[gamma]
                 /\ pc' = "done"
                 /\ UNCHANGED <<gamma, i>>
            ELSE /\ gamma' = (gamma * Factor) % p0
                 /\ i' = i + 1
                 /\ UNCHANGED <<result, pc>>
       ELSE /\ pc' = "done"
            /\ UNCHANGED <<gamma, i, result>>
    /\ UNCHANGED <<p0, g0, h0, table, value, j>>

Done == pc = "done" /\ UNCHANGED vars

Next == Baby \/ Giant \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Baby \/ Giant)

-----------------------------------------------------------------------------
TypeOK ==
    /\ p0 \in 2..MaxP /\ g0 \in 1..p0 - 1 /\ h0 \in 0..p0 - 1
    /\ table \in [0..MaxP - 1 -> -1..MaxP]
    /\ value \in 0..p0 - 1
    /\ j \in 0..MaxP /\ i \in 0..MaxP + 1
    /\ pc \in {"baby", "giant", "done"}

\* value = g^j, and every recorded j is the smallest exponent of its residue
BabyKept ==
    /\ pc = "baby" => value = PowM(g0, j, p0)
    /\ \A v \in 0..p0 - 1 : table[v] # -1 =>
          /\ PowM(g0, table[v], p0) = v
          /\ \A y \in 0..table[v] - 1 : PowM(g0, y, p0) # v

\* gamma = h * g^(-i m), and no exponent below i * m hits h
GiantKept ==
    pc = "giant" =>
        /\ gamma = (h0 * PowM(Factor, i, p0)) % p0
        /\ \A y \in 0..i * M - 1 : PowM(g0, y, p0) # h0

\* the baby and giant steps cover [0, p): m * m > p - 1
Covers == M * M > p0 - 1

\* Same result as the oracle.
FinalCorrect == pc = "done" => result = Oracle(g0, h0, p0)

Terminates == <>(pc = "done")
=============================================================================
