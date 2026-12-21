----------------------- MODULE TetrationMod -----------------------
(***************************************************************************)
(* tm_phi as a state machine: one transition per recursion level of the    *)
(* phi tower. A call evaluates the base cases directly; the generalized    *)
(* Euler case pushes <<a, k, m, phi(m)>> and continues at (a, k - 1,        *)
(* phi(m)); a return pops the frame and answers a^(r + phi(m)) mod m.      *)
(* Checked against the oracle: the exact tower T(a, k) mod m, with T       *)
(* defined by the recurrence T(a, 0) = 1, T(a, k) = a^T(a, k - 1); the      *)
(* tower is bounded so every value fits TLC's 32-bit integers.              *)
(* Mode = "exponent" is tm_exponent_decoy (the exponent reduced mod m       *)
(* instead of the phi chain: (2, 2, 2) answers 1, not 0) and Mode =        *)
(* "modphi" is tm_modphi_decoy (the +phi(m) forgotten in the return step:  *)
(* (4, 3, 2) answers 1, not 0): both should violate FinalCorrect.          *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxM, Mode

RECURSIVE Gcd(_, _)
Gcd(x, y) == IF y = 0 THEN x ELSE Gcd(y, x % y)

\* Euler's phi from the definition: the count of coprime residues
Phi(n) == Cardinality({i \in 1..n : Gcd(i, n) = 1})

\* a^e mod m by binary exponentiation: every product stays below m^2
RECURSIVE ModPow(_, _, _)
ModPow(b, e, mod) ==
    IF e = 0 THEN 1 % mod
    ELSE LET h == ModPow(b, e \div 2, mod)
         IN IF e % 2 = 0 THEN (h * h) % mod ELSE ((h * h) * b) % mod

\* the exact tower: T(a, 0) = 1, T(a, k) = a^T(a, k - 1); 0^0 = 1 as in
\* Python, which TLA+ ^ refuses to compute
SafPow(b, e) == IF e = 0 THEN 1 ELSE b ^ e

RECURSIVE Tet(_, _)
Tet(b, h) == IF h = 0 THEN 1 ELSE SafPow(b, Tet(b, h - 1))

Oracle(b, h, mod) == IF h = 0 THEN 1 % mod ELSE ModPow(b, Tet(b, h - 1), mod)

VARIABLES a0, k0, m0, a, k, m, stack, result, pc
vars == <<a0, k0, m0, a, k, m, stack, result, pc>>

\* the exact cases of tm_phi: the tower a tetrated k - 1 times stays small
Base(ba, bk, bm, br) ==
    \/ bm = 1 /\ br = 0
    \/ bm > 1 /\ bk = 0 /\ br = 1 % bm
    \/ bm > 1 /\ ba = 0 /\ br = (IF bk % 2 = 0 THEN 1 % bm ELSE 0)
    \/ bm > 1 /\ ba = 1 /\ br = 1 % bm
    \/ bm > 1 /\ bk = 1 /\ br = ba % bm
    \/ bm > 1 /\ bk = 2 /\ br = ModPow(ba, ba, bm)
    \/ bm > 1 /\ ba = 2 /\ bk = 3 /\ br = ModPow(2, 4, bm)
    \/ bm > 1 /\ ba = 2 /\ bk = 4 /\ br = ModPow(2, 16, bm)
    \/ bm > 1 /\ ba = 2 /\ bk = 5 /\ br = ModPow(2, 65536, bm)
    \/ bm > 1 /\ ba = 3 /\ bk = 3 /\ br = ModPow(3, 27, bm)

Init ==
    /\ a0 \in 0..4
    /\ k0 \in 0..5
    /\ m0 \in 1..MaxM
    /\ \/ a0 < 2                       \* the tower collapses: any height
       \/ a0 = 2 /\ k0 <= 5            \* the exponent 2 tetrated 4 times = 65536
       \/ a0 = 3 /\ k0 <= 3            \* the exponent 3 tetrated 2 times = 27
       \/ a0 = 4 /\ k0 <= 3            \* the exponent 4 tetrated 2 times = 256
    /\ a = a0 /\ k = k0 /\ m = m0
    /\ stack = << >>
    /\ result = -1
    /\ pc = "call"

\* the phi tower's base case: answer directly, no recursion
CallBase ==
    /\ pc = "call"
    /\ Mode # "exponent"
    /\ \E r \in 0..(m - 1) : Base(a, k, m, r)
    /\ result' = CHOOSE r \in 0..(m - 1) : Base(a, k, m, r)
    /\ pc' = IF stack = << >> THEN "done" ELSE "return"
    /\ UNCHANGED <<a0, k0, m0, a, k, m, stack>>

\* the generalized-Euler case: recurse at phi(m)
CallEuler ==
    /\ pc = "call"
    /\ Mode # "exponent"
    /\ ~\E r \in 0..(m - 1) : Base(a, k, m, r)
    /\ stack' = Append(stack, <<a, k, m, Phi(m)>>)
    /\ k' = k - 1
    /\ m' = Phi(m)
    /\ UNCHANGED <<a0, k0, m0, a, result, pc>>

\* tm_exponent_decoy: the base case at k <= 1
CallExpBase ==
    /\ pc = "call"
    /\ Mode = "exponent"
    /\ k <= 1
    /\ result' = (IF k = 1 THEN a % m ELSE 1 % m)
    /\ pc' = IF stack = << >> THEN "done" ELSE "return"
    /\ UNCHANGED <<a0, k0, m0, a, k, m, stack>>

\* tm_exponent_decoy: recurse at the same modulus m
CallExpStep ==
    /\ pc = "call"
    /\ Mode = "exponent"
    /\ k > 1
    /\ stack' = Append(stack, <<a, k, m, 0>>)
    /\ k' = k - 1
    /\ UNCHANGED <<a0, k0, m0, a, m, result, pc>>

\* a return: pop the frame and apply the exponent rule of the mode
ReturnStep ==
    /\ pc = "return"
    /\ Len(stack) > 0
    /\ LET f == Head(stack)
           exp == IF Mode # "phi" THEN result ELSE result + f[4]
       IN /\ a' = f[1] /\ k' = f[2] /\ m' = f[3]
          /\ stack' = Tail(stack)
          /\ result' = ModPow(f[1], exp, f[3])
          /\ pc' = IF stack' = << >> THEN "done" ELSE "return"
    /\ UNCHANGED <<a0, k0, m0>>

Finish == pc = "done" /\ UNCHANGED vars

Step == CallBase \/ CallEuler \/ CallExpBase \/ CallExpStep \/ ReturnStep
Next == Step \/ Finish
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

TypeOK ==
    /\ pc \in {"call", "return", "done"}
    /\ (pc # "done" => result \in -1..(MaxM - 1))

\* every frame below the top holds the phi of the one above it: the chain
\* m, phi(m), phi(phi(m)), ... the recursion walks down
ChainOK == Mode # "phi" \/ \A i \in 1..(Len(stack) - 1) : stack[i + 1][3] = stack[i][4]

FinalCorrect == pc = "done" => result = Oracle(a0, k0, m0)

Terminates == <>(pc = "done")
=============================================================================
