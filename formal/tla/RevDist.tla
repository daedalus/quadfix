-------------------------------- MODULE RevDist --------------------------------
(***************************************************************************)
(* revdist_stack from library.toml as a state machine, checked against the *)
(* `reversal_distance` specification (breadth-first search over signed     *)
(* reversals) on every signed permutation of 1..n, n <= MaxN.              *)
(*                                                                         *)
(* Framed sequence: seq = 0, (2x-1, 2x) or (-2x, -2x-1) per x, 2n+1; pos   *)
(* is its inverse; gray edge k joins values 2k, 2k+1 at positions          *)
(* lo[k] < hi[k]; black edges join positions 2t, 2t+1.                     *)
(*                                                                         *)
(*   for k in range(n + 1):                 # cycles of the breakpoint graph *)
(*       if seen[k]: continue                                              *)
(*       cycles += 1; q = 2 * k                                            *)
(*       while not seen[q // 2]:                                           *)
(*           seen[q // 2] = True; q = pos[seq[q ^ 1] ^ 1]                  *)
(*   for i in range(m):                     # overlap components (BMY)     *)
(*       k = seq[i] // 2; b = lo[k]                                        *)
(*       if i == b: stack.append([b, hi[k]])                               *)
(*       end = hi[k]                                                       *)
(*       while stack[-1][0] > b:                                           *)
(*           top = stack.pop(); end = max(end, top[1]); parent[top[0]] = b *)
(*       stack[-1][1] = max(stack[-1][1], end)                             *)
(*       if i == stack[-1][1]: stack.pop()                                 *)
(*   comp, oriented, size, circ, hurdles, fortress: one pass each          *)
(*   return n + 1 - cycles + h + fortress                                  *)
(*                                                                         *)
(* One step per loop iteration of the two loops above; the closing passes  *)
(* are written as definitions. Hurdles = FALSE is revdist_nohurdle_decoy:  *)
(* n + 1 - cycles (RevDist_decoy.cfg). No permutation with n <= 6 has a    *)
(* fortress, so the fortress term is evaluated but never 1 here.           *)
(* Positions, values and edges are 0-based as in Python.                   *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxN, Hurdles

Abs(x) == IF x < 0 THEN -x ELSE x
Max(x, y) == IF x >= y THEN x ELSE y
Min(x, y) == IF x <= y THEN x ELSE y
Xor1(v) == IF v % 2 = 0 THEN v + 1 ELSE v - 1

Signed(n) == { q \in [1..n -> (-n..n) \ {0}] :
                   \A s, t \in 1..n : s # t => Abs(q[s]) # Abs(q[t]) }
Inputs == UNION { Signed(n) : n \in 0..MaxN }

\* oracle_reversal_distance: breadth-first distance from the identity.
Rev(q, a, b) == [t \in 1..Len(q) |-> IF t < a \/ t > b THEN q[t] ELSE -q[a + b - t]]
Ball[d \in 0..(MaxN + 1)] ==
    IF d = 0 THEN { [t \in 1..n |-> t] : n \in 0..MaxN }
    ELSE Ball[d - 1] \cup UNION { { Rev(q, a, b) : a, b \in 1..Len(q) } : q \in Ball[d - 1] }
DistTab == [q \in Inputs |-> CHOOSE d \in 0..(MaxN + 1) :
                                 q \in Ball[d] /\ (d = 0 \/ q \notin Ball[d - 1])]

VARIABLES q, k, w, seen, cycles, i, stack, parent, end, pops, walks, pc
vars == <<q, k, w, seen, cycles, i, stack, parent, end, pops, walks, pc>>

N == Len(q)
M == 2 * N + 2
SeqF == [s \in 0..(M - 1) |->
            IF s = 0 THEN 0 ELSE IF s = M - 1 THEN s
            ELSE LET x == q[(s + 1) \div 2]
                 IN IF s % 2 = 1 THEN (IF x > 0 THEN 2 * x - 1 ELSE -2 * x)
                                 ELSE (IF x > 0 THEN 2 * x ELSE -2 * x - 1)]
Pos == [v \in 0..(M - 1) |-> CHOOSE s \in 0..(M - 1) : SeqF[s] = v]
Lo(e) == Min(Pos[2 * e], Pos[2 * e + 1])
Hi(e) == Max(Pos[2 * e], Pos[2 * e + 1])
B == Lo(SeqF[i] \div 2)
Top == stack[Len(stack)]
Front == SubSeq(stack, 1, Len(stack) - 1)

Init ==
    /\ q \in Inputs
    /\ k = 0 /\ w = 0
    /\ seen = [e \in 0..N |-> FALSE]
    /\ cycles = 0
    /\ i = 0 /\ stack = << >> /\ end = 0 /\ pops = 0 /\ walks = 0
    /\ parent = [s \in 0..(M - 1) |-> -1]
    /\ pc = "cycle"

\* for k in range(n + 1): if seen[k]: continue; cycles += 1; q = 2 * k
Cycle ==
    /\ pc = "cycle"
    /\ IF k > N
       THEN pc' = "push" /\ UNCHANGED <<k, w, cycles>>
       ELSE IF seen[k]
       THEN k' = k + 1 /\ UNCHANGED <<w, cycles, pc>>
       ELSE /\ cycles' = cycles + 1 /\ w' = 2 * k /\ pc' = "walk"
            /\ UNCHANGED k
    /\ UNCHANGED <<q, seen, i, stack, parent, end, pops, walks>>

\* while not seen[q // 2]: seen[q // 2] = True; q = pos[seq[q ^ 1] ^ 1]
Walk ==
    /\ pc = "walk"
    /\ IF ~seen[w \div 2]
       THEN /\ seen' = [seen EXCEPT ![w \div 2] = TRUE]
            /\ w' = Pos[Xor1(SeqF[Xor1(w)])]
            /\ walks' = walks + 1
            /\ UNCHANGED <<k, pc>>
       ELSE k' = k + 1 /\ pc' = "cycle" /\ UNCHANGED <<seen, w, walks>>
    /\ UNCHANGED <<q, cycles, i, stack, parent, end, pops>>

\* if i == b: push [b, hi[k]]; end = hi[k]
Push ==
    /\ pc = "push"
    /\ IF i >= M
       THEN pc' = "done" /\ UNCHANGED <<stack, end>>
       ELSE /\ stack' = IF i = B THEN Append(stack, <<B, Hi(SeqF[i] \div 2)>>) ELSE stack
            /\ end' = Hi(SeqF[i] \div 2)
            /\ pc' = "pop"
    /\ UNCHANGED <<q, k, w, seen, cycles, i, parent, pops, walks>>

\* while stack[-1][0] > b: pop, widen end, link to b
Pop ==
    /\ pc = "pop"
    /\ IF stack = << >>
       THEN pc' = "raise" /\ UNCHANGED <<stack, parent, end, pops>>
       ELSE IF Top[1] > B
            THEN /\ stack' = Front
                 /\ end' = Max(end, Top[2])
                 /\ parent' = [parent EXCEPT ![Top[1]] = B]
                 /\ pops' = pops + 1
                 /\ UNCHANGED pc
            ELSE pc' = "merge" /\ UNCHANGED <<stack, parent, end, pops>>
    /\ UNCHANGED <<q, k, w, seen, cycles, i, walks>>

\* stack[-1][1] = max(stack[-1][1], end); if i == stack[-1][1]: pop
Merge ==
    /\ pc = "merge"
    /\ LET top == <<Top[1], Max(Top[2], end)>>
       IN stack' = IF i = top[2] THEN Front ELSE Front \o <<top>>
    /\ i' = i + 1
    /\ pc' = "push"
    /\ UNCHANGED <<q, k, w, seen, cycles, parent, end, pops, walks>>

Done == pc \in {"done", "raise"} /\ UNCHANGED vars

Next == Cycle \/ Walk \/ Push \/ Pop \/ Merge \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Cycle \/ Walk \/ Push \/ Pop \/ Merge)

\* ---- closing passes, as definitions ------------------------------------
RECURSIVE Root(_)
Root(s) == IF parent[s] = -1 THEN s ELSE Root(parent[s])
Comp(e) == SeqF[Root(Lo(e))] \div 2
Members(c) == { e \in 0..N : Comp(e) = c }
Oriented(c) == \E e \in Members(c) : (Hi(e) - Lo(e)) % 2 = 0
\* unoriented and not a single adjacency
Bad(c) == ~Oriented(c) /\ Cardinality(Members(c)) # 1

\* circ: components of bad edges by position, consecutive repeats merged,
\* then a last run equal to the first dropped (it is circular).
RECURSIVE Runs(_, _)
Runs(s, acc) ==
    IF s >= M THEN acc
    ELSE LET c == Comp(SeqF[s] \div 2)
         IN Runs(s + 1, IF ~Bad(c) \/ (acc # << >> /\ acc[Len(acc)] = c) THEN acc
                        ELSE Append(acc, c))
Circ == LET r == Runs(0, << >>)
        IN IF Len(r) > 1 /\ r[1] = r[Len(r)] THEN SubSeq(r, 1, Len(r) - 1) ELSE r
R == Len(Circ)
Count(c) == Cardinality({ t \in 1..R : Circ[t] = c })
Prev(t) == IF t = 1 THEN R ELSE t - 1
Nxt(t) == IF t = R THEN 1 ELSE t + 1
HurdleAt == { t \in 1..R : Count(Circ[t]) = 1 }
H == Cardinality(HurdleAt)
Supers == Cardinality({ t \in HurdleAt :
                            R > 2 /\ Circ[Prev(t)] = Circ[Nxt(t)] /\ Count(Circ[Prev(t)]) = 2 })
Fortress == IF H >= 3 /\ H % 2 = 1 /\ Supers = H THEN 1 ELSE 0
Result == N + 1 - cycles + (IF Hurdles THEN H + Fortress ELSE 0)

\* revdist_overlap's components: closure of pairwise interleaving edges
Overlap(a, b) == \/ Lo(a) < Lo(b) /\ Lo(b) < Hi(a) /\ Hi(a) < Hi(b)
                 \/ Lo(b) < Lo(a) /\ Lo(a) < Hi(b) /\ Hi(b) < Hi(a)
RECURSIVE Reach(_, _)
Reach(S, d) == IF d = 0 THEN S ELSE Reach(S \cup { b \in 0..N : \E a \in S : Overlap(a, b) }, d - 1)

-----------------------------------------------------------------------------
TypeOK ==
    /\ q \in Inputs
    /\ cycles \in 0..(MaxN + 1)
    /\ pc \in {"cycle", "walk", "push", "pop", "merge", "done", "raise"}

NoRaise == pc # "raise"

\* Each walk step marks a new black edge: the cycle pass is O(n).
WalkLinear == walks = Cardinality({ e \in 0..N : seen[e] }) /\ walks <= N + 1

\* Parents point left; pops + stack <= pushes <= positions: the stack pass is O(n).
ParentsLeft == \A s \in 0..(M - 1) : parent[s] < s
Amortized == pops + Len(stack) <= M

\* The stack yields the overlap components of the quadratic version.
ComponentsMatch ==
    pc = "done" => \A a, b \in 0..N : (Comp(a) = Comp(b)) <=> (b \in Reach({a}, N))

FinalCorrect == pc = "done" => Result = DistTab[q]

Terminates == <>(pc \in {"done", "raise"})
=============================================================================
