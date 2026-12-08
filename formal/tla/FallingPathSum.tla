------------------------------ MODULE FallingPathSum ------------------------------
(***************************************************************************)
(* falling_deque from library.toml as a state machine, checked against     *)
(* the `falling_path_sum` specification for every grid of dimensions       *)
(* 1 <= rows <= MaxR and 1 <= cols <= MaxD over Vals.                       *)
(*                                                                         *)
(*   def falling_deque(c):                                                  *)
(*       from collections import deque                                     *)
(*       rows, cols = len(c), len(c[0])                                     *)
(*       dp = c[0][:]                                                       *)
(*       for i in range(1, rows):                                           *)
(*           q = deque()                                                    *)
(*           ndp = [0] * cols                                               *)
(*           for j in range(cols):                                          *)
(*               while q and dp[q[-1]] >= dp[j]:                            *)
(*                   q.pop()                                                *)
(*               q.append(j)                                                *)
(*               while q[0] < j - 2:                                        *)
(*                   q.popleft()                                            *)
(*               if j > 0:                                                  *)
(*                   ndp[j - 1] = c[i][j - 1] + dp[q[0]]                    *)
(*           while q and q[0] < cols - 2:                                   *)
(*               q.popleft()                                                *)
(*           ndp[cols - 1] = c[i][cols - 1] + dp[q[0]]                      *)
(*           dp = ndp                                                       *)
(*       return min(dp)                                                     *)
(*                                                                         *)
(* Indices are 1-based: at column c the front expires when Head(q) <= c-3,  *)
(* i.e. q[0] < j-2 zero-based; the drain expires Head(q) <= cols-2.        *)
(* Expire = TRUE  is falling_deque.                                         *)
(* Expire = FALSE is falling_deque_decoy (FallingPathSum_decoy.cfg): the    *)
(* thresholds are c-2 and cols-1, dropping one column too many.            *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS Vals, MaxR, MaxD, Expire

Inputs == UNION { [1..R -> [1..D -> Vals]] :
                  R \in 1..MaxR, D \in 1..MaxD }

RECURSIVE DPRow(_, _)
DPRow(g, rr) ==
    IF rr = 1 THEN [cc \in DOMAIN g[1] |-> g[1][cc]]
    ELSE LET prev == DPRow(g, rr - 1)
             win(cc) == { prev[k] : k \in {cc - 1, cc, cc + 1} \intersect DOMAIN g[1] }
         IN [cc \in DOMAIN g[1] |->
             g[rr][cc] + CHOOSE m \in win(cc) : \A v \in win(cc) : m <= v]

\* oracle_falling_path_sum: the minimum over all falling paths.
Oracle(g) ==
    LET final == DPRow(g, Cardinality(DOMAIN g))
    IN CHOOSE m \in { final[k] : k \in DOMAIN g[1] } :
           \A k \in DOMAIN g[1] : m <= final[k]

VARIABLES a, r, c, q, ndp, dp, result, pops, pc
vars == <<a, r, c, q, ndp, dp, result, pops, pc>>

Last == q[Len(q)]
Cols(g) == Cardinality(DOMAIN g[1])
Rows(g) == Cardinality(DOMAIN g)

Init ==
    /\ a \in Inputs
    /\ r = 1
    /\ c = 1
    /\ q = << >>
    /\ dp = [j \in 1..MaxD |-> IF j \in DOMAIN a[1] THEN a[1][j] ELSE 0]
    /\ ndp = [j \in 1..MaxD |-> 0]
    /\ result = 0
    /\ pops = 0
    /\ pc = "rowadvance"

\* while q and q[0] < c - 2 (0-based): q.popleft()
ExpireFront ==
    /\ pc = "expire"
    /\ IF q # << >> /\ Head(q) <= (IF Expire THEN c - 3 ELSE c - 2)
       THEN /\ q' = Tail(q)
            /\ pops' = pops + 1
            /\ UNCHANGED pc
       ELSE /\ pc' = "back"
            /\ UNCHANGED <<q, pops>>
    /\ UNCHANGED <<a, r, c, ndp, dp, result>>

\* while q and dp[q[-1]] >= dp[c]: q.pop()
PopBack ==
    /\ pc = "back"
    /\ IF q # << >> /\ dp[Last] >= dp[c]
       THEN /\ q' = SubSeq(q, 1, Len(q) - 1)
            /\ pops' = pops + 1
            /\ UNCHANGED pc
       ELSE /\ pc' = "push"
            /\ UNCHANGED <<q, pops>>
    /\ UNCHANGED <<a, r, c, ndp, dp, result>>

\* q.append(c); if c > 1: ndp[c-1] = a[r][c-1] + dp[q[0]]
Push ==
    /\ pc = "push"
    /\ q' = Append(q, c)
    /\ IF c > 1
       THEN ndp' = [ndp EXCEPT ![c - 1] = a[r][c - 1] + dp[Head(Append(q, c))]]
       ELSE UNCHANGED ndp
    /\ c' = c + 1
    /\ pc' = IF c = Cols(a) THEN "drain" ELSE "expire"
    /\ UNCHANGED <<a, r, dp, result, pops>>

\* while q and q[0] < cols - 2 (0-based): q.popleft(); then the last column
Drain ==
    /\ pc = "drain"
    /\ IF q # << >> /\ Head(q) <= (IF Expire THEN Cols(a) - 2 ELSE Cols(a) - 1)
       THEN /\ q' = Tail(q)
            /\ pops' = pops + 1
            /\ UNCHANGED <<a, r, c, ndp, dp, result, pc>>
       ELSE /\ dp' = [ndp EXCEPT ![Cols(a)] = a[r][Cols(a)] + dp[Head(q)]]
            /\ pc' = "rowadvance"
            /\ UNCHANGED <<a, r, c, q, ndp, result, pops>>

\* last row: result = min(dp); otherwise start the next row
RowAdvance ==
    /\ pc = "rowadvance"
    /\ IF r = Rows(a)
       THEN /\ result' = CHOOSE v \in { dp[j] : j \in DOMAIN a[1] } :
                  \A j \in DOMAIN a[1] : v <= dp[j]
            /\ pc' = "done"
            /\ UNCHANGED <<r, c, q, ndp, dp>>
       ELSE /\ r' = r + 1
            /\ c' = 1
            /\ q' = << >>
            /\ ndp' = [j \in 1..MaxD |-> 0]
            /\ pc' = "expire"
            /\ UNCHANGED <<dp, result>>
    /\ UNCHANGED <<a, pops>>

Done == pc = "done" /\ UNCHANGED vars

Next == ExpireFront \/ PopBack \/ Push \/ Drain \/ RowAdvance \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ r \in 1..(MaxR + 1)
    /\ c \in 1..(MaxD + 1)
    /\ q \in Seq(1..MaxD)
    /\ dp \in [1..MaxD -> Int]
    /\ ndp \in [1..MaxD -> Int]
    /\ result \in Int
    /\ pops \in 0..(MaxR * MaxD)
    /\ pc \in {"expire", "back", "push", "drain", "rowadvance", "done"}

ResultCorrect == pc = "done" => result = Oracle(a)

FinalCorrect == pc = "done" => result = Oracle(a)

\* The deque holds earlier indices in increasing order whose dp values strictly
\* increase from front to back, all below the current column.
DequeMonotone ==
    pc \in {"expire", "back", "push", "drain"} =>
        /\ \A p \in 1..Len(q) : q[p] < c
        /\ \A p \in 1..(Len(q) - 1) : q[p] < q[p+1] /\ dp[q[p]] < dp[q[p+1]]

Terminates == <>(pc = "done")
=============================================================================
