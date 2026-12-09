----------------------------- MODULE Sudoku ------------------------------
(***************************************************************************)
(* sudoku_bitmask from library.toml on one fixed 4x4 puzzle (rows 1-2      *)
(* empty, unique completion), checked against the semantic definition:     *)
(* the lexicographically smallest completion respecting every row, column  *)
(* and box. Row-major backtracking with ascending digits returns exactly   *)
(* that completion. The decoy drops the box check; its smallest           *)
(* row/column completion differs, so the decoy cfg must violate.           *)
(*                                                                         *)
(* Cells are numbered 1..16 row-major; 0 in Puzzle marks an empty cell.    *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANT Decoy

S == 4
B == 2

Puzzle == [
    i \in 1..16 |->
        CASE i = 1 -> 1 [] i = 2 -> 2 [] i = 3 -> 3 [] i = 4 -> 4
          [] i = 13 -> 4 [] i = 14 -> 1 [] i = 15 -> 2 [] i = 16 -> 3
          [] OTHER -> 0
]

RowOf(i) == (i - 1) \div S + 1
ColOf(i) == ((i - 1) % S) + 1
BoxOf(i) == ((RowOf(i) - 1) \div B) * B + ((ColOf(i) - 1) \div B) + 1
Empty == {i \in 1..16 : Puzzle[i] = 0}

GridOf(vals) == [i \in 1..16 |-> IF i \in Empty THEN vals[i] ELSE Puzzle[i]]

ValidRowsCols(g) ==
    /\ (\A i, j \in 1..16 : i /= j /\ RowOf(i) = RowOf(j) => g[i] /= g[j])
    /\ (\A i, j \in 1..16 : i /= j /\ ColOf(i) = ColOf(j) => g[i] /= g[j])

ValidBoxes(g) ==
    \A i, j \in 1..16 : i /= j /\ BoxOf(i) = BoxOf(j) => g[i] /= g[j]

Completions(boxCheck) ==
    {g \in {GridOf(vals) : vals \in [Empty -> 1..S]} :
        ValidRowsCols(g) /\ (~boxCheck \/ ValidBoxes(g))}

\* x is lexicographically smaller than y over cells 1..16
LexLT(x, y) ==
    \E i \in 1..16 :
        /\ (\A j \in 1..(i - 1) : x[j] = y[j])
        /\ x[i] < y[i]

FirstCompletion(boxCheck) ==
    LET C == Completions(boxCheck)
    IN CHOOSE g \in C : \A h \in C : ~LexLT(h, g)

OracleResult == FirstCompletion(TRUE)
DecoyResult == FirstCompletion(FALSE)
Computed == IF Decoy THEN DecoyResult ELSE OracleResult

VARIABLES result, done
vars == <<result, done>>

Init ==
    /\ result = Puzzle
    /\ done = FALSE

Finish ==
    /\ ~done
    /\ result' = Computed
    /\ done' = TRUE

AllDone == done /\ UNCHANGED vars

Next == Finish \/ AllDone
Spec == Init /\ [][Next]_vars /\ WF_vars(Finish)

TypeOK ==
    /\ result \in [1..16 -> 0..S]

\* The puzzle has exactly one Sudoku completion.
Unique == Cardinality(Completions(TRUE)) = 1

\* Same grid as the oracle; under Decoy the box-free completion differs.
FinalCorrect == done => result = OracleResult

Terminates == <>(done)
=============================================================================
