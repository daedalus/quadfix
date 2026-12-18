---------------------- MODULE LongestValidParentheses ----------------------
(***************************************************************************)
(* lvp_stack: a stack of open indices over a base, the index before the    *)
(* current valid run; a close that empties the stack, or any other         *)
(* character, becomes the new base. Checked against every balanced         *)
(* substring for every string of length <= MaxLen over "(", ")" and "x".   *)
(* NoRebase = TRUE is the decoy that skips other characters instead of     *)
(* rebasing, so "()x()" reads as 5 (TLC should report a violation of       *)
(* BestSound).                                                             *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, NoRebase

Chars == {"(", ")", "x"}
Inputs == UNION {[1..m -> Chars] : m \in 0..MaxLen}

\* depth of s[lo + 1..hi]; Balanced: only parens, never below 0, ends at 0
Depth(s, lo, hi) == Cardinality({p \in lo + 1..hi : s[p] = "("})
                    - Cardinality({p \in lo + 1..hi : s[p] = ")"})
Balanced(s, lo, hi) ==
    /\ \A p \in lo + 1..hi : s[p] \in {"(", ")"}
    /\ \A m \in lo..hi : Depth(s, lo, m) >= 0
    /\ Depth(s, lo, hi) = 0

\* the longest balanced substring ending at or before position i (0-based end i)
LongestUpTo(s, i) ==
    LET S == {p[2] - p[1] : p \in {q \in (0..i) \X (0..i) : q[1] <= q[2] /\ Balanced(s, q[1], q[2])}}
    IN CHOOSE m \in S : \A x \in S : x <= m

Oracle(s) == LongestUpTo(s, Len(s))

Max(x, y) == IF x >= y THEN x ELSE y

\* indices are 0-based as in Python; -1 is the initial base
VARIABLES s, i, stack, best, pc
vars == <<s, i, stack, best, pc>>

Init ==
    /\ s \in Inputs
    /\ i = 0
    /\ stack = <<-1>>
    /\ best = 0
    /\ pc = IF Len(s) = 0 THEN "done" ELSE "loop"

Step ==
    /\ pc = "loop"
    /\ LET c == s[i + 1]
       IN CASE c = "(" -> /\ stack' = Append(stack, i)
                          /\ UNCHANGED best
            [] c = ")" -> LET rest == SubSeq(stack, 1, Len(stack) - 1)
                          IN IF rest /= <<>>
                             THEN /\ stack' = rest
                                  /\ best' = Max(best, i - rest[Len(rest)])
                             ELSE /\ stack' = <<i>>
                                  /\ UNCHANGED best
            [] OTHER -> /\ stack' = IF NoRebase THEN stack ELSE <<i>>
                        /\ UNCHANGED best
    /\ i' = i + 1
    /\ pc' = IF i + 1 = Len(s) THEN "done" ELSE "loop"
    /\ UNCHANGED s

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ s \in Inputs
    /\ i \in 0..MaxLen
    /\ best \in 0..MaxLen
    /\ Len(stack) \in 1..MaxLen + 1
    /\ pc \in {"loop", "done"}

\* above the base: the unmatched '(' in increasing order, and every gap between
\* two entries (and after the last one) is balanced
StackShape ==
    /\ \A k \in 2..Len(stack) : s[stack[k] + 1] = "(" /\ stack[k - 1] < stack[k]
    /\ \A k \in 1..Len(stack) :
        Balanced(s, stack[k] + 1, IF k < Len(stack) THEN stack[k + 1] ELSE i)

BestSound == best <= Oracle(s)

\* after position i the best run ending at or before i is known
BestCorrect == best = LongestUpTo(s, i)

FinalCorrect == pc = "done" => best = Oracle(s)

Terminates == <>(pc = "done")
=============================================================================
