----------------------------- MODULE RemoveDigit ---------------------------
(***************************************************************************)
(* remove_digit_descent from library.toml against the definition: the      *)
(* largest value obtainable by deleting one digit of the decimal string.   *)
(* A digit string is a sequence of its digits; deleting position i joins   *)
(* the two parts. The descent rule deletes the first digit followed by a   *)
(* larger one (the last digit when the digits never ascend).               *)
(* Decoy = TRUE is remove_digit_last_decoy: always delete the last digit.  *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANT Decoy

Instances ==
    {<<1, 5, 2>>, <<6, 3, 8, 5>>, <<1, 1, 2>>, <<3, 2, 1>>, <<1, 0, 0>>}

DeleteAt(s, i) == SubSeq(s, 1, i - 1) \o SubSeq(s, i + 1, Len(s))

RECURSIVE Val(_)
Val(s) ==
    IF Len(s) = 0
    THEN 0
    ELSE s[1] * (10 ^ (Len(s) - 1)) + Val(SubSeq(s, 2, Len(s)))

OracleVal(s) ==
    LET vals == {Val(DeleteAt(s, i)) : i \in 1..Len(s)}
    IN CHOOSE v \in vals : \A w \in vals : w <= v

RECURSIVE DescIdx(_, _)
DescIdx(s, i) ==
    IF i >= Len(s)
    THEN Len(s)
    ELSE IF s[i] < s[i + 1] THEN i ELSE DescIdx(s, i + 1)

DescentVal(s) == Val(DeleteAt(s, DescIdx(s, 1)))
DecoyVal(s) == Val(DeleteAt(s, Len(s)))
Computed(s) == IF Decoy THEN DecoyVal(s) ELSE DescentVal(s)

VARIABLES s, result, done
vars == <<s, result, done>>

Init ==
    /\ s \in Instances
    /\ result = 0
    /\ done = FALSE

Finish ==
    /\ ~done
    /\ result' = Computed(s)
    /\ done' = TRUE
    /\ UNCHANGED s

AllDone == done /\ UNCHANGED vars

Next == Finish \/ AllDone
Spec == Init /\ [][Next]_vars /\ WF_vars(Finish)

TypeOK ==
    /\ s \in Instances
    /\ result \in 0..99999

\* Same value as the definition; under Decoy the last-digit deletion differs.
FinalCorrect == done => result = OracleVal(s)

Terminates == <>(done)
=============================================================================
