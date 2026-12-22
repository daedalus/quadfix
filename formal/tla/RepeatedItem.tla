---------------------------- MODULE RepeatedItem ----------------------------
(***************************************************************************)
(* repeated_item_hashed from library.toml as a state machine, checked      *)
(* against oracle_repeated_item on every input of length <= MaxLen over    *)
(* {0, 1, T, N1, N2, U}: T is True (== 1), N1 and N2 are two NaN objects   *)
(* (equal to nothing, found only by identity), U is unhashable.            *)
(*                                                                         *)
(*   if len(a) < Cut:                  # list scan                         *)
(*       seen = []; for x in a: if x in seen: return True; seen.append(x)  *)
(*       return False                                                      *)
(*   seen = set()                                                          *)
(*   for x in a:                                                           *)
(*       try:    if x in seen: return True; seen.add(x)                    *)
(*       except TypeError:             # from here on seen is a list       *)
(*               seen = list(seen); if x in seen: return True              *)
(*               seen.append(x)                                            *)
(*   return False                                                          *)
(*                                                                         *)
(* SkipNaN = TRUE is repeated_item_nan_decoy: NaN is never looked up       *)
(* (RepeatedItem_decoy.cfg). Fallback = FALSE is repeated_item_set_decoy:  *)
(* the TypeError escapes (RepeatedItem_set_decoy.cfg).                     *)
(* seen is modelled as the set of its items, for the list as well: only    *)
(* membership is observable.                                               *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS T, N1, N2, U, MaxLen, Cut, SkipNaN, Fallback

Items == {0, 1, T, N1, N2, U}
NaNs == {N1, N2}
Inputs == UNION { [1..n -> Items] : n \in 0..MaxLen }

\* Python's x == y, and what `in` tests: the same object, or equal.
Key(x) == IF x = T THEN 1 ELSE x
Equal(x, y) == Key(x) = Key(y) /\ x \notin NaNs
Same(x, y) == x = y \/ Equal(x, y)
In(x, s) == \E y \in s : Same(y, x)

\* oracle_repeated_item
Oracle(a) == \E j \in 1..Len(a) : \E i \in 1..(j-1) : Same(a[i], a[j])

Range(s) == { s[j] : j \in 1..Len(s) }

VARIABLES a, i, seen, kind, result, pc
vars == <<a, i, seen, kind, result, pc>>

Init ==
    /\ a \in Inputs
    /\ i = 1
    /\ seen = {}
    /\ kind = IF Len(a) < Cut THEN "list" ELSE "set"
    /\ result = FALSE
    /\ pc = "loop"

Exhausted == i > Len(a) /\ pc' = "done" /\ UNCHANGED <<i, seen, kind, result>>

\* The same step on a set and on a list: found, or remembered.
Look ==
    IF In(a[i], seen)
    THEN result' = TRUE /\ pc' = "done" /\ UNCHANGED <<i, seen>>
    ELSE seen' = seen \cup {a[i]} /\ i' = i + 1 /\ UNCHANGED <<result, pc>>

ListStep == kind = "list" /\ Look /\ UNCHANGED kind

SetStep ==
    /\ kind = "set"
    /\ IF SkipNaN /\ a[i] \in NaNs
       THEN i' = i + 1 /\ UNCHANGED <<seen, kind, result, pc>>
       ELSE IF a[i] # U
       THEN Look /\ UNCHANGED kind
       ELSE IF Fallback
       THEN Look /\ kind' = "list"
       ELSE pc' = "raise" /\ UNCHANGED <<i, seen, kind, result>>

Step == pc = "loop" /\ (Exhausted \/ (i <= Len(a) /\ (ListStep \/ SetStep))) /\ UNCHANGED a

Done == pc \in {"done", "raise"} /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ i \in 1..(MaxLen + 1)
    /\ seen \subseteq Items
    /\ kind \in {"set", "list"}
    /\ result \in BOOLEAN
    /\ pc \in {"loop", "done", "raise"}

NoRaise == pc # "raise"

\* While looping, seen holds exactly the items read, and none repeats.
PrefixCorrect ==
    pc = "loop" => /\ seen = Range(SubSeq(a, 1, i - 1))
                   /\ ~Oracle(SubSeq(a, 1, i - 1))

\* A set never holds an unhashable item.
SetHashable == kind = "set" => U \notin seen

FinalCorrect == pc = "done" => result = Oracle(a)

Terminates == <>(pc \in {"done", "raise"})
=============================================================================
