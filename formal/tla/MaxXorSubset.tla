------------------------------ MODULE MaxXorSubset ---------------------------
(***************************************************************************)
(* The linear-basis machine of maxxor_basis over every input sequence of   *)
(* vectors (subsets of 1..Bits) of length <= MaxLen: insert a vector by     *)
(* clearing its top bit against the stored one.                             *)
(* Wrong = TRUE is maxxor_noreduce_decoy: the first vector per top bit is  *)
(* kept without reducing (TLC should report a violation of SpanEq).        *)
(* Vectors are modelled as sets of bit positions; Num is their integer.    *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets, Naturals

CONSTANTS Bits, MaxLen, Wrong, None

Vecs == SUBSET (1..Bits)
Inputs == UNION {[1..m -> Vecs] : m \in 0..MaxLen}

MaxBit(S) == CHOOSE b \in S : \A y \in S : b >= y

Xor(S, T) == (S \ T) \cup (T \ S)

RECURSIVE XorSet(_)
XorSet(T) ==
    IF T = {} THEN {}
    ELSE LET v == CHOOSE x \in T : TRUE IN Xor(v, XorSet(T \ {v}))

Span(vecs) == {XorSet(T) : T \in SUBSET vecs}

RECURSIVE Num(_)
Num(S) == IF S = {} THEN 0 ELSE 2 ^ (MaxBit(S) - 1) + Num(S \ {MaxBit(S)})

MaxOf(S) == CHOOSE m \in S : \A x \in S : x <= m

Oracle(a) == MaxOf({Num(v) : v \in Span({a[m] : m \in 1..Len(a)})})

RECURSIVE Reduce(_, _)
Reduce(basis, x) ==
    IF x = {} \/ basis[MaxBit(x)] = None THEN x
    ELSE Reduce(basis, Xor(x, basis[MaxBit(x)]))

VARIABLES a, basis, i, pc
vars == <<a, basis, i, pc>>

Init ==
    /\ a \in Inputs
    /\ basis = [b \in 1..Bits |-> None]
    /\ i = 1
    /\ pc = IF Len(a) = 0 THEN "done" ELSE "insert"

\* one input vector
Insert ==
    /\ pc = "insert"
    /\ i <= Len(a)
    /\ LET x == a[i]
           r == Reduce(basis, x)
           new == IF Wrong
                  THEN IF x = {} \/ basis[MaxBit(x)] /= None
                       THEN basis
                       ELSE [basis EXCEPT ![MaxBit(x)] = x]
                  ELSE IF r = {} THEN basis
                       ELSE [basis EXCEPT ![MaxBit(r)] = r]
       IN /\ basis' = new
          /\ i' = i + 1
          /\ pc' = IF i' > Len(a) THEN "done" ELSE "insert"
    /\ UNCHANGED <<a>>

Done == pc = "done" /\ UNCHANGED vars

Next == Insert \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Insert)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ basis \in [1..Bits -> Vecs \cup {None}]
    /\ i \in 1..Len(a) + 1
    /\ pc \in {"insert", "done"}

\* the basis spans exactly the input vectors inserted so far
SpanEq ==
    Span({basis[b] : b \in {c \in 1..Bits : basis[c] /= None}})
        = Span({a[m] : m \in 1..i - 1})

\* a triangular basis has no redundant vector and each stored vector's top
\* bit is unique
Triangular ==
    /\ \A b \in 1..Bits : basis[b] /= None => MaxBit(basis[b]) = b
    /\ \A b \in 1..Bits : basis[b] /= None => \A c \in (b + 1)..Bits : c \notin basis[b]

FinalCorrect == pc = "done" => MaxOf({Num(v) : v \in Span({basis[b] : b \in {c \in 1..Bits : basis[c] /= None}})}) = Oracle(a)

Terminates == <>(pc = "done")
=============================================================================
