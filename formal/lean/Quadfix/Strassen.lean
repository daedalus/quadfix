/-!
# Strassen: `matmul_strassen`'s rank-7 table multiplies 2 x 2 matrices

`library.toml`'s `matmul_strassen` recurses on the 2 x 2 blocks of a matrix
with the table `U`, `V`, `W` (blocks in row-major order 11, 12, 21, 22):

```python
prods = [mul(combine(u, xs), combine(v, ys)) for u, v in zip(U, V)]
c11, c12, c21, c22 = (combine(w, prods) for w in zip(*W))
```

`tensor.py` and the `MatrixMultiplyStrassen` TLA+ model check the table's
Brent equations on bounded inputs. Here:

* `brent_holds`: the table, as written in `library.toml`, satisfies all 64
  Brent equations of the 2 x 2 product tensor (kernel `decide`).
* `strassen_step`: the seven products and four sums the table encodes equal
  the 2 x 2 product for every integer input.

Modelling choices: entries are `Int` (the library form runs only on Python
ints). Blocks larger than 1 x 1 are not modelled here.
-/
namespace Quadfix.Strassen

/-- `U[r]`: the `A`-blocks summed into product `r`, as in `library.toml`. -/
def U : List (List Int) :=
  [[1, 0, 0, 1], [0, 0, 1, 1], [1, 0, 0, 0], [0, 0, 0, 1], [1, 1, 0, 0], [-1, 0, 1, 0],
   [0, 1, 0, -1]]

/-- `V[r]`: the `B`-blocks summed into product `r`. -/
def V : List (List Int) :=
  [[1, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, -1], [-1, 0, 1, 0], [0, 0, 0, 1], [1, 1, 0, 0],
   [0, 0, 1, 1]]

/-- `W[r]`: how product `r` adds into the `C`-blocks. -/
def W : List (List Int) :=
  [[1, 0, 0, 1], [0, 0, 1, -1], [0, 1, 0, 1], [1, 0, 1, 0], [-1, 1, 0, 0], [0, 0, 0, 1],
   [1, 0, 0, 0]]

/-- The 2 x 2 product tensor: block `a = (i, j)` of `A` times block `b = (j, k)`
of `B` adds into block `c = (i, k)` of `C`, row-major. -/
def T (a b c : Nat) : Int :=
  if a / 2 = c / 2 ∧ a % 2 = b / 2 ∧ b % 2 = c % 2 then 1 else 0

/-- `∑ᵣ U[r][a]·V[r][b]·W[r][c]`. -/
def rankSum (a b c : Nat) : Int :=
  (List.range 7).foldl
    (fun acc r => acc + (U.getD r []).getD a 0 * (V.getD r []).getD b 0 * (W.getD r []).getD c 0)
    0

/-- Every Brent equation of the table, checked by the kernel. -/
theorem brent_holds :
    (List.range 64).all (fun i => rankSum (i % 4) ((i / 4) % 4) (i / 16) == T (i % 4) ((i / 4) % 4) (i / 16))
      = true := by
  decide

/-- The products and sums the table encodes are the 2 x 2 product. -/
theorem strassen_step (a11 a12 a21 a22 b11 b12 b21 b22 : Int) :
    let m1 := (a11 + a22) * (b11 + b22)
    let m2 := (a21 + a22) * b11
    let m3 := a11 * (b12 - b22)
    let m4 := a22 * (b21 - b11)
    let m5 := (a11 + a12) * b22
    let m6 := (a21 - a11) * (b11 + b12)
    let m7 := (a12 - a22) * (b21 + b22)
    m1 + m4 - m5 + m7 = a11 * b11 + a12 * b21 ∧
    m3 + m5 = a11 * b12 + a12 * b22 ∧
    m2 + m4 = a21 * b11 + a22 * b21 ∧
    m1 - m2 + m3 + m6 = a21 * b12 + a22 * b22 := by
  intro m1 m2 m3 m4 m5 m6 m7
  simp only [m1, m2, m3, m4, m5, m6, m7, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  -- one `omega` per block: on the conjunction it would use `Classical.choice`
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

end Quadfix.Strassen
