# quadfix — From O(n^2) to O(n).

![quadfix logo](logo.jpeg)

I, Darío Clavijo can only take credit for prompting several LLMs to make this piece of work.

Formerly acl-sair, acl stands for Algorithmic Convergence Laboratory.

`quadfix` finds quadratic code in Python programs, explains why it is quadratic,
and, for problems it recognizes, replaces it with a verified linear version.

It reads program structure with [tree-sitter](https://tree-sitter.github.io/)
and checks behaviour against specifications written from the mathematical
definitions (**SAIR**, semantic representation). It also describes how code runs
(**AIR**, operational representation) and synthesizes replacements with
**CEGIS** (counterexample-guided inductive synthesis).

**quadfix is only as smart as its library.** It recognizes a problem by
running your function against a specification, and it rewrites only to a
replacement that the library holds or that CEGIS builds from the library's
sketches. Code that matches no specification still gets bounds and hints, but
only a few mechanical patterns in it are rewritten (see `--rewrite`). Each specification, linear implementation and decoy
added to `specs.py` / `library.toml` widens what it can fix. The list is under
[Built-in problems](#built-in-problems).

The implementation is split into concern modules under `src/quadfix/`; its only
dependencies are tree-sitter and the tree-sitter Python grammar.
[Z3](https://github.com/Z3Prover/z3) is optional: it adds bounded equivalence
proofs (`--prove`, `quadfix prove`).

```bash
pip install -r requirements.txt     # tree-sitter, tree-sitter-python
pip install -r requirements-smt.txt # optional: z3-solver, for --prove
python -m quadfix samples/sample.py    # analyze a program
python -m quadfix demo                 # run the built-in laboratory (~3 min; --quick: ~2 min)
```

## Analyzing a program

```bash
python -m quadfix analyze prog.py            # static analysis (also: quadfix prog.py)
cat prog.py | python -m quadfix -            # from stdin
python -m quadfix prog.py --run              # + identify, measure, propose
python -m quadfix prog.py --run --cache      # + reuse results of earlier runs
python -m quadfix prog.py --rewrite fast.py  # + write a patched, re-verified copy
python -m quadfix prog.py --rewrite fast.py --prove   # + Z3 proof per rewrite
python -m quadfix prog.py -f two_sum         # one function (repeatable)
python -m quadfix prog.py --json             # machine-readable report
python -m quadfix prog.py --format short     # linter output: path:line: rule message
python -m quadfix prog.py --sarif out.sarif  # + SARIF 2.1.0 log for code scanning
```

Every mode that reads files (`analyze`, the `quadfix FILE` shorthand and `prove`)
expands its file arguments itself, so quoted patterns work in shells and CI
runners that do not glob:

```bash
python -m quadfix "src/**/*.py" --json       # glob; ** recurses (not into symlinked dirs); matches are sorted, .py only
python -m quadfix src/ tests/unit/           # a directory is searched recursively
python -m quadfix a.py "lib/*.py" --sarif out.sarif   # one SARIF run for all files
python -m quadfix "src/**/*.py" --rewrite fast/       # --rewrite takes a directory: fast/<relative path>
python -m quadfix prove "src/**/*.py" f g -n 6        # files without both f and g are skipped
```

A single file behaves as before. With a glob, a directory or several arguments,
`--json` prints a list with one report per file, the text report repeats per
file, and the exit status is the worst of the files (`analyze`: 2 if a pattern
matches nothing or a file cannot be read, else 1 if a rewrite fails; `prove`:
2, then 1, then 3, then 0). Hidden directories and `__pycache__` are skipped,
duplicates are dropped, and `-` (stdin) cannot be combined with other files.
`analyze` reads only Python: a file named `x.java`, `x.js`, `x.rs`, `x.c`, `x.php`
(any extension but `.py`, `.pyw`, `.pyi`, or none) is refused as `not a Python
file` and counts as unreadable (exit 2). There is no translation from other languages.
`demo` reads no files.

### Static analysis (default)

Every function, method, nested function, async function, and top-level code that
contains loops gets a report. The analysis needs no imports and works on files
with syntax errors, because tree-sitter recovers and the report says where.

- **Loop structure.** It reports loop nests and their extents, counting
  comprehensions as loops. Extents are `n` for loops over input sequences, or a
  parameter name such as `k`.
- **Loops over a part of the loop variable.** `for row in rows: for c in row`
  and `[list(x) for x in args]` walk the loop's data once, so the inner loop (or
  the copy, slice, `.index`, `in` test on the variable) adds no factor: the bound
  is linear in the *total size* of the nested data. This holds for `v`, `v.attr`,
  `v[i]`, `v.items()`, `enumerate(v)`, `range(len(v))`, `map(f, v)` and
  `filter(f, v)` of the *direct* parent loop's variable, provided the body does not
  rebind it. `map` and `filter` count with one iterable and an `f` that is a cheap
  builtin (`int`, `str.strip`, `None`) the module does not redefine; any other `f`
  may scan (`map(a.index, v)`) and stays quadratic. `range(i)` is not a part
  of `i`: it counts to the value, so `for j in range(i)` stays quadratic. The
  report carries a caveat when this rule fired; it assumes the elements are
  distinct pieces of the input (a shared element repeated n times is not).
- **Amortized loops.** A `while` loop that pops a stack, deque or heap on every
  iteration, where that container is only pushed outside the loop, can run at
  most as many times as there are pushes. It adds nothing to the bound. This is
  why a monotonic stack is `O(n)` even though its loops are nested.
- **Called functions.** The cost of a function of the same file, module-level or
  nested, counts once per call, in the caller's names: `[x - mean(a) for x in a]`
  is `n^2` when `mean` sums its argument, also through other functions. A hint names
  the call. Functions that call each other in a cycle are taken as one group, which
  makes the call graph a DAG; it is walked callees first, so each function is
  analysed once. Not counted: an argument that is new data on every pass
  (`total(row) for row in rows` is linear in the data), constants, a callee's
  non-counting `while` (often a short walk, as in union-find), and callees that are
  decorated (they may be cached) or suppressed. `map(f, xs)`,
  `filter(f, xs)`, `sorted(xs, key=f)`, `min`, `max` and `xs.sort(key=f)` count like
  `[f(x) for x in xs]`, also when `f` is a lambda or a scan (`ys.index`). Other methods,
  other callbacks and imports are not followed. A function that only passes on a callee's quadratic bound shows
  it as `(from ...)`, `inherited_from` in JSON; `--fail-on`, `short` and SARIF report
  the callee alone.
- **Recursion.** The bound ignores it, and a caveat says so: on the recursive
  function and on every function that calls it, directly or through other
  functions of the file. `map(f, x)` and `filter(f, x)` inside `f` are recursion
  too. Copies are counted, once per
  level, when the recursion shrinks its input by a constant: `f(a[1:])`,
  `x, *rest = a` or `case [x, *rest]` before `f(rest)`, `[x] + f(rest)`,
  `f(n - 1, acc + [x])`. Each is `n^2` in all. A function that calls itself more than
  once per level, each call one step on (`f(n - 1) + f(n - 2)`, `f(a, i + 1)` in a
  loop), makes about `2^n` calls: `O(2^n)`, also when a call carries a set, dict, list or
  bitmask with one item added (`f(i + 1, used | {r})`). Asking for the same result twice per level (`if f(t.left) > f(t.right):
  return f(t.left)`) counts as `n^2` too. So does passing on what a search left over,
  `f(s[j:])` with `j` from `s.find(x)` or a stepping loop. Not flagged: recursions that
  halve their input or walk a tree once, calls in exclusive branches, parsers that
  consume a stream, and functions that are decorated or keep results
  (`memo[n] = ...`, `seen.add(n)`).
- **Ints that keep growing.** Python ints have no fixed size, so each step on one costs
  its digits. Counted once more per loop: `r *= i` with `i` from a `range`, `r *= x`
  with `x` from a list (also `math.prod(a)`, `reduce(mul, a)`),
  `r = r * 10 + d`, `x = (x << 3) + (x << 1)`, `t = a ** t`. `factorial(n) //
  factorial(r)` counts as `n^2`. Not flagged: ints reduced in the loop (`%`, `//`, `&`),
  float starts, `d *= 2` alone, array shapes, and a non-counting `while`. Items of
  unknown type are taken as ints, and a caveat says so; `list[float]` is not flagged.
  The power tower `t = a ** t` grows faster than `2^n`: it is `O(k*2^k)` for `k` levels,
  with a caveat that this is a lower bound.
- **Indices that walk back.** A `while` whose index steps on in one branch and back
  beside a swap in another (gnome sort) runs up to `n^2` times.
- **Products and enumerators.** `range(n * n)` and `range(n**2)` count two
  factors. `combinations(a, 2)` and `product(a, a)` count `n^2`; an enumerator
  with no literal width (`combinations(a, k)`) counts as `n^2` with a caveat that
  this is a lower bound.
- **Exponential code.** `O(2^n)` ranks above every power of n. It covers `range(1 << n)`,
  `range(2 ** n)`, `while m < 1 << n` with `m += 1`, a countdown from
  `1 << n`, a `while True` that stops there (`if m >= 1 << n: break`), `permutations(a)`,
  `product(a, repeat=n)`, submask loops (`sub = (sub - 1) & mask`, on one line
  or two; `O(3^n)` inside a loop over all `2^n` masks), the recursions that call
  themselves more than once per level and power towers. The exponent must come from a parameter or a `len(...)`:
  `range(1 << level)` with a local `level` counts as one pass.
- **Hidden linear work inside loops.** It flags `x in some_list`, `list.pop(0)`,
  `insert`, `index`/`count`/`remove`/`rindex`/`rfind`, `sum`/`max`/`min`/`sorted` over a
  sequence, and slices, also in the condition of a `while`. Membership on sets and
  dicts is not flagged. `x in ys` on a parameter of unknown type gets a caveat, and
  `--run` times the function.
- **Accumulation by `+`.** `out += piece` on `bytes` or a tuple, and
  `out = out + piece` / `out = piece + out`, copy everything accumulated so far:
  flagged when the type is visible (`out = b""`, `out + [x]`) and an enclosing
  loop keeps growing `out`. `list +=`, `str +=` and `s = s + piece` grow in place
  in CPython and are not flagged. A `str` attribute or alias, which CPython does
  copy, is missed.
- **Hints.** Each hint has a line number. Patterns covered: pairwise `i < j`
  scans (a set/dict for equality, a dict of complements for pair-sums),
  backward nearest-smaller scans (a monotonic stack), list membership (a set),
  `pop(0)` (`collections.deque`), accumulation by `+` (`join`), `itertools` permutations/combinations/product
  enumerations (a counting identity), and repeated aggregates (a running value,
  prefix sums, or a monotonic deque), temporary-variable swaps (`t = x; x = y; y = t`), XOR swaps (`x ^= y; y ^= x; x ^= y`, which
  zero the value when both operands are one element and fail on non-ints) and
  swap-based comparison sorts (bubble, selection, insertion; XOR, tuple or
  temporary swap of two elements of one list under a loop nest), and power-of-two
  modulo (`x % (1 << y)`, `x % (2 ** y)` -> `x & ((1 << y) - 1)`). A counting `while`
  (`i = a; while i <= n: ...; i += x`) is read as `for i in range(a, n + 1, x)`,
  so it also feeds the pairwise hint. It is reported only when `i` is dead
  afterwards (the `for` ends at `n`, the `while` at `n + 1`), the body has no
  `continue`, and neither `i`, the bound nor the step changes in the body. A
  variable step carries "(when `x` > 0)": 0 never ends the `while`, a negative
  step empties the `range`. Aliases and
  calls that mutate the bound's sequence are not tracked. Where the library
  corpus decides a fix direction, the hint carries the evidence
  (`library corpus: 10/11 rewrites resolved by an indexed set/dict pass`); a
  pattern whose tagged specs spread over several fix families — the generic
  pairwise scan, `shift`, `copy` — stays silent rather than guess.

```text
-- previous_lower  (line 7)  params: prices
   loops: 2 (0 amortized)   nested-loop bound: O(n^2)   estimated bound: O(n^2)
   hint: line 12: backward scan for the nearest smaller/greater element -> a monotonic stack makes it O(n) overall

-- unique_in_order  (line 51)  params: xs
   loops: 1 (0 amortized)   nested-loop bound: O(n)   estimated bound: O(n^2)
   hidden cost: line 55: `x not in seen` - membership test on a list scans it
   hint: line 55: `x not in seen` inside a loop -> keep a set alongside (or instead of) the list
```

### `--run`: behaviour, growth, replacements

`--run` imports the file as a module, not as `__main__`, so `if __name__ == "__main__"` blocks do not run. A file inside a package (`__init__.py` beside it) imports as part of that package, so relative imports resolve; `--rewrite` checks its copy with the original's package, wherever `OUT` is. The program sees only its own path in `sys.argv`, never quadfix's arguments. Then, for each module-level function:

1. **Identification.** The function runs on the full test set of each built-in
   specification with the same number of arguments. A match means equal output
   on every input, whatever the function is called. The probes are ordered by
   the function's static patterns and the measured rewrite-mechanism table
   (`mechanisms.py`), then by how much the function's syntax tree resembles
   each library implementation beyond what they all share (`similarity.py`): plausible specifications are
   probed first. Only the cost
   changes. A function can match two specifications when one contains the other
   (a suffix array of a permutation is its inverse permutation): the wider one is
   reported, whichever is probed first. A function
   whose loops are amortized container state over an auxiliary container, with
   no hidden-cost pattern — never a slow form in the library corpus — skips
   this stage and growth measurement with a visible `run: skipped` reason; a
   static finding is never suppressed by it.
   What no specification matches is tried again through an **adapter**: its
   parameters in another order (up to three), its result in another format. The
   name says which: `two_sum[args 1,0; found]` is `two_sum` called as `f(t, a)`
   and answering `True`/`False`. Formats: list for tuple and back (also of the
   items), one-based indices, `-1`, `False`, an empty or a `-1`-filled pair for
   `None`, whether something was found, negation, nonzero, length. The match must
   hold on every case with equal types (`1` is not `True`), the function must be
   superlinear on that specification's worst inputs, and one with a single answer
   for everything matches nothing. Replacement, guards, re-verification and
   `--prove` (up to two arguments) work as for a direct match; a proof's
   counterexample lists the arguments in the specification's order. A function
   whose static bound is linear is tried only against the specifications whose cost
   that bound cannot see (`x in b`).
   A direct match whose results have another number type is named the same way:
   `duplicate[int]` returns `1`/`0`, and so does its rewrite (`float`, and lists of
   either, as well). A rewrite that would return another type than the original
   (`return 1` ... `return False`) is refused. Inputs that hold a bool are exempt: of
   two equal items, `True` and `1`, either may come back.
   **Methods** run without their receiver when the body never mentions it (`self`,
   `cls`, `super()`); static methods always do. Others, properties and closures are
   skipped, and the report says why. Fragments and mechanical rewrites stay with
   module-level functions.

   **Attributes.** A function that uses a list parameter only to read one attribute
   of its items (`items[i].price`, `for x in items: x.price`, slices, `enumerate`,
   `reversed`, `y = items[i]`) is run on the list of those values. The rewrite reads
   them once and calls the replacement:

   ```python
   _quadfix_f_column0 = _quadfix_f_column_of0(items)
   if _quadfix_f_column0 is not None and <int guard on it>:
       return _quadfix_f(_quadfix_f_column0, t)
   ...  # your original body, unchanged
   ```

   The reader gives `None`, and your body runs, for anything but a list whose items
   all store the attribute plainly (instance attribute, slot, named tuple field): a
   property or `__getattr__` could run your code early. Two attributes, a method call,
   a write, or an item used whole (returned, compared) are not covered, nor are
   dict rows (`items[i]["price"]`).
1. **Growth.** It counts executed lines on five adversarial input shapes and fits
   a log-log slope: about 1 is linear, about 2 is quadratic. Every call runs
   under a line budget (`--budget`), a wall-clock backstop (20 s per call) and a
   memory cap (256 MiB per call), so a runaway function is stopped. A call stopped
   this way is `unknown`, not a result.
   The program's own top-level code runs under the same guards when imported; a
   runaway there is reported as an import error.
   After each call the harness takes back stdin, stdout and stderr: a function
   handed an int path (`open(1)` closes fd 1) or one that rebinds `sys.stdout`
   no longer kills the report. While the program runs, its output goes to stderr,
   writes to fd 1 and child processes included: stdout carries only the report,
   so `--json` stays parseable. The calls run in an empty temporary directory with an
   empty stdin, so a guessed `"a"` handed to `open(path, "w")` or `os.remove(path)`
   misses your files and `input()` does not wait. A function that opens a relative
   path therefore does not find your file; the import still runs in your
   directory, with your stdin. Absolute paths are not protected. `sys.exit()` or any other
   `BaseException` in a call is its behaviour (`raise SystemExit`), under `prove` too; at import
   it is an import error. `os._exit()` and
   signals still end quadfix: they never reach Python's exception handling.
   Line counting cannot see work done inside C builtins (`max` over a slice,
   `list.pop(0)`, `in` on a list). When the static estimate is higher than the
   line counts, the function is also timed at larger sizes (`--time-sizes`): the
   fastest of 5 calls per input, with the cycle collector paused.
1. **Replacement.** For an identified function: a CEGIS-synthesized program, or
   else the library implementation with the lowest growth, with its own bound
   and growth. Candidates are ranked by line-count slope. When a candidate's
   static bound is higher than its line counts, it is also timed, so a
   `sum(a[i:j])` per window is never chosen as "linear".

1. **Partial matches.** A function that matches no specification is also
   searched for *fragments*: runs of consecutive statements, at any block depth,
   that hold a loop and compute a known specification on their own. A fragment's
   inputs are the locals it reads before binding them; its output is the one
   variable it writes that is read afterwards (or anywhere in an enclosing
   loop). The run becomes a function and goes through the same identification.
   Runs that `return`, `yield`, `break` out of an outer loop, rebind scope or
   mutate their inputs in place are skipped, as is the whole body (identified
   above). Overlapping matches keep the largest run.

Functions that match no specification still get growth measurements. They use a
default input model: a list of ints, plus `k = n/4` for a second argument. If the
function raises on that, the first combination it runs on is used, for up to four
arguments: lists of ints, permutations, ints, square matrices, int pairs, adjacency
lists, lists of strings, strings. The report names it:

```text
   run: guessed inputs of size n: square int matrix, n cells
```

`n` is the total size of a guessed input (a matrix has `n` cells, not `n` rows), or
the value of an int. A guess may not be what the function means: a string function
may be measured on lists. Guessed inputs are only measured on, never used to verify
a rewrite. In `--json` it is `dynamic.input_model`. Or pass your own:

```bash
python -m quadfix prog.py --run -f two_sum --input-gen 'lambda n, rng: [(list(range(n)), -1)]'
```

**Candidates for unmatched functions (report only).** When such a function is
superlinear, it becomes its own oracle: CEGIS looks for a sketch filling that
agrees with it on every input tried, and the report prints the first one that is
measurably faster.

```text
   candidate: `frontier` sketch agrees with this function on 1575 inputs (lists of ints); static O(n), measured ~n (slope 1.0); not proven, not applied:
      from collections import deque
      def synth(a):
          ...
```

The inputs are a guess at what your function accepts: lists of ints, plus an int
`k >= 1` for a second argument, or your `--input-gen` (asked for sizes 0 to 40).
Check the candidate on your own domain. `--rewrite` never applies it and `--prove`
does not cover it. Inputs your function raises on are counted, not compared. There
is no candidate if the function changes its arguments, differs between two runs on
the same input, gives one answer for everything, has under 100 distinct inputs, or
if running it on all of them passes `--budget` lines or 10 s. Results are compared
by `repr`, so `1` and `True` differ. In `--json` it is `dynamic.synthesis`.

> `--run` executes the file's top-level code. Use it on code you trust.

### `--rewrite OUT`

`--rewrite` writes a copy of the file in which each identified function, where
the replacement is measurably faster (a lower slope and, by the clock, no slower at
the largest size timed), gets the replacement body. The original
signature, annotations, decorators, docstring and indentation are kept. The
replacement's parameters are renamed to yours, its locals that clash with them get
a fresh name (`seen_2`), and missing imports (`from collections import deque`) are
added. The new file is then imported, and
each rewritten function is checked again against its specification and its
growth measured again:

```text
   rewrote skyline_area (histogram, synthesized by CEGIS, int-guarded): verified on 7156 inputs; now ~n (slope 0.99)
```

Specifications are checked on ints, but your function may also get strings,
floats or other objects. Before splicing, the replacement is run against your
original on the specification's cases (the first 300 exhaustive, the first 100
random) with the ints of every flat list, list of rows, deeper list tree (a game
tree `[1, [2, [0]]]`), list of ints beside strings, floats or both (`[1, "a", 0.5]`, those kept),
list of int tuples or ints (`[(0, 1), 2]`), tuple tree
(`[((1, 0),), [2]]`), `bytes` and scalar int argument (a window size, a target,
`n`) turned into `str`, float with NaN and 1.5,
`tuple`, `frozenset` (a partial order) and `list` (unhashable). Under `str`, a
`bytes` argument becomes the same text as a `str`; under the others, a list of
the mapped byte values. A string becomes the list of its characters, or of its mapped
code points, unless it stands beside a list (the field name of `sort_by_key`). If both return the same result or raise the same
exception every time, the body is replaced. If not (a monotonic stack on NaN,
say), the replacement goes in as a helper behind an int guard, and your own body
stays in place for all other items:

```python
def skyline_area(heights):
    if heights.__class__ is list and all(_v.__class__ in (int, bool) for _v in heights):
        return _quadfix_skyline_area(heights)
    ...  # your original body, unchanged
```

A list of rows is guarded row by row (`_r.__class__ is list and all(...)`), a
`bytes` argument by `.__class__ is bytes`, a string by `.__class__ is str`, a scalar by `.__class__ in (int, bool)`,
a list of ints and strings by `_v.__class__ in (int, bool, str)` (`float` for
floats, both for both), a list of
tuples item by item (`[((0,), (0,))]` fails it), a deeper tree by a
`_quadfix_<name>_int_tree` checker added next to the helper, a tuple tree by
`_quadfix_<name>_int_tuple_tree`. The checkers walk the tree without recursion
and fail on a node that contains itself, so such input goes to your original.
A problem defined by `<` alone (`comparison_sort`) also admits a list of 4 or
more NaN-free floats (ints allowed beside them) or plain `str` items, 8 or more plain `bytes`
(`_v == _v` keeps NaN out), a list of 16 or more plain tuples, or of plain
lists (never both: a list and a tuple do not compare), of those, one kind
(number or `str`) per position (`_quadfix_<name>_ordered_tuples` checks it), and a list of 24 or more plain frozensets, or plain sets (never both), of those that nest by
inclusion (`_quadfix_<name>_frozenset_chain`: `<` is a subset test, total only
on a chain), unless the rewrite differs on `str`, tuple or list items. Shorter lists
keep your body, where the extra scans cost more than they save. Sets that
do not nest keep your body too: their order depends on the algorithm.
For `sort_by_key(rows, k)` the guard checks only the key column: 11 or more
plain dicts that all hold a `str` key `k`, its values NaN-free numbers or all
`str` (`_quadfix_<name>_keyed_column`); other fields may hold anything. A dict
subclass, a row without `k`, a non-`str` key or fewer rows keep your body.
A scalar the specification never checks below some value of 0 or more (`window`'s
k >= 1, a count's n >= 0) is also guarded by that value: `width.__class__ in
(int, bool) and width >= 1`. Below it your body runs, since what it does there
(raise on `max([])`, sum negative slices) was never compared; a rewrite that
otherwise replaces the whole body goes in behind this guard alone
(`floor-guarded`). Scalars checked at negative values (a search target) get no floor.
Where every case keeps one scalar at or below another (`ncr`'s `r <= n`) and your
function answers differently from the rewrite above it (0, not an exception), the guard adds `r <= n`.
A flat int list is also tried as a tuple and as a `range`: if your function takes it and
the rewrite answers otherwise, `nums.__class__ is list` guards it (`list-guarded`).
A function that already calls its `_quadfix_` helper is not rewritten again.
If your function changes a list argument and returns that list (an in-place sort), the
result is written back: `a[:] = _quadfix_sort(a)`, then `return a`. If it changes an
argument in any other way that the rewrite does not, the rewrite is refused.
A function with an effect outside itself (`LOG.append(x)`, `print(x)`, `global n; n += 1`,
also through a function of the same file) is not rewritten: the effect would be lost.
Optional parameters the replacement does not take must have their defaults:
`has_dup(a, negate=False)` gets `if negate is False:`, any other value keeps your body; a
default that is no plain number, text, bool or None refuses the rewrite, unless the
parameter is unused. The ints and texts your code mentions and the specification's cases do
not (`if 99 in a`, `if len(a) > 500`) are tried too, an int with its neighbours, and a different answer refuses the
rewrite; if only a text such as `"*"` makes the difference, lists of ints are rewritten.
Where every case has rows of one width (points `[x, y]`), rows one shorter and one longer
are tried too; if the rewrite answers otherwise, the guard adds `len(_v) == 2` per row.
The body kept below a guard gets the mechanical rewrites except prefix sums (a list used as a queue becomes a
`deque`) if it then still agrees with your function on all of the above without the guard.
Lists get the same treatment. Where the specification checks sorted lists only
(`merge_two_sorted_lists`, `binary_search`, `median_two_sorted`) the guard adds
`a == sorted(a)`; where it checks no item below 0 (or 1) and the rewrite differs
from your function there, `min(h, default=0) >= 0`. In the same way, only if your function
differs there: `len(set(a)) == len(a)` where no list repeats an item, and
`max(a, default=0) <= len(a)` where none exceeds the length (`missing_number` needs
all three, and 96 items: below that the checks cost more than they save). The sorted check is O(n), so an original that is already ~n is not
rewritten to a sorted-list form, and neither is a fragment: a linear search stays a linear search, with the replacement named in the report.
The report says `int guard:` with the first difference. Widened runs get at most
200,000 lines each. A case where both the original and the replacement run over
(`while a != b` never ends on NaN) shows no difference; it is not counted, and
the rest of that item type is skipped. Only one side over the budget counts as a
difference. A one-line function has no line to put the guard on, so its
rewrite is refused. After the rewrite, the same comparison runs again, and a
difference withholds it.

All of this holds for a matched fragment too: where a guard is needed, its helper
(`_quadfix_<spec>_<line>`) holds the guard and the fragment's own statements.
A matched fragment is replaced by `out = _quadfix_<spec>(inputs)`, and the
verified replacement is added once per spec before the first function that uses
it. A fragment rewrite is checked on the library replacement (specification) and
on the rewritten enclosing function against the original, on the input model
(`--input-gen` or the default one); with no model the rewrite is refused, and
when no input returns normally on the original (all raise) the check is
inconclusive and the rewrite withheld. If
either check fails, all fragment edits for that spec are withheld. `--prove`
does not cover fragments.

A function that matches no specification can still carry a pattern whose fix
needs no identification. A counting `while` with a literal step becomes the
`for`-`range` form (the dead `i = a` and the `i += k` go), and a list used only as a queue (`append`, `pop(0)`,
`insert(0, x)`, back-`pop()` kept as is, and nothing else — no subscripting, no comparison, not returned
and not passed anywhere) becomes a `collections.deque`. Each pattern's edits go
in as one group and are verified against the original on the input model, like a
fragment; a group that fails is withheld whole.

A membership test `expr in a` in a loop, `a` a list parameter, reads a set built
before the loop:

```python
    _a_set = set(a) if type(a) is list and len(a) >= 16 and {int, bool}.issuperset(map(type, a)) else a
    for i, x in enumerate(a):
        if x * 3 + 1 in _a_set:
```

If the guard fails, `_a_set` is `a` itself: floats, NaN, unhashable items and short
lists run the original test. The hint stays a hint unless all of these hold:

- the tested value is an int whenever the guard holds (`+ - * // %` on loop
  indices, items of guarded lists, int parameters and `len`);
- nothing in the function can change the list: no unknown call, no method,
  store or `+=` on anything that may be a parameter (operators, iteration and
  `str()` are assumed not to mutate their operands);
- the outermost loop runs over a parameter, has no `continue` or `raise`, and
  tests on every step;
- the rewrite is measurably faster on the input model (otherwise
  `skipped: not measurably faster`).

A loop that may `return` or `break` keeps scanning for 32 steps and builds the set
then, if the list it runs over has 64 items or more:

```python
    _a_set, _a_steps = a, 0
    for x in a:
        _a_steps += 1
        if _a_steps == 32:
            _a_set = set(a) if ... else a
        if x * 3 + 1 in _a_set:
            return x
```

Stopping before step 32 costs only the counter (a few percent, up to 15% on
16-item lists); stopping right after it costs about 1.2x. `any(...)` and
`all(...)` over a generator have no place for the counter and stay a hint.

When most tests hit one of the first items, the scan was already short and the
set makes the call up to about 2x slower.

`sum(a[:i])`, `sum(a[i:])` and `sum(a[i:j])` in a loop read prefix sums under the
same guard, refusals and speed check, with `itertools.accumulate` imported:

```python
    _a_sums = list(accumulate(a, initial=0)) if type(a) is list and ... else None
    for i in range(len(a)):
        out.append((_a_sums[i] if _a_sums else sum(a[:i])) * 2 - a[i])
```

Floats keep the original sum: a running total rounds differently. Also refused:

- a bound not known to stay within `0..len(a)`. Known are literals, `len(a)`,
  and indices of `range(...)` over those or of `enumerate(a)`, plus or minus a
  literal. `a[: i - 1]` at `i = 0` counts from the end;
- a fixed-width slice (`a[i : i + 3]`), a slice with a step, a loop that may
  `return` or `break`.

Windows `sum(a[i : i + k])` too, where `k` is an int parameter, half of one
(`k // 2`, `(k + 1) // 2`, `k >> 1`, or a local bound once to it) or the index of a
loop around the window, and `max(...)` and `min(...)` in the bounds:

```python
    _a_sums = list(accumulate(a, initial=0)) if ... and 16 <= k <= len(a) - 16 and ... else None
    for i in range(len(a) - k + 1):
        out.append((_a_sums[i + k] - _a_sums[i] if _a_sums else sum(a[i : i + k])) * 2)
```

A narrower window keeps the original sum, and so does one that leaves the loop
fewer than 16 steps. Under `range(len(a))` the end becomes
`_a_sums[min(i + k, len(a))]`, cut where the slice is. `a[i - k : i]` is rewritten
only where `i >= k` is known, as in `range(k, len(a))`. The ends may
be locals (`lo = max(0, i - k)`, or `lo, hi = ...`). Bounds may mix
`k` and `k // 2` (`a[i - k // 2 : i - k // 2 + k]`), up to `k // 8`; the guard is then
on `k // 2`. Refused: two parameters or divisors in one window, and widths in
another form (`2 * k`).

Exit status: 0 on success, 1 if a rewrite fails re-verification or a
`--fail-on` finding remains, 2 if the file cannot be read.

### `--fail-on KIND`: linter / pre-commit mode

`--fail-on quadratic` (an O(n^2)-or-worse function) and `--fail-on hidden-cost`
(a hidden linear-work line), repeatable, exit 1 when any such finding remains and
print one `path:line: rule message` line per finding to stderr (stdout under
`--format short`, which prints them already). Findings in a
function marked `# quadfix false positive:` do not count. Without the flag, exit
codes are unchanged. As a pre-commit hook (static analysis only, never `--run`):

```yaml
- repo: https://github.com/daedalus/quadfix
  rev: <tag>
  hooks:
  - id: quadfix            # quadfix analyze --format short --fail-on quadratic
    # args: [--fail-on, hidden-cost]   # also block hidden linear work
```

### `--format short`: linter output

Replaces the report with one line per unsuppressed finding, sorted by line within
each file, and nothing else (no parse-error notes, no rewrite details):

```
prog.py:1: quadfix.quadratic `f` is O(n^2)
prog.py:4: quadfix.hidden-cost `x in out`: membership test on a list scans it
```

No findings, no output. Exit codes are unchanged. `--json` and `--format short`
cannot be combined (exit 2). `--format text` is the default report.

### `[tool.quadfix]`: config file

`analyze` reads defaults from `[tool.quadfix]` in the nearest `pyproject.toml`
(current directory, then its parents), or from `--config FILE`. Keys spell the
flags without `--`; flags on the command line override them, and `--fail-on`
adds to the configured kinds.

```toml
[tool.quadfix]
fail-on = ["quadratic", "hidden-cost"]
sizes = [50, 100, 200, 400]
time-sizes = [500, 1000, 2000, 4000]
budget = 3000000
prove-timeout = 60
```

Nothing that runs the analysed code (`--run`, `--rewrite`, `--prove`) or
unpickles a file (`--cache`) can be set from a config file. An unknown key, a
wrong type, a non-positive number or an unreadable file is a usage error
(exit 2). `prove` and `demo` read no config.

### `--sarif OUT`: code-scanning export

Writes the static findings as a SARIF 2.1.0 log (stdout and exit code unchanged).
One `quadfix.quadratic` warning per function whose bound is O(n^2) or worse, at its
definition line (with the hints and any verified replacement), and one
`quadfix.hidden-cost` note per hidden linear-work line. Upload with
`github/codeql-action/upload-sarif`. Not schema-validated in tests.

### `# quadfix false positive: REASON`: known false positives

A comment starting with `quadfix false positive:` inside a function body (or at the top level,
for the `<module>` entry) marks that function's bound as a known false positive. The reason
runs on through the comment lines that directly follow. The comment must be inside the
function: one above the `def`, in a nested function, or inside a string is ignored.

An annotated function is skipped entirely: no analysis at all (static or dynamic), no bound,
no hidden costs. It still appears in the report with bound `"suppressed"` and the reason
(`suppression` in `--json`, `suppressed: REASON` in the text report). Under `--sarif` it
emits no result. Under `--fail-on` its findings do not block, and other exit codes are not
affected. The annotation is a human claim that quadfix does not verify.

### `--prove [N]`: bounded equivalence proofs (Z3)

Testing checks a few thousand inputs drawn from small value sets. `--prove`
covers **every list of integers of length ≤ N** (default 5), for every window
size `k` where the problem has one. It runs the unmodified Python functions on
integers backed by Z3 terms and explores every branch a comparison can take. On
each path Z3 is asked whether the two functions can behave differently, where
behaviour is the result or the type of exception raised. If no path allows a
difference, equivalence is proved up to N. Otherwise Z3 returns a
counterexample, and since lengths are tried in increasing order it is the
shortest one.

- `--run --prove`: proves each identified function equivalent to its replacement.
- `--rewrite OUT --prove`: proves each **rewritten** function equivalent to your
  **original** one, checking the actual rewrite in the actual file. A rewrite
  that fails its proof or its tests is withheld: `OUT` keeps your original
  function, and the exit status is 1.

```text
   rewrote previous_lower (nearest, library nearest_guarded, int-guarded): verified on 2888 inputs; now ~n (slope 0.99)
     proof (original vs rewritten): EQUIVALENT for every integer list of length <= 5 [65 paths, 0.1s]
```

This catches bugs that testing cannot reach. `samples/sentinel.py` initializes a
running maximum with `-width * 1000`. It matches the window-maximum spec on all 7,408
test inputs (values in [-10, 10]), so it is identified and a rewrite is
proposed. (A plain `-1000` is found without `--prove`: the constants in your code are
tried.) The proof then shows that the original and the rewrite disagree:

```text
   rewrote window_peak (window, synthesized by CEGIS): FAILED: original and rewrite differ: COUNTEREXAMPLE f([-1001], 1): [-1000] vs [-1001] [3 paths, 0.0s]; now ~n (slope 1.0)
     NOT APPLIED: the output file keeps the original function
```

`quadfix prove FILE F G` proves any two module-level functions of a file
equivalent. They must take `(list)` or `(list, k)`; `k` is enumerated over
`1..n+1`. Options are `-n N`, `--nonneg` (values ≥ 0), `--timeout S` and
`--json`. Exit status: 0 proved, 1 counterexample, 2 usage error, 3
inconclusive (unsupported or timed out).

```bash
$ python -m quadfix prove prototypes/02_monotonic_frontiers.py largest_rectangle largest_rectangle_brute -n 2
largest_rectangle vs largest_rectangle_brute: COUNTEREXAMPLE f([-1]): raises ValueError vs 0 [2 paths, 0.0s]
```

What the engine supports:

- integer arithmetic (`+ - *`, unary minus, `abs`);
- comparisons, including with `float("inf")`;
- integers stored in lists, tuples, deques and heaps;
- `min`, `max` and `sorted`;
- `isinstance(x, int)` is true for a symbolic integer, so an int-only guard
  is proved on its int path, not on its fallback.

When a program needs a concrete value instead (hashing into a set or dict,
indexing with a value, `//`, `%`, `str()`, float arithmetic), the result is
reported as **not provable here**, never as proved. This is why `has_repeat`
→ `dup_guarded` is not proved: the replacement hashes its elements.
`repeated_item` is proved only on the short-list scan its replacement keeps
below 24 items; the hashed path is tested, not proved.

Cost grows with the number of paths, which grows exponentially with N. As
measured:

- nearest smaller: 197 paths, under 1 s, at N = 6;
- histogram: 5,862 paths, about 28 s, at N = 5.

`--prove-timeout S` (default 60) caps each proof. When the cap is hit, the
report gives the largest length that was fully proved.

### `--cache`: reuse results across runs

`--cache` keeps the expensive results of a run in `.cache/quadfix/cache.pkl`
under the current directory and reuses them when the same code is analyzed
again: each function's static AIR, identification under `--run`, the chosen
replacement per problem (the CEGIS search included, so it is not repeated) and
completed proofs under `--prove` or `quadfix prove`.

Entries are keyed by a hash of the function itself: its code, defaults, closure
cells and the values of the globals it reads. Editing a function, or a global it
uses, changes the hash, so it is a miss, never a stale hit. The file is a
pickle, and loading it runs whatever it encodes: pass `--cache` only where you
trust it, as with `--run`. It cannot be turned on from `[tool.quadfix]`. Delete
the file (or the `.cache` directory) to start over.

## Built-in problems

| spec | definition | linear replacement |
|---|---|---|
| `nearest` | index of the nearest strictly smaller element to the left, or −1 | monotonic stack on exact int/bool or str items, else the scan (library); NaN and sets have no total order |
| `window` | maximum of every window of size `k` | monotonic deque (CEGIS) |
| `histogram` | largest rectangle under a histogram | stack, resolve on pop (CEGIS) |
| `duplicate` | is there a pair `i < j` with `a[i] == a[j]`? | guarded hash set; from 16 items, flat list rows hashed as tuples (library) |
| `two_sum` | first pair `i < j` (by `i`, then `j`) with `a[i] + a[j] == t`, or `None` | last-index dict, ints only (library) |
| `unique` | first occurrences in order, under list membership | guarded hash set (CEGIS; library `unique_guarded`) |
| `filter_notin` | items of `a` absent from the list `b`, in order, under list membership | guarded hash set of `b` (CEGIS; library `filter_notin_guarded`) |
| `concat_reversed` | chunks joined last to first (`x_n ++ ... ++ x_1`); the left-nested `acc = c + acc` copies the accumulator every step | `reversed` + `extend` into one list (library) |
| `drain` | sum of a queue consumed front to back with `pop(0)` | one pass, then `clear()` (library) |
| `window_sum` | `sum()` of every window of size `k` | running sum, ints only (library) |
| `weighted_window_sum` | `sum((j + 1) * a[i + j])` over every window of size `k` | running window sum and weighted total, ints only (library); O(n) instead of O(n k) |
| `interleave` | components of labels that interleave (`a..b..a..b`), as smallest position | one stack of active extents (library) |
| `sliding_window_min` | minimum of every window of size `k` | monotonic deque (CEGIS) |
| `merge_two_sorted_lists` | all elements of two sorted lists, sorted | two pointers (library) |
| `k_way_merge` | k sorted lists merged into one sorted list | heap of `(value, row, position)`, exact int/bool (library); O(N log k) instead of O(k · N) |
| `prefix_max` | `max(a[0..i])` for every `i` | running maximum (CEGIS) |
| `affine_prefix` | last index of the longest prefix of `(xs[i], ys[i])` on one affine line `y = a·x + b` (a vertical pair is not affine) | one carried anchor: `O(n)` instead of refitting every prefix, `O(n²)` (library) |
| `majority_vote` | element occurring more than `n/2` times, or `None` | Boyer–Moore vote + one count (library) |
| `cycle_detection` | first repeated node on the walk `0 → a[0] → …`, or −1 if it leaves `0..n−1` | visited set (library; Floyd also verified) |
| `comparison_sort` | sorted copy of a list of comparable items (int, float, str, tuple) | `sorted` (library; bottom-up merge sort also verified); gnome, cocktail shaker, odd-even transposition and shifting insertion sorts are the slow references. Rewrites are guarded to ints, NaN-free floats, `str`, `bytes`, flat tuples or lists of those and set or frozenset chains: NaN and incomparable sets have no total order |
| `counting_sort` | sorted copy of a list of ints | counting sort (library), `sorted` once the range exceeds 2n; bubble, selection (XOR swap) and insertion sorts are the slow references |
| `next_greater_element` | for each `i`, the first larger value to the right, or −1 | monotonic stack (CEGIS; library `nge_stack`) |
| `levenshtein` | edit distance (insert, delete, substitute) | Myers bit-parallel (library) |
| `levenshtein_similarity` | `1 − distance / max length` | Myers bit-parallel (library) |
| `levenshtein_coarse` | number of differing 64-element blocks | slice compare per block (library); already linear |
| `hamming_distance` | positions where equal-length sequences differ | none: the definition is already linear |
| `ascii_valid` | is every byte below `0x80` (strict US-ASCII)? | `bytes.isascii()`; the scan is already linear, so this is a constant-factor win (library) |
| `mtf` | move-to-front encoding of bytes: each byte's rank in the recency order, then it moves to the front | `list.index` for the rank and `pop` + `insert` for the move, both C memmoves (library); the shift loop is the quadratic reference |
| `unmtf` | inverse move-to-front: each index selects from the recency order, which moves to the front | `pop` + `insert`, one C memmove per step (library); the shift loop is the quadratic reference |
| `reversal_distance` | fewest signed reversals sorting a signed permutation of `1..n` | Hannenhalli–Pevzner, components by the `interleave` stack (library) |
| `edge_components` | seeds linked by shared edges, as smallest seed index | union-find over first owners (library) |
| `tree_distance_sums` | per node of a parent-array tree, sum of distances to all nodes | subtree sizes, then rerooting (library) |
| `paint_spans` | owner of each byte: first span `(off, size)` covering it, or −1 | next-free skip list, path-compressed (library) |
| `overlap_count` | per window `(start, width)`, how many others it intersects | two sorted arrays and bisect, `O(n log n)` (library) |
| `subtree_shapes` | per node, smallest node with the same labelled ordered subtree | bottom-up interning (library) |
| `centered` | each element minus the mean of all | mean hoisted out of the loop (CEGIS; library `center_hoisted`) |
| `pareto_front` | indices of 2-D points no other point dominates | sort, then one scan, `O(n log n)` (library) |
| `tri_pairs` | number of index pairs `0 <= k <= j < n` (the triangular number `n(n+1)/2`) | closed form, exact for every integer `n` (library) |
| `tri_pairs_incl` | number of index pairs `0 <= k <= j <= n` (`(n+1)(n+2)/2`) | closed form, exact for every integer `n` (library) |
| `prefix_sums` | `sum()` of every prefix | running total, ints only (library) |
| `difference_array` | array after range increments `[l, r) += v` on a zero list of length `n` | difference array: one entry per range end, then one prefix pass, exact int/bool (library); O(n + updates) instead of O(updates · n) |
| `suffix_max` | maximum of every suffix | right-to-left running maximum, then reverse (library) |
| `prefix_min` | running minimum | running minimum (CEGIS; library `pmin_running`) |
| `filter_in` | items of `a` present in the list `b`, in order, under list membership | guarded hash set of `b` (CEGIS; library `filter_in_guarded`) |
| `subset_check` | is every item of `a` in the list `b`? (list membership) | guarded hash set of `b` (CEGIS `set_all`; library `subset_guarded`) |
| `count_each` | for every item, how often it occurs (`list.count` semantics) | guarded dict of counts (library) |
| `normalized` | each element divided by the sum of all | sum hoisted out of the loop (CEGIS; library `norm_hoisted`) |
| `min_shifted` | each element minus the minimum of all | minimum hoisted out of the loop (CEGIS; library `minshift_hoisted`) |
| `max_scaled` | each element divided by the maximum of all | maximum hoisted out of the loop (CEGIS; library `maxscale_hoisted`) |
| `single_sum` | sum of `f(k, j)` over the pairs `0 <= k < n, k <= j < g(k)` | flat two-variable enumeration; the flattened single loop recomputing the prefix sums per index is quadratic, timed (library) |
| `convolution` | sum of `f(n - m) * g(m)` over `-M <= m <= M`, 0 when `M < 0` | the definition; linear, no asymptotic gain (library) |
| `convolution_delta` | `(f * g)(n + 1) - (f * g)(n)` over the same window | one fused sum of differences, about 1.3x two convolutions (library) |
| `max_profit` | best `a[j] - a[i]` over `i < j`, floored at 0 | running minimum, ints only (library) |
| `stock_k_transactions` | best profit with at most `k` buy-then-sell rounds, one share at a time | one column at a time with the best buy as a running maximum, exact int/bool (library); O(k · n) instead of O(k · n²) |
| `max_subarray` | largest sum of a non-empty contiguous run, 0 for the empty list | Kadane, ints only (library) |
| `subarray_sum_k` | number of non-empty contiguous runs summing to `k` | prefix-sum dict, ints only (library) |
| `pair_count_diff` | number of pairs `i < j` with `a[j] - a[i] == k` | counts of earlier values, ints only (library) |
| `longest_consecutive` | longest run `x, x + 1, ...` of values present, repeats once | hash set, walk from run starts only, ints only (library) |
| `prepend_build` | string built by prepending each piece (`acc = c + acc`, `insert(0, c)`) | append, reverse once, join (library) |
| `lis_length` | length of the longest strictly increasing subsequence | patience sorting with `bisect_left`, numeric lists without NaN (library); O(n log n), not linear |
| `count_inversions` | number of pairs `i < j` with `a[i] > a[j]` | bottom-up merge sort that counts the jumps, numeric lists without NaN (library); O(n log n) |
| `min_pair_diff` | smallest `abs(a[j] - a[i])` over `i < j`, `None` without a pair | sort, then neighbours, ints only (library); O(n log n) |
| `substring_all` | every start of a pattern in a text, overlapping matches, the empty pattern at every position | Z-function over `pat + sentinel + text`, `str` only, timed (library); O(n + m), see the note below; the Rabin-Karp rolling hash `substr_rolling` is a second linear library impl |
| `longest_palindrome` | length of the longest palindromic substring | Manacher (library); O(n) |
| `count_palindromic_substrings` | number of palindromic substrings, occurrences counted | Manacher radii summed, `str` only (library); O(n) instead of O(n²) |
| `z_array` | for each position, the length of the longest prefix of the text matching there, 0 at position 0 | Z-function with a capped mirror seed (library); O(n) |
| `prefix_function` | for each prefix, the length of its longest proper border (pi[0] = 0) | KMP border automaton (library); O(n) |
| `palindrome_radii` | odd/even palindrome radii per centre (Manacher d1/d2 counts) | Manacher (library); O(n) |
| `lcs_length` | length of the longest common subsequence of two texts | bit-parallel LCS, one big-int step per character (library); O((n/word)·m) |
| `distinct_substrings` | number of distinct non-empty substrings of a text | suffix automaton, lengths minus suffix-link lengths (library); O(n) |
| `expectiminimax` | value of a game tree with chance nodes under optimal play (root max, alternating levels, chance nodes take weighted averages) | alpha-beta at the max/min nodes, chance children in full (library); fewer nodes than the full scan |
| `minimax` | value of a game tree under optimal play (root max, alternating levels) | alpha-beta pruning (library); far fewer nodes than the full scan |
| `alpha_beta` | alpha-beta return value within [alpha, beta] (game-tree value clamped to the window) | fail-hard alpha-beta with best-first child ordering and principal variation search (library); far fewer nodes on ordered trees |
| `unique_intersection` | distinct items of `a` also in the list `b`, in order of first appearance in `a`, under list membership | guarded hash sets of `b` and of the output (CEGIS; library `unique_intersection_guarded`) |
| `integer_period` | smallest period `p < n` of a sequence (`xs[j] == xs[j + p]` everywhere, a partial last cycle allowed), else `None` | KMP failure function, `n - fail[n - 1]`, for exact int/str items, timed (library); O(n) |
| `euler_quadratic_primes` | `(k, a, b)` for `a, b` in `[-l, l)` with the longest run of primes `n^2 + a*n + b` for `n = 0..k-1` (first pair on ties) | only prime `b` can start a run (`n = 0` gives `b`), values tested against a sieve below `6 l^2 + 2 l + 2`, timed (library); exact int `l` only |
| `ncr` | binomial coefficient `C(n, r)` for `0 <= r <= n` | `math.comb` on exact ints (library); constant factor over the factorial form, rewrite withheld when only that gain is measured |
| `factorial` | `n!` for integers `n >= 0` | binary splitting: pairwise product tree, the running product below 512 factors, timed (library); subquadratic big-int work, rewrite withheld when the gain is not measured |
| `fibonacci` | `F(n)` for integers `n >= 0` (`F(0) = 0`, `F(1) = 1`) | running pair `(a, b) = (F(i), F(i + 1))` (library); O(n) |
| `min_coins` | fewest coins (unlimited supply) summing to `amount`; `-1` if impossible (denominations `>= 1`, `amount >= 0`) | DP over amounts: `dp[a] = 1 + min dp[a - c]` (library); O(amount · coins) |
| `coin_change_ways` | number of coin multisets summing to `amount` (unlimited supply) | coin-by-coin DP over the amount array, exact int/bool (library); O(coins · amount) instead of O(coins · amount²) |
| `activity_selection` | maximum number of pairwise non-overlapping activities `[start, finish)`; touching allowed | sort by finish, scan (library); O(n log n) |
| `weighted_interval_scheduling` | largest total profit of pairwise non-overlapping jobs `[start, finish, profit)`; touching allowed | sort by finish, `best[i + 1] = max(best[i], best[k] + p)` with `k` found by bisect (library); O(n log n) |
| `min_rotation` | index of the lexicographically smallest rotation of a string, the smallest index on a tie | two candidates and a match length, the loser jumps past the matched run (library, timed); O(n) |
| `suffix_array` | start indices of the suffixes of `s` in lexicographic order (a shorter suffix that is a prefix of a longer one comes first) | prefix doubling: re-rank by `(rank[i], rank[i + k])`, the ranked length doubles per round (library); O(n log^2 n) |
| `lcp_array` | lengths of the longest common prefixes of adjacent suffix-array neighbours of `s` | Kasai: walk the suffixes in text order, carry `h` minus one per step (library); O(n) |
| `longest_repeating_substring` | the longest substring of `s` occurring at least twice (overlaps allowed), the lexicographically smallest on ties | the first maximum of the Kasai lcp array (library); O(n) |
| `longest_common_substring` | the longest string occurring in both `a` and `b`, the lexicographically smallest on ties | the suffix automaton of `a`, `b` streamed through it (library); O(len(a) + len(b)) |
| `longest_common_prefix` | the longest prefix shared by every word | min and max word compared once (library); O(total length) with the scan in C |
| `wildcard_match` | whether `p` matches all of `s`, with `?` standing for one character and `*` for any run including the empty one | two pointers with the last star remembered, on a mismatch the star eats one more character (library); linear outside pathological backtracking |
| `burrows_wheeler_transform` | the last column of the rotation matrix of `s`: the rotations sorted, ties (periodic `s`) by rotation start index | prefix doubling over the rotations: re-rank by `(rank[i], rank[(i + k) mod n])`, the ranked length doubles per round (library); O(n log^2 n) |
| `inverse_burrows_wheeler_transform` | the smallest rotation of the string whose BWT is `t` (the inverse of `burrows_wheeler_transform`, canonical up to rotation) | LF mapping with a counting-sort walk from row 0 (library); O(n) instead of O(n^2 log n) |
| `run_length_encode` | `[[count, value], ...]` runs of equal adjacent values | one pass, extending the open run (library); O(n) instead of O(n^2) on one long run |
| `decode_string` | `k[encoded]` groups decoded, nested, multi-digit `k` | one stack pass of (prefix, count) (library); O(n + output) instead of O(n²) slicing |
| `multi_pattern_search` | every occurrence of every distinct non-empty pattern of `words` in `s`, as (start, pattern) pairs sorted by start then pattern | Aho-Corasick: the patterns a goto trie, the BFS fail links, one pass emits the output chains (library); O(n + total pattern length + hits log hits) |
| `median_pairwise_product` | the median of all n² ordered-pair products `a[i] * a[j]` (i = j included, both orders; items >= 0, non-empty), the upper middle when n² is even | binary search on the value, the pairs below it counted by two pointers over the sorted list (library); O(n log n + n log V) |
| `hybrid_integer_count` | the number of `p^q * q^p <= n` over primes `p < q` (Euler 800's `C(n)`: `C(800) = 2`) | sieve of the primes up to `bit_length(n)`, then two pointers on `q*log(p) + p*log(q) <= log(n)` with the boundary re-checked on the exact integers (library); O(n log log n) |
| `assignment_max` | the largest total of one entry per row of `grid`, all in distinct columns (rectangular, rows <= columns; 0 when empty) | bitmask DP over the column subsets, each entry the max over dropping one set bit (library); O(2^k · k) |
| `missing_number` | the one value of `0..len(a)` absent from `a` (each other value once) | xor fold: `result ^= i ^ v` (library); O(n), `timed` |
| `binary_search` | first index of `t` in the sorted (non-decreasing) list `a`, or `-1` if absent | bisect-left bracket halving (library); O(log n) |
| `max_non_adjacent_sum` | maximum sum over subsets with no two adjacent (empty subset allowed) | two-variable sweep: best with last taken / skipped (library); O(n) |
| `word_break` | whether `s` segments into one or more dictionary words (reuse allowed; words non-empty) | reachable-position jumps by dictionary words (library); O(n · words) |
| `subset_sum` | whether some subset of `arr` sums to `required_sum` (elements and `required_sum` ≥ 0; empty subset sums to 0) | achievable sums as bits of one integer, masked to the target (library); O(n) bitset steps; `subset_sum_sparse` (reachable-sum set) and `subset_sum_mitm` (two half-sets, one lookup per sum) are library alternatives for huge targets |
| `sum_over_subsets` | for every mask, the sum of the entries at its submasks (the subset-sum / zeta transform) | one pass per bit, exact int/bool (library); O(b · 2^b) instead of O(3^b) |
| `is_isomorphic` | whether `s` and `t` have the same pattern of equalities (`s[i] == s[j]` iff `t[i] == t[j]`) | two dicts: the character map and its inverse (library); O(n) |
| `h_index` | largest `h` such that at least `h` papers have ≥ `h` citations (citations ≥ 0) | sort, then scan from the largest citation down (library); O(n) after the sort, `timed` |
| `optimal_merge_cost` | least total cost of merging all files pairwise (a merge costs the sum of the two sizes; sizes ≥ 0) | heap of sizes: repeatedly merge the two smallest (library); O(n log n) |
| `is_prime` | whether `n` is prime (exactly two divisors; `n` ≥ 0) | trial division to √n only (library); O(√n) |
| `mode` | sorted distinct values with maximal frequency (empty list gives `[]`) | one counting pass (`Counter`), keep maximal-count values (library); O(n), `timed` |
| `search_sorted_matrix` | 0-based `(row, col)` of `t` in a matrix with non-decreasing rows and columns (distinct entries), or `(-1, -1)` if absent | staircase from the top-right corner (library); O(rows + cols) |
| `josephus` | last person standing in a circle of `n` people when every `k`-th is eliminated, counting from person 1 (`n` ≥ 1, `k` ≥ 1) | index recurrence `J(m) = (J(m-1) + k - 1) % m + 1` (library); O(n), `timed` |
| `sudoku` | completed grid of a uniquely-solvable Sudoku puzzle (`0` = empty; `None` if the givens conflict or no completion exists) | bitmasks per row/column/box plus most-constrained-cell first (library); the scan solver's tries grow superlinearly in the emptied cells |
| `remove_digit` | largest number obtainable by deleting one digit of `\|n\|` (`\|n\|` ≥ 10) | delete the first digit followed by a larger one (library); O(digits), `timed` |
| `largest_divisible_chain_length` | length of the longest subset whose elements pairwise divide or are divided (positive ints) | sorted DP, longest chain ending at each element (library); O(n²) |
| `minimum_cost_path` | cheapest right/down path sum from top-left to bottom-right of a non-empty integer matrix (endpoints counted) | copy then relax each cell from top/left neighbours (library); O(rows·cols) |
| `osa_distance` | optimal string alignment distance of `a` and `b` (Levenshtein plus adjacent transposition at cost 1) | prefix DP with the `d[i-2][j-2]` transposition term (library); O(\|a\|·\|b\|) |
| `min_palindrome_cuts` | minimum cuts partitioning the string into palindromes (empty string needs none) | palindrome table by increasing length + cut DP (library); O(n²) |
| `partition_count` | number of partitions of `n` into positive parts, order irrelevant (`n` ≥ 0) | coin-change DP, one part size at a time (library); O(n²) |
| `longest_palindromic_subsequence_length` | length of the longest palindromic subsequence of the string (empty string gives 0) | interval DP by increasing length (library); O(n²) |
| `discrete_log` | smallest `x` in `[0, p)` with `g^x mod p == h`, `None` if none (`p >= 2`) | baby-step giant-step: a table of `g^j` for `j < m = isqrt(p - 1) + 1`, then `h · g^(-i m)` for `i <= m`; exact ints with `g` a unit mod `p` and `0 <= h < p` (library); O(√p) |
| `remove_all` | the items of `a` that are not `x` (list equality), in order | from 256 items: the reference loop for 4 copies, then in-place deletions resumed from the last position (to 64 copies), then one filtering pass, timed (library); O(n) |
| `first_positions` | for each query, the index of its first occurrence in `a`; -1 if absent | first-index dict built from the end, then a lookup per query; from 24 items and queries, exact int/str items (library); O(n + q) |
| `partition_labels` | sizes of the most pieces the string splits into with no character in two pieces | greedy cut over a last-position dict; from 12288 characters (below it `rindex` is faster), exact `str`; worst case scaled to 50n characters (library); O(n) |
| `pivot_index` | smallest index whose left items sum to its right items; -1 if none | running left sum against `total - left - a[i]`; exact int/bool items (library); O(n) |
| `subarray_min_sum` | sum of the minimum of every non-empty contiguous run | previous-smaller / next-smaller-or-equal by one monotonic stack, `a[i] · (i - left) · (right - i)`; exact int/bool items (library); O(n) |
| `max_width_ramp` | largest `j - i` with `i <= j` and `a[i] <= a[j]`; 0 for the empty list | stack of strict prefix minima, popped by a right-to-left scan; exact int/bool items (library); O(n) |
| `distinct_in_windows` | number of distinct items in each length-`k` window (`k >= 1`, hashable items) | sliding count dict, a key deleted at 0; from `k = 16` and 16 windows; same hashing as `set()` (CEGIS `count_map`; library `distinct_in_windows_counts`); O(n) |
| `anagram_starts` | start indices of the windows of `s` that are anagrams of `p` | sliding count difference and the number of characters off; from a 16-character pattern and 32 windows, exact `str` (library); O(n) |
| `group_anagrams` | words with the same letter counts grouped, groups by first appearance, words in order | dict keyed by the sorted word; from 16 words, exact `str` (library); O(n · w log w) |
| `kth_largest` | the k-th largest item, duplicates counted (`1 <= k <= len(a)`) | `heapq.nlargest(k, a)[-1]`; from `k = 16`, exact int/bool/non-NaN float items (library); O(n log k) |
| `subarray_sums_total` | sum of the sums of every non-empty contiguous run | closed form `a[i] · (i + 1) · (n - i)`; exact int/bool items (library); O(n) |
| `odd_sum_subarrays` | number of non-empty contiguous runs with an odd sum | prefix-parity counts; exact int/bool items (library); O(n) |
| `multiples_sum` | sum of the integers `k` in `[0, n)` divisible by 3 or 5 (Euler 1) | inclusion–exclusion over three arithmetic series, exact ints (library); O(1) |
| `figurate_intersection` | the numbers `<= n` that are triangular, pentagonal and hexagonal, ascending (Euler 45) | walk the hexagonal numbers (all triangular), keep those with `1 + 24x` a square `r²`, `r ≡ 5 mod 6`; exact ints, timed (library); O(√n) instead of O(n) list membership |
| `streak_count` | how many `n` with `1 < n < N` have `streak(n) == s`, `streak(n)` the largest `k` with `i + 1` dividing `n + i` for every `i < k` (`s >= 1`, Euler 601) | `m // lcm(1..s) - m // lcm(1..s+1)` with `m = max(N - 2, 0)`; exact ints, from `N >= s + 6` (library); O(s) |
| `eulercoin_sum` | sum of the terms `k * inc mod m`, `k = 1..m-1`, smaller than every earlier term (`m >= 2`, `gcd(inc, m) == 1`, Euler 700) | smallest / largest term so far: `lo + hi` is the next record, runs of coins summed as arithmetic series, `hi` grown in one step (Euclid); exact ints, from `m = 10` (library); O(log m) |
| `prime_pair_connection` | smallest `x * 10^d + p1` (`x >= 0`, `d` the digit count of `p1`) divisible by `p2` (`p1 >= 1`, `p2 >= 1` coprime to 10, Euler 134) | `x = -p1 * (10^d)^-1 mod p2` by three-argument `pow`; exact ints (library); O(log p2) |
| `totient` | Euler's phi: how many `k` in `1..n` have `gcd(k, n) == 1` (`n >= 1`) | trial factorisation to `√n`, `phi -= phi // p` per prime factor, then the prime left above `√n`; integer division, exact ints (library); O(√n) |
| `binom_prime_factor_sum` | sum of the prime factors of `C(n, r)`, with multiplicity (`0 <= r <= n`, Euler 231) | Legendre's formula over a prime sieve, `C(n, r)` never built; exact ints from `min(r, n - r) >= 64` and `min(r, n - r) · n >= 2^16`, timed (library); O(n log log n) instead of factoring an n-bit number |
| `totient_chain_lengths` | for `n = 0..L`, the number of terms in `n, φ(n), φ(φ(n)), ..., 1` (0 for `n = 0`, Euler 214) | totient sieve, then `length[i] = length[φ(i)] + 1`; exact ints (library); O(L log log L) instead of O(L²) |
| `reciprocal_pair_count` | how many pairs `1 <= x <= y` have `1/x + 1/y = 1/n` (`n >= 1`, Euler 108) | `(x - n)(y - n) = n²`: `(τ(n²) + 1) // 2` with `τ(n²) = ∏(2e + 1)` by trial division; exact ints (library); O(√n) |
| `divisor_power_summatory` | `Σ_{i=1..n} σ_k(i) mod M`, `σ_k(i)` the sum of `d^k` over the divisors of `i` (`n >= 0`, `k >= 0`, `M >= 1`, Euler 401) | blocks of equal `n // j`, each `q · (S_k(hi) − S_k(lo − 1))` with Faulhaber power sums; exact ints with `k <= 3`, from `n = 48` (library); O(√n) |
| `floor_div_sum` | the number of divisors of `1, 2, ..., n` summed, `Σ_{j=1..n} n // j` (OEIS A006218) | Dirichlet's hyperbola, `2 · Σ_{j <= √n} n // j − ⌊√n⌋²`, `D(0..4)` from a table; exact ints (library); O(√n) instead of O(n√n) |
| `block_fill_count` | ways to fill a row of `n` cells with blocks at least 3 long, any two separated by an empty cell (`n >= 0`, Euler 114) | `f(i) = f(i-1) + 1 + Σ f(0..i-4)` with the prefix sum carried forward; exact ints, timed (library); O(n) additions instead of a slice sum per step |
| `aliquot_sums_upto` | for `k = 0..n`, the sum of the divisors of `k` below `k` (0 for `k = 0`, Euler 21/23/95) | divisor sieve, each `d <= n/2` added to `2d, 3d, ...`; exact ints (CEGIS `divisor_sieve`; library `aliquot_sums_upto_sieve`); O(n log n) instead of O(n²) |
| `divisor_counts_upto` | for `k = 0..n`, the number of divisors of `k` (0 for `k = 0`, Euler 12/179, A000005) | divisor sieve, +1 on every multiple of every `d`; exact ints (CEGIS `divisor_sieve`; library `divisor_counts_upto_sieve`); O(n log n) instead of O(n²) |
| `divisor_square_sums_upto` | for `k = 0..n`, the squares of the divisors of `k` summed (0 for `k = 0`, Euler 211, A001157) | divisor sieve, `d²` added to every multiple of every `d`; exact ints (CEGIS `divisor_sieve`; library `divisor_square_sums_upto_sieve`); O(n log n) instead of O(n²) |
| `totients_upto` | for `k = 0..n`, Euler's φ(k) (0 for `k = 0`, Euler 69/70/72, A000010) | totient sieve, `phi[m] -= phi[m] // p` on the multiples of each prime; exact ints (library); O(n log log n) instead of O(n² log n) |
| `mobius_upto` | for `k = 0..n`, the Möbius function μ(k) (0 for `k = 0`, Euler 193/464, A008683) | linear sieve, every composite struck once by its smallest prime, `μ(i·p) = 0` if `p` divides `i` else `-μ(i)`; exact ints (library); O(n) instead of O(n²/log n) |
| `smallest_factor_upto` | for `k = 0..n`, the smallest prime factor of `k` (`k` itself for `k < 2`, Euler 521, A020639) | smallest-prime-factor sieve, each prime `p <= √n` claims the unclaimed multiples from `p²`; exact ints (library); O(n log log n) instead of O(n²/log n) |
| `radicals_upto` | for `k = 0..n`, the product of the distinct primes dividing `k` (0 for `k = 0`, Euler 124, A007947) | product sieve, each prime multiplied into all its multiples; exact ints (library); O(n log log n) instead of O(n²/log n) |
| `first_n_primes` | the first `n` primes in ascending order (Euler 7, A000040) | sieve of Eratosthenes to Rosser's bound `n (ln n + ln ln n)` (`n >= 6`; a table below), then the first `n`; exact ints (library); O(n log n log log n) instead of O(n² log n) |
| `smallest_prime_factor_sum` | the smallest prime factors of `2..n` summed (Euler 521) | sieve, each prime `p <= √n` adds `p` for every multiple it strikes first, survivors add themselves; exact ints (library); O(n log log n) instead of O(n²/log n) |
| `squarefree_count` | how many `k` in `1..n` are squarefree (Euler 193) | Möbius inversion `Σ μ(d)·(n // d²)` over `d <= √n`, μ by a sieve to `√n`; exact ints (library); O(√n) instead of O(n√n) |
| `semiprime_count` | how many `k <= n` are a product of exactly two primes (Euler 187, A072000) | `Σ π(n // p) - π(p) + 1` over primes `p <= √n`, π at every `n // i` by Lucy's sieve; exact ints (library); O(n^(3/4)) instead of O(n²/log n) |
| `smooth_count` | how many `k` in `1..L` have every prime factor `<= B` (1 included, Euler 204) | depth-first walk over non-decreasing products of the primes `<= B`, each smooth `k` made once; exact ints (library); O(answer + B log log B) instead of O(L·B) |
| `cube_full_divisor_count` | S(N): the cube-full divisors of every `k` in `1..N` counted (1 included, Euler 694) | the sum turned around, `Σ N // c` over cube-full `c <= N`, made by a depth-first walk over primes `<= N^(1/3)` with exponents `>= 3`; exact ints (library); O(N^(1/3)) terms instead of O(N²) |
| `eight_divisor_count` | how many `k <= N` have exactly eight divisors (Euler 501) | the shapes `p⁷`, `p³q` (`p ≠ q`) and `pqr` counted with π at the values `N // m` from Lucy's sieve; exact ints (library); O(N^(3/4)) instead of O(N²) |
| `gcd_pair_sum` | `gcd(i, j)` summed over `1 <= i <= j <= N` (Euler 625) | `Σ d·Φ(N // d)`, `Φ` the totient prefix sums from one sieve; exact ints (library); O(N log log N) instead of O(N² log N) |
| `coprime_pair_count` | how many pairs `1 <= i < j <= n` are coprime (Euler 355) | `φ(2) + … + φ(n)` from one totient sieve; exact ints (library); O(n log log n) instead of O(n² log n) |
| `range_lcm_sum` | `lcm(s1, …, s2)` summed over `1 <= s1 <= s2 <= N` (Euler 858) | one running lcm for each `s1`, `lcm(s1..s2) = lcm(lcm(s1..s2-1), s2)`; exact ints (library); O(N²) lcm steps instead of O(N³) |
| `sum_two_squares` | how many pairs `0 <= a <= b` have `a² + b² = N` (Euler 273) | `b = isqrt(N - a²)`, the only candidate, for each `a` with `2a² <= N`; exact ints (library); O(√N) instead of O(N) |
| `right_triangle_count` | how many integer right triangles `a < b < c` have perimeter `p` (Euler 39) | `b = p(p - 2a) / (2(p - a))`, one candidate for each `a < p/3`; exact ints (library); O(p) instead of O(p³) |
| `max_window_product` | the largest product of `k` consecutive items, items `>= 0` (Euler 8, 11) | one running product of the window's nonzero items plus a zero count, the leaving item divided out exactly; exact ints (library); O(n) instead of O(nk) |
| `power_of_two_with_prefix` | the `n`-th `j < limit` whose `2^j` starts with the digits of `L`, -1 if fewer (Euler 686) | the fractional part of `j·log10 2` against `[log10 L, log10(L+1))`, redone in 60-digit decimals within `1e-6` of a bound and decided on `1 << j` within `1e-30`; exact ints (library); O(1) float work per `j` instead of an O(j) `str` |
| `max_square_remainder` | the largest remainder of `(a-1)^n + (a+1)^n` over `n >= 1` mod `a^2`, `a >= 3` (Euler 120) | `2a·⌊(a-1)/2⌋`, `a(a-1)` for odd `a` and `a(a-2)` for even; exact ints (library); O(1) instead of O(a²) |
| `triple_with_sum` | the lexicographically smallest integer right triangle `a < b < c` with perimeter `n`, none if none exists (Euler 9) | `b = n(n - 2a) / (2(n - a))`, one candidate for each `a < n/3`; exact ints (library); O(n) instead of O(n²) |
| `abundant_sum_free` | how many `k` in `1..l` are not the sum of two abundant numbers (Euler 23) | proper divisor sums sieved, the abundant numbers as bits of one integer, the covered sums by one shift-OR each (library); O(l log l) instead of O(l²) |
| `balanced_mobius_ranges` | the balance of every interval `[a, b]` with `2 <= a <= b <= n` summed: the `mu = +1` count minus the `mu = -1` count (Euler 464) | prefix counts of the two mobius signs, two subtractions per pair (library); O(n²) instead of O(n³) |
| `longest_prime_run_sum` | the sum of the first longest run of consecutive items (items >= 0) with a prime total <= L, none if no run qualifies (Euler 50) | one running total per start, the early break when it passes L, primality by trial division only when the run would improve (library); O(n^2) on the clock instead of O(n^3) |
| `primes_upto` | every prime `p <= n`, ascending | sieve of Eratosthenes on a `bytearray`, trial division below 16, timed (library); O(n log log n) |
| `transitive_closure` | closure of a 0/1 adjacency matrix: `reach[i][j]` iff a path of >= 1 edges | Warshall on bitset rows (one big-int OR per row), plain loop below 8 nodes or on ragged input, timed (library); O(n^3 / word size) |
| `topological_order` | lexicographically smallest topological order of a DAG, `[]` if cyclic | Kahn with a heap, exact int adjacency lists (library); O((n + m) log n) instead of O(n²) |
| `floyd_warshall` | all-pairs shortest paths, zero diagonal, no negative weights | same recurrence a row at a time, skipping rows with no path to `k`, timed (library); still O(n^3), rewrite withheld when only that gain is measured |
| `matrix_multiply` | `A * B` for square integer matrices | int matrices of 6 or more rows: columns of `B` once, then `sum(map(mul, row, col))` per cell, timed (library); from 16 rows Kronecker substitution while every cell fits a 256-bit signed slot: each row of `B` packed into one int, row `i` of `C` one sum of `n` big-int products, still O(n^3) bit work but `n^2` multiplies in C (`matmul_kronecker`; 0.7x `matmul_strassen` at 16 rows, 0.1x at 256-512); wider entries take Strassen's rank-7 tensor decomposition from 256 rows on even sizes down to 128-row leaves, O(n^2.81) (`matmul_strassen`, 0.85-0.95x the zip form) |
| `max_subarray_ninf` | largest sum of a non-empty contiguous run, `-inf` for `[]` (`max_subarray` returns 0) | Kadane on exact ints (library); O(n) |
| `max_product` | largest product of a non-empty contiguous run, `-inf` for `[]` | best and worst product ending at each element, exact ints (library); O(n) |
| `closest_pair` | smallest `abs(a[i] - a[j])` over `i < j`, `inf` without a pair (`min_pair_diff` returns `None`) | sort and compare neighbours, exact ints (library); O(n log n) |
| `longest_palindrome_str` | the longest palindromic substring itself, the leftmost on a tie (`longest_palindrome` returns the length) | Manacher, `str` only, timed (library); O(n) |
| `pascal_table` | Pascal's triangle as an `(n + 1) x (n + 1)` table, zeros above the diagonal | each row's interior is the previous row's adjacent sums, one `map(add, ...)` per row into the preallocated table, `n >= 256` only (0.56–0.78x), timed (library); the table has n^2 entries, so a constant factor and the rewrite is withheld |
| `coprime_pairs` | every pair `1 <= i < j <= n` with no common divisor above 1, by `i` then `j` | cross out the multiples of the primes of `i` with slice assignments, `n >= 128` only (library); O(n^2) output, a constant factor, rewrite withheld |
| `congruent_pairs` | every index pair `i < j` whose values differ by a multiple of a non-zero modulus | bucket indices by residue, pair within a bucket, exact ints (library); O(n + k) for k pairs |
| `goldbach_pairs` | every `(p, q)` with `p <= q` prime and `p + q == n`, by `p` | one sieve and one pass over `p <= n / 2`, timed (library); O(n log log n). The function must define its own `is_prime` for `--run` to execute it |
| `convex_hull` | hull vertices counter-clockwise from the least point, **no three points collinear** | Andrew's monotone chain, exact int pairs (library); O(n log n). Gift wrapping stops early or never stops on collinear hull points; the chain returns the strict hull there |
| `distance_matrix` | squared Euclidean distance between every two points | fill one triangle and mirror it, points unpacked once, 16 or more points (library); n^2 entries, a constant factor, rewrite withheld |
| `max_points_on_line` | largest number of points `(x, y)` on one line, duplicates included | slope dict per anchor, reduced by `gcd`, exact int/bool (library); O(n²) expected instead of O(n³) |
| `digit_multiply` | product of two digit arrays (least significant digit first) in base `base` | convert to native ints, multiply with C big-int arithmetic, convert back, guarded on int digits and `base >= 2` (library); the work moves into C, rewrite withheld |
| `knapsack` | 0/1 knapsack value, weights `>= 0` | one row rebuilt per item with a comprehension, timed (library); still O(n * capacity), a constant factor (3-4x), rewrite withheld |
| `milp` | binary MILP optimum `max c.x` with `A.x <= b`, `None` when infeasible | branch and bound on the exact LP relaxation, two-phase rational simplex (library); exponential worst case, but the relaxation prunes the enumeration at the root when it is integral |
| `binom_sum_incl` | sum of `C(i, j)` over `0 <= j <= i <= n`, `n >= 0` | closed form `2^(n+1) - 1` (library); O(1) lines, O(n) bit work |
| `binom_sum_excl` | sum of `C(i, j)` over `0 <= j <= i <= n - 1`, `n >= 0` | closed form `2^n - 1` (library); O(1) lines, O(n) bit work |
| `binom_sum_pos` | sum of `C(i, j)` over `1 <= j <= i <= n`, `n >= 0` | closed form `2^(n+1) - n - 2` (library); O(1) lines, O(n) bit work |
| `gcd` | greatest common divisor, integers `>= 1` | Euclid's remainder step (library); O(log) instead of O(max) subtractions |
| `mult` | `x * y` for `y >= 0`, by repeated addition | `x * y` (library); `y <= 0` gives 0. The quarter-square identity `((x + y)^2 - (x - y)^2) / 4` is also verified, but `x * y` stays the ranked replacement |
| `powmod` | `base^exponent mod modulus`, `exponent >= 0`, `modulus >= 1` | three-argument `pow` (library); O(log exponent) |
| `mulmod` | `a * b mod m`, `b >= 0`, `m >= 1`, by repeated addition | `a * b % m` (library); double-and-add over the bits of `b` is also verified, O(log b) |
| `tree_eval` | root value of a full binary tree in heap order: `leaves` and one `k × k` table per internal node (`tables[i][left][right]`); the tree-evaluation problem | one bottom-up pass over an array of node values (library); the recursion that re-checks both children before using them calls each child twice per node, `4^h = n²` for `n` leaves |
| `clean_interpolation_sum` | `p(x) mod P` for a coefficient list (fewer than `P`) and an odd prime `P`, recovered as minus the sum of `p(ωʲ·τ + x)` over the `P − 1` powers of a primitive root `ω`, whatever the junk value `τ` is (the clean-computation identity of the Cook–Mertz tree-evaluation algorithm) | one Horner pass at `x` (library); `P − 1` Horner passes is `O(n²)` |
| `clean_product_roots` | `prod(xs) mod P` for two value lists of equal length below `P − 1` and an odd prime `P`, recovered as minus the sum over the `P − 1` powers of a primitive root `ω` of `∏ᵢ(ωʲ·τᵢ + xᵢ)`, whatever the junk values `τᵢ` are (Lemma 7 of the Cook–Mertz algorithm: the clean AND) | one running product (library); `P − 1` products of `n` terms is `O(n²)` |
| `three_sum` | every distinct value triple `x ≤ y ≤ z` from three distinct positions with `x + y + z == 0`, each once | sort the distinct values, walk a two-pointer pair per first element, O(n²) (library; Tier-3 precedent); the triple loop is O(n³) |
| `rod_cutting` | best revenue of a rod of length `n` cut into pieces, piece `k` sold at `prices[k − 1]` (the empty rod sells for 0) | bottom-up DP over the total length, O(n²) (library); recomputing every prefix is O(n³), the naive recursion exponential |
| `daily_temperatures` | steps to the next strictly greater value (0 if none) | monotonic stack, backward pass (CEGIS; library `daily_stack`); O(n) |
| `valid_parentheses` | is a string over `()[]{}` properly nested | stack of openers (library); the repeated-`replace` form is O(n^2) |
| `first_missing_positive` | smallest integer >= 1 not in the list | hash set on exact ints (library); the `while k in a` form is O(n^2) |
| `move_zeroes` | non-zero items in order, then the zeros | write-pointer swap on exact ints (library); `pop(i)` per zero is O(n^2) |
| `min_subarray_len` | shortest run of `a` with sum >= `t`; 0 if none | sliding window for `t >= 1` and items >= 0 (library); O(n) |
| `first_unique` | index of the first item that occurs exactly once; -1 if none | `Counter` on exact ints and strings (library); `a.count(x)` per item is O(n^2) |
| `sub_mod` | `n mod a` by subtraction, `a >= 1`, `n >= 0` | `n % a` (library) |
| `sub_divmod` | `(n // d, n % d)` by subtraction, `d >= 1`, `n >= 0` | `divmod(n, d)` (library) |
| `legendre` | 0 if `q` divides `p`, 1 if `p` is a square mod `q`, else -1 | Euler's criterion once trial division proves `q` an odd prime, else the scan (library); O(sqrt q) |
| `prime_factors` | prime factors of `n >= 2`, ascending, with multiplicity | trial division to `sqrt(n)` (library); O(sqrt n) instead of O(n) |
| `pow10` | `x * 10^(p - 1)` for `p >= 1`, `x` for `p <= 1` | `x * 10 ** (p - 1)` (library); the shift-and-add loop is O(p) big-int steps |
| `tchoukaillon` | OEIS A382454: solutions winning the Tchoukaillon game with `n` seeds and `2n` pits; equivalently the Mahonian number `M(2n+1, n)` | prefix sums replace the `O(j)` inner loop and the hidden `np[:n+1]` slice copy (library); O(n^2) instead of O(n^3), timed |
| `a352881` | OEIS A352881: `k` in `[1, 10^n)` maximizing the divisors `d` of `k*k` with `max(1, k*k // (10^n - k) + 1) <= d <= k` | smallest-prime-factor sieve plus per-`k` divisor generation from its factorization (library); O(10^n · polylog) instead of O(10^{2n}) |
| `trapping_rain_water` | water held between bars of heights `>= 0`: `sum(min(left max, right max) - height)` | two pointers, the lower side's running max bounds its water, exact ints (library); O(n) |
| `min_window` | shortest window of `s` holding every character of `t` with multiplicity, leftmost on a tie, `""` if none | sliding window with a need table and a missing count, `str` only (library); O(n + m) |
| `product_except_self` | per entry, the product of all the other entries | prefix products then suffix products, no division, exact ints (library); O(n) |
| `candy` | fewest candies, one each at least, a child above a neighbour's rating gets more | left pass then right pass taking the larger (library); O(n) |
| `gas_station` | first station to start a full lap of a circuit (`gas[i]` in, `cost[i]` out), `-1` if none | one pass: a failing tank moves the start past it, a lap exists iff the total is not negative, exact ints (library); O(n) |
| `rotate_array` | the list rotated right by `k` places (left when `k < 0`), returned as a new list | three reverses of `k % n`: whole, first `k`, rest (library); O(n), an in-place `a[:] = ...` form is not matched |
| `merge_intervals` | closed `[start, end]` intervals fused where they share a point (touching fuses), ordered by start | sort, then one scan (library); O(n log n), intervals as lists |
| `jump_game` | can the last index be reached from index 0 with jumps of at most `a[i]` | greedy farthest reach, exact ints (library); O(n) |
| `min_jumps` | fewest jumps from 0 to the last index (`a[i]` = farthest jump), −1 if unreachable | level scan with the farthest reach per level, exact ints (library); O(n) instead of O(n²) |
| `longest_unique` | length of the longest substring without a repeated character | sliding window with the last index of each character, `str` only (library); O(n) |
| `container_water` | largest `min(h[i], h[j]) * (j - i)` over `i < j`, heights `>= 0` | two pointers, the shorter wall moves in, exact ints (library); O(n) |
| `power_swap_pairs` | the number of pairs `1 <= x < y <= n` with `x ** y` congruent to `y ** x` modulo `n` | the list `y ** x` for the `y` above `x` advances one exponent per `x` and the row `x ** y` is walked by one multiplication, `n >= 32` only, exact ints, timed (library); still O(n^2) steps, a constant factor (3-4x) with O(n) memory; `--run` rewrites only when the measured growth differs, which it usually does not |
| `power_swap_ordered` | the number of ordered pairs `1 <= x, y <= n` with `x ** y` congruent to `y ** x` modulo `n`, the diagonal included | `n` diagonal pairs plus twice the rolling count of `power_swap_pairs`, same cutoff, exact ints, timed (library); a constant factor (3-6x), same rewrite rule |
| `falling_path_sum` | the smallest falling-path sum of a grid: one cell per row, neighbouring rows in the same or an adjacent column | two rows (`falling_rows`), one row reused in place (`falling_rolling`), a monotonic deque over the last three columns (`falling_deque`), or the top-down recursion with a memo (`falling_recursive`); O(rows) per implementation, timed (library) |
| `weighted_sums` | the weighted prefix sums `sum(weights[i] * values[i])` of every prefix `0..i`, two equal-length lists | running product-sum on exact ints (library); O(n) instead of the O(n^2) per-prefix rescan |
| `spiral_diagonal_sum` | sum of both diagonals of the `n x n` number spiral, the centre counted once (`n <= 0` is 0) | ring formula: side `m` contributes `4m² − 6m + 6`, the inner spiral is the same problem (library); O(n) instead of O(n²) time and memory |
| `proper_divisors` | divisors of `n` below `n`, ascending (`n <= 1` has none) | every divisor below √n comes with its cofactor: one pass to √n into a set, then sort (library); O(√n) instead of O(n) |
| `multiplicative_order` | smallest `k >= 1` with `a^k == 1 (mod n)`, `None` when `a` is not a unit (`n = 1` is order 1) | `phi(n)`, then one prime factor removed at a time while the power stays 1 (library); O(√n + log² n) instead of O(order · log n) |
| `count_smaller_after` | for each item, how many later items are strictly smaller | right to left, a Fenwick tree over value ranks counts the smaller items already seen; ints only, anything else keeps the scan (library); O(n log n) instead of O(n^2) |
| `running_median` | median of every prefix, the mean of the two middle items for even lengths | a max-heap of the lower half and a min-heap of the upper half; ints only, anything else keeps the sorted prefixes (library); O(n log n) instead of O(n^2 log n) |
| `range_sum_queries` | `sum(a[l:r])` for each `(l, r)` query, Python slice rules included | bounds normalised by `slice.indices`, then one prefix-sum table; int items and bounds only, and the slice sums stay while they cover at most 2n items (library); O(n + q) instead of O(n · q) |
| `maximal_rectangle` | area of the largest rectangle of cells `== 1` in a grid | each row turns the grid into column heights, a stack finds the largest rectangle under them (library); O(R·C) instead of O(R²·C²) |
| `subarray_xor_k` | number of non-empty contiguous runs whose XOR is `k` | prefix XORs counted in a dict seeded with `{0: 1}`; ints only (library); O(n) instead of O(n^2) |
| `longest_valid_parentheses` | length of the longest balanced substring of `(` and `)` | a stack of open indices over the index before the current run; any other character starts a new run (library); O(n) instead of O(n^2) |
| `celebrity` | the person everybody else knows who knows nobody else (`knows[i][j]` truthiness, diagonal ignored), or -1 | one elimination pass leaves the only possible candidate, one pass verifies it (library); O(n) cells read instead of O(n^2) |
| `four_sum_count` | number of index tuples with `a[i] + b[j] + c[k] + d[l] == 0` | a table of `(a, b)` pair-sum counts, each `(c, d)` pair looks up the sum that cancels it; ints only (library); O(n^2) instead of O(n^4) |
| `auc` | ROC AUC of scores against 0/1 labels: P(positive above negative) + half the ties, `None` without both classes | one sort and the positive rank sum rescaled, NaN scores out of the ranking (library); O(n log n) instead of O(pos · neg) |
| `drop_columns` | every row with the given 0-based column indices removed (an out-of-range index removes nothing) | the column set built once, one pass per row (library), timed; O(total length + columns) instead of a list scan per character |
| `benjamini_hochberg` | Benjamini-Hochberg q-values: each p scaled by `m / rank`, monotone from the top, capped at 1 | sorted once, one backward pass carrying the minimum (library); O(m log m) instead of O(m²) |
| `max_bipartite_matching` | largest number of left nodes matched to distinct right neighbours | Kuhn's augmenting paths (library); polynomial instead of the exhaustive search |
| `matrix_trace` | sum of the main diagonal `m[i][i]` (rows too short to reach it add nothing) | one diagonal cell per row (library); O(n) instead of O(n^2) cells |
| `set_matrix_zeroes` | a copy with every row and column that holds a 0 set to 0 | zero rows and columns marked in one pass, the copy built in a second (library); O(rows · cols) instead of a row and column clear per zero |
| `submatrix_sum_k` | number of non-empty rectangles whose cells sum to `k` | per pair of the shorter side, prefix-sum counts along the longer; ints only (library); O(short² · long) instead of O(rows² · cols²) |
| `matrix_power` | `A^k` of a square integer matrix, `k >= 0` (`A^0` is the identity) | repeated squaring; ints only (library); O(log k) multiplications instead of k |
| `determinant` | `det A` of a square integer matrix (the empty matrix gives 1) | fraction-free Gaussian elimination (Bareiss), exact; ints only, below 3 x 3 the sum unrolled (library); O(d³) instead of the O(d · d!) Leibniz sum |
| `linear_solve` | `x` of `A x = b` as exact `Fraction`s for a square integer `A`, `None` when `det A = 0` | fraction-free Gauss-Jordan elimination, one `Fraction` per unknown; ints only, below 2 x 2 Cramer's rule unrolled (library); O(d³) instead of Cramer's rule, d + 1 Leibniz sums |
| `tridiagonal_solve` | `x` of a tridiagonal system (bands `a`, `b`, `c`, right side `d`) as dense float Gaussian elimination without pivoting computes it | the Thomas algorithm in the dense operation order, so every rounding matches (a zero may come out `-0.0`, `== 0.0`); finite int/float bands from 5 rows only, a zero pivot or a non-finite step keeps the dense form (library); O(d) instead of O(d³) |
| `nth_permutation` | the `n`-th (0-based) permutation of `items` in `itertools.permutations` order (by position), `None` outside `[0, k!)` (Euler 24) | the factorial number system: each digit of `n` picks the next position from the pool, exact int `n >= 3k` (the scan is faster below) (library); O(k²) instead of walking `n` permutations |
| `count_larger_perms` | how many distinct integers from rearranging the digits of `n >= 0` exceed `n` (Euler 862) | multiset ranking: each larger available digit `e` at a position leaves `rest! · count[e] / prod(count!)` larger arrangements, exact int of 4 or more digits (library); O(k · 10) instead of O(k!) |
| `restricted_strings_count` | attendance strings of length `days` over O, A, L with at most one L and no AAA (Euler 191) | six states (lates used, trailing absences), one step a day (library); O(days) instead of O(3^days) |
| `subset_sum_counts` | for each `s` in `0..sum(items)`, how many subsets of `items` (ints `>= 0`) sum to `s` (Euler 249's table) | count DP over the sums, descending so each item is used once, exact int/bool (library); O(n · total) instead of O(2^n · n) |
| `prime_partition_count` | how many multisets of primes sum to `n` (1 for `n == 0`, 0 for `n < 0`; Euler 77) | a sieve, then the coin-change DP with the primes as coins, exact int/bool (library); O(n · π(n)) instead of the exponential recursion |
| `permutation_rank` | the 0-based lexicographic rank of `perm` among the orderings of its distinct items (Euler 24 backwards) | Lehmer digits from the right with a Fenwick tree, Horner fold, exact int/bool, 40 or more items (library); O(n log n) instead of O(n²) |
| `inverse_permutation` | `q` with `q[perm[i]] == i`, for `perm` a permutation of `0..n-1` | one write per position, exact int/bool, 32 or more items; a non-permutation takes the `index()` scan, which raises as the original does (library, timed); O(n) instead of O(n²) |
| `is_permutation` | is `b` a rearrangement of `a` (the same items with the same multiplicities, by `==`)? | one `Counter` per side, exact int/bool/str items, 32 or more (library, timed); O(n) expected instead of O(n²) |
| `permutation_parity` | sign of a permutation of 0..n-1: +1 for an even number of inversions, −1 for odd | cycle walk, sign (−1)^(n − cycles), exact int/bool items forming a permutation, 12 or more (library); O(n) instead of O(n²) |
| `triangle_max_path` | the largest top-to-bottom path sum of a triangle (row i has i + 1 entries), each step to column j or j + 1; 0 when empty (Euler 18) | bottom-up row fold, `best[j] = row[j] + max(best[j], best[j + 1])` (library); O(cells) instead of O(2^rows) |
| `collatz_longest` | the start below `ub` with the longest Collatz chain, the smallest on a tie; 0 when `ub <= 1` (Euler 14) | a table of chain lengths: walk each start only until it drops below itself (library); O(ub) instead of O(ub log ub), a log factor, decisive at the ranking sizes |
| `square_digit_chain_count` | how many starts below `limit` reach 89 by repeatedly summing the squares of their digits (Euler 92) | digit DP: count the numbers below `limit` per digit-square sum (at most 81 per digit), then run each sum's chain once; exact ints, 40 or more (library); O(digits² · 810) instead of O(limit) chains |
| `digit_count_upto` | how often digit `d` is written in 1..`n` (leading zeros not written) | per position p = 10^k: `high * p` from full cycles (zero drops its first), plus `p` or `low + 1` from the current digit; exact ints, `d` in 0..9 (library); O(log n) instead of O(n log n) |
| `next_poly_terms` | for each prefix of `ys` (the values at x = 1..k), the value at k + 1 of the lowest-degree polynomial through it (Euler 101's OP(k, k + 1)) | one difference table along `ys`: a new value shifts down its diagonal in O(k), the next term is the diagonal's sum; exact ints (library); O(n²) instead of a Lagrange fit per prefix, O(n³) |
| `cube_roots_of_unity_count` | how many residues x mod n have x³ ≡ 1 (mod n) (Euler 272's C(n), plus x = 1) | by CRT a product over n's prime powers: 3 per prime ≡ 1 (mod 3), 3 for 9 ∣ n, else 1; trial division, exact ints (library); O(√n) instead of O(n) |
| `farey_count_between` | how many reduced fractions lie strictly between 1/3 and 1/2 with denominator ≤ `limit` (Euler 73) | Möbius inversion of a closed-form count of the unreduced pairs: Σ μ(d)·C(limit // d), a μ sieve; exact ints of 40 or more, a table below (library); O(limit log log limit) instead of O(limit²) gcds |
| `largest_idempotent` | the largest a < n with a² ≡ a (mod n) (Euler 407's M(n)) | a = n − d is idempotent iff n ∣ d(d + 1), so d ≥ ⌊√n⌋: scan d from ⌊√n⌋ for ⌊√n⌋/3 steps, then by CRT the largest sum of the e_q ≡ 1 (mod q), 0 (mod n/q) over n's prime powers q; exact ints of 2048 or more, below the scan's fixed cost wins (library); O(√n) instead of O(n) |
| `column_agreement_pairs` | over every pair of equal-length int rows, how many columns agree, summed | per column, each row adds the earlier rows holding its value: one dict pass, O(n · width) (library) |
| `pairwise_gap_sum` | `sum(abs(a[j] - a[i]))` over `i < j` | sort, then `i * x` minus the running sum, exact int/bool (library); O(n log n) |
| `shortest_cover_length` | length of the shortest prefix whose overlapping occurrences cover the string | Breslauer's on-line covers over the KMP failure function (library); O(n) |
| `interval_coloring` | per span `[start, end)`, the smallest color free when spans are placed in start order | a heap of open spans by end and a heap of free colors (library); O(n log n) |
| `sort_by_key` | dict rows sorted stably by the field `k` (int, float or `str` values) | `sorted(rows, key=itemgetter(k))` (library; bottom-up merge sort on `row[k]` also verified); bubble and insertion sorts on `row[k]` are the slow references. Rewrites are guarded to 11+ plain dicts holding `k` with a total-order column; `--prove` reports unsupported (dict rows) |
| `banded_solve` | `x` of `A x = d` as dense float Gaussian elimination without pivoting computes it | elimination inside the band (`p` bands below, `q` above the diagonal: no pivoting keeps the fill inside them) in the dense operation order, so every rounding matches (a zero may come out `-0.0`, `== 0.0`); from 16 rows, plain int/float cells within ±2^53, while the band work stays under a ninth of the dense; a wide band, a zero pivot or a non-finite step keeps the dense form (library); O(d·p·q) after an O(d²) scan instead of O(d³) |
| `chinese_remainder` | smallest x ≥ 0 with x = r_i (mod m_i) for every i (m_i ≥ 1); None if there is none (Euler 271's family) | generalized CRT: the running x (mod m) merges each r_i (mod m_i) through the extended gcd, stopping at the first inconsistent pair; exact ints, moduli ≥ 1 (library); O(k log m) instead of O(∏ m) |
| `sqrt_cf_period` | the period of the continued fraction of √n (0 for a perfect square; Euler 64) | the exact (m, d, a) integer recurrence: the periodic part ends at a = 2a₀, one small-int step per term; exact ints (library; a high-precision decimal expansion with a block search is the slow reference); O(period) instead of O(period²) float work |
| `pell_min_x` | smallest x > 1 with x² − D·y² = 1 for an integer y ≥ 1 (D ≥ 2 a non-square; Euler 66) | the convergents of √D by the same (m, d, a) recurrence as `sqrt_cf_period`: the first h/k with h² − Dk² = 1; exact ints (library; the y-scan is the slow reference); O(period) against O(y_fund) |
| `tetration_mod` | a↑↑k mod m (a tower of k a's, 0 of them 1; Euler 188's hyperexponent) | the φ tower: every exponent below the generalized-Euler bound is one exact pow, above it a^x ≡ a^(x mod φ(m) + φ(m)) (mod m) for x ≥ log₂m, so the recursion climbs the φ chain, ≤ log₂m levels; exact ints (library; the exact big-int tower is the slow reference, timed); never touches a big tower |
| `digit_sum_constrained_count` | how many `digits`-digit numbers (no leading zero) have every 3 consecutive digits summing ≤ `bound` (Euler 164's shape) | a digit DP over the last two digits: ≤ 90 states, one pass of 10 next digits per position; exact ints (library; the full enumeration is the slow reference); O(digits·900) instead of O(digits·10^digits) |
| `van_eck` | the first n terms of Van Eck's sequence (A181391): after 0, each term is the distance back to the previous occurrence of the last term, 0 when it is new | a dict of each value's last index, one lookup per term (library); O(n) instead of the O(n²) backward scan |
| `self_numbers` | the self numbers (A003052) in 1..n: k with no j ≥ 1 such that j + digit sum(j) = k | mark j + digit sum(j) once per j, then read the unmarked ones; exact int/bool (library); O(n log n) instead of the O(n²) per-number generator scan |
| `modular_inverse` | smallest x in 0..m−1 with a·x ≡ 1 (mod m), `None` if none (m ≤ 0 included) | extended Euclid: the Bezout coefficient of a, one pass of O(log m) divisions; exact ints with m ≥ 1 (library); O(log m) instead of the O(m) residue scan |
| `pairwise_xor_sum` | sum of `a[i] ^ a[j]` over `i < j` | per bit, `ones × zeros × 2^b`; exact non-negative int/bool (library); O(n · bits) instead of O(n²) |
| `min_swaps` | fewest swaps of two items sorting a permutation of `0..n−1` | one walk per cycle: `n − cycles`; a permutation of `0..n−1` only, anything else keeps the selection count (library); O(n) instead of O(n²) |
| `closest_pair_points` | the smallest squared distance between two 2D points [x, y]; inf without a pair (distinct from the 1D `closest_pair`) | a one-function divide and conquer: each level re-sorts its slice by x, recurses on the halves, then scans the y-sorted strip with the dy < d early break (≤ 7 points share a d·2d strip box); exact int coordinates (library; the TAP brute force is the slow reference); O(n log²n) instead of O(n²) |
| `is_bipartite` | True if the undirected graph (every edge listed in both rows, self-loops allowed) has a 2-colouring | one BFS pass per component: each vertex takes the opposite colour of its discoverer, a conflict means an odd cycle (library; the all-2^n-colourings scan is the slow reference); O(n + e) instead of O(2^n·e) |
| `longest_dag_path` | the number of edges on the longest directed path of a DAG (adj[u] lists u's successors) | Kahn's topological walk carrying the longest path to each node, dist[v] = max(dist[v], dist[u] + 1) as v's last incoming edge settles (library; the all-paths stack walk is the slow reference); O(n + e) instead of O(paths·path length) |
| `stable_matching` | the donor-optimal stable matching: the recipient of each donor, among the perfect matchings with no blocking pair (Gale–Shapley with the donors proposing) | the proposals walk with the recipients' ranks in per-row dicts (the_algorithms' `.index()` scans are the hidden cost the rewrite removes), at most n² proposals (library; the permutation scan with a stability check is the slow reference) |
| `continued_fraction` | Euclidean partial quotients of `x / y` (`y != 0`), floor division | one walk appending in order (library); the prepend form moves the whole tail per quotient, O(k²) element moves instead of O(k) |
| `strongly_connected_components` | strongly connected components of a digraph, each node labelled by the smallest node of its component | Kosaraju, a finish-order pass then a reverse pass, O(n + e) instead of one reachability BFS per node and direction |
| `bridges` | edges whose removal disconnects their endpoints, ascending (undirected, each edge in both rows) | Tarjan's low-link in one DFS, O(n + e) instead of re-checking connectivity per edge |
| `articulation_points` | vertices whose removal leaves more connected components, ascending | the same low-link pass with the root rule, O(n + e) instead of recounting components per vertex |
| `eulerian_trail` | True if one trail uses every edge exactly once | degree parity plus one connectivity pass, O(n + e) instead of a backtracking search |
| `minimum_spanning_tree` | total weight of the lightest spanning tree of `n` nodes, `None` when disconnected | Kruskal: one sort and union-find, O(e log e) instead of rescanning every edge per Prim step |
| `from_chunks` | integer from little-endian base-10 chunks (`sum chunks[i] · 10^i`) | split in half, convert each half, recombine with one `10**mid` multiplication (library); subquadratic big-int work instead of the Horner fold's quadratic accumulator, timed |
| `max_flow` | maximum flow value from `s` to `t` | Dinic's level graph with blocking-flow paths, O(V²E) instead of one unit per augmenting path |
| `pslq` | shortest primitive integer relation of a list of ints (squared norm, then lexicographic), `None` if none | PSLQ's reduction loop in exact integers retires a spanning set of kernel rows, then Fincke–Pohst enumeration certifies the shortest (library); exponential box scan replaced, exact int/bool only |
| `connected_components` | component label per node (the smallest node of its component) after linking the edges | union-find: path halving, union by rank, then each component labelled by its smallest node (library); `O(α(n))` per union instead of `O(n)` |
| `repeated_item` | is some item in the list of the items before it (`if x in seen: return True; seen.append(x)`)? | hash set, from 24 items; a list again from the first unhashable item on (library) |
| `walsh_hadamard_transform` | for every `a < n`, the sum of `f[x] · (-1)^popcount(a & x)` over `x < n` (the Walsh spectrum; any `n`, as if zero-padded) | butterfly over a zero-padded power-of-two copy, exact int/bool (library); O(n log n) instead of O(n²) |
| `travelling_salesman` | cost of the cheapest closed tour through every node of a square cost matrix, directed costs, ints only (one node gives its diagonal cell, the empty matrix 0) | Held–Karp over the sets of visited nodes, from 7 nodes; the scan below (library); O(n² · 2^n) instead of O(n!), still exponential, memory O(√n · 2^n) |

Each specification is checked with a bounded-exhaustive input set plus seeded
random inputs. The `duplicate`, `unique` and `repeated_item` inputs include `1 == True`, a
shared NaN object, strings and unhashable lists. The usual rewrite
`len(set(a)) != len(a)` fails on those inputs. The guarded version skips
NaN-like values and falls back to the exact pairwise scan when an element is
unhashable; `duplicate` first hashes flat list rows as tuples (from 16 items, rows
no wider than the list is long). The int-guarded specs (`two_sum`, `window_sum`, `range_sum_queries`,
`four_sum_count`) also carry `OffsetInt`, an int subclass whose `+`/`-` are off
by one; `majority_vote` carries a shared NaN; `levenshtein` and
`levenshtein_similarity` carry NaN and unhashable tokens; `levenshtein_coarse`
carries lists holding `None`.

Every decoy is a plausible wrong rewrite, and each one fails its spec:

- `duplicate`: rows and tuples hashed into one set (`[[0], (0,)]` gives `True`, but a list never equals a tuple).
- `two_sum`: the one-pass dict returns the pair with the smallest `j`
  (`[-1, -1, 0], -1` gives `(1, 2)`, not `(0, 2)`).
- `affine_prefix`: a point with the same x but a different y is skipped instead of ending the prefix (`[0, 0, 1], [0, 1, 1]` gives 2, not 0); integer-quotiented slopes compare equal when they are not (`[0, 2, 3], [0, 1, 2]` gives 2, not 1).
- `weighted_window_sum`: the window sum slid before it is subtracted (`[1, 0]`, `k = 1` gives `[1, 1]`, not `[1, 0]`).
- `difference_array`: the end marker added instead of subtracted (`n = 2`, one update `[0, 1, 1]` gives `[1, 2]`, not `[1, 0]`); the prefix started at `diff[1]`, so the first position loses its increment.
- `k_way_merge`: the scan stops when one list is exhausted (`[[0], [1, 2]]` gives `[0]`, not `[0, 1, 2]`); an empty row reaches the heap init and raises.
- `sum_over_subsets`: the update runs from the mask into its submask (`[0, 1]` gives `[1, 1]`, not `[0, 1]`); the original weights are read instead of the updated table (`[1, 1, 1, 1]` gives `[1, 2, 2, 3]`, not `[1, 2, 2, 4]`).
- `max_points_on_line`: the raw difference is the slope key (`[(0, 0), (1, 1), (2, 2)]` gives 2, not 3); duplicates of the anchor are skipped instead of carried to every slope (`[(0, 0), (0, 0), (1, 0)]` gives 2, not 3).
- `coin_change_ways`: amount outer, coins inner counts permutations (`[1, 2]`, 3 gives 3, not 2); the empty combination is never seeded (every amount gives 0).
- `stock_k_transactions`: `k` is ignored and every rising segment summed (`[1, 4, 2, 5]`, `k = 1` gives 6, not 4); the transaction column is read at the current day, so one rise is counted twice (`[1, 2, 3]`, `k = 2` gives 4, not 2).
- `min_jumps`: always takes the farthest single jump, with no level tracking (`[2, 3, 0, 0]` lands on index 2 and is stuck: −1, not 2); the last index starts a level of its own (`[1, 1]` gives 2, not 1).
- `longest_common_prefix`: the shortest word alone is not a common prefix (`["ab", "ac", "abc"]` gives `"ab"`, not `"a"`); the minimum alone can be longer than the common prefix (`["ab", "ac"]` gives `"ab"`, not `"a"`).
- `count_palindromic_substrings`: distinct palindromes counted once (`"aaa"` gives 3, not 6); even centres forgotten (`"aa"` gives 2, not 3).
- `topological_order`: a LIFO stack gives a valid but not the smallest order (`[[1, 2], [], []]` gives `[0, 2, 1]`); no cycle check, a cyclic graph still yields every node (`[[1], [0]]` gives `[0, 1]`, but a cycle has no order).
- `decode_string`: each digit replaces the number instead of extending it (`12[a]` gives 2 a's); the count is not reset when a group opens (`2[a]3[b]` makes 23 b's).
- `two_sum`, `window_sum`: float rounding. `t - x == y` does not imply
  `x + y == t`, and a running float sum drifts from `sum()`. The replacements
  take the fast path for ints only.
- `two_sum`, `window_sum`, `range_sum_queries`, `four_sum_count`: an
  `isinstance(x, int)` guard admits an int subclass that redefines `+`/`-`
  (`OffsetInt`, `1 + 1 == 3`): `[1, OffsetInt(1)]` with target 3 gives `None`,
  not `(0, 1)`; `[OffsetInt(1), OffsetInt(1)]` with `k = 1` gives `[2, 4]`, not
  `[2, 2]`; `[1, OffsetInt(1)]` with three `(0, 2)` queries gives 4s, not 3s;
  `[OffsetInt(1)], [-1], [-1], [-2]` gives 0, not 1.
- `majority_vote`: `==` alone never matches NaN, not even the same object
  (`[NaN]` gives `None`, not NaN; `list.count` checks identity first).
- `levenshtein`, `levenshtein_similarity`: the Myers path without its
  fallback. The dict lookup matches NaN by identity (`[NaN]` against `[NaN]`
  gives 0 and 1.0, not 1 and 0.0) and an unhashable token raises (`[[1]]`
  against `[[2]]`).
- `levenshtein_coarse`: a missing position compared as a `None` element
  (`[None]` against `[]` gives 0, not 1).
- `unique`: `list(dict.fromkeys(xs))` raises on unhashable elements.
- `drain`: `pop()` from the back reorders a float sum.
- `interleave`: the linear algorithm is Bader, Moret and Yan, "A Linear-Time
  Algorithm for Computing Inversion Distance Between Signed Permutations"
  (2001): one stack of extents in place of the quadratic overlap graph.
  Merging only the start of popped extents empties the stack early
  (`[0, 1, 0, 1]` raises).
- `reversal_distance`: `n + 1 − cycles` without hurdles (`[2, 1]` gives 2,
  not 3). No permutation with `n <= 6` has a fortress, so that term is
  unchecked.
- `edge_components`: first owner per edge, no union (`[[0], [1], [0, 1]]`).
- `tree_distance_sums`: subtree sums without the rerooting pass (`[-1, 0]`).
- `paint_spans`: refusing a span whose first byte is taken (`[(0, 1), (0, 2)]`).
- `overlap_count`: counting windows that only touch (`[(0, 1), (1, 1)]`).
- `subtree_shapes`: sorted children (unordered AHU) merge mirrored subtrees.
- `centered`: mean of the prefix seen so far, a stale cache (`[1, -1]`).
- `pareto_front`: strict improvement only drops equal points (`[(0, 0), (0, 0)]`).
- `tri_pairs`: the closed form of the inclusive bounds, `(n+1)(n+2)/2` (`n = 0` gives 1, not 0), and the diagonal `k == j` dropped, `n(n-1)/2` (`n = 1` gives 0, not 1).
- `tri_pairs_incl`: the closed form of the exclusive bounds, `n(n+1)/2` (`n = 0` gives 0, not 1).
- `prefix_sums`: the running total on any element type drifts from `sum()` (`[1e16, 1.0, 1.0, -1e16]`); the fast path takes exact ints only. Off by one: the total before the current element.
- `suffix_max`: scanning from the left returns the prefix maximum (`[1, 3, 2]`).
- `prefix_min`: sentinel 0 instead of the first element (`[2, 3]` gives `[0, 0]`).
- `filter_in`, `subset_check`, `count_each`: hash-only versions raise on unhashable elements (`[[0]]`); `set(a) & set(b)` drops order and repeats; `len(set(a) & set(b)) == len(a)` is False for `[1, 1]` in `[1]`; counting from the item on gives `[2, 1]` for `[1, 1]`.
- `normalized`, `min_shifted`, `max_scaled`: the total, minimum or maximum of the prefix seen so far, a stale cache (`[1, 3]`, `[3, 1]`, `[1, 2]`).
- `single_sum`: `k < j` drops every diagonal pair (`n = 1`, `g(0) = 1` gives 0, not 1); no `max(0, .)` lets a row above the diagonal (`g(1) = 0`) make its length negative, so the prefix stops being monotone and the binary search mislands (`n = 2`, bounds `(2, 0)` gives 1, not 2).
- `convolution`, `convolution_delta`: the fold without the `M < 0` guard adds `f(n) * g(0)` to an empty window (`n = 1`, `M = -1`, `f(k) = k`, `g(k) = k + 1` gives 1, not 0); `range(-M, M)` drops the last term (`n = 1`, `M = 0` gives 0, not 1).
- `lis_length`: `bisect_right` lets an equal value extend a run (`[1, 1]` gives 2); appending only when the value beats the last tail never replaces a tail (`[1, 0, 1]` gives 1, not 2).
- `count_inversions`: neighbours only (`[1, 0, 0]` gives 1, not 2); `<=` on the merge counts equal values (`[0, 0]` gives 1, not 0).
- `min_pair_diff`: neighbours in the original order (`[1, 9, 2]`); `0` for "no pair" instead of `None`.
- `substring_all`: resuming after each match, like `str.count`, loses overlaps (`"aaa"`, `"aa"` gives `[0]`); the empty pattern matching nowhere (`"ab"`, `""`).
- `substring_all` Rabin-Karp: hash equality treated as a match without the slice verify (the collision decoy; `"aa"`, `"bb"` reports `[0]` under base 1 mod 2).
- `longest_palindrome`: odd centres only (`"aa"` gives 1, not 2); even centres only (`"a"` gives 0, not 1).
- `z_array`: the mirrored seed copied without the box-end cap (`"aaa"` gives `[0, 2, 2]`, not `[0, 2, 1]`).
- `prefix_function`: a single fallback step instead of following the link chain (`"aaab"` gives `[0, 1, 2, 1]`, not `[0, 1, 2, 0]`).
- `palindrome_radii`: even palindromes dropped (`"aa"` gives even `[0, 0]`, not `[0, 1]`).
- `lcs_length`: longest common substring instead of subsequence (`"abc"`, `"ac"` gives 1, not 2); the bitset shift without the `| 1` (`"a"`, `"a"` gives 0, not 1).
- `distinct_substrings`: counting suffixes without subtracting shared prefixes (`"aa"` gives 3, not 2); SAM lengths summed without the suffix-link subtraction (`"aa"` gives 3, not 2).
- `minimax`: every node treated as max (`[[-1, 0]]` gives 0, not -1); pruning on the first improvement instead of a cutoff (`[-1, 0]` gives -1, not 0).
- `alpha_beta`: fail-soft returns escaping the window (`-1` in window `[0, 0]` gives -1, not 0); PVS without the re-search pass (`[0, [5]]` in window [0, 10] gives 1, not 5).
- `unique_intersection`: hash-only version raises on unhashable elements (`[[0]]`); `list(set(a) & set(b))` drops the order of `a` (`[1, 0]` in `[0, 1]`); filtering without dropping repeats keeps both of `[0, 0]` in `[0]`; the nested-loop spelling with `==` alone ignores identity, so a shared NaN is dropped and `--run` does not rewrite it.
- `integer_period`: comparing only the first half of the blocks (`[0, 0, 1]` gives 1, not `None`); whole repetitions only (`[0, 1, 0]` gives `None`, not 2); the length returned when nothing repeats (`[0, 1]` gives 2, not `None`).
- `euler_quadratic_primes`: ranges one too high (`l = 2` reaches `b = 2` and gives a run); taking the last pair of a tie instead of the first (`l = 3`); counting 1 as prime (`l = 2`: `b = 1` starts a run).
- `expectiminimax`: chance nodes treated as max (`[((1, 0), (1, 2))]` gives 2, not 1); weights never normalised (`((1, 3), (1, 3))` gives 6, not 3); leaf bounds of ±3 written in (`[4]` gives 3, not 4).
- `ncr`: division truncated before the next factor (`C(4, 2)` gives 4, not 6); numerator one factor too long (`C(2, 0)` gives 2, not 1).
- `factorial`: an odd leftover factor dropped when pairing (`4!` gives 6, not 24); range one short (`2!` gives 1, not 2).
- `fibonacci`: seeds `(1, 1)` instead of `(0, 1)` (`f(0)` gives 1, not 0).
- `min_coins`: greedy largest-first ([1, 3, 4] for 6 takes 3 coins, optimum 3 + 3 = 2).
- `activity_selection`: earliest-start greedy ([(0, 10), (1, 2), (3, 4)] takes 1, optimum 2).
- `weighted_interval_scheduling`: earliest-finish greedy that ignores profit (`[0, 1, 1], [0, 2, 5]` takes 1, optimum 5); touching jobs treated as overlapping (`[0, 1, 1], [1, 2, 1]` gives 1, not 2).
- `min_rotation`: the larger candidate returned when every rotation ties (`"aa"` gives 1); smallest suffix instead of smallest rotation (`"aa"` gives 1).
- `suffix_array`: the doubling rank pair read cyclically, as if sorting rotations (`"aa"` gives `[0, 1]`, not `[1, 0]`).
- `lcp_array`: the LCP stored per text position instead of per sorted position (`"aaa"` gives `[2, 1]`, not `[1, 2]`).
- `longest_repeating_substring`: the second occurrence required past the first, as if overlaps did not count (`"aaa"` gives `"a"`, not `"aa"`); the last of the tied longest repeats kept (`"aabb"` gives `"b"`, not `"a"`).
- `longest_common_substring`: the feed restarted at the root on every mismatch, the suffix-link walk dropped ((`"aba"`, `"bab"`) gives `"ba"`, not `"ab"`); the subsequence table instead of the substring one ((`"abc"`, `"acb"`) gives `"ab"`, not `"a"`).
- `wildcard_match`: the star required to eat at least one character, the empty run dropped (`("", "*")` gives False, not True).
- `burrows_wheeler_transform`: the plain suffixes sorted instead of the rotations, no sentinel (`"baa"` gives `"aba"`, not `"baa"`).
- `multi_pattern_search`: after a hit the scan resumes after the hit's end, so the overlapping occurrence is missed ((`"aaa"`, `["aa"]`) gives `[(0, "aa")]`, not `[(0, "aa"), (1, "aa")]`).
- `median_pairwise_product`: the lower middle taken for even counts ([0, 1, 2, 3] gives 1, not 2; at n = 2 the two `xy` copies always fill both middles).
- `hybrid_integer_count`: the raw float log without the exact-integer guard (3^13 * 13^3 = 3502727631 gives 11, not 12: the two logs round 3.55e-15 above the bound and drop the boundary pair).
- `assignment_max`: greedy by row, each row keeping its own best free column ([[3, 2], [3, 1]] gives 4, not 5).
- `missing_number`: top of the range taken as `len(a) - 1` in the sum formula ([0, 2] gives -1, not 1).
- `binary_search`: last occurrence instead of the first ([1, 1] for 1 gives 1, not 0).
- `max_non_adjacent_sum`: largest-first greedy ([5, 9, 6] takes 9, optimum 5 + 6 = 11).
- `word_break`: longest-word-first greedy ("aaaa" with ["aaa", "aa"] strands the last "a": False, not True).
- `subset_sum`: largest-first greedy fit ([6, 5, 5] for 10 takes 6 and strands 4: False, not True); sparse sums that let an element repeat (`[2]` for 4 is False, not True); meet in the middle without the empty subset on one side (`[]` for 0 is True, not False); an item above the target shifted into the bitset (`[10**20]` for 1 raises `OverflowError`, not False).
- `is_isomorphic`: forward map only, no inverse check ("ab" / "aa" gives True, not False).
- `h_index`: strict `<` in the sorted scan ([1, 1] falls through to 2, not 1).
- `optimal_merge_cost`: merge neighbouring pairs in the given order ([1, 2, 3, 4] merges (1+2) and (3+4) first: 20, not 19).
- `is_prime`: trial divisors 2, 3, 5 only (49 = 7² slips through as prime).
- `mode`: middle element instead of most frequent ([1, 1, 2, 3] gives [2], not [1]).
- `search_sorted_matrix`: binary search over the flattened matrix ([[1, 3], [2, 4]] misses 2).
- `josephus`: off-by-one step in the recurrence (`(J + k) % m`; (2, 1) gives 1, not 2).
- `sudoku`: candidate check ignores the box (the empty 4x4 completes to a Latin square with digits repeated in boxes, not a Sudoku).
- `remove_digit`: always delete the last digit (152 gives 15, not 52).
- `largest_divisible_chain_length`: greedy chain from the maximum ([2, 3, 4, 8, 9] gives 2, not 3).
- `minimum_cost_path`: step-greedy to the smaller neighbour ([[1, 1, 1], [2, 2, 3], [1, 1, 1]] gives 7, not 6).
- `osa_distance`: plain Levenshtein, no transposition term ("ab" → "ba" gives 2, not 1).
- `min_palindrome_cuts`: cut between every pair of unequal neighbours ("abba" gives 2, not 0).
- `partition_count`: part sizes from 2 up, forgetting the 1s (5 gives 2, not 7).
- `longest_palindromic_subsequence_length`: longest palindromic substring instead ("bbbab" gives 3, not 4).
- `discrete_log`: `x` from 1 (`(1, 1, 2)` gives 1, not 0); baby steps overwriting the table, keeping the largest `j` (`(1, 1, 2)` gives 1, not 0).
- `remove_all`: removes only the first copy (`([1, 1], 1)` gives `[1]`, not `[]`).
- `first_positions`: plain dict assignment keeps the last index (`([1, 1], [1])` gives `[1]`, not `[0]`).
- `partition_labels`: first position instead of the last ("aa" gives `[1]`, not `[2]`).
- `pivot_index`: `a[i]` counted on the right (`[1]` gives -1, not 0).
- `subarray_min_sum`: strict on both sides (`[1, 1]` gives 4, not 3).
- `max_width_ramp`: widths from the running minimum only (`[1, 0, 1]` gives 1, not 2).
- `distinct_in_windows`: counts at 0 never deleted (`([1, 2], 1)` gives `[1, 2]`, not `[1, 1]`).
- `anagram_starts`: sets of characters compared, not counts (`("aab", "abb")` gives `[0]`, not `[]`).
- `group_anagrams`: keyed by the set of letters (`["a", "aa"]` gives one group, not two).
- `kth_largest`: duplicates dropped first (`([1, 1], 2)` raises, not 1).
- `subarray_sums_total`: one end too few, `(i + 1) · (n - i - 1)` (`[1]` gives 0, not 1).
- `odd_sum_subarrays`: odd items counted, not odd runs (`[1, 2]` gives 1, not 2).
- `multiples_sum`: the multiples of 15 never subtracted (16 gives 75, not 60).
- `figurate_intersection`: pentagonal test without the perfect-square check (120 gives `[1, 120]`, not `[1]`).
- `streak_count`: the first term only, `streak(n) >= s` (`(1, 4)` gives 2, not 1).
- `eulercoin_sum`: stops at the first new maximum instead of growing it (`(2, 5)` gives 2, not 3).
- `prime_pair_connection`: inverts `10^(d - 1)` instead of `10^d` (`(1, 7)` gives 61, not 21).
- `totient`: the prime left above `√n` never applied (2 gives 2, not 1).
- `binom_prime_factor_sum`: each prime counted once, without its multiplicity (`(4, 1)` gives 2, not 4).
- `totient_chain_lengths`: the chain of 1 seeded with 0 terms (`L = 1` gives `[0, 0]`, not `[0, 1]`).
- `reciprocal_pair_count`: `τ(n²) // 2` misses `x = y = 2n` (1 gives 0, not 1).
- `divisor_power_summatory`: block end one past `n // q` (`(2, 0, 1000)` gives 4, not 3).
- `floor_div_sum`: the hyperbola without the `⌊√n⌋²` square (1 gives 2, not 1).
- `block_fill_count`: the prefix one index too long, `Σ f(0..i-3)` (3 gives 3, not 2).
- `aliquot_sums_upto`: each `k` counts itself, σ instead of s (1 gives `[0, 1]`, not `[0, 0]`).
- `divisor_counts_upto`: Euler 12's `cfac` per `k`, a square root counted twice and 1 given two divisors (1 gives `[0, 2]`, not `[0, 1]`); the sieve stopped at `d <= n/2` (1 gives `[0, 0]`).
- `divisor_square_sums_upto`: the multiples start at `2d`, so `k` itself is skipped (1 gives `[0, 0]`, not `[0, 1]`).
- `totients_upto`: `(p - 1) / p` applied once per prime power instead of once per prime (4 gives φ(4) = 1, not 2).
- `mobius_upto`: the square case never zeroed, `μ(i·p) = -μ(i)` always (4 gives μ(4) = 1, not 0).
- `smallest_factor_upto`: every prime overwrites its multiples, so the largest prime factor wins (6 gives 3, not 2).
- `radicals_upto`: `p` multiplied in once per prime power, `p^e` instead of `p` (4 gives rad(4) = 4, not 2).
- `first_n_primes`: Rosser's bound used below `n = 6`, where it fails (2 sieves to 0 and gives `[]`, not `[2, 3]`).
- `smallest_prime_factor_sum`: 1 counted as its own smallest factor (1 gives 1, not 0).
- `squarefree_count`: Euler 193b's `(n - 1) // d²`, which counts `k < n` (1 gives 0, not 1).
- `semiprime_count`: the `+ 1` for `p · p` dropped (4 gives 0, not 1).
- `smooth_count`: the walk bounded by `k < L` (`(2, 2)` gives 1, not 2).
- `cube_full_divisor_count`: only 1 and the prime cubes counted (16 gives 18, not 19).
- `eight_divisor_count`: `p³q` counted with `q = p` too, though `p⁴` has five divisors (16 gives 1, not 0).
- `gcd_pair_sum`: the pairs `i < j` only, the diagonal `gcd(i, i) = i` dropped (1 gives 0, not 1).
- `coprime_pair_count`: `φ(1)` counted too, as if `(1, 1)` were a pair (1 gives 1, not 0).
- `range_lcm_sum`: a running product instead of the running lcm (4 gives 84, not 60: the runs `1..4` and `2..4` give 24, not 12).
- `sum_two_squares`: Euler 273's `F3`, `a >= 1` with `gcd(a, b) = 1`, the primitive representations only (1 gives 0, not 1).
- `right_triangle_count`: every `a < p` with `b > a` not required, each triangle counted twice (12 gives 2, not 1).
- `max_window_product`: no zero count, so a zero that leaves the window is never divided out and the product stays 0 (`[0, 5]`, `k = 1` gives 0, not 5).
- `power_of_two_with_prefix`: the walk starts at `j = 1` and misses `2^0 = 1` (`(1, 1, 10)` gives 4, not 0).
- `max_square_remainder`: the wrong floor `2a·⌊a/2⌋` (4 gives 16, not 8).
- `triple_with_sum`: the last triple, not the first (60 gives `(15, 20, 25)`, not `(10, 24, 26)`).
- `abundant_sum_free`: the covered `k` counted, not the free ones, the dropped `not` (1 gives 0, not 1; 24 gives 1, not 23).
- `balanced_mobius_ranges`: the prefix one index short, the range `[a + 1, b]` drops `m = a` (2 gives 0, not -1; 4 gives -2, not -7).
- `longest_prime_run_sum`: the first qualifying run, not the longest (`[2, 1]` with `L = 3` gives `[2] = 2`, not the whole-run `3`).
- `primes_upto`: marking loop that stops before sqrt(n) (`4` stays prime); striking from `p` instead of `p * p` (`n = 4` loses `2`).
- `transitive_closure`: intermediate node as the middle loop (the 3-cycle `0 -> 1 -> 2 -> 0` stays incomplete); diagonal set first (`[[0]]` gives `[[1]]`).
- `floyd_warshall`: intermediate node as the innermost loop (wrong on 4 nodes); a missing edge ending the pass instead of skipping the row (`[[0, 1, 1], [inf, 0, 1], [1, inf, 0]]`).
- `matrix_multiply`: rows of `B` used as columns, i.e. `A * B^T` (`[[0, 0], [0, 1]]` times `[[0, 0], [1, 0]]`); inner sum one term short (`[[1]]` times `[[1]]` gives `[[0]]`); Strassen down to 1 x 1 with `m6 = (A21 + A11)(B11 + B12)` (`[[1, 0], [0, 0]]` squared gives `[[1, 0], [0, 2]]`).
- `max_subarray_ninf`: best starts at the value 0 (`[-1]` gives 0, not -1); largest prefix sum (`[-1, 2]` gives 1, not 2).
- `max_product`: only the best product carried (`[-2, 1, -2]` gives 1, not 4); no fresh start at an element (`[-2, 1]` gives -2, not 1).
- `closest_pair`: neighbours in the original order (`[-1, 0, -1]` gives 1, not 0); 0 for "no pair" (`[]` gives 0, not `inf`).
- `longest_palindrome_str`: the rightmost palindrome on a tie (`"ab"` gives `"b"`); odd centres only (`"aa"` gives `"a"`).
- `pascal_table`: rows stopping at the diagonal (`n = 1` gives `[[1], [1, 1]]`); one row short (`n = 0` gives `[]`).
- `coprime_pairs`: `j = i` allowed (`n = 1` gives `[(1, 1)]`); `j` as the outer loop (`n = 4` lists `(2, 3)` before `(1, 4)`).
- `congruent_pairs`: equal values instead of equal residues (`[0, 2]`, modulus 2); pairs grouped by bucket instead of by `i` (`[0, 1, 1, 0, 0]`).
- `goldbach_pairs`: `p < q` (`n = 4` loses `(2, 2)`); 1 counted as prime (`n = 2` gives `(1, 1)`).
- `convex_hull`: the lower hull only (a triangle loses its top vertex); clockwise order.
- `distance_matrix`: the distance without the square (`[(0, 0), (3, 4)]` gives 5, not 25); the upper triangle only (`D[1][0]` stays 0).
- `knapsack`: items reusable (`[1]`, `[1]`, capacity 2 gives 2, not 1); weight strictly under the capacity (`[1]`, `[1]`, capacity 1 gives 0); branch-and-bound bound stopping at the first item that does not fit instead of the fractional fill (`[1, 2]`, `[1, 3]`, capacity 1 gives 0, not 1).
- `milp`: the feasibility scan asks whether SOME row holds instead of every row (`([], [], [])` gives `None`, not 0); the phase-1 row negation without its right-hand side (`([], [[]], [-1])` gives 0, not `None`); the bound of the remaining variables only, so it is not an upper bound (`([-2, 1]`, `[[-2, -2], [-1, 2]]`, `[-1, 1]` gives -2, not -1).
- `binom_sum_incl`: diagonal skipped (`n = 0` gives 0, not 1); last `-1` dropped (`n = 0` gives 2, not 1).
- `binom_sum_excl`: bounds one too long (`n = 0` gives 1, not 0); last `-1` dropped (`n = 0` gives 1, not 0).
- `binom_sum_pos`: `j` from 0 (`n = 0` gives 1, not 0); last `-1` dropped (`n = 0` gives 1, not 0).
- `gcd`: stops while `b` is 1 (`gcd(2, 1)` gives 2); remainder taken the wrong way round (`gcd(1, 2)` gives 2).
- `mult`: low bit read after the shift (`mult(1, 1)` gives 0); loop one addition short (`mult(2, 1)` gives 0).
- `powmod`: `1` never reduced (`powmod(2, 0, 1)` gives 1); one multiply short (`powmod(2, 1, 5)` gives 1).
- `mulmod`: double-and-add with the sum never reduced (`mulmod(2, 3, 3)` gives 3); low bit read after the shift (`mulmod(1, 1, 5)` gives 0).
- `tree_eval`: left and right child swapped in the table lookup (leaves `[0, 1]` under the table `[[0, 0], [1, 1]]` give 1, not 0); one table per level instead of one per node (`[0, 0, 1, 1]` under XOR, XOR, LEFT gives 0, not 1).
- `three_sum`: no deduplication of the value triples (`[0, 0, 0, 0]` reports `(0, 0, 0)` twice, not once).
- `rod_cutting`: never cut, sell the whole rod (`[1, 5, 8, 9]`, `n = 4` gives 9, not 10: two pieces of 2).
- `clean_interpolation_sum`: the sum without the minus sign (`[1]` over `P = 3` gives 2, not 1); one root of unity too few (the term for `ω^(P−1) = 1` dropped).
- `clean_product_roots`: the sum without the minus sign (the empty product over `P = 3` gives 2, not 1); one root of unity too few (the term for `ω^(P−1) = 1` dropped).
- `daily_temperatures`: equal values counted as greater (`[0, 0]` gives `[1, 0]`); looking left instead of right (`[0, 1]` gives `[0, 0]`).
- `valid_parentheses`: counting each kind and ignoring order (`")("` gives `True`); no emptiness test at the end (`"("` gives `True`).
- `first_missing_positive`: counting the distinct positive items (`[2]` gives 2, not 1); searching from 0 (`[]` gives 0).
- `move_zeroes`: popping with the index moving on skips the item that slides in (`[0, 0, 1]` gives `[0, 1, 0]`); swapping with the end reverses the non-zero items (`[0, 1, 2]` gives `[2, 1, 0]`). Swapping on mixed spellings (`False`, `0`) reorders the zeros, so those keep the pop loop.
- `min_subarray_len`: asking for a sum of exactly `t` (`[2]`, `t = 1` gives 0); shrinking once per step instead of while the sum reaches `t` (`[1, 1, 5]`, `t = 5` gives 3, not 1). Negative items and `t < 1` keep the scan.
- `first_unique`: looking only at items to the right (`[0, 0]` gives 1, not -1); an unguarded `Counter` raises on an unhashable item (`[[0]]`).
- `sub_mod`, `sub_divmod`: strict comparison (`(1, 1)` gives 1, and `(0, 1)`); operands or pair swapped.
- `legendre`: residue `q - 1` not mapped to -1 (`legendre(2, 5)` gives 4); no primality test (`legendre(2, 9)` gives 7).
- `prime_factors`: leftover prime dropped (`6` gives `[2]`); strict bound (`4` gives `[4]`).
- `pow10`: one zero too many (`pow10(1, 2)` gives 100); no `p <= 0` guard (`pow10(1, 0)` gives 0.1).
- `tchoukaillon`: prefix-sum index one short (`pre[min(i, L-1)]` instead of `pre[min(i, L-1) + 1]`; `a(1)` gives 0, not 2).
- `a352881`: lower bound dropped (`f(1)` gives 6, not 2).
- `trapping_rain_water`: the taller side moves first (`[0, 0, 1]` gives 1, not 0); the loop stops one step early (`[1, 0, 1]` gives 0, not 1).
- `min_window`: never shrinks (`("ab", "b")` gives `"ab"`); records the window after contracting (`("a", "a")` gives `""`).
- `product_except_self`: total divided by the entry (`[0, 1]` raises); suffix pass missing (`[1, 2]` gives `[1, 1]`).
- `candy`: left pass only (`[2, 1]` gives 2, not 3); right pass overwrites instead of taking the larger (`[0, 1, 2, 0]` gives 6, not 7).
- `gas_station`: no total test (`([0], [1])` gives start 1, not -1); tank never reset (`([0, 0, 1], [1, 0, 0])` gives 2, not 1).
- `rotate_array`: the two cuts swapped, a left rotation (`[1, 2, 3], 1`); `k` not reduced (`[1, 2], 3` gives `[1, 2]`).
- `merge_intervals`: touching intervals kept apart (`[[1, 2], [2, 3]]`); end overwritten, not maximised (`[[1, 5], [2, 3]]` gives `[[1, 3]]`).
- `jump_game`: strict backward comparison (`[1, 0]` gives `False`); no stall test (`[0, 0]` gives `True`).
- `longest_unique`: left edge moves back to an old sighting (`"abba"` gives 3, not 2); window restarts at the repeat (`"abac"` gives 2, not 3).
- `container_water`: the taller wall moves in (`[0, 1, 1]` gives 0, not 1); width `j - i + 1` (`[1, 1]` gives 2).
- `power_swap_pairs`: the exponent one step behind (`n = 2` gives 1, not 0); the diagonal `y = x` counted (`n = 1` gives 1, not 0).
- `power_swap_ordered`: the diagonal forgotten (`n = 1` gives 0, not 1); each unordered pair counted once (`n = 4` gives 5, not 6).
- `falling_path_sum`: the deque drops one column too many from the three-column window (`[[0, 2], [2, 0]]` gives 2, not 0).
- `weighted_sums`: the prefix ends one item early (`[1], [1]` gives `[0]`, not `[1]`); an unguarded running total drifts from the compensated `sum()` on float products (`[1, 1, 1]` weights over `[1e16, 0.1, -1e16]` values gives `0.0`, not `0.1`).
- `spiral_diagonal_sum`: the ring sum without its `+ 6` (the side-2 ring gives 4, not 10); the centre removed even when the two diagonals do not share one (`n = 2` gives 9, not 10).
- `proper_divisors`: the square root never paired (4 gives `[1]`, not `[1, 2]`); `n` counted among its own proper divisors (2 gives `[1, 2]`, not `[1]`).
- `multiplicative_order`: `phi(n)` returned unreduced (2 mod 7 has order 3, φ(7) = 6); the unit check dropped, so a non-unit reports `n` instead of `None` (2 mod 6 gives 6, not `None`).
- `count_smaller_after`: the Fenwick query from the item's own rank, so an equal later item counts (`[0, 0]` gives `[1, 0]`, not `[0, 0]`).
- `running_median`: an even prefix reports its upper middle item instead of the mean (`[1, 2]` gives `[1, 2]`, not `[1, 1.5]`).
- `range_sum_queries`: raw bounds index the prefix table, so -1 is its last entry (`[1, 2]` with `(-1, 2)` gives `[0]`, not `[2]`).
- `maximal_rectangle`: a zero cell does not reset its column's height (`[[0, 1], [1, 0]]` gives 2, not 1).
- `subarray_xor_k`: no `{0: 1}` seed, so a run starting at index 0 is never counted (`[2]` with `k = 2` gives 0, not 1).
- `longest_valid_parentheses`: one left-to-right counter pass never closes an open run from the right (`"(()"` gives 0, not 2).
- `celebrity`: the elimination survivor returned unverified (nobody knows anybody, `n = 2`: 0, not -1).
- `four_sum_count`: a set of pair sums counts each sum once, not once per pair (`[0, 0], [0], [0], [0]` gives 1, not 2).
- `auc`: tied scores keep their position as rank, no averaging (`[1, 1]` labelled `[1, 0]` gives 0.0, not 0.5); ties count as losses (`[0, 0]` labelled `[1, 0]` gives 0.0, not 0.5).
- `drop_columns`: columns read as 1-based (`["ab"]`, `[0]` gives `["ab"]`, not `["b"]`); the first dropped column truncates the row (`["abc"]`, `[1]` gives `["a"]`, not `["ac"]`).
- `benjamini_hochberg`: the minimum not carried down, so q is not monotone (`[0.02, 0.03]` gives `[0.04, 0.03]`, not `[0.03, 0.03]`); monotone in input order instead of p order (`[0.5, 0.01]` gives `[0.01, 0.01]`, not `[0.5, 0.02]`).
- `max_bipartite_matching`: greedy first free neighbour, no rerouting (`[[0, 1], [0]]` gives 1, not 2); every left node with a neighbour counted, collisions ignored (`[[0], [0]]` gives 2, not 1).
- `matrix_trace`: every row assumed to reach the diagonal (`[[]]` raises `IndexError`, not 0).
- `set_matrix_zeroes`: zeros written into the matrix being scanned cascade (`[[0, 1], [1, 1]]` gives all zeros, not `[[0, 0], [0, 1]]`).
- `submatrix_sum_k`: the empty prefix never seeded, so a run from the first column is missed (`[[1]]`, `1` gives 0, not 1).
- `matrix_power`: starts from `A`, not the identity (`[[2]]`, `0` gives `[[2]]`, not `[[1]]`).
- `determinant`: a row swap without the sign flip (`[[0, 1], [1, 0]]` gives 1, not -1).
- `linear_solve`: a zero pivot read as singular, no swap tried (`[[0, 1], [1, 0]]`, `[1, 2]` gives `None`, not `[2, 1]`).
- `tridiagonal_solve`: the textbook Thomas order `c'[i] = c[i] / den`, exact in reals, rounded differently (`[0, 0]`, `[3, 2]`, `[1, 0]`, `[2, -1]` gives `x[0] = 0.8333333333333333`, not `2.5 / 3 = 0.8333333333333334`).
- `sort_by_key`: a merge that takes the right row on a tie (`<=`) is unstable; indexing rows by key keeps one row per key (both: two rows with key 0 come out as the second first, or alone).
- `banded_solve`: the lower bandwidth `p` also bounds the columns (`[[1, 1], [0, 1]]`, `[0, 1]` gives `[0.0, 1.0]`, not `[-1.0, 1.0]`).
- `comparison_sort`: `sorted(set(a))` drops repeats (`[0, 0]` gives `[0]`); a merge sort that never copies the right run's tail (`[0, 1]` gives `[0]`).
- `nth_permutation`: a 1-based index (`[], 0` gives `None`, not `()`); the pool sorted by value first, as Euler 24 sorts its digits (`[1, 0], 0` gives `(0, 1)`, not `(1, 0)`).
- `count_larger_perms`: `>=` counts `n` itself (0 gives 1, not 0); no dedupe, positions instead of integers (101 gives 2, not 1: 110 counted twice).
- `restricted_strings_count`: the absence run off by one, AAA allowed (3 gives 20, not 19); two lates allowed (2 gives 9, not 8).
- `subset_sum_counts`: reachability instead of counts (`[0]` gives `[1]`, not `[2]`); the inner loop ascending reuses an item (`[1, 1]` gives `[1, 2, 3]`, not `[1, 2, 1]`).
- `prime_partition_count`: 1 counted as a prime (1 gives 1, not 0); amount outer, primes inner counts orderings (5 gives 3, not 2).
- `permutation_rank`: the query after the insert counts the item itself (`[0]` gives 1, not 0); smaller items anywhere, the value's rank (`[0, 1]` gives 1, not 0).
- `inverse_permutation`: the permutation applied twice, right only for orders up to 3 (`[1, 2, 3, 0]` gives `[2, 3, 0, 1]`, not `[3, 0, 1, 2]`); `perm` returned as it is, right only for involutions (`[1, 2, 0]` gives `[1, 2, 0]`).
- `is_permutation`: sets drop multiplicities and lengths (`[0, 0], [0]` gives True); membership instead of counts (`[0, 0], [0, 1]` gives True).
- `permutation_parity`: sign of the cycle count instead of n − cycles (`[0]` gives −1); adjacent descents only (`[1, 2, 0]` gives −1).
- `triangle_max_path`: the larger child each step (`[[0], [0, 1], [5, 0, 0]]` gives 1, not 5); each row's maximum, adjacency ignored (the same triangle gives 6).
- `collatz_longest`: a value at or above `ub` ends the walk (4 gives 2, not 3); ties keep the later start (20 gives 19, not 18).
- `square_digit_chain_count`: stops at the first repeated value and tests it, as Euler 74's loop does (3 gives 0, not 1: 2's chain repeats at 4); counts `limit` itself (3 gives 2).
- `digit_count_upto`: counts zero like any digit, leading zeros included ((1, 0) gives 1, not 0); counts 1..n − 1 ((1, 1) gives 0, not 1).
- `next_poly_terms`: Lagrange with float division (`[0, 2^53 + 1]` gives 2^54, not 2^54 + 2); drops the top difference (`[0, 1]` gives `[0, 1]`, not `[0, 2]`).
- `cube_roots_of_unity_count`: forgets the 9 case (9 gives 1, not 3); counts 3 like a prime ≡ 1 (mod 3) (3 gives 3, not 1).
- `farey_count_between`: counts the endpoints 1/3 and 1/2 (2 gives 1, not 0); counts unreduced pairs (10 gives 5: 4/10 beside 2/5).
- `chinese_remainder`: runs the merge without the consistency check ([0, 1] mod [2, 4] gives 0, not None); tests `x % m == r` with the residue unreduced ([1] mod [1] gives None, not 0).
- `sqrt_cf_period`: iterates the complete quotient in plain floats, so a long period's 2a₀ term is missed (139 gives 393, not 18); compares only the first half of the blocks, so a short block tiles the early terms (819 gives 1, not 10).
- `pell_min_x`: takes the convergent at index period − 1 without checking it solves +1 (an odd period returns the −1 solution: 2 gives 1, not 3); takes the convergent one term past the period (3 gives 5, not 2).
- `tetration_mod`: reduces the exponent mod m (2, 2, 2 gives 1, not 0; Euler 188's own (2, 3, 3) gives 2, not 1); forgets the +φ(m) in the generalized-Euler exponent (4, 3, 2 gives 1, not 0).
- `digit_sum_constrained_count`: allows 0 as a first digit (1 with any bound gives 10, not 9); never checks the final position's window (3 with bound 0 gives 900, not 0).
- `closest_pair_points`: drops the strip step, so a closest pair across the split line is missed ([[0, 0], [0, 1], [0, 1], [1, 0]] gives 1, not 0); compares only consecutive entries of the y-sorted strip, so the pair [0, 3]–[0, 4] behind [2, 3] is missed ([[0, 0], [0, 3], [0, 4], [1, 1], [2, 3]] gives 2, not 1).
- `is_bipartite`: first-fit colouring in vertex order, rejected past two colours (the crown K3,3 minus a matching needs a third); colours only the component of vertex 0, so a triangle in another component goes unnoticed.
- `longest_dag_path`: takes the BFS depth from every source, not the longest path (0→1→2 beside 0→2 gives 1, not 2); counts vertices instead of edges ([[1], []] gives 2, not 1).
- `stable_matching`: first fit without displacement, so the recipient's own preference never counts; flips the comparison, so the recipient keeps the donor she likes less (both give [0, 1], not [1, 0] on donors [[0, 1], [0, 1]] with recipients [[1, 0], [0, 1]]).
- `continued_fraction`: the final quotient dropped (`3/1` gives `[]`, not `[3]`); truncation toward zero instead of floor (`(-1, 2)` gives `[0, -2]`, not `[-1, 2]`).
- `strongly_connected_components`: forward reachability only (`[[1], [0], [0]]` gives `[0, 0, 0]`, not `[0, 0, 2]`); every node its own component (`[[1], [0]]` gives `[0, 1]`).
- `bridges`: no back-edge update, so every tree edge looks like a bridge (a triangle gives two edges, not none); an edge is a bridge only between two degree-1 ends (a path gives none).
- `articulation_points`: degree above one (a triangle's nodes all have degree 2 but none is a cut); no back-edge update (a cycle's every node looks like a cut).
- `eulerian_trail`: parity only, no connectivity (a triangle plus a lone edge has two odd vertices but no trail); connectivity only, parity ignored (a star with 3 leaves has four odd vertices).
- `minimum_spanning_tree`: the `n - 1` lightest edges without a cycle check (a triangle of weight 1 plus a pendant of weight 2 gives 3, not 4); no disconnection check (a graph of two separate edges gives 1, not `None`).
- `max_flow`: capacity forgotten, one use per edge (one edge of capacity 5 gives 1); parallel edges overwritten (edges 1 and 2 from the same pair give 2, not 3).
- `from_chunks`: the most-significant-first fold reads `[0, 1]` as 1, not 10; the high half's length as exponent shifts odd lengths one place too far (`[0, 0, 1]` gives 1000, not 100).
- `largest_idempotent`: ignores the trivial idempotent 1 (2 gives 0, not 1); drops the CRT inverse, e_q = n/q (6 gives 5, not 4).
- `column_agreement_pairs`: one per repeat instead of one per earlier equal row (three equal rows give 2, not 3); only wholly equal rows count (`[[0, 0], [0, 1]]` gives 0, not 1).
- `pairwise_gap_sum`: the sweep without the sort (`[1, 0]` gives -1, not 1); adjacent gaps only (`[0, 1, 2]` gives 2, not 4).
- `shortest_cover_length`: the smallest period (`"aba"` gives 2, not 3); the border's cover taken unchecked (`"aba"` gives 1, not 3).
- `interval_coloring`: touching spans kept apart (`[(0, 1), (1, 2)]` gives `[0, 1]`, not `[0, 0]`); input order instead of start order (`[(1, 2), (0, 2)]` gives `[0, 1]`, not `[1, 0]`).
- `van_eck`: the first occurrence kept instead of the last (`[0, 0, 1, 0, 3]`, not `[0, 0, 1, 0, 2]`); the recorded position one ahead (`[0, 0, 0]`, not `[0, 0, 1]`).
- `self_numbers`: only the last digit added, so 11 comes out self (`[1, 3, 5, 7, 9, 11]` up to 11, not `[1, 3, 5, 7, 9]`); a generator assumed at k − digit sum(k), so 2 comes out self (`[1, 2]`, not `[1]`).
- `modular_inverse`: Fermat's `a^(m−2)` used for every modulus (`(3, 10)` gives 1, not 7); the Bezout coefficient returned without the gcd check (`(2, 4)` gives 1, not `None`).
- `pairwise_xor_sum`: OR summed instead of XOR (`[1, 3]` gives 3, not 2); equal-bit pairs counted, `ones × ones` (`[3, 3]` gives 12, not 0).
- `min_swaps`: the inversion count, swaps of adjacent items (`[2, 1, 0]` gives 3, not 1); the cycle count itself (`[0, 1, 2]` gives 3, not 0).
- `pslq`: the first relation the reduction retires, not the shortest (`[1, 2, 3]` gives `[0, 3, -2]`, norm 13, not `[1, 1, -1]`); no sign normalization (`[-1, -1]` gives `[-1, 1]`, not `[1, -1]`); only the first two entries (`[1, 2, 3]` gives `[2, -1, 0]`, norm 5, not `[1, 1, -1]`).
- `connected_components`: b takes a's label with no union, so the rest of b's set keeps theirs (`(2, [[1, 0]])` gives `[1, 1]`, not `[0, 0]`); each component labelled by its last node, not its smallest (`(2, [[0, 1]])` gives `[1, 1]`); raw union-find roots as labels (`(2, [[1, 0]])` gives `[1, 1]`, not `[0, 0]`).
- `repeated_item`: NaN skipped as for `duplicate` (`[nan, nan]`, one object, gives `False`, not `True`); `len(set(a)) != len(a)` raises on an unhashable item (`[[0]]`).
- `walsh_hadamard_transform`: the difference taken the other way round (`[1, 0]` gives `[1, -1]`, not `[1, 1]`); a partner past the end skipped instead of padded with zero (`[0, 0, 1]` gives `[1, 0, -1]`, not `[1, 1, -1]`).
- `travelling_salesman`: nearest neighbour first (`[[0, 0, 0], [0, 0, 0], [1, 0, 0]]` gives 1, not 0); the way home left out (`[[0, 0], [1, 0]]` gives 0, not 1).

`substring_all` is identified but a rewrite is withheld at the sizes `--run` measures: a slice
compare per start runs at `memcmp` speed in C, so the Python Z-function is slower than the quadratic
scan below about 50 000 characters (and on random text at every size). It wins on long near-matches
(`"a" * 100000` against `"a" * 49999 + "b"`: about 55 ms against 130 ms).

The last eight come from `daedalus/fuzzer`; only the exact,
behaviour-preserving part of each change is a problem here (sampling, MinHash
and caching across calls change results).

## The laboratory (`quadfix demo`)

The demo runs the full pipeline on the built-in library and checks its own
results:

1. **SAIR**: specifications and their case counts.
1. **Library**: slow, fast and deliberately wrong (decoy) implementations, checked
   against the specifications. Each decoy is caught with a minimal counterexample.
1. **AIR**: static bounds. For example, `nearest_scan` stays `O(n^2)`,
   `nearest_stack` is `O(n)`, `window_heap` is `O(n log n)`, and `window_scan`
   is `O(n*k)`.
1. **Cost growth**: executed-line slopes (≈1.98 for quadratic, ≈1.00 for linear).
1. **CEGIS**: program sketches with holes (frontier, resolve, running, best,
   index, two_pointer, bitset, merge_scan, hoist, set_filter, best_minmax, prefix_dict, frontier_rtl, divisor_sieve, count_map, set_all, eliminate, thomas, band_sweep; 607 candidates per spec). Each counterexample is kept, and later candidates are tested against them before
   the verifier runs. It finds every correct filling and lists the specs that
   have no solution in this grammar.
   It then checks every library tensor table (`U`, `V`, `W`) against the Brent
   equations of its block product (decoys must fail), prints the flattening rank
   (the largest rank of the tensor's three unfoldings, a lower bound on any
   decomposition over Q: `optimal` when the table meets it, else the gap; 4 for
   the 2 x 2 product, so Strassen's 7 shows `gap 3`) and asks Z3 for a scheme at
   the same rank: `found`, `none at this rank over {-1, 0, 1}`, `none at this
   rank over Q (below the flattening rank)` (decided without Z3), `unknown
   (timeout)` or `unsupported (z3 not installed)`.
1. **Convergence**: random renaming and comparison flips, edited directly in the
   source over tree-sitter byte ranges. Thousands of program variants reduce to a
   few hundred normalized trees and a couple of hundred behaviours (the demo
   prints the current counts). The synthesized histogram program turns out to equal
   `hist_stack` up to renaming. A wrong program that only collides on the probe
   set is split off again by a counterexample from its specification.
1. **Report**: a verified replacement for every quadratic implementation.
1. **Limits**: what has and has not been established.

```bash
python -m quadfix demo --quick | --show-source | --mutants 25 --seed 7
```

## What is and isn't proven

Whether a program halts is undecidable (Turing, 1936), and Rice's theorem extends
that to every non-trivial property of what a program computes, "is equivalent to
this specification" included. So quadfix gives up completeness, never soundness:
it checks bounded domains, proves up to a bound, rewrites only to implementations
its library holds, and treats a run it had to stop as *unknown*, never as an answer.

Established for each accepted replacement:

- equal output to an independent oracle on every input of a bounded-exhaustive
  domain, plus random inputs;
- a static bound from a sufficient amortization rule, matched by measured growth.
- with `--rewrite`, the same behaviour as your original on the specification's
  cases (flat int lists, lists of int rows, deeper int list trees, lists of ints
  and strings and/or floats, lists of int tuples, int tuple trees, `bytes`, strings, scalar ints) mapped to
  `str`, NaN float, `tuple`, `frozenset` and `list` items, or an int guard that
  sends every other item to your original body; a scalar below its smallest
  checked value (when that is 0 or more) always runs your original body, and so
  does an unsorted list where only sorted ones were checked. A tuple or `range` for a
  list, and a scalar above one it never exceeded in the cases, do too if a probe
  shows a difference there. An item below the
  smallest checked one, a repeated item or one above the list's length does too, if
  none was checked and a probe shows a difference there.

With `--prove`, additionally:

- equivalence to your original function for **every** integer list up to the
  length bound (and every window size, or every integer target for
  `two_sum`), or over **every** integer for the one-argument `tri_pairs`
  counts, proved by Z3, for code inside the supported subset.

Not established:

- **Item types beyond the five widened ones.** A rewrite that matches your original
  on `str`, NaN, `tuple`, `frozenset` and `list` items goes in without a guard, so a
  custom class with its own `<` or `==` (or `Decimal`, a numpy scalar) is not
  checked. Lists mixing ints with `str` or `float` subclasses, bools or
  other items are not widened. Where your original does not finish on
  an item type within the widened budget, that type is not compared at all.
- **Other containers.** Only a flat int list is tried as a tuple and a `range`. A
  `deque`, an array, a `list` subclass or a tuple of rows is not.
- **Relations between inputs.** Beyond the list and scalar conditions above, what a
  specification's cases have in common is not guarded:
  `tree_distance_sums` checks valid parent lists, `max_flow` edges to existing nodes. On other inputs a rewrite may differ from your original.
- **Calls that do not finish.** A call stopped by the line budget (`--budget`), the
  wall-clock limit (20 s) or the memory cap (256 MiB) is `unknown`: it equals no
  result, itself included, so two runs that were both stopped are not "the same
  behaviour". Identification reports it as inconclusive and a rewrite whose check hit
  it is withheld. The line budget counts tracked Python only. The wall-clock backstop
  stops runaway Python anywhere, but it needs `SIGALRM` and the main thread (so not
  Windows and not worker threads), and it cannot interrupt one long call into C
  (a huge `pow`, `sum(range(10**12))`) before that call returns. The memory cap stops
  that call's allocations (reading an endless fd, a huge list); it needs `RLIMIT_AS`
  (not Windows) and is a backstop, not a sandbox.
- **`--prove` on list-of-lists inputs.** `concat_reversed` takes a list of lists, which the
  integer-list prover cannot reach; `--prove` reports it as not provable rather than
  proving it vacuously.
- **Equivalence for all lengths.** `--prove` is bounded. Unbounded proofs need
  loop invariants; see `formal/` for hand-written models of the built-in
  problems.
- **General algorithm discovery.** The specifications and the sketches are
  written by hand; CEGIS fills holes in them but does not invent new skeletons.
- **Exact static bounds.** The static analysis is a heuristic: `while` trip
  counts are assumed to be about `n`, recursion is modelled only by the shapes above, and only
  module-level functions and methods that ignore their receiver are executed.
- **The guarded hash rewrites in every case** (`duplicate`, `unique`, `repeated_item`,
  `two_sum`, `interleave`; `edge_components` and `subtree_shapes` use dicts
  unguarded and need hashable edges and labels; `distinct_in_windows` counts in a
  dict where the original builds sets). They assume hash agrees with `==` (for
  `duplicate`, on the cells of list rows too), `==` is
  reflexive for non-NaN values, transitive (an equivalence relation: `interleave`
  groups labels by it) and free of side effects.
- **Float equality of `tridiagonal_solve` past the model.** `tri_thomas` performs
  the dense form's float operations in the same order: TLA+ checks this on
  operation terms for n ≤ 4, assuming `x * 0 = 0`, `x - 0 = x` and `0 / p = 0`
  for finite values, and the tests compare bit for bit. A zero may come out
  `-0.0` where the dense form gives `0.0` (equal under `==`).
- **Float equality of `banded_solve` past the model.** `band_elimination` performs
  the dense form's float operations on the band in the same order: TLA+ checks
  this on operation terms for n ≤ 4 and every zero pattern, under the same
  assumptions, and the tests compare bit for bit from 16 rows.
- **Spec cases and large inputs.** In every non-decoy library impl, the spec's
  cases run every line that the spec's worst-case inputs of size 64, 256 and 1024
  run (`tests/test_spec_coverage.py`; `tools/tree_pipeline/coverage.py` lists the
  lines no case runs, mostly fallbacks for other input types). Gates above those
  sizes, such as Strassen's 256 rows, are listed below.
- **`matmul_kronecker`'s packing against the spec.** The specification's cases stop
  below 10 rows, plus random 16- and 17-row pairs and one 16-row pair of 2^130
  entries (the wide branch); the packing starts at 16. TLA+ checks it on 2 x 2 matrices, Lean
  proves the slot decoding for every slot width and `Int` row (given the width
  bound, which TLA+ checks), and the tests compare it with the oracle at 16 to 64
  rows and with `matmul_zip` at 512; the spec verifier itself never reaches it.
- **`matmul_strassen`'s recursion against the spec.** The specification's cases stop
  below 10 rows; the recursion starts at 256. Its table is proved (Brent
  equations: `tensor.py`, TLA+, Lean for every `Int`), one level is model-checked
  on 2 x 2 matrices, and the tests compare it with `matmul_zip` at 256 to 512
  rows; the spec verifier itself never reaches it.
- **Growth in the matrix dimension.** The slow sides of `determinant`,
  `linear_solve` and `travelling_salesman` are factorial, so their worst-case input of size n has
  dimension about log2 n: the measured growth is in n, not in the dimension.
- **Fragment equivalence.** A fragment matches a specification on the test set;
  the enclosing function is compared with its rewrite only on the input model.
  Output variables are found by name, so aliasing (`b = a; b.append(x)`) and
  side effects outside the run are not seen.
- **List membership and prefix sums rewrites.** Rest on a syntactic check that nothing changes the
  list and on the run-time int guard; tested and fuzzed, with no formal model.
  Another thread changing the list during the loop is not seen.
- **Argument mutation.** Specs compare return values only. `drain_iter`
  consumes the queue like `pop(0)` does, also when an addition raises, but
  not atomically: concurrent callers on one queue need their own lock. `remove_all`
  returns a new list: a caller relying on `while x in a: a.remove(x)` emptying
  `a` itself loses that.
- **`--prove` on operators outside the supported subset.** The symbolic prover
  walks `+`, `-`, `*`, comparisons, `abs`, and (for a *concrete* non-negative
  shift amount) `<<` and `>>`, which lower to multiplication and floor
  division. Anything else that needs a concrete value (`//`, `%`, `/`,
  `**`, `&`, `|`, `^`, `~`, hashing into a set/dict, indexing with a value,
  `str()`, float arithmetic, `1 << n` with a symbolic `n`) stops the proof as
  `unsupported` instead of guessing.
  A raise seen symbolically is re-run on a concrete input of its path: one
  Python does not make there (`Fraction(x)`, `x.bit_length()`) is `unsupported`
  too, never an equal behaviour; so is a difference absent on the concrete input.

## Formal models

`formal/` contains TLA+ models of the linear replacements (with their decoys)
and of quadfix's own machinery (the CEGIS loop, the cache, the call-graph walk),
for the TLC model checker, and Lean 4 proofs that `nearest_stack`,
`dup_guarded`, `nge_stack`, `pmax_running` and `majority_boyer` match their
specifications on all integer inputs (`Int`; `nge_stack` in index form), and that
`matmul_strassen`'s rank-7 table multiplies 2 x 2 integer matrices and
`matmul_kronecker` reads every cell back from its packed row. It also proves the
amortized bound of `nearest_stack` and that CEGIS returns exactly the correct
candidates. See [`formal/README.md`](formal/README.md). TLC passes every model
and reports a violation for every decoy; `lake build` checks every proof.

## Tests

```bash
python3 -m pytest -q --timeout=60 tests     # needs pytest-timeout for the flag
                                            # test_prove.py is skipped without z3
```

## Repository layout

```
src/quadfix/        the tool, split by concern
  common.py         shared utilities
  specs.py          SAIR: oracles and specifications
  library.py        loads library.toml
  library.toml      reference implementations (slow, fast, decoy)
  mechanisms.py     rewrite-mechanism metadata (spec -> fix family, pattern affinity)
  air.py            AIR: tree-sitter structure and mutation
  growth.py         cost growth
  cegis.py          sketch synthesis
  views.py          methods without self, items[i].price as a list of prices
  inputs.py         guessed growth inputs for functions that do not take a list of ints
  adapters.py       known specs under another parameter order or result format
  oracle.py         the analysed function as CEGIS oracle, for code no spec matches
  signatures.py     behavioural signatures
  similarity.py     tree similarity to the library impls, for probe order (index: similarity.json)
  targets.py        target loading and parsing
  fragments.py      statement runs inside a function (partial matches)
  effects.py        what a function does besides returning (print, a changed global)
  mechanical.py     mechanical pattern rewrites (counting while, list-as-queue, list membership, prefix sums)
  sarif.py          SARIF 2.1.0 export of the report
  tensor.py         bilinear maps as tensors: Brent check, Z3 synthesis of low-rank decompositions
  config.py         [tool.quadfix] defaults from pyproject.toml
  analysis.py       analysis, rewrite, report
  proof.py          Z3 bounded equivalence proofs
  demo.py           the laboratory experiment
  cli.py            argparse entry point
  paths.py          file/glob expansion for the FILE arguments
  acl.py            compatibility facade
tools/tree_pipeline/  static tree analysis of library impls (tools/tree_pipeline/README.md)
tools/cegis_bench.py  CEGIS synthesis benchmark (coverage per spec, sketch, mechanism)
tools/library_ablation.py  what is still detected with every library impl removed, with and without specs (~3 min; `--specs a,b`)
tools/similarity_index.py  rewrite `similarity.json` after editing `library.toml`
tools/sketcher.py  draft a Sketch from a library impl: operators and small literals become holes; reports the specs it solves (`--emit` prints the template)
tools/tla_coverage.py  which library problems have a TLA+ model (`[FILTER]`)
tools/fuzz.py, tools/fuzzkit/  robustness fuzzer: `python tools/fuzz.py [analyze paths mutate] [--seed N] [--replay FILE]`
tools/lint_ratchet.sh  mypy/lizard against .github/*-baseline.txt (CI, pre-commit)
tools/scan_use_before_def.py  import-time loads of names bound later (CI)
samples/sample.py   quadratic functions under unrelated names + everyday code
samples/broken.py   a file with a syntax error
samples/sentinel.py a bug that tests miss and --prove catches
samples/tchoukaillon.py, samples/tchoukaillon_fixed.py  the Tchoukaillon problem, before/after
tests/              pytest suite (--prove tests need z3-solver)
requirements-smt.txt  optional z3-solver dependency
formal/tla/         TLA+ models (TLC)
formal/lean/        Lean 4 proofs (lake build)
prototypes/         the original prototypes, verbatim
```

## History

The first commit holds the prototypes from the design conversation that
started this project, exactly as written. Running them showed defects that
`quadfix` fixes:

- **CEGIS v0.2 accepted the wrong candidate.** It checked a `"counterexample"`
  key the search never set, so it accepted the strict-pop candidate and then
  failed its own exhaustive check.
- **The AIR extractor crashed on the first assignment.** It passed a list to
  `ast.walk`.
- **The discovery engine labelled unrelated code as sliding-window maximum.** It
  matched nearest-smaller and even bubble sort.
- **ACL v0.1 skipped its own experiment.** It defined its oracles and its
  mutation operator but never called them.
- **The pairwise-duplicate rewrite changed behaviour.** `len(set(a)) != len(a)`
  disagrees with the nested loop on a shared NaN and raises on unhashable
  elements.
- **Some reported histogram counts could not be reproduced** (1,990 and 19,900
  comparisons) on any input shape.
