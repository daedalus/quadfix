"""Direct unit tests for quadfix core functions (growth, cegis, mutation, serialization)."""

from __future__ import annotations

import random

import quadfix.acl as acl


def test_copy_args_does_not_mutate_inputs():
    a = [1, 2, 3]
    args = (a, 5)
    copied = acl.copy_args(args)
    assert copied[0] == [1, 2, 3]
    copied[0].append(99)
    assert a == [1, 2, 3]


def test_regression_copy_args_nested_rows():
    # an in-place matrix routine (Floyd-Warshall) writes through the shared rows of a shallow copy
    rows = [[1, 2], [3, 4]]
    copied = acl.copy_args((rows, 5))
    copied[0][0][0] = 99
    copied[0][1].append(7)
    assert rows == [[1, 2], [3, 4]]
    assert copied[1] == 5


def test_copy_args_keeps_mixed_and_empty_lists():
    assert acl.copy_args(([], [[]], ["ab", "c"], (1, 2))) == ([], [[]], ["ab", "c"], (1, 2))


def test_copy_args_skips_only_plain_values():
    # adversarial: only exact plain types are kept as they are. A list subclass is
    # still copied (to a list), an int subclass is the same object, and depth 5 is shared
    class Rows(list):
        pass

    class Offset(int):
        pass

    rows, offset, deep = Rows([1]), Offset(3), [[[[[[1]]]]]]
    got_rows, got_offset, got_deep = acl.copy_args((rows, [offset], deep))
    assert got_rows == [1] and type(got_rows) is list and got_rows is not rows
    assert got_offset[0] is offset
    assert got_deep[0][0][0][0] is not deep[0][0][0][0]
    assert got_deep[0][0][0][0][0] is deep[0][0][0][0][0]


def test_run_safe_returns_value():
    def f(x):
        return x * 2

    assert acl.run_safe(f, (21,)) == ("ok", 42)


def test_run_safe_captures_exception_type():
    def f(x):
        raise ValueError("boom")

    assert acl.run_safe(f, (1,)) == ("raise", "ValueError")


def test_arity():
    def f(a, b, c=3):
        return a + b + c

    assert acl.arity(f) == 3


def test_load_compiles_single_function():
    src = "def g(x):\n    return x + 1\n"
    fn = acl.load(src, "unit")
    assert fn(41) == 42


def test_load_rejects_zero_functions():
    import pytest

    with pytest.raises(ValueError):
        acl.load("x = 5\n", "empty")


def test_lists_enumerates_alphabet():
    result = list(acl.lists((0, 1), 0, 2))
    assert [0] in result
    assert [1, 1] in result
    assert len(result) == 1 + 2 + 4  # lengths 0, 1, 2


def test_short_hash_deterministic():
    assert acl.short_hash("hello") == acl.short_hash("hello")
    assert len(acl.short_hash("hello")) == 12


def test_shapes_returns_five_shapes():
    rng = random.Random(0)
    shapes = acl.shapes(5, rng)
    assert len(shapes) == 5
    assert shapes[0] == [0, 1, 2, 3, 4]
    assert shapes[1] == [5, 4, 3, 2, 1]


def test_fit_slope_linear_and_quadratic():
    ns = [10, 100, 1000]
    linear = [10, 100, 1000]
    slope = acl.fit_slope(ns, [float(c) for c in linear])
    assert abs(slope - 1.0) < 0.1


def test_growth_label():
    assert acl.growth_label(0.1) == "~1"
    assert acl.growth_label(1.0) == "~n"
    assert acl.growth_label(1.4) == "between n and n^2"
    assert acl.growth_label(2.0) == "~n^2"


def test_bound_rank():
    assert acl.bound_rank("O(1)")[0] == 0
    assert acl.bound_rank("O(n)")[0] == 1
    assert acl.bound_rank("O(n^2)")[0] == 2
    assert acl.bound_rank("O(n log n)")[1] is True


def test_degree():
    assert acl.degree("O(n)") == 1
    assert acl.degree("O(n^2)") == 2
    assert acl.degree("~n") == 1
    assert acl.degree("~n^2") == 2


def test_measure_growth_linear_library():
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == "nearest_stack")
    fn = acl.load(src, "measure")
    spec = acl.SPECS["nearest"]
    g = acl.measure_growth(fn, spec, [20, 40, 80])
    assert g.slope is not None
    assert g.label in ("~1", "~n")


def test_raw_and_normalized_hash():
    src = "def f(a):\n    return a\n"
    assert acl.raw_hash(src) == acl.raw_hash(src)
    assert acl.normalized_hash(src) == acl.normalized_hash(src)


def test_mutate_preserves_normalized_hash():
    src = "def f(a):\n    x = a[0]\n    return x\n"
    rng = random.Random(42)
    mutated = acl.mutate(src, rng)
    assert acl.normalized_hash(mutated) == acl.normalized_hash(src)


def test_regression_mutate_keeps_nested_defs_distinct():
    # every nested def was renamed to the outer function's new name: the last
    # one shadowed the others (matmul_strassen_sign_decoy recursed forever)
    src = (
        "def f(a):\n"
        "    def double(x):\n"
        "        return 2 * x\n"
        "\n"
        "    def inc(x):\n"
        "        return x + 1\n"
        "\n"
        "    return inc(double(a))\n"
    )
    for seed in range(8):
        mutated = acl.mutate(src, random.Random(seed))
        assert acl.load(mutated, "m")(3) == 7, mutated
        assert acl.normalized_hash(mutated) == acl.normalized_hash(src)


def test_mutate_keeps_a_nested_def_named_like_the_outer():
    # an inner def may reuse the outer name: calls inside resolve to the inner one
    src = "def f(a):\n    def f(x):\n        return x + 1\n\n    return f(a)\n"
    assert acl.load(acl.mutate(src, random.Random(0)), "m")(3) == 4


def test_extract_air_basic():
    src = "def f(a):\n    for x in a:\n        pass\n    return a\n"
    air = acl.extract_air(src)
    assert air.function == "f"
    assert air.naive_bound == "O(n)"


def test_cegis_nearest():
    result = acl.cegis(acl.SPECS["nearest"], acl.SKETCHES)
    assert len(result.solutions) >= 1
    assert all(s.holes["pop"] == ">=" for s in result.solutions)


def test_spec_verify_finds_decoy():
    spec = acl.SPECS["nearest"]
    src = next(s for n, sp, d, s in acl.LIBRARY_SOURCES if n == "nearest_leq_decoy")
    fn = acl.load(src, "decoy")
    cex, _checked = spec.verify(fn)
    assert cex is not None


def test_spec_verify_accepts_correct():
    spec = acl.SPECS["nearest"]
    src = next(s for n, sp, d, s in acl.LIBRARY_SOURCES if n == "nearest_stack")
    fn = acl.load(src, "correct")
    cex, checked = spec.verify(fn)
    assert cex is None
    assert checked > 0


def test_behaviour_signature_deterministic():
    src = "def f(a):\n    return len(a)\n"
    fn = acl.load(src, "sig")
    sig1 = acl.behaviour_signature(fn)
    sig2 = acl.behaviour_signature(fn)
    assert sig1 == sig2


def test_proof_domain_defaults():
    d = acl.ProofDomain()
    assert d.with_k is False
    assert d.nonneg is False


def test_growth_dataclass_label():
    g = acl.Growth(costs=[1, 2, 3], slope=1.0)
    assert g.label == "~n"


def test_counterexample_str():
    cex = acl.Counterexample(args=([1, 2],), expected=[0, -1], actual=("ok", [9]))
    assert "expected" in str(cex)
    assert "got" in str(cex)


def test_regression_copy_args_copies_nested_trees_and_dicts():
    # tree-shaped cases are lists of lists of lists: a shallow copy shares the leaves
    tree = [[[1, 2]]]
    args = (tree, {"k": [1]}, ([0, [1, 2]],))
    copied = acl.copy_args(args)
    copied[0][0][0].append(99)
    copied[1]["k"].append(99)
    copied[2][0][1].append(99)
    assert tree == [[[1, 2]]]
    assert args[1] == {"k": [1]}
    assert args[2] == ([0, [1, 2]],)


def test_regression_ensure_imports_ignores_function_local_imports():
    src = "def f(a):\n    import heapq\n    return heapq.heappush(a, 1)\n"
    out = acl.ensure_imports(src, {"heapq": "import heapq"})
    assert out.startswith("import heapq\n")


def test_regression_ensure_imports_sees_module_level_imports():
    src = "import heapq\n\ndef f(a):\n    return heapq.heappush(a, 1)\n"
    assert acl.ensure_imports(src, {"heapq": "import heapq"}) == src


def test_regression_behaviour_signature_handles_any_arity():
    # PROBES has keys 1..4 only; arity 0 or 5 used to raise KeyError
    assert acl.behaviour_signature(lambda: 1)
    assert acl.behaviour_signature(lambda a, b, c, d, e: 1)
