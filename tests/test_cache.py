"""--cache: results by function hash, kept in .cache/quadfix/cache.pkl."""

from __future__ import annotations

import argparse
import json
import pickle
import threading

import pytest

import quadfix.acl as acl
from quadfix import analysis, cache
from quadfix import proof as proof_module

SQUARE = "def square(a):\n    return [x * x for x in a]\n"
QUADRATIC = "def f(a):\n    for x in a:\n        for y in a:\n            print(x, y)\n"
LINEAR = "def f(a):\n    return sum(a)\n"


@pytest.fixture(autouse=True)
def _fresh_cache():
    """No test sees another's cache (the store is process-global)."""
    cache.disable_cache()
    yield
    cache.disable_cache()


def _load(src: str, tag: str = "f"):
    return acl.load(src, f"test:{tag}")


def _lib(name: str):
    src = next(s for n, _spec, _d, s in acl.LIBRARY_SOURCES if n == name)
    return acl.load(src, f"test:{name}")


def _boom(*_args, **_kwargs):
    raise AssertionError("recomputed instead of using the cache")


def _opts(**kw):
    return argparse.Namespace(
        **dict(
            function=None,
            run=False,
            rewrite=None,
            input_gen=None,
            sizes=[20, 40],
            time_sizes=[50, 100],
            budget=100_000,
            **kw,
        )
    )


# ---- the function hash ------------------------------------------------------


def test_function_hash_is_stable_for_equal_functions():
    assert cache.function_hash(_load(SQUARE)) == cache.function_hash(_load(SQUARE))


def test_function_hash_tracks_the_code():
    assert cache.function_hash(_load(SQUARE)) != cache.function_hash(
        _load("def square(a):\n    return [x + x for x in a]\n")
    )


def test_function_hash_tracks_global_values():
    def scaled(scale):
        scope = {"SCALE": scale}
        exec("def f(a):\n    return [x * SCALE for x in a]\n", scope)  # noqa: S102
        return scope["f"]

    # equal values hash equal (a hit) ...
    assert cache.function_hash(scaled(2)) == cache.function_hash(scaled(2))
    # ... different values do not (no wrong hit)
    assert cache.function_hash(scaled(2)) != cache.function_hash(scaled(3))


def test_adversarial_global_mutated_in_place_changes_the_hash():
    # the digest is of the content, not the object's identity
    scope = {"TABLE": [1, 2]}
    exec("def f(a):\n    return TABLE[a]\n", scope)  # noqa: S102
    first = cache.function_hash(scope["f"])
    scope["TABLE"].append(3)
    assert cache.function_hash(scope["f"]) != first


def test_adversarial_cyclic_globals_terminate():
    scope: dict = {}
    exec("def f(a):\n    return GLOBAL_F(a)\n", scope)  # noqa: S102
    scope["GLOBAL_F"] = scope["f"]
    assert cache.function_hash(scope["f"])


def test_falsification_global_edit_in_the_file_changes_the_key(tmp_path):
    # end to end through load_target: editing a constant the function reads
    # is a new key, so the stale entry can never answer for it
    path = tmp_path / "prog.py"

    def key():
        src = path.read_text()
        namespace = acl.load_target(str(path), src)
        return cache.function_hash(namespace["f"])

    path.write_text("LIMIT = 3\ndef f(a):\n    return [x for x in a if x < LIMIT]\n")
    first = key()
    path.write_text("LIMIT = 4\ndef f(a):\n    return [x for x in a if x < LIMIT]\n")
    assert key() != first


# ---- the store --------------------------------------------------------------


def test_entries_persist_across_sessions(tmp_path):
    path = str(tmp_path / "cache.pkl")
    cache.enable_cache(path)
    assert cache.cached("kind", lambda: "value", 1) == "value"
    cache.flush_cache()
    cache.disable_cache()

    cache.enable_cache(path)
    assert cache.cached("kind", lambda: pytest.fail("recomputed"), 1) == "value"


def test_key_includes_every_part(tmp_path):
    cache.enable_cache(str(tmp_path / "cache.pkl"))
    assert cache.cached("kind", lambda: "one", 1) == "one"
    assert cache.cached("kind", lambda: "two", 2) == "two"


def test_none_is_not_a_cacheable_result(tmp_path):
    cache.enable_cache(str(tmp_path / "cache.pkl"))
    calls = []

    def compute():
        calls.append(1)
        return None

    cache.cached("kind", compute, "x")
    cache.cached("kind", compute, "x")
    assert len(calls) == 2


def test_corrupt_cache_is_ignored_then_rewritten(tmp_path, capsys):
    path = tmp_path / "cache.pkl"
    path.write_bytes(b"not a pickle")
    cache.enable_cache(str(path))
    assert cache.cached("kind", lambda: 1, "x") == 1
    cache.flush_cache()
    assert pickle.loads(path.read_bytes())["entries"]
    assert "ignoring unreadable cache" in capsys.readouterr().err


def test_older_version_is_discarded(tmp_path):
    path = tmp_path / "cache.pkl"
    stale = {"version": cache.CACHE_VERSION - 1, "entries": {"kind:x": 1}}
    path.write_bytes(pickle.dumps(stale))
    cache.enable_cache(str(path))
    assert cache.active_cache().entries == {}


def test_entries_are_bounded(tmp_path, monkeypatch):
    monkeypatch.setattr(cache, "MAX_ENTRIES", 3)
    cache.enable_cache(str(tmp_path / "cache.pkl"))
    for i in range(5):
        cache.cached("kind", lambda i=i: i, i)
    entries = cache.active_cache()
    assert len(entries.entries) == 3
    assert entries.get(cache.cache_key("kind", 0)) is None  # the oldest went first
    assert entries.get(cache.cache_key("kind", 4)) == 4


def test_unpicklable_results_are_dropped_not_fatal(tmp_path):
    path = tmp_path / "cache.pkl"
    cache.enable_cache(str(path))
    lock = threading.Lock()
    cache.cached("lock", lambda: lock, "x")
    cache.cached("int", lambda: 7, "y")
    cache.flush_cache()
    cache.disable_cache()

    cache.enable_cache(str(path))
    assert cache.active_cache().get(cache.cache_key("int", "y")) == 7
    assert cache.active_cache().get(cache.cache_key("lock", "x")) is None


# ---- the decorator ----------------------------------------------------------


def test_decorator_reuses_results_across_sessions(tmp_path):
    path = str(tmp_path / "cache.pkl")
    calls = []

    @cache.cache_result()
    def double(x):
        calls.append(x)
        return 2 * x

    cache.enable_cache(path)
    assert double(3) == 6
    cache.flush_cache()
    cache.disable_cache()

    cache.enable_cache(path)
    assert double(3) == 6
    assert calls == [3]  # not called again
    assert double.__name__ == "double"  # wraps kept the metadata


def test_decorator_keys_on_every_argument(tmp_path):
    cache.enable_cache(str(tmp_path / "cache.pkl"))

    @cache.cache_result()
    def add(x, y=0):
        return x + y

    assert add(1, y=2) == 3
    assert add(1, y=3) == 4  # a different keyword argument is a different call


def test_decorator_keys_a_function_argument_by_its_hash(tmp_path):
    cache.enable_cache(str(tmp_path / "cache.pkl"))
    calls = []

    @cache.cache_result()
    def apply(fn, x):
        calls.append(fn)
        return fn(x)

    inc = lambda x: x + 1  # noqa: E731
    dec = lambda x: x - 1  # noqa: E731
    assert apply(inc, 1) == 2
    assert apply(dec, 1) == 0
    assert len(calls) == 2
    assert apply(inc, 1) == 2
    assert len(calls) == 2  # the same function argument hits


def test_decorator_editing_the_function_changes_the_key(tmp_path):
    cache.enable_cache(str(tmp_path / "cache.pkl"))

    def make(body):
        scope: dict = {}
        exec(f"def f(x):\n    return {body}\n", scope)  # noqa: S102
        return cache.cache_result()(scope["f"])

    first, second = make("x + 1"), make("x + 2")
    assert first(1) == 2
    assert second(1) == 3  # not the answer cached for the other body


def test_decorator_keep_decides_what_is_stored(tmp_path):
    cache.enable_cache(str(tmp_path / "cache.pkl"))
    calls = []

    @cache.cache_result(keep=lambda value: value > 0)
    def f(x):
        calls.append(x)
        return x

    f(1)  # kept
    f(0)  # not kept ...
    f(0)  # ... so it is recomputed
    assert calls == [1, 0, 0]


def test_adversarial_opaque_arguments_do_not_share(tmp_path):
    cache.enable_cache(str(tmp_path / "cache.pkl"))
    calls = []

    @cache.cache_result()
    def f(obj):
        calls.append(obj)
        return len(calls)

    one, two = object(), object()
    assert f(one) == 1
    assert f(one) == 1  # the same object hits
    assert f(two) == 2  # another object is never answered from one's entry


# ---- the cached stages ------------------------------------------------------


def test_identify_result_is_reused(tmp_path, monkeypatch):
    path = str(tmp_path / "cache.pkl")
    fn = _lib("nearest_scan")
    cache.enable_cache(path)
    first = acl.identify(fn, 100_000, ["backward_scan"])
    cache.flush_cache()
    cache.disable_cache()

    cache.enable_cache(path)
    monkeypatch.setattr(analysis, "_routed_candidates", _boom)
    assert acl.identify(fn, 100_000, ["backward_scan"]) == first


def test_air_is_reused(tmp_path, monkeypatch):
    path = str(tmp_path / "prog.py")
    cache.enable_cache(str(tmp_path / "cache.pkl"))
    opts = _opts()
    first = acl.analyze_program(path, QUADRATIC, opts)
    cache.flush_cache()
    cache.disable_cache()

    cache.enable_cache(str(tmp_path / "cache.pkl"))
    monkeypatch.setattr("quadfix.air.CallGraph.air", _boom)
    assert acl.analyze_program(path, QUADRATIC, opts) == first


def test_run_reuses_identification(tmp_path, monkeypatch):
    monkeypatch.chdir(tmp_path)
    prog = tmp_path / "prog.py"
    prog.write_text(LINEAR)
    argv = [str(prog), "--run", "--sizes", "20,40", "--cache"]
    assert acl.run_analyze(argv) == 0
    monkeypatch.setattr(analysis, "_routed_candidates", _boom)
    assert acl.run_analyze(argv) == 0  # every probe came from the cache


def test_cache_flag_writes_the_file_in_cwd(tmp_path, monkeypatch):
    monkeypatch.chdir(tmp_path)
    prog = tmp_path / "prog.py"
    prog.write_text(LINEAR)
    assert acl.run_analyze([str(prog), "--cache"]) == 0
    path = tmp_path / ".cache" / "quadfix" / "cache.pkl"
    assert pickle.loads(path.read_bytes())["entries"]


def test_without_the_flag_nothing_is_written(tmp_path, monkeypatch):
    monkeypatch.chdir(tmp_path)
    prog = tmp_path / "prog.py"
    prog.write_text(LINEAR)
    assert acl.run_analyze([str(prog)]) == 0
    assert not (tmp_path / ".cache").exists()


# ---- proofs -----------------------------------------------------------------


def test_prove_result_is_reused(tmp_path, monkeypatch):
    pytest.importorskip("z3")
    path = str(tmp_path / "cache.pkl")
    f = _load("def f(a):\n    return len(a)\n", "f")
    g = _load("def g(a):\n    return len(a)\n", "g")
    cache.enable_cache(path)
    first = proof_module.prove_equivalent(f, g, acl.ProofDomain(), 3)
    assert first.status == "proved"
    cache.flush_cache()
    cache.disable_cache()

    cache.enable_cache(path)
    monkeypatch.setattr(proof_module, "_prove_lists", _boom)
    assert proof_module.prove_equivalent(f, g, acl.ProofDomain(), 3).status == "proved"
    # the length bound is part of the key: a wider proof is computed
    with pytest.raises(AssertionError):
        proof_module.prove_equivalent(f, g, acl.ProofDomain(), 4)


def test_timeout_is_not_cached(tmp_path, monkeypatch):
    pytest.importorskip("z3")
    cache.enable_cache(str(tmp_path / "cache.pkl"))
    f = _load("def f(a):\n    return len(a)\n", "f")
    g = _load("def g(a):\n    return len(a)\n", "g")
    calls = []

    def fake_prove(_f, _g, _domain, max_n, _deadline, proof):
        calls.append(max_n)
        proof.status = "timeout"

    monkeypatch.setattr(proof_module, "_prove_lists", fake_prove)
    assert proof_module.prove_equivalent(f, g, acl.ProofDomain(), 2).status == "timeout"
    assert proof_module.prove_equivalent(f, g, acl.ProofDomain(), 2).status == "timeout"
    assert len(calls) == 2  # the clock-dependent result was recomputed


def test_prove_cli_with_cache(tmp_path, monkeypatch):
    pytest.importorskip("z3")
    monkeypatch.chdir(tmp_path)
    path = tmp_path / "mod.py"
    path.write_text("def f(a):\n    return len(a)\n\ndef g(a):\n    return len(a)\n")
    assert acl.run_prove([str(path), "f", "g", "-n", "2", "--cache"]) == 0
    assert (tmp_path / ".cache" / "quadfix" / "cache.pkl").exists()


def test_regression_cached_run_reports_the_same_results(tmp_path, monkeypatch, capsys):
    # A warm run equals the cold one. The wall clock is the only thing the
    # cache never reuses, so it is frozen here: everything else must be
    # byte-identical, or the cache changed a result.
    monkeypatch.chdir(tmp_path)
    prog = tmp_path / "prog.py"
    prog.write_text(
        "def missing(a):\n"
        "    for x in range(len(a) + 1):\n"
        "        if x not in a:\n"
        "            return x\n"
    )
    frozen = dict(sizes=[], costs=[], seconds=[], slope=None, label="frozen")
    monkeypatch.setattr(analysis, "time_growth", lambda *_a, **_k: dict(frozen))
    monkeypatch.setattr(
        analysis, "time_growths", lambda fns, *_a, **_k: [dict(frozen) for _ in fns]
    )

    def report():
        assert acl.run_analyze([str(prog), "--run", "--cache", "--sizes", "20,40", "--json"]) == 0
        return json.loads(capsys.readouterr().out)

    cold = report()
    monkeypatch.setattr(analysis, "_REPLACEMENTS", {})  # the warm run reloads it too
    # the warm run must be served by the cache: a recomputed AIR or probe raises
    monkeypatch.setattr(analysis, "_routed_candidates", _boom)
    monkeypatch.setattr("quadfix.air.CallGraph.air", _boom)
    warm = report()
    assert cold == warm
    # control: the timing path did run (the frozen label is in the report)
    assert "frozen" in set(_labels(cold))


def _labels(value):
    """Every dict's `label` value in a nested report."""
    if isinstance(value, dict):
        for key, item in value.items():
            if key == "label":
                yield item
            yield from _labels(item)
    elif isinstance(value, list):
        for item in value:
            yield from _labels(item)
