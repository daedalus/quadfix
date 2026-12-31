"""Tests for --prove: bounded equivalence proofs with Z3 (pytest -q --timeout=15)."""

import argparse
import ctypes
import subprocess
import sys
import textwrap
from pathlib import Path

import pytest

pytest.importorskip("z3")

import quadfix.acl as acl
import quadfix.proof as proof_module

ROOT = Path(__file__).resolve().parents[1]

PLAIN = acl.ProofDomain()


def lib(name):
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)
    return acl.load(src.strip("\n") + "\n", f"test:{name}")


def define(src):
    namespace = {}
    exec(textwrap.dedent(src), namespace)
    return namespace


def opts(**kw):
    base = dict(
        function=None,
        run=True,
        rewrite=None,
        input_gen=None,
        sizes=[50, 100, 200],
        time_sizes=[500, 1000, 2000, 4000],
        budget=3_000_000,
        prove=3,
        prove_timeout=10.0,
    )
    base.update(kw)
    return argparse.Namespace(**base)


def test_proves_library_replacements():
    assert (
        acl.prove_equivalent(lib("nearest_scan"), lib("nearest_stack"), PLAIN, 5).status == "proved"
    )
    window = acl.prove_equivalent(
        lib("window_scan"), lib("window_deque"), acl.ProofDomain(with_k=True), 4
    )
    assert window.status == "proved" and window.proved_up_to == 4
    hist = acl.prove_equivalent(
        lib("hist_intervals"), lib("hist_stack"), acl.ProofDomain(nonneg=True), 3
    )
    assert hist.status == "proved"


def test_smallest_counterexample_for_decoys():
    p = acl.prove_equivalent(lib("nearest_scan"), lib("nearest_leq_decoy"), PLAIN, 5)
    assert p.status == "counterexample" and p.counterexample == [[0, 0]]
    assert p.outputs == (("ok", [-1, -1]), ("ok", [-1, 0]))
    p = acl.prove_equivalent(
        lib("hist_intervals"), lib("hist_width_decoy"), acl.ProofDomain(nonneg=True), 4
    )
    assert p.status == "counterexample" and len(p.counterexample[0]) == 1


def test_finds_bug_that_testing_misses():
    ns = define("""
        def peak(a, k):
            out = []
            for i in range(len(a) - k + 1):
                best = -1000
                for j in range(i, i + k):
                    if a[j] > best:
                        best = a[j]
                out.append(best)
            return out
    """)
    cex, _checked = acl.SPECS["window"].verify(ns["peak"])
    assert cex is None  # tests cannot see it
    p = acl.prove_equivalent(lib("window_scan"), ns["peak"], acl.ProofDomain(with_k=True), 3)
    assert p.status == "counterexample"
    values, k = p.counterexample
    assert min(values) < -1000 and k >= 1


def test_hashing_is_reported_unsupported_not_proved():
    p = acl.prove_equivalent(lib("dup_pairs"), lib("dup_guarded"), PLAIN, 3)
    assert p.status == "unsupported" and "hashing" in p.reason


def test_exceptions_are_behaviour_and_infinity_is_supported():
    ns = define("""
        def low(a):
            m = float("inf")
            for x in a:
                m = min(m, x)
            return m if a else None
        def low2(a):
            return min(a) if a else None
        def strict(a):
            if any(x < 0 for x in a):
                raise ValueError("negative")
            return len(a)
        def lenient(a):
            return len(a)
    """)
    assert acl.prove_equivalent(ns["low"], ns["low2"], PLAIN, 4).status == "proved"
    p = acl.prove_equivalent(ns["strict"], ns["lenient"], PLAIN, 3)
    assert p.status == "counterexample"
    assert p.outputs[0] == ("raise", "ValueError")
    assert (
        acl.prove_equivalent(ns["strict"], ns["lenient"], acl.ProofDomain(nonneg=True), 3).status
        == "proved"
    )


def test_timeout_reports_partial_progress():
    p = acl.prove_equivalent(
        lib("hist_intervals"), lib("hist_stack"), acl.ProofDomain(nonneg=True), 9, timeout=1.0
    )
    assert p.status in ("partial", "timeout")
    assert p.proved_up_to < 9


def test_analyze_proves_original_against_replacement():
    sample = ROOT / "samples" / "sample.py"
    report = acl.analyze_program(str(sample), sample.read_text(), opts(function=["previous_lower"]))
    proof = report["functions"][0]["dynamic"]["proof"]
    assert proof["status"] == "proved" and proof["proved_up_to"] == 3


def test_rewrite_withheld_when_proof_fails(tmp_path):
    sentinel = ROOT / "samples" / "sentinel.py"
    out = tmp_path / "out.py"
    report = acl.analyze_program(str(sentinel), sentinel.read_text(), opts(rewrite=str(out)))
    (r,) = report["rewrites"]
    assert r["proof"]["status"] == "counterexample"
    assert not r["verified"] and not r["applied"]
    assert out.read_text() == sentinel.read_text()  # original kept


def test_rewrite_proved_end_to_end(tmp_path):
    sample = ROOT / "samples" / "sample.py"
    out = tmp_path / "fast.py"
    report = acl.analyze_program(
        str(sample),
        sample.read_text(),
        opts(rewrite=str(out), function=["previous_lower", "rolling_peak"]),
    )
    statuses = {r["function"]: r["proof"]["status"] for r in report["rewrites"]}
    assert statuses == {"previous_lower": "proved", "rolling_peak": "proved"}
    assert all(r["applied"] for r in report["rewrites"])


def test_prove_subcommand_exit_codes():
    proto = str(ROOT / "prototypes" / "02_monotonic_frontiers.py")
    run = lambda *a: subprocess.run(
        [sys.executable, "-m", "quadfix", "prove", *a],
        capture_output=True,
        text=True,
        timeout=60,
    )
    ok = run(proto, "nearest_smaller", "nearest_smaller_brute", "-n", "4")
    assert ok.returncode == 0 and "EQUIVALENT" in ok.stdout
    bad = run(proto, "largest_rectangle", "largest_rectangle_brute", "-n", "2")
    assert bad.returncode == 1 and "raises ValueError" in bad.stdout
    usage = run(proto, "nearest_smaller", "sliding_max_brute")
    assert usage.returncode == 2


def test_regression_isinstance_guard_takes_fast_path_under_proof():
    # A bug only on the int path: a proof that ran the fallback would say "proved".
    ns = define("""
        def buggy(a, k):
            if not all(isinstance(x, int) for x in a):
                return [sum(a[i : i + k]) for i in range(len(a) - k + 1)]
            return [sum(a[i : i + k]) + 1 for i in range(len(a) - k + 1)]
    """)
    control = acl.prove_equivalent(
        lib("wsum_slices"), lib("wsum_slices"), acl.ProofDomain(with_k=True), 3
    )
    assert control.status == "proved"
    p = acl.prove_equivalent(lib("wsum_slices"), ns["buggy"], acl.ProofDomain(with_k=True), 3)
    assert p.status == "counterexample"


def test_proves_new_replacements_or_reports_unsupported():
    window = acl.SPECS["window_sum"].proof_domain
    assert acl.prove_equivalent(lib("wsum_slices"), lib("wsum_running"), window, 4).status == (
        "proved"
    )
    assert acl.prove_equivalent(lib("drain_pop0"), lib("drain_iter"), PLAIN, 4).status == "proved"
    p = acl.prove_equivalent(lib("wsum_slices"), lib("wsum_offbyone_decoy"), window, 4)
    assert p.status == "counterexample"
    for slow, fast in [
        ("two_sum_pairs", "two_sum_guarded"),
        ("unique_scan", "unique_guarded"),
        ("interleave_arcs", "interleave_stack"),
    ]:
        spec = next(s for n, s, _d, _src in acl.LIBRARY_SOURCES if n == slow)
        p = acl.prove_equivalent(lib(slow), lib(fast), acl.SPECS[spec].proof_domain, 3)
        assert p.status == "unsupported" and "hashing" in p.reason, (slow, p.summary())


def test_regression_two_sum_proof_covers_any_target():
    # the second argument is a target, not a window size: a difference at
    # t = 100 (outside 1..n+1) must be found
    domain = acl.SPECS["two_sum"].proof_domain
    slow = lib("two_sum_pairs")

    def odd(a, t):
        return None if t == 100 else slow(a, t)

    assert acl.prove_equivalent(slow, slow, domain, 3).status == "proved"  # control
    p = acl.prove_equivalent(slow, odd, domain, 3)
    assert p.status == "counterexample" and p.counterexample[1] == 100


def test_proves_over_one_symbolic_integer():
    # with_int: one symbolic integer argument, no list lengths to enumerate
    domain = acl.ProofDomain(with_int=True)
    ns = define("""
        def succ(n):
            return n + 1
        def succ_flipped(n):
            return 1 + n
        def next_(n):
            return n + 2
    """)
    p = acl.prove_equivalent(ns["succ"], ns["succ_flipped"], domain, 5)
    assert p.status == "proved" and "every integer" in p.summary()
    p = acl.prove_equivalent(ns["succ"], ns["next_"], domain, 5)
    assert p.status == "counterexample" and p.counterexample == [0]


def test_tri_pairs_proof_reports_unsupported_not_vacuous():
    # range(n) and // need concrete values: the int domain must say
    # "not provable here", never a vacuous equivalence over list inputs
    domain = acl.SPECS["tri_pairs"].proof_domain
    assert domain.with_int
    p = acl.prove_equivalent(lib("tri_pairs_scan"), lib("tri_pairs_closed"), domain, 5)
    assert p.status == "unsupported"


def test_comparison_sort_proof_is_not_vacuous():
    # the list domain fills the one argument: a decoy gets a counterexample,
    # hashing (set) is an honest unsupported, two real sorts are proved equal
    domain = acl.SPECS["comparison_sort"].proof_domain
    merge, tail = lib("cmpsort_merge"), lib("cmpsort_merge_tail_decoy")
    assert acl.prove_equivalent(merge, tail, domain, 4, timeout=10).status == "counterexample"
    gnome, dedup = lib("cmpsort_gnome"), lib("cmpsort_set_decoy")
    assert acl.prove_equivalent(gnome, dedup, domain, 4, timeout=10).status == "unsupported"
    shift = lib("cmpsort_shift")
    assert acl.prove_equivalent(gnome, shift, domain, 4, timeout=10).status == "proved"


def test_sort_by_key_proof_reports_unsupported_not_vacuous():
    # (rows of dicts, key) fills no integer-list domain: both sides would raise
    # the same TypeError, a vacuous equivalence that hides the decoys
    domain = acl.SPECS["sort_by_key"].proof_domain
    assert domain.nested
    p = acl.prove_equivalent(lib("sbk_merge"), lib("sbk_merge_tie_decoy"), domain, 4)
    assert p.status == "unsupported"


def test_ncr_proof_reports_unsupported_not_vacuous():
    # (n, r) fills no integer-list or single-integer domain: both sides would
    # raise the same TypeError, a vacuous equivalence that hides the decoys
    domain = acl.SPECS["ncr"].proof_domain
    assert domain.nested
    p = acl.prove_equivalent(lib("ncr_factorial"), lib("ncr_early_div_decoy"), domain, 5)
    assert p.status == "unsupported"


def test_factorial_proof_reports_unsupported_not_vacuous():
    # range(2, n + 1) needs a concrete n: never a vacuous equivalence that hides the decoys
    domain = acl.SPECS["factorial"].proof_domain
    assert domain.with_int
    p = acl.prove_equivalent(lib("factorial_loop"), lib("factorial_short_range_decoy"), domain, 5)
    assert p.status == "unsupported"


def test_fibonacci_proof_reports_unsupported_not_vacuous():
    # range(n) needs a concrete n: never a vacuous equivalence that hides the decoys
    domain = acl.SPECS["fibonacci"].proof_domain
    assert domain.with_int
    p = acl.prove_equivalent(lib("fibonacci_loop"), lib("fibonacci_seeds_decoy"), domain, 5)
    assert p.status == "unsupported"


def test_min_coins_proof_reports_unsupported_not_vacuous():
    # the (coins, amount) shape has no prover domain: never a vacuous equivalence
    domain = acl.SPECS["min_coins"].proof_domain
    assert domain.nested
    p = acl.prove_equivalent(lib("min_coins_dp"), lib("min_coins_greedy_decoy"), domain, 5)
    assert p.status == "unsupported"


def test_missing_number_proof_finds_the_decoy_counterexample():
    # the domain fills the arity (one integer list): the prover reaches both
    # functions and reports the decoy's counterexample, never a vacuous proof
    domain = acl.SPECS["missing_number"].proof_domain
    p = acl.prove_equivalent(
        lib("missing_number_scan"), lib("missing_number_wrong_max_decoy"), domain, 5
    )
    assert p.status == "counterexample"
    assert p.outputs[0] != p.outputs[1]


def test_subset_sum_proof_reports_unsupported_not_vacuous():
    # a (list, target) pair is nested for the prover: never a vacuous proof
    domain = acl.SPECS["subset_sum"].proof_domain
    assert domain.nested and domain.with_target
    p = acl.prove_equivalent(lib("subset_sum_dp"), lib("subset_sum_greedy_decoy"), domain, 5)
    assert p.status == "unsupported"


def test_h_index_proof_finds_the_decoy_counterexample():
    # nonneg domain: the prover reaches both functions and reports the
    # strict scan's counterexample ([0]: sorted gives 0, strict gives 1)
    domain = acl.SPECS["h_index"].proof_domain
    p = acl.prove_equivalent(lib("h_index_sorted"), lib("h_index_strict_decoy"), domain, 5)
    assert p.status == "counterexample"
    assert p.outputs[0] != p.outputs[1]


def test_optimal_merge_cost_proof_finds_the_decoy_counterexample():
    # nonneg domain: the prover reaches both functions and reports the
    # in-order decoy's counterexample (outputs differ), never a vacuous proof
    domain = acl.SPECS["optimal_merge_cost"].proof_domain
    p = acl.prove_equivalent(
        lib("optimal_merge_cost_heap"), lib("optimal_merge_cost_in_order_decoy"), domain, 5
    )
    assert p.status == "counterexample"
    assert p.outputs[0] != p.outputs[1]


def test_is_prime_proof_reports_unsupported_not_vacuous():
    # mod on the symbolic integer is outside the prover: never a vacuous proof
    domain = acl.SPECS["is_prime"].proof_domain
    assert domain.with_int
    p = acl.prove_equivalent(lib("is_prime_sqrt"), lib("is_prime_small_decoy"), domain, 5)
    assert p.status == "unsupported"


def test_mode_proof_reports_unsupported_not_vacuous():
    # hashing a symbolic list element is outside the prover: never a vacuous proof
    p = acl.prove_equivalent(
        lib("mode_counter"), lib("mode_median_decoy"), acl.SPECS["mode"].proof_domain, 5
    )
    assert p.status == "unsupported"


def test_search_sorted_matrix_proof_reports_unsupported_not_vacuous():
    # a matrix argument has no prover domain: never a vacuous proof
    domain = acl.SPECS["search_sorted_matrix"].proof_domain
    assert domain.nested
    p = acl.prove_equivalent(
        lib("search_sorted_matrix_staircase"),
        lib("search_sorted_matrix_flat_decoy"),
        domain,
        5,
    )
    assert p.status == "unsupported"


def test_josephus_proof_reports_unsupported_not_vacuous():
    # an (n, k) int pair has no prover domain: never a vacuous proof
    domain = acl.SPECS["josephus"].proof_domain
    assert domain.nested
    p = acl.prove_equivalent(
        lib("josephus_recurrence"), lib("josephus_off_by_one_decoy"), domain, 5
    )
    assert p.status == "unsupported"


def test_milp_proof_reports_unsupported_not_vacuous():
    # a matrix argument has no prover domain: never a vacuous proof
    domain = acl.SPECS["milp"].proof_domain
    assert domain.nested
    p = acl.prove_equivalent(lib("milp_bnb"), lib("milp_nofixed_decoy"), domain, 5)
    assert p.status == "unsupported"


def test_sudoku_proof_reports_unsupported_not_vacuous():
    # a grid argument has no prover domain: never a vacuous proof
    domain = acl.SPECS["sudoku"].proof_domain
    assert domain.nested
    p = acl.prove_equivalent(lib("sudoku_bitmask"), lib("sudoku_nobox_decoy"), domain, 5)
    assert p.status == "unsupported"


def test_remove_digit_proof_reports_unsupported_not_vacuous():
    # str()/int() on a symbolic integer are outside the prover: never vacuous
    domain = acl.SPECS["remove_digit"].proof_domain
    p = acl.prove_equivalent(lib("remove_digit_descent"), lib("remove_digit_last_decoy"), domain, 5)
    assert p.status == "unsupported"


def test_largest_divisible_chain_proof_reports_unsupported_not_vacuous():
    # % on symbolic list elements is outside the prover: never a vacuous proof
    domain = acl.SPECS["largest_divisible_chain_length"].proof_domain
    p = acl.prove_equivalent(
        lib("largest_divisible_dp"), lib("largest_divisible_greedy_decoy"), domain, 5
    )
    assert p.status == "unsupported"


def test_minimum_cost_path_proof_reports_unsupported_not_vacuous():
    # a matrix argument has no prover domain: never a vacuous proof
    domain = acl.SPECS["minimum_cost_path"].proof_domain
    assert domain.nested
    p = acl.prove_equivalent(
        lib("minimum_cost_path_dp"), lib("minimum_cost_path_greedy_decoy"), domain, 5
    )
    assert p.status == "unsupported"


def test_tree_eval_proof_reports_unsupported_not_vacuous():
    # a list of tables has no prover domain: never a vacuous proof
    domain = acl.SPECS["tree_eval"].proof_domain
    assert domain.nested
    p = acl.prove_equivalent(lib("tree_eval_bottom_up"), lib("tree_eval_swapped_decoy"), domain, 5)
    assert p.status == "unsupported"


def test_clean_interpolation_sum_proof_reports_unsupported_not_vacuous():
    # a coefficient list with a modulus has no prover domain: never a vacuous proof
    domain = acl.SPECS["clean_interpolation_sum"].proof_domain
    assert domain.nested
    p = acl.prove_equivalent(
        lib("clean_interp_horner"), lib("clean_interp_nosign_decoy"), domain, 5
    )
    assert p.status == "unsupported"


def test_clean_product_roots_proof_reports_unsupported_not_vacuous():
    # two value lists with a modulus have no prover domain: never a vacuous proof
    domain = acl.SPECS["clean_product_roots"].proof_domain
    assert domain.nested
    p = acl.prove_equivalent(
        lib("clean_product_direct"), lib("clean_product_nosign_decoy"), domain, 5
    )
    assert p.status == "unsupported"


def test_three_sum_proof_reports_unsupported_not_vacuous():
    # nonneg domain fills the arity; hashing for the value set is outside the
    # prover (as for mode): an honest unsupported, never a vacuous proof
    domain = acl.SPECS["three_sum"].proof_domain
    assert domain.nonneg and not domain.nested
    p = acl.prove_equivalent(lib("three_sum_sorted"), lib("three_sum_dup_decoy"), domain, 5)
    assert p.status == "unsupported"


def test_rod_cutting_proof_reports_unsupported_not_vacuous():
    # a (prices list, n) pair is nested for the prover: never a vacuous proof
    domain = acl.SPECS["rod_cutting"].proof_domain
    assert domain.nested
    p = acl.prove_equivalent(lib("rod_cutting_dp"), lib("rod_cutting_uncut_decoy"), domain, 5)
    assert p.status == "unsupported"


def test_longest_palindromic_subsequence_proof_reports_unsupported_not_vacuous():
    # a string argument has no prover domain: never a vacuous proof
    domain = acl.SPECS["longest_palindromic_subsequence_length"].proof_domain
    assert domain.nested
    p = acl.prove_equivalent(
        lib("longest_palindromic_subsequence_dp"),
        lib("longest_palindromic_subsequence_substring_decoy"),
        domain,
        5,
    )
    assert p.status == "unsupported"


def test_partition_count_proof_reports_unsupported_not_vacuous():
    # range(n) over a symbolic integer is outside the prover: never vacuous
    domain = acl.SPECS["partition_count"].proof_domain
    assert domain.with_int
    p = acl.prove_equivalent(
        lib("partition_count_dp"), lib("partition_count_no_ones_decoy"), domain, 5
    )
    assert p.status == "unsupported"


def test_min_palindrome_cuts_proof_reports_unsupported_not_vacuous():
    # a string argument has no prover domain: never a vacuous proof
    domain = acl.SPECS["min_palindrome_cuts"].proof_domain
    assert domain.nested
    p = acl.prove_equivalent(
        lib("min_palindrome_cuts_dp"), lib("min_palindrome_cuts_split_decoy"), domain, 5
    )
    assert p.status == "unsupported"


def test_osa_distance_proof_reports_unsupported_not_vacuous():
    # a (string, string) pair has no prover domain: never a vacuous proof
    domain = acl.SPECS["osa_distance"].proof_domain
    assert domain.nested
    p = acl.prove_equivalent(lib("osa_distance_dp"), lib("osa_distance_lev_decoy"), domain, 5)
    assert p.status == "unsupported"


def test_is_isomorphic_proof_reports_unsupported_not_vacuous():
    # a (string, string) pair has no prover domain: never a vacuous proof
    domain = acl.SPECS["is_isomorphic"].proof_domain
    assert domain.nested
    p = acl.prove_equivalent(
        lib("is_isomorphic_dicts"), lib("is_isomorphic_one_way_decoy"), domain, 5
    )
    assert p.status == "unsupported"


def test_word_break_proof_reports_unsupported_not_vacuous():
    # a (string, word list) pair has no prover domain: never a vacuous proof
    domain = acl.SPECS["word_break"].proof_domain
    assert domain.nested
    p = acl.prove_equivalent(lib("word_break_dp"), lib("word_break_longest_decoy"), domain, 5)
    assert p.status == "unsupported"


def test_max_non_adjacent_sum_proof_finds_the_decoy_counterexample():
    # the domain fills the arity (one integer list): the prover reaches both
    # functions and reports the decoy's counterexample, never a vacuous proof
    domain = acl.SPECS["max_non_adjacent_sum"].proof_domain
    p = acl.prove_equivalent(
        lib("max_non_adjacent_sum_pair"),
        lib("max_non_adjacent_sum_greedy_decoy"),
        domain,
        5,
    )
    assert p.status == "counterexample"
    assert p.outputs[0] != p.outputs[1]


def test_binary_search_proof_reports_unsupported_not_vacuous():
    # sortedness is a precondition no prover domain expresses: never vacuous
    domain = acl.SPECS["binary_search"].proof_domain
    assert domain.nested
    p = acl.prove_equivalent(lib("binary_search_log"), lib("binary_search_last_decoy"), domain, 5)
    assert p.status == "unsupported"


def test_activity_selection_proof_reports_unsupported_not_vacuous():
    # a list of pairs has no prover domain: never a vacuous equivalence
    domain = acl.SPECS["activity_selection"].proof_domain
    assert domain.nested
    p = acl.prove_equivalent(
        lib("activity_selection_greedy"),
        lib("activity_selection_earliest_start_decoy"),
        domain,
        5,
    )
    assert p.status == "unsupported"


@pytest.mark.parametrize(
    "spec, good, decoy",
    [
        ("min_rotation", "min_rotation_two_pointer", "min_rotation_suffix_decoy"),
        ("suffix_array", "suffix_array_doubling", "suffix_array_cyclic_decoy"),
        ("lcp_array", "lcp_array_kasai", "lcp_array_slot_decoy"),
        ("wildcard_match", "wildcard_match_greedy", "wildcard_match_emptystar_decoy"),
        (
            "burrows_wheeler_transform",
            "bwt_doubling",
            "bwt_suffix_order_decoy",
        ),
        (
            "multi_pattern_search",
            "multi_pattern_aho",
            "multi_pattern_skip_decoy",
        ),
        (
            "assignment_max",
            "assignment_max_dp",
            "assignment_max_greedy_decoy",
        ),
        (
            "longest_common_substring",
            "lcs_substr_automaton",
            "lcs_substring_subseq_decoy",
        ),
        (
            "longest_repeating_substring",
            "longest_repeating_sa_lcp",
            "longest_repeating_nonoverlap_decoy",
        ),
        (
            "weighted_interval_scheduling",
            "weighted_interval_scheduling_dp",
            "weighted_interval_scheduling_strict_decoy",
        ),
    ],
)
def test_backlog_specs_proof_reports_unsupported_not_vacuous(spec, good, decoy):
    # strings and lists of jobs have no prover domain: never a vacuous equivalence
    domain = acl.SPECS[spec].proof_domain
    assert domain.nested
    assert acl.prove_equivalent(lib(good), lib(decoy), domain, 5).status == "unsupported"


def test_power_swap_pairs_proof_reports_unsupported_not_vacuous():
    # range(1, n + 1) needs a concrete n: never a vacuous equivalence that hides the decoys
    domain = acl.SPECS["power_swap_pairs"].proof_domain
    assert domain.with_int
    p = acl.prove_equivalent(
        lib("power_swap_pairs_rolling"), lib("power_swap_pairs_diagonal_decoy"), domain, 5
    )
    assert p.status == "unsupported"


def test_power_swap_ordered_proof_reports_unsupported_not_vacuous():
    domain = acl.SPECS["power_swap_ordered"].proof_domain
    assert domain.with_int
    p = acl.prove_equivalent(
        lib("power_swap_ordered_rolling"), lib("power_swap_ordered_once_decoy"), domain, 5
    )
    assert p.status == "unsupported"


def test_primes_upto_proof_reports_unsupported_not_vacuous():
    # range(2, n + 1) needs a concrete n: never a vacuous equivalence that hides the decoys
    domain = acl.SPECS["primes_upto"].proof_domain
    assert domain.with_int
    p = acl.prove_equivalent(lib("primes_trial"), lib("primes_mark_self_decoy"), domain, 5)
    assert p.status == "unsupported"


def test_transitive_closure_proof_reports_unsupported_not_vacuous():
    # a matrix is a list of lists: integer lists cannot reach it, so both sides would raise the
    # same TypeError, a vacuous equivalence that hides the decoys
    domain = acl.SPECS["transitive_closure"].proof_domain
    assert domain.nested
    p = acl.prove_equivalent(lib("closure_loop"), lib("closure_reflexive_decoy"), domain, 3)
    assert p.status == "unsupported"


def test_floyd_warshall_proof_reports_unsupported_not_vacuous():
    domain = acl.SPECS["floyd_warshall"].proof_domain
    assert domain.nested
    p = acl.prove_equivalent(lib("floyd_loop"), lib("floyd_k_inner_decoy"), domain, 3)
    assert p.status == "unsupported"


def test_falling_path_sum_proof_reports_unsupported_not_vacuous():
    # a matrix is a list of lists: integer lists cannot reach it, so both sides would raise the
    # same TypeError, a vacuous equivalence that hides the decoy
    domain = acl.SPECS["falling_path_sum"].proof_domain
    assert domain.nested
    p = acl.prove_equivalent(lib("falling_rows"), lib("falling_deque_decoy"), domain, 3)
    assert p.status == "unsupported"


def test_matrix_multiply_proof_reports_unsupported_not_vacuous():
    domain = acl.SPECS["matrix_multiply"].proof_domain
    assert domain.nested
    p = acl.prove_equivalent(lib("matmul_loop"), lib("matmul_short_inner_decoy"), domain, 3)
    assert p.status == "unsupported"
    p = acl.prove_equivalent(lib("matmul_loop"), lib("matmul_strassen_sign_decoy"), domain, 3)
    assert p.status == "unsupported"


def test_pascal_table_proof_reports_unsupported_not_vacuous():
    # range(n + 1) needs a concrete n: never a vacuous equivalence that hides the decoys
    domain = acl.SPECS["pascal_table"].proof_domain
    assert domain.with_int
    p = acl.prove_equivalent(lib("pascal_cells"), lib("pascal_short_decoy"), domain, 5)
    assert p.status == "unsupported"


def test_coprime_pairs_proof_reports_unsupported_not_vacuous():
    domain = acl.SPECS["coprime_pairs"].proof_domain
    assert domain.with_int
    p = acl.prove_equivalent(lib("coprime_gcd"), lib("coprime_self_decoy"), domain, 5)
    assert p.status == "unsupported"


def test_goldbach_pairs_proof_reports_unsupported_not_vacuous():
    domain = acl.SPECS["goldbach_pairs"].proof_domain
    assert domain.with_int
    p = acl.prove_equivalent(lib("goldbach_loops"), lib("goldbach_one_decoy"), domain, 5)
    assert p.status == "unsupported"


def test_congruent_pairs_proof_reports_unsupported_not_vacuous():
    # the target is the modulus: a symbolic one reaches the pair scan's `%`, never a vacuous proof
    domain = acl.SPECS["congruent_pairs"].proof_domain
    assert domain.with_target
    p = acl.prove_equivalent(lib("congruent_scan"), lib("congruent_equal_decoy"), domain, 3)
    assert p.status == "unsupported"


@pytest.mark.parametrize(
    "spec, loop, decoy",
    [
        ("binom_sum_incl", "binom_incl_loop", "binom_incl_strict_decoy"),
        ("binom_sum_excl", "binom_excl_loop", "binom_excl_long_decoy"),
        ("binom_sum_pos", "binom_pos_loop", "binom_pos_from_zero_decoy"),
    ],
)
def test_binom_sum_proof_reports_unsupported_not_vacuous(spec, loop, decoy):
    # range(n + 1) needs a concrete n: never a vacuous equivalence that hides the decoys
    domain = acl.SPECS[spec].proof_domain
    assert domain.with_int
    p = acl.prove_equivalent(lib(loop), lib(decoy), domain, 5)
    assert p.status == "unsupported"


def test_single_sum_proof_reports_unsupported_not_vacuous():
    # the domain fills the (g, f) callables in, but range(n) still needs a
    # concrete value: never a vacuous equivalence over mismatched arity
    domain = acl.SPECS["single_sum"].proof_domain
    assert domain.with_int and domain.with_funcs
    p = acl.prove_equivalent(lib("single_sum_rescan"), lib("single_sum_scan"), domain, 5)
    assert p.status == "unsupported"


@pytest.mark.parametrize("spec", ["convolution", "convolution_delta"])
def test_convolution_proof_reports_unsupported_not_vacuous(spec):
    # (n, M, f, g) fills no integer-list domain: a vacuous equivalence would
    # hide the unguarded fold, so the honest answer is unsupported
    domain = acl.SPECS[spec].proof_domain
    fast = "convolution_sum" if spec == "convolution" else "convolution_delta_fused"
    slow = "convolution_folded_decoy" if spec == "convolution" else "convolution_delta_short_decoy"
    p = acl.prove_equivalent(lib(slow), lib(fast), domain, 3)
    assert p.status == "unsupported"


@pytest.mark.parametrize(
    "spec, slow, decoy",
    [
        ("gcd", "gcd_subtract", "gcd_early_stop_decoy"),
        ("mult", "mult_repeat_add", "mult_short_loop_decoy"),
        ("powmod", "powmod_loop", "powmod_short_exponent_decoy"),
        ("mulmod", "mulmod_loop", "mulmod_shift_first_decoy"),
        ("discrete_log", "discrete_log_scan", "discrete_log_from_one_decoy"),
        ("sub_mod", "sub_mod_loop", "sub_mod_strict_decoy"),
        ("sub_divmod", "sub_divmod_loop", "sub_divmod_strict_decoy"),
        ("legendre", "legendre_scan", "legendre_no_minus_decoy"),
        ("pow10", "pow10_shift_loop", "pow10_off_by_one_decoy"),
    ],
)
def test_integer_pair_proofs_report_unsupported_not_vacuous(spec, slow, decoy):
    # several integer arguments fill no integer-list domain: a vacuous equivalence would hide the decoy
    domain = acl.SPECS[spec].proof_domain
    assert domain.nested
    p = acl.prove_equivalent(lib(slow), lib(decoy), domain, 5)
    assert p.status == "unsupported"


def test_prime_factors_proof_reports_unsupported_not_vacuous():
    # range(2, n) needs a concrete n: never a vacuous equivalence that hides the decoys
    domain = acl.SPECS["prime_factors"].proof_domain
    assert domain.with_int
    p = acl.prove_equivalent(
        lib("prime_factors_scan"), lib("prime_factors_strict_decoy"), domain, 5
    )
    assert p.status == "unsupported"


def test_tchoukaillon_proof_reports_unsupported_not_vacuous():
    # range(1, 2*n + 2) needs a concrete n: never a vacuous equivalence that
    # hides the decoys. The n << 1 bitshift is no longer a blocker thanks to
    # concrete-shift support in proof.py; the symbolic range bound still is,
    # the same constraint that bites factorial and primes_upto.
    domain = acl.SPECS["tchoukaillon"].proof_domain
    assert domain.with_int
    p = acl.prove_equivalent(
        lib("tchoukaillon_loop"), lib("tchoukaillon_off_by_one_decoy"), domain, 5
    )
    assert p.status == "unsupported"


# -- shift support: lshift/rshift by a concrete amount lower to Z3 Int arithmetic,
#    symbolic/negative amounts stay unsupported. Closes the lshift blocker that
#    hid equivalence of the OEIS A382454 Tchoukaillon counter (see
#    test_tchoukaillon.py).
def test_lshift_by_concrete_amount_proves_equivalent_to_multiplication():
    domain = acl.ProofDomain(with_int=True)
    ns = define("""
        def doubled(n):
            return n << 1
        def times_two(n):
            return n * 2
        def shifted(n):
            return n << 3
        def times_eight(n):
            return n * 8
    """)
    p = acl.prove_equivalent(ns["doubled"], ns["times_two"], domain, 5)
    assert p.status == "proved" and "every integer" in p.summary()
    p = acl.prove_equivalent(ns["shifted"], ns["times_eight"], domain, 5)
    assert p.status == "proved"


def test_rshift_by_concrete_amount_proves_equivalent_to_another_shift():
    # n >> 1 lowers to z3.Int `/` (floor division by 2). n // 2 itself stays
    # unsupported (floordiv is on the unsupported list), but two rshifts lower
    # to the same z3 expression, so the proof goes through. (n >> 1) >> 1
    # equals n >> 2; n >> 2 vs n >> 1 differs at n = 2 (1 vs 0 in floor
    # division), so the proof must catch it.
    domain = acl.ProofDomain(with_int=True)
    ns = define("""
        def quartered(n):
            return n >> 2
        def halved_twice(n):
            return (n >> 1) >> 1
        def halved(n):
            return n >> 1
    """)
    p = acl.prove_equivalent(ns["quartered"], ns["halved_twice"], domain, 5)
    assert p.status == "proved" and "every integer" in p.summary()
    p = acl.prove_equivalent(ns["quartered"], ns["halved"], domain, 5)
    # Z3 finds *a* counterexample, not necessarily the minimum one (its model
    # completion is order-sensitive); any small positive value where the two
    # floor-divisions differ is correct. n=2 -> 0 vs 1, n=3 -> 0 vs 1.
    assert p.status == "counterexample"
    # verify the counterexample itself: the two shifts really differ there
    # (Z3's model completion is order-sensitive, so no exact value is pinned)
    n = p.counterexample[0]
    assert ns["quartered"](n) != ns["halved"](n)


def test_reflected_lshift_stays_unsupported():
    # `1 << n` has the symbolic value on the right: __rlshift__ is still on
    # the unsupported list, because 2 ** n is nonlinear in Z3 Int.
    domain = acl.ProofDomain(with_int=True)
    ns = define("""
        def pow2(n):
            return 1 << n
    """)
    p = acl.prove_equivalent(ns["pow2"], ns["pow2"], domain, 5)
    assert p.status == "unsupported" and "rlshift" in p.reason


def test_lshift_finds_counterexample_to_a_buggy_doubler():
    # n << 1 lowers to n * 2; an off-by-one (n * 2 + 1) must be caught.
    domain = acl.ProofDomain(with_int=True)
    ns = define("""
        def good(n):
            return n << 1
        def bad(n):
            return n * 2 + 1
    """)
    p = acl.prove_equivalent(ns["good"], ns["bad"], domain, 5)
    assert p.status == "counterexample"
    assert p.counterexample == [0]


@pytest.mark.parametrize(
    "spec, slow, decoy",
    [
        ("trapping_rain_water", "rain_per_bar", "rain_wrong_side_decoy"),
        ("product_except_self", "product_nested", "product_prefix_only_decoy"),
        ("candy", "candy_outward", "candy_one_pass_decoy"),
        ("container_water", "container_all_pairs", "container_move_taller_decoy"),
    ],
)
def test_list_problem_proof_finds_the_decoy_and_proves_the_control(spec, slow, decoy):
    # the integer-list domain fills the arity: the decoy is a real counterexample, never a
    # vacuous equivalence, and the reference proved against itself is the control (Rule 19)
    domain = acl.SPECS[spec].proof_domain
    assert not domain.nested and not domain.with_int
    assert acl.prove_equivalent(lib(slow), lib(slow), domain, 4).status == "proved"
    assert acl.prove_equivalent(lib(slow), lib(decoy), domain, 4).status == "counterexample"


@pytest.mark.parametrize(
    "spec, slow, decoy",
    [
        ("min_window", "window_all_widths", "window_noshrink_decoy"),
        ("gas_station", "gas_try_each", "gas_no_total_decoy"),
        ("merge_intervals", "intervals_pairwise", "intervals_open_decoy"),
        ("longest_unique", "unique_every_start", "unique_left_back_decoy"),
        ("z_array", "z_naive", "z_nocap_decoy"),
        ("prefix_function", "pi_naive", "pi_onejump_decoy"),
        ("palindrome_radii", "radii_expand", "radii_odd_only_decoy"),
        ("lcs_length", "lcs_dp", "lcs_substring_decoy"),
        ("distinct_substrings", "distinct_substrs", "distinct_suffixes_decoy"),
        ("minimax", "minimax_plain", "minimax_alwaysmax_decoy"),
        ("alpha_beta", "alphabeta_plain", "alphabeta_badbound_decoy"),
        ("alpha_beta", "pvs_plain", "pvs_no_research_decoy"),
        ("expectiminimax", "expectiminimax_plain", "expectiminimax_chancemax_decoy"),
    ],
)
def test_nested_problem_proof_reports_unsupported_not_vacuous(spec, slow, decoy):
    # strings, lists of lists and a pair of lists are out of reach of integer lists: both
    # sides would raise the same TypeError, a vacuous equivalence that hides the decoys
    domain = acl.SPECS[spec].proof_domain
    assert domain.nested
    assert acl.prove_equivalent(lib(slow), lib(decoy), domain, 4).status == "unsupported"


@pytest.mark.parametrize(
    "spec, slow, decoy",
    [
        ("rotate_array", "rotate_shift_loop", "rotate_no_modulo_decoy"),
        ("jump_game", "jump_reach_table", "jump_backward_strict_decoy"),
    ],
)
def test_range_bound_problem_proof_reports_unsupported_not_vacuous(spec, slow, decoy):
    # range() over a symbolic bound needs a concrete value: an honest "unsupported"
    domain = acl.SPECS[spec].proof_domain
    assert domain.with_target or domain.nonneg
    assert acl.prove_equivalent(lib(slow), lib(decoy), domain, 4).status == "unsupported"


def test_longest_prime_run_sum_proof_reports_unsupported_not_vacuous():
    # range() over the symbolic len(a) and slice sums inside the loop: an honest
    # "unsupported", never a vacuous equivalence
    domain = acl.SPECS["longest_prime_run_sum"].proof_domain
    assert domain.with_target or domain.nonneg
    slow = lib("longest_prime_run_sum_scan")
    decoy = lib("longest_prime_run_sum_first_decoy")
    assert acl.prove_equivalent(slow, decoy, domain, 4).status == "unsupported"


@pytest.mark.parametrize(
    "spec, slow, decoy",
    [
        ("daily_temperatures", "daily_scan", "daily_equal_decoy"),
        ("daily_temperatures", "daily_scan", "daily_left_decoy"),
        ("first_missing_positive", "missing_scan", "missing_zero_decoy"),
        ("move_zeroes", "move_pop_append", "move_skip_decoy"),
        ("move_zeroes", "move_pop_append", "move_swap_end_decoy"),
        ("min_subarray_len", "minlen_all_starts", "minlen_exact_decoy"),
        ("min_subarray_len", "minlen_all_starts", "minlen_shrink_once_decoy"),
        ("first_unique", "unique_first_count", "unique_first_later_decoy"),
    ],
)
def test_interview_classic_proof_finds_the_decoy_counterexample(spec, slow, decoy):
    domain = acl.SPECS[spec].proof_domain
    assert acl.prove_equivalent(lib(slow), lib(slow), domain, 3).status == "proved"  # control
    assert acl.prove_equivalent(lib(slow), lib(decoy), domain, 4).status == "counterexample"


@pytest.mark.parametrize(
    "spec, slow, decoy",
    [
        ("valid_parentheses", "paren_reduce", "paren_count_decoy"),
        ("first_missing_positive", "missing_scan", "missing_count_decoy"),
    ],
)
def test_interview_classic_proof_reports_unsupported_not_vacuous(spec, slow, decoy):
    # a string, and a `while k in a` membership loop, are out of reach of the symbolic lists
    domain = acl.SPECS[spec].proof_domain
    assert acl.prove_equivalent(lib(slow), lib(decoy), domain, 4).status == "unsupported"


@pytest.mark.parametrize(
    "spec, slow, decoy",
    [
        ("remove_all", "remove_all_while_in", "remove_all_once_decoy"),
        ("pivot_index", "pivot_index_slices", "pivot_index_right_includes_decoy"),
        ("subarray_min_sum", "subarray_min_sum_pairs", "subarray_min_sum_strict_decoy"),
        ("max_width_ramp", "max_width_ramp_pairs", "max_width_ramp_argmin_decoy"),
        ("kth_largest", "kth_largest_remove_max", "kth_largest_distinct_decoy"),
        ("subarray_sums_total", "subarray_sums_total_pairs", "subarray_sums_total_short_decoy"),
        ("weighted_sums", "weighted_sums_rescan", "weighted_sums_exclusive_decoy"),
    ],
)
def test_list_problem_proof_finds_the_decoy_counterexample(spec, slow, decoy):
    domain = acl.SPECS[spec].proof_domain
    assert acl.prove_equivalent(lib(slow), lib(slow), domain, 3).status == "proved"  # control
    assert acl.prove_equivalent(lib(slow), lib(decoy), domain, 4).status == "counterexample"


@pytest.mark.parametrize(
    "spec, slow, decoy",
    [
        ("first_positions", "first_positions_index", "first_positions_last_decoy"),
        ("partition_labels", "partition_labels_rindex", "partition_labels_first_decoy"),
        ("distinct_in_windows", "distinct_in_windows_sets", "distinct_in_windows_stale_decoy"),
        ("anagram_starts", "anagram_starts_sorted", "anagram_starts_set_decoy"),
        ("group_anagrams", "group_anagrams_scan", "group_anagrams_set_decoy"),
        ("odd_sum_subarrays", "odd_sum_subarrays_pairs", "odd_sum_subarrays_items_decoy"),
    ],
)
def test_list_problem_proof_reports_unsupported(spec, slow, decoy):
    # strings, hashing and `%` are out of reach of the symbolic lists
    domain = acl.SPECS[spec].proof_domain
    assert acl.prove_equivalent(lib(slow), lib(decoy), domain, 4).status == "unsupported"


@pytest.mark.parametrize(
    "spec, slow, decoy",
    [
        ("multiples_sum", "multiples_sum_scan", "multiples_sum_no_overlap_decoy"),
    ],
)
def test_euler_problem_proof_reports_unsupported_not_vacuous(spec, slow, decoy):
    # range(n), `%` and `//` need concrete values: never a vacuous equivalence that hides the decoy
    domain = acl.SPECS[spec].proof_domain
    assert domain.with_int or domain.nested
    assert acl.prove_equivalent(lib(slow), lib(decoy), domain, 5).status == "unsupported"


# (spec, slow, decoy) for the Euler problems whose arguments the prover cannot reach
EULER_UNSUPPORTED = [
    ("streak_count", "streak_count_walk", "streak_count_first_term_decoy"),
    ("eulercoin_sum", "eulercoin_sum_walk", "eulercoin_sum_first_run_decoy"),
    (
        "prime_pair_connection",
        "prime_pair_connection_walk",
        "prime_pair_connection_short_power_decoy",
    ),
    ("totient", "totient_gcd_count", "totient_no_leftover_decoy"),
    (
        "binom_prime_factor_sum",
        "binom_prime_factor_sum_factor",
        "binom_prime_factor_sum_distinct_decoy",
    ),
    ("totient_chain_lengths", "totient_chain_lengths_walk", "totient_chain_lengths_seed_decoy"),
    ("reciprocal_pair_count", "reciprocal_pair_count_scan", "reciprocal_pair_count_half_decoy"),
    (
        "divisor_power_summatory",
        "divisor_power_summatory_scan",
        "divisor_power_summatory_block_end_decoy",
    ),
    ("floor_div_sum", "floor_div_sum_divisors", "floor_div_sum_no_square_decoy"),
    ("block_fill_count", "block_fill_count_slices", "block_fill_count_long_prefix_decoy"),
    ("aliquot_sums_upto", "aliquot_sums_upto_scan", "aliquot_sums_upto_self_decoy"),
    ("divisor_counts_upto", "divisor_counts_upto_scan", "divisor_counts_upto_half_decoy"),
    (
        "divisor_square_sums_upto",
        "divisor_square_sums_upto_scan",
        "divisor_square_sums_upto_skip_self_decoy",
    ),
    ("totients_upto", "totients_upto_gcd_count", "totients_upto_per_power_decoy"),
    ("mobius_upto", "mobius_upto_trial", "mobius_upto_no_square_decoy"),
    ("smallest_factor_upto", "smallest_factor_upto_trial", "smallest_factor_upto_largest_decoy"),
    ("radicals_upto", "radicals_upto_trial", "radicals_upto_per_power_decoy"),
    ("first_n_primes", "first_n_primes_trial", "first_n_primes_small_bound_decoy"),
    (
        "smallest_prime_factor_sum",
        "smallest_prime_factor_sum_trial",
        "smallest_prime_factor_sum_with_one_decoy",
    ),
    ("squarefree_count", "squarefree_count_trial", "squarefree_count_below_decoy"),
    ("semiprime_count", "semiprime_count_trial", "semiprime_count_no_square_decoy"),
    ("smooth_count", "smooth_count_divide", "smooth_count_strict_decoy"),
    (
        "cube_full_divisor_count",
        "cube_full_divisor_count_scan",
        "cube_full_divisor_count_cubes_decoy",
    ),
    ("eight_divisor_count", "eight_divisor_count_scan", "eight_divisor_count_fourth_power_decoy"),
    ("gcd_pair_sum", "gcd_pair_sum_pairs", "gcd_pair_sum_off_diagonal_decoy"),
    ("coprime_pair_count", "coprime_pair_count_pairs", "coprime_pair_count_with_one_decoy"),
    ("range_lcm_sum", "range_lcm_sum_runs", "range_lcm_sum_product_decoy"),
    ("sum_two_squares", "sum_two_squares_pairs", "sum_two_squares_primitive_decoy"),
    (
        "right_triangle_count",
        "right_triangle_count_triples",
        "right_triangle_count_unordered_decoy",
    ),
    (
        "power_of_two_with_prefix",
        "power_of_two_with_prefix_str",
        "power_of_two_with_prefix_from_one_decoy",
    ),
    (
        "max_square_remainder",
        "max_square_remainder_scan",
        "max_square_remainder_floor_decoy",
    ),
    ("triple_with_sum", "triple_with_sum_pairs", "triple_with_sum_last_decoy"),
    ("abundant_sum_free", "abundant_sum_free_pairs", "abundant_sum_free_covered_decoy"),
    (
        "balanced_mobius_ranges",
        "balanced_mobius_ranges_scan",
        "balanced_mobius_ranges_short_decoy",
    ),
]


@pytest.mark.parametrize("spec, slow, decoy", EULER_UNSUPPORTED)
def test_euler_proofs_report_unsupported_not_vacuous(spec, slow, decoy):
    # several integer arguments, or range(n) / `%` / `//` on one: never a vacuous equivalence
    domain = acl.SPECS[spec].proof_domain
    assert domain.with_int or domain.nested
    assert acl.prove_equivalent(lib(slow), lib(decoy), domain, 5).status == "unsupported"


def test_max_window_product_decoy_proof_is_unsupported_not_vacuous():
    # the decoy divides the running product by a symbolic item: `//` is out of the prover's
    # reach, so the answer is "unsupported", never a proof that hides the sticky zero
    domain = acl.SPECS["max_window_product"].proof_domain
    assert domain.with_k
    slow = lib("max_window_product_scan")
    decoy = lib("max_window_product_sticky_zero_decoy")
    assert acl.prove_equivalent(slow, decoy, domain, 5).status == "unsupported"


def test_figurate_intersection_proof_times_out_not_vacuous():
    # `while k * (k + 1) // 2 <= n` branches on the symbolic n at every k: the search never ends,
    # and the honest answer is a timeout, never "proved"
    domain = acl.SPECS["figurate_intersection"].proof_domain
    assert domain.with_int
    slow, decoy = lib("figurate_intersection_lists"), lib("figurate_intersection_no_square_decoy")
    assert acl.prove_equivalent(slow, decoy, domain, 5, timeout=2.0).status == "timeout"


def _wrapped_timeout():
    """f whose first call runs until the alarm, which comes out wrapped the way
    ctypes wraps it when it lands inside a z3 call: ctypes.ArgumentError, an
    ordinary Exception. Later calls return at once (the replay of a reported
    counterexample runs without the alarm)."""
    import ctypes

    calls = []

    def f(xs):
        calls.append(xs)
        if len(calls) > 1:
            return 0
        try:
            while True:
                pass
        except BaseException as exc:  # noqa: BLE001 - mimics ctypes' wrapping
            raise ctypes.ArgumentError(f"argument 1: {exc!r}") from exc

    return f


def test_regression_alarm_inside_z3_is_a_timeout():
    # CI: hist_intervals vs hist_stack "differed" on [4, 4, 3, 3], both 12.
    p = acl.prove_equivalent(_wrapped_timeout(), lambda xs: 0, PLAIN, 2, timeout=0.2)
    assert p.status == "timeout", p
    assert p.counterexample is None


def test_regression_exception_before_deadline_is_behaviour():
    # Control: a real exception within the time limit is still a difference.
    def raises(xs):
        raise ValueError

    p = acl.prove_equivalent(raises, lambda xs: 0, PLAIN, 2, timeout=5.0)
    assert p.status == "counterexample"
    assert p.counterexample == [[]]


def _raise_argument_error(*_args, **_kw):
    # the alarm firing inside a z3 call: ctypes re-raises ProofTimeout as ArgumentError
    raise ctypes.ArgumentError("argument 2: ProofTimeout:")


def test_regression_alarm_inside_z3_reports_timeout(monkeypatch):
    monkeypatch.setattr(proof_module._PathContext, "__init__", _raise_argument_error)
    monkeypatch.setattr(proof_module, "_expired", lambda _deadline: True)
    p = acl.prove_equivalent(lib("nearest_scan"), lib("nearest_stack"), acl.ProofDomain(), 3)
    assert p.status == "timeout"


def test_regression_argument_error_before_deadline_propagates(monkeypatch):
    # control: before the deadline the same error is a real failure, not a timeout
    monkeypatch.setattr(proof_module._PathContext, "__init__", _raise_argument_error)
    monkeypatch.setattr(proof_module, "_expired", lambda _deadline: False)
    with pytest.raises(ctypes.ArgumentError):
        acl.prove_equivalent(lib("nearest_scan"), lib("nearest_stack"), acl.ProofDomain(), 3)


def test_mtf_proof_finds_the_decoy_counterexample():
    # the rank taken after the move is always 0: at [1] the scan says 1, the decoy 0
    domain = acl.SPECS["mtf"].proof_domain
    p = acl.prove_equivalent(lib("mtf_scan"), lib("mtf_after_decoy"), domain, 5)
    assert p.status == "counterexample"
    assert p.counterexample == [[1]]


def test_median_pairwise_product_proof_finds_the_decoy_counterexample():
    # the lower middle differs from the upper exactly on even n: the prover
    # reaches both functions over the non-negative list domain and reports
    # one such list (which one varies), never a vacuous proof
    domain = acl.SPECS["median_pairwise_product"].proof_domain
    assert domain.nonneg
    p = acl.prove_equivalent(
        lib("median_pairwise_product_all"),
        lib("median_pairwise_product_lower_decoy"),
        domain,
        5,
    )
    assert p.status == "counterexample"
    args = p.counterexample[0]
    assert len(args) == 4 and all(x >= 0 for x in args)


def test_hybrid_integer_count_proof_reports_timeout_not_vacuous():
    # the reference's `while (1 << q) * q * q <= n` branches on the symbolic n
    # at every q: the search never ends, and the honest answer is a timeout,
    # never "proved" (the decoy's float log rounds the boundary its own way)
    domain = acl.SPECS["hybrid_integer_count"].proof_domain
    assert domain.with_int
    slow, decoy = lib("hybrid_integer_count_scan"), lib("hybrid_integer_count_float_decoy")
    assert acl.prove_equivalent(slow, decoy, domain, 5, timeout=2.0).status == "timeout"


def test_unmtf_proof_reports_unsupported_not_vacuous():
    # the alphabet read at a symbolic index is outside the prover: an honest
    # unsupported, never a vacuous proof
    domain = acl.SPECS["unmtf"].proof_domain
    assert not domain.nested
    p = acl.prove_equivalent(lib("unmtf_scan"), lib("unmtf_keep_decoy"), domain, 5)
    assert p.status == "unsupported"


def test_regression_two_argument_spec_domains_are_not_vacuous():
    # a domain that fills only one argument makes both sides raise TypeError:
    # equal, so any pair would be "proved". Fill the arity instead.
    for name, pair in (
        ("merge_two_sorted_lists", (lambda a, b: sorted(a + b), lambda a, b: a + b)),
        ("subtree_shapes", (lambda p, lab: lab, lambda p, lab: lab[:1])),
    ):
        domain = acl.SPECS[name].proof_domain
        good, wrong = pair
        p = acl.prove_equivalent(good, wrong, domain, 3, timeout=10)
        assert p.status == "counterexample", name


def test_regression_nested_two_argument_spec_is_unsupported_not_vacuous():
    # bytes arguments cannot be modelled: say so instead of proving nothing
    for name in (
        "hamming_distance",
        "levenshtein",
        "levenshtein_coarse",
        "levenshtein_similarity",
    ):
        p = acl.prove_equivalent(lambda a, b: 0, lambda a, b: 1, acl.SPECS[name].proof_domain, 2)
        assert p.status == "unsupported", name


def test_regression_negative_max_len_is_rejected():
    with pytest.raises(ValueError):
        acl.prove_equivalent(sorted, sorted, PLAIN, -1)


def test_regression_unknown_branch_is_explored_not_pruned(monkeypatch):
    # a side Z3 answers "unknown" for may still be reachable: only unsat may
    # prune it, or an unproven path would count as proved
    z3 = pytest.importorskip("z3")
    proof_module.require_z3()
    ctx = proof_module._PathContext([], [], float("inf"))

    class UnknownSolver:
        def push(self):
            pass

        def pop(self):
            pass

        def add(self, *_args):
            pass

        def check(self):
            return z3.unknown

    ctx.solver = UnknownSolver()
    take = ctx.branch(z3.Bool("c"))
    assert take is True
    assert ctx.pending == [[False]]  # the False side is still queued


def test_regression_prove_load_is_budgeted_and_exit_is_usage(tmp_path):
    path = tmp_path / "exits.py"
    path.write_text("import sys\nsys.exit(0)\ndef f(a): return a\ndef g(a): return a\n")
    rc = acl.run_prove([str(path), "f", "g"])
    assert rc == 2


def test_regression_prove_load_error_is_usage_not_counterexample(tmp_path):
    path = tmp_path / "raises.py"
    path.write_text("raise RuntimeError('boom')\ndef f(a): return a\ndef g(a): return a\n")
    assert acl.run_prove([str(path), "f", "g"]) == 2


def test_regression_negative_max_len_flag_is_usage(tmp_path):
    path = tmp_path / "fns.py"
    path.write_text("def f(a): return a\ndef g(a): return a\n")
    with pytest.raises(SystemExit) as exc:
        acl.run_prove([str(path), "f", "g", "-n", "-1"])
    assert exc.value.code == 2


def test_weighted_window_sum_proof_is_not_vacuous():
    domain = acl.SPECS["weighted_window_sum"].proof_domain
    assert acl.prove_equivalent(lib("wwsum_scan"), lib("wwsum_running"), domain, 4).status == (
        "proved"
    )
    p = acl.prove_equivalent(lib("wwsum_scan"), lib("wwsum_stale_decoy"), domain, 4)
    assert p.status == "counterexample"


def test_k_way_merge_proof_reports_unsupported_not_vacuous():
    # a list of lists is nested for the prover: never a vacuous equivalence
    domain = acl.SPECS["k_way_merge"].proof_domain
    assert domain.nested
    p = acl.prove_equivalent(lib("kway_scan"), lib("kway_heap"), domain, 5)
    assert p.status == "unsupported"


def test_sum_over_subsets_proof_is_not_vacuous():
    domain = acl.SPECS["sum_over_subsets"].proof_domain
    assert acl.prove_equivalent(lib("sos_submasks"), lib("sos_dp"), domain, 4).status == "proved"
    p = acl.prove_equivalent(lib("sos_submasks"), lib("sos_superset_decoy"), domain, 4)
    assert p.status == "counterexample"


def test_walsh_hadamard_transform_proof_is_not_vacuous():
    domain = acl.SPECS["walsh_hadamard_transform"].proof_domain
    assert acl.prove_equivalent(lib("wht_scan"), lib("wht_butterfly"), domain, 4).status == "proved"
    p = acl.prove_equivalent(lib("wht_scan"), lib("wht_sign_decoy"), domain, 4)
    assert p.status == "counterexample"


def test_max_points_on_line_proof_reports_unsupported_not_vacuous():
    # points are tuples: an integer list unpacks into nothing, so both sides
    # would raise the same TypeError, a vacuous equivalence
    domain = acl.SPECS["max_points_on_line"].proof_domain
    assert domain.nested
    p = acl.prove_equivalent(lib("maxpts_triples"), lib("maxpts_slopes"), domain, 5)
    assert p.status == "unsupported"


def test_coin_change_ways_proof_reports_unsupported_not_vacuous():
    # a symbolic memo key and a symbolic index: never a vacuous equivalence
    domain = acl.SPECS["coin_change_ways"].proof_domain
    assert domain.with_target
    p = acl.prove_equivalent(lib("coinways_recursive"), lib("coinways_dp"), domain, 4)
    assert p.status == "unsupported"


def test_stock_k_transactions_proof_is_not_vacuous():
    domain = acl.SPECS["stock_k_transactions"].proof_domain
    assert acl.prove_equivalent(lib("stock_table"), lib("stock_rolling"), domain, 4).status == (
        "proved"
    )
    p = acl.prove_equivalent(lib("stock_table"), lib("stock_reuse_decoy"), domain, 4)
    assert p.status == "counterexample"


def test_min_jumps_proof_is_not_vacuous():
    domain = acl.SPECS["min_jumps"].proof_domain
    assert acl.prove_equivalent(lib("jumps_dp"), lib("jumps_greedy"), domain, 4).status == "proved"
    p = acl.prove_equivalent(lib("jumps_dp"), lib("jumps_off_by_one_decoy"), domain, 4)
    assert p.status == "counterexample"


def test_longest_common_prefix_proof_reports_unsupported_not_vacuous():
    # strings are not reachable by integer lists: without the nested flag the
    # prover would prove a vacuous TypeError equivalence
    domain = acl.SPECS["longest_common_prefix"].proof_domain
    assert domain.nested
    p = acl.prove_equivalent(lib("lcp_rescan"), lib("lcp_minmax"), domain, 4)
    assert p.status == "unsupported"


def test_count_palindromic_substrings_proof_reports_unsupported_not_vacuous():
    domain = acl.SPECS["count_palindromic_substrings"].proof_domain
    assert domain.nested
    p = acl.prove_equivalent(lib("pal_all_slices"), lib("pal_count_manacher"), domain, 4)
    assert p.status == "unsupported"


def test_topological_order_proof_reports_unsupported_not_vacuous():
    domain = acl.SPECS["topological_order"].proof_domain
    assert domain.nested
    p = acl.prove_equivalent(lib("topo_scan"), lib("topo_heap"), domain, 4)
    assert p.status == "unsupported"


def test_decode_string_proof_reports_unsupported_not_vacuous():
    domain = acl.SPECS["decode_string"].proof_domain
    assert domain.nested
    p = acl.prove_equivalent(lib("decode_rescan"), lib("decode_stack"), domain, 4)
    assert p.status == "unsupported"


def test_spiral_diagonal_sum_proof_reports_unsupported_not_vacuous():
    # the matrix reference indexes rows by the symbolic n: an honest
    # unsupported, never a vacuous proof
    domain = acl.SPECS["spiral_diagonal_sum"].proof_domain
    assert domain.with_int
    p = acl.prove_equivalent(lib("spiral_matrix_sum"), lib("spiral_ring_sum"), domain, 4)
    assert p.status == "unsupported" and p.int_arg
    d = acl.prove_equivalent(lib("spiral_matrix_sum"), lib("spiral_center_decoy"), domain, 4)
    assert d.status == "counterexample"


def test_proper_divisors_proof_is_not_vacuous():
    domain = acl.SPECS["proper_divisors"].proof_domain
    p = acl.prove_equivalent(lib("divisors_scan"), lib("divisors_pairs"), domain, 4)
    assert p.status in ("proved", "unsupported")
    assert not (p.status == "unsupported" and p.int_arg is False)
    d = acl.prove_equivalent(lib("divisors_scan"), lib("divisors_strict_decoy"), domain, 4)
    assert d.status != "proved"


def test_multiplicative_order_proof_reports_unsupported_not_vacuous():
    # two integer arguments are outside the prover: an honest unsupported, never
    # a vacuous proof
    domain = acl.SPECS["multiplicative_order"].proof_domain
    assert domain.nested
    p = acl.prove_equivalent(lib("order_scan"), lib("order_reduce"), domain, 4)
    assert p.status == "unsupported"


@pytest.mark.parametrize(
    "spec, slow, fast, decoy",
    [
        ("count_smaller_after", "csa_scan", "csa_fenwick", "csa_leq_decoy"),
        ("running_median", "median_sorted", "median_heaps", "running_median_upper_decoy"),
        ("range_sum_queries", "rsq_slices", "rsq_prefix", "rsq_raw_index_decoy"),
        ("maximal_rectangle", "rect_corners", "rect_histogram", "rect_noreset_decoy"),
        ("subarray_xor_k", "sxk_pairs", "sxk_prefix", "sxk_noseed_decoy"),
        ("longest_valid_parentheses", "lvp_starts", "lvp_stack", "lvp_onepass_decoy"),
        ("celebrity", "celeb_scan", "celeb_eliminate", "celeb_noverify_decoy"),
        ("continued_fraction", "cf_prepend", "cf_append", "cf_drop_last_decoy"),
        ("strongly_connected_components", "scc_reach", "scc_kosaraju", "scc_forward_decoy"),
        ("bridges", "bridges_rescan", "bridges_tarjan", "bridges_noback_decoy"),
        (
            "articulation_points",
            "articulation_rescan",
            "articulation_tarjan",
            "articulation_degree_decoy",
        ),
        ("eulerian_trail", "euler_search", "euler_parity_connected", "euler_parity_decoy"),
        ("minimum_spanning_tree", "mst_prim_rescan", "mst_kruskal", "mst_lightest_decoy"),
        ("max_flow", "flow_dfs_unit", "flow_dinic", "flow_paths_decoy"),
        ("four_sum_count", "foursum_quads", "foursum_pairs", "foursum_distinct_decoy"),
    ],
)
def test_outside_the_prover_reports_unsupported_not_vacuous(spec, slow, fast, decoy):
    # dict keys, true division, xor or nested arguments are outside the prover:
    # an honest unsupported for the replacement and the decoy, never a vacuous proof
    domain = acl.SPECS[spec].proof_domain
    assert acl.prove_equivalent(lib(slow), lib(fast), domain, 4).status == "unsupported"
    assert acl.prove_equivalent(lib(slow), lib(decoy), domain, 4).status == "unsupported"


def test_auc_proof_is_not_vacuous():
    # two symbolic integer lists: the rank form is proved, the strict decoy found
    domain = acl.SPECS["auc"].proof_domain
    assert domain.with_list
    p = acl.prove_equivalent(lib("auc_pairs"), lib("auc_rank"), domain, 3)
    assert p.status == "proved" and p.proved_up_to >= 3
    d = acl.prove_equivalent(lib("auc_pairs"), lib("auc_strict_decoy"), domain, 3)
    assert d.status == "counterexample"


def test_drop_columns_proof_reports_unsupported_not_vacuous():
    # rows are strings: an honest unsupported, never a vacuous proof
    domain = acl.SPECS["drop_columns"].proof_domain
    assert domain.nested
    p = acl.prove_equivalent(lib("drop_columns_rescan"), lib("drop_columns_mask"), domain, 4)
    assert p.status == "unsupported"


def test_benjamini_hochberg_proof_reports_unsupported_not_vacuous():
    # m / rank is a true division on a symbolic int: an honest unsupported
    domain = acl.SPECS["benjamini_hochberg"].proof_domain
    p = acl.prove_equivalent(lib("bh_rescan"), lib("bh_suffix_min"), domain, 4)
    assert p.status == "unsupported" and "truediv" in p.reason


def test_max_bipartite_matching_proof_reports_unsupported_not_vacuous():
    # a list of neighbour lists: an honest unsupported, never a vacuous proof
    domain = acl.SPECS["max_bipartite_matching"].proof_domain
    assert domain.nested
    p = acl.prove_equivalent(lib("matching_search"), lib("matching_kuhn"), domain, 4)
    assert p.status == "unsupported"


@pytest.mark.parametrize(
    "spec, slow, fast, decoy",
    [
        ("matrix_trace", "trace_scan", "trace_diagonal", "trace_square_decoy"),
        ("set_matrix_zeroes", "zeroes_clear", "zeroes_marks", "zeroes_cascade_decoy"),
        ("submatrix_sum_k", "submat_pairs", "submat_prefix_counts", "submat_noseed_decoy"),
        ("matrix_power", "matpow_repeat", "matpow_squaring", "matpow_k0_decoy"),
        ("travelling_salesman", "tsp_scan", "tsp_held_karp", "tsp_open_path_decoy"),
    ],
)
def test_matrix_proofs_report_unsupported_not_vacuous(spec, slow, fast, decoy):
    # a list of rows: integer lists cannot reach it, an honest unsupported
    domain = acl.SPECS[spec].proof_domain
    assert domain.nested
    assert acl.prove_equivalent(lib(slow), lib(fast), domain, 4).status == "unsupported"
    assert acl.prove_equivalent(lib(slow), lib(decoy), domain, 4).status == "unsupported"


@pytest.mark.parametrize(
    "spec, slow, fast, decoy",
    [
        ("determinant", "det_leibniz", "det_bareiss", "det_noswap_sign_decoy"),
        ("linear_solve", "solve_cramer", "solve_gauss_jordan", "solve_zero_pivot_decoy"),
        ("tridiagonal_solve", "tri_dense", "tri_thomas", "tri_textbook_decoy"),
    ],
)
def test_elimination_proofs_report_unsupported_not_vacuous(spec, slow, fast, decoy):
    # rows or four float bands: integer lists cannot reach them, an honest unsupported
    domain = acl.SPECS[spec].proof_domain
    assert domain.nested
    assert acl.prove_equivalent(lib(slow), lib(fast), domain, 4).status == "unsupported"
    assert acl.prove_equivalent(lib(slow), lib(decoy), domain, 4).status == "unsupported"


def test_nth_permutation_proof_is_not_vacuous():
    # k is enumerated concretely over symbolic items: the factoradic is proved
    # and both decoys give counterexamples
    domain = acl.SPECS["nth_permutation"].proof_domain
    assert domain.with_k
    assert (
        acl.prove_equivalent(lib("nthperm_scan"), lib("nthperm_factoradic"), domain, 4).status
        == "proved"
    )
    for decoy in ("nthperm_onebased_decoy", "nthperm_sorted_decoy"):
        p = acl.prove_equivalent(lib("nthperm_scan"), lib(decoy), domain, 4)
        assert p.status == "counterexample", decoy


def test_count_larger_perms_proof_reports_unsupported_not_vacuous():
    # str() of a symbolic int: an honest unsupported, never a vacuous proof
    domain = acl.SPECS["count_larger_perms"].proof_domain
    assert domain.with_int
    p = acl.prove_equivalent(lib("clp_scan"), lib("clp_multiset_rank"), domain, 4)
    assert p.status == "unsupported"


def test_restricted_strings_count_proof_reports_unsupported_not_vacuous():
    # a symbolic repeat count: an honest unsupported, never a vacuous proof
    domain = acl.SPECS["restricted_strings_count"].proof_domain
    assert domain.with_int
    p = acl.prove_equivalent(lib("rs_enumerate"), lib("rs_state_dp"), domain, 4)
    assert p.status == "unsupported"


def test_subset_sum_counts_proof_reports_unsupported_not_vacuous():
    # sum(items) sizes the output: a symbolic length, never a vacuous proof
    domain = acl.SPECS["subset_sum_counts"].proof_domain
    assert domain.nonneg
    p = acl.prove_equivalent(lib("ssc_subsets"), lib("ssc_dp"), domain, 4)
    assert p.status == "unsupported"


def test_prime_partition_count_proof_reports_unsupported_not_vacuous():
    # range(2, n + 1) on a symbolic n: an honest unsupported, never a vacuous proof
    domain = acl.SPECS["prime_partition_count"].proof_domain
    assert domain.with_int
    p = acl.prove_equivalent(lib("pp_recursive"), lib("pp_coin_dp"), domain, 4)
    assert p.status == "unsupported"


def test_permutation_rank_proof_is_not_vacuous():
    # below 40 items the replacement runs the scan: proved for lengths <= 4
    domain = acl.SPECS["permutation_rank"].proof_domain
    assert (
        acl.prove_equivalent(lib("prank_scan"), lib("prank_fenwick"), domain, 4).status == "proved"
    )


def test_permutation_rank_proof_reports_unsupported_not_vacuous():
    # the decoys' sorted-position dict hashes symbolic items: never proved
    domain = acl.SPECS["permutation_rank"].proof_domain
    for decoy in ("prank_selfcount_decoy", "prank_anywhere_decoy"):
        assert (
            acl.prove_equivalent(lib("prank_scan"), lib(decoy), domain, 4).status == "unsupported"
        ), decoy


def test_inverse_permutation_proof_is_not_vacuous():
    # below 32 items the replacement runs index(): proved for lengths <= 4;
    # the copy decoy gets a counterexample, the square decoy is never proved
    domain = acl.SPECS["inverse_permutation"].proof_domain
    assert (
        acl.prove_equivalent(lib("invperm_index"), lib("invperm_scatter"), domain, 4).status
        == "proved"
    )
    assert (
        acl.prove_equivalent(lib("invperm_index"), lib("invperm_copy_decoy"), domain, 4).status
        == "counterexample"
    )
    assert (
        acl.prove_equivalent(lib("invperm_index"), lib("invperm_square_decoy"), domain, 4).status
        != "proved"
    )


def test_is_permutation_proof_is_not_vacuous():
    # below 32 items the replacement runs count(): proved for short lists;
    # the membership decoy gets a counterexample
    domain = acl.SPECS["is_permutation"].proof_domain
    assert domain.with_list
    assert (
        acl.prove_equivalent(lib("isperm_count"), lib("isperm_counter"), domain, 3).status
        == "proved"
    )
    p = acl.prove_equivalent(lib("isperm_count"), lib("isperm_member_decoy"), domain, 3)
    assert p.status == "counterexample"


def test_permutation_parity_proof_is_not_vacuous():
    # below 12 items the replacement runs the inversion scan: proved for
    # lengths <= 4; the descents decoy gets a counterexample, the cycle-count
    # decoy (a while loop) is never proved
    domain = acl.SPECS["permutation_parity"].proof_domain
    assert (
        acl.prove_equivalent(lib("parity_inversions"), lib("parity_cycles"), domain, 4).status
        == "proved"
    )
    assert (
        acl.prove_equivalent(
            lib("parity_inversions"), lib("parity_descents_decoy"), domain, 4
        ).status
        == "counterexample"
    )
    assert (
        acl.prove_equivalent(
            lib("parity_inversions"), lib("parity_cyclecount_decoy"), domain, 4
        ).status
        != "proved"
    )


def test_triangle_max_path_proof_reports_unsupported_not_vacuous():
    # a triangle is a list of lists: integer lists cannot reach it, so both sides would raise
    # the same TypeError, a vacuous equivalence that hides the decoy
    domain = acl.SPECS["triangle_max_path"].proof_domain
    assert domain.nested
    p = acl.prove_equivalent(lib("tri_recursive"), lib("tri_greedy_decoy"), domain, 3)
    assert p.status == "unsupported"


def test_collatz_longest_proof_reports_unsupported_not_vacuous():
    # every chain is an unbounded while loop: the bounded prover cannot unroll it,
    # so the replacement and the decoys report unsupported, never proved
    domain = acl.SPECS["collatz_longest"].proof_domain
    assert domain.with_int
    for other in ("collatz_table", "collatz_cap_decoy", "collatz_lasttie_decoy"):
        p = acl.prove_equivalent(lib("collatz_scan"), lib(other), domain, 4)
        assert p.status == "unsupported", other


def test_square_digit_chain_count_proof_reports_unsupported_not_vacuous():
    # each chain is an unbounded while loop over str(): the bounded prover cannot
    # unroll it, so the replacement and the decoys report unsupported, never proved
    domain = acl.SPECS["square_digit_chain_count"].proof_domain
    assert domain.with_int
    for other in ("sdc_digit_dp", "sdc_firstrepeat_decoy", "sdc_inclusive_decoy"):
        p = acl.prove_equivalent(lib("sdc_scan"), lib(other), domain, 4)
        assert p.status == "unsupported", other


def test_digit_count_upto_proof_reports_unsupported_not_vacuous():
    # two integer arguments: no symbolic domain fills them, so the replacement and the
    # decoys report unsupported, never proved
    domain = acl.SPECS["digit_count_upto"].proof_domain
    assert domain.nested
    for other in ("dcu_positions", "dcu_leadingzero_decoy", "dcu_exclusive_decoy"):
        p = acl.prove_equivalent(lib("dcu_scan"), lib(other), domain, 4)
        assert p.status == "unsupported", other


def test_next_poly_terms_proof_reports_unsupported_not_vacuous():
    # the Lagrange fit builds Fractions, which a symbolic int cannot enter: the
    # replacement and the decoys report unsupported, never proved
    domain = acl.SPECS["next_poly_terms"].proof_domain
    for other in ("npt_differences", "npt_float_decoy", "npt_lowdegree_decoy"):
        p = acl.prove_equivalent(lib("npt_lagrange"), lib(other), domain, 4)
        assert p.status == "unsupported", other


def test_cube_roots_of_unity_count_proof_reports_unsupported_not_vacuous():
    # the scan's range(n) needs a concrete n: the replacement and the decoys
    # report unsupported, never proved
    domain = acl.SPECS["cube_roots_of_unity_count"].proof_domain
    assert domain.with_int
    for other in ("cru_factor", "cru_nine_decoy", "cru_three_decoy"):
        p = acl.prove_equivalent(lib("cru_scan"), lib(other), domain, 4)
        assert p.status == "unsupported", other


def test_largest_idempotent_proof_reports_unsupported_not_vacuous():
    # the scan's range(n - 1, 0, -1) needs a concrete n: the replacement and the
    # decoys report unsupported, never proved
    domain = acl.SPECS["largest_idempotent"].proof_domain
    assert domain.with_int
    for other in ("idem_crt", "idem_trivial_decoy", "idem_noinverse_decoy"):
        p = acl.prove_equivalent(lib("idem_scan"), lib(other), domain, 4)
        assert p.status == "unsupported", other


def test_farey_count_between_proof_reports_unsupported_not_vacuous():
    # the scan's range(limit) needs a concrete limit: the replacement and the
    # decoys report unsupported, never proved
    domain = acl.SPECS["farey_count_between"].proof_domain
    assert domain.with_int
    for other in ("farey_mobius", "farey_endpoints_decoy", "farey_unreduced_decoy"):
        p = acl.prove_equivalent(lib("farey_scan"), lib(other), domain, 4)
        assert p.status == "unsupported", other


@pytest.mark.parametrize(
    "domain",
    [acl.ProofDomain(with_int=True), acl.ProofDomain(), acl.ProofDomain(with_k=True)],
)
def test_regression_arity_mismatch_is_unsupported(domain):
    # with_int filled one argument of a two-argument pair: both raised TypeError, so
    # n + d and n - d were "EQUIVALENT for every integer". Too few or too many
    # arguments is unsupported, never proved.
    two = (
        acl.load("def f(n, d):\n    return n + d\n", "a"),
        acl.load("def g(n, d):\n    return n - d\n", "b"),
    )
    three = (
        acl.load("def f(a, b, c):\n    return a\n", "a"),
        acl.load("def g(a, b, c):\n    return b\n", "b"),
    )
    one = (acl.load("def f(a):\n    return a\n", "a"), acl.load("def g(a):\n    return 0\n", "b"))
    for f, g in (two, three, one):
        supplied = 1 + (domain.with_k or domain.with_target or domain.with_list)
        if f.__code__.co_argcount == supplied:
            continue
        p = acl.prove_equivalent(f, g, domain, 3)
        assert p.status == "unsupported", (domain, f.__code__.co_argcount)
        assert "argument" in p.reason


FRACTION_SUM = (
    "def f(xs):\n    from fractions import Fraction\n    return [int(Fraction(x)) for x in xs]\n"
)


def test_regression_symbolic_only_raise_is_unsupported():
    # Fraction(symbolic int) raised TypeError on both sides: equal, so a pair that
    # differs on every list of length 2 was "EQUIVALENT"; concretely neither raises
    f = acl.load(FRACTION_SUM, "a")
    g = acl.load(FRACTION_SUM.replace("for x in xs]", "for x in xs] + [0] * (len(xs) == 2)"), "b")
    assert f([0, 0]) != g([0, 0])  # control: they do differ
    p = acl.prove_equivalent(f, g, acl.ProofDomain(), 3)
    assert p.status == "unsupported", p.summary()
    assert "symbolic" in p.reason


def test_regression_counterexample_outputs_differ():
    # one side raised only under symbolic execution: [0] was reported as a
    # counterexample although both return [0] on it
    f = acl.load(FRACTION_SUM, "a")
    g = acl.load("def g(xs):\n    return list(xs)\n", "b")
    p = acl.prove_equivalent(f, g, acl.ProofDomain(), 3)
    assert p.status != "counterexample" or not acl.same_behaviour(*p.outputs), p.summary()
    assert p.status != "proved"


def test_real_raise_on_both_sides_still_proves():
    # control: a raise that Python makes concretely (IndexError on []) stays behaviour
    f = acl.load("def f(xs):\n    return xs[0]\n", "a")
    g = acl.load("def g(xs):\n    return xs[:1][0]\n", "b")
    assert acl.prove_equivalent(f, g, acl.ProofDomain(), 3).status == "proved"


def test_banded_proof_reports_unsupported_not_vacuous():
    # a list of rows: integer lists cannot reach it, an honest unsupported
    domain = acl.SPECS["banded_solve"].proof_domain
    assert domain.nested
    for other in ("band_elimination", "band_lower_width_decoy"):
        assert (
            acl.prove_equivalent(lib("band_dense"), lib(other), domain, 4).status == "unsupported"
        )


def test_chinese_remainder_proof_reports_unsupported_not_vacuous():
    # the scan's range(total) needs concrete moduli: the replacement and the
    # decoys report unsupported, never proved
    domain = acl.SPECS["chinese_remainder"].proof_domain
    assert domain.with_list
    for other in ("crt_merge", "crt_unchecked_decoy", "crt_modcheck_decoy"):
        assert acl.prove_equivalent(lib("crt_scan"), lib(other), domain, 4).status == "unsupported"


def test_sqrt_cf_period_proof_reports_unsupported_not_vacuous():
    # the state-return while loop is unbounded: the replacement and the decoys
    # report unsupported, never proved
    domain = acl.SPECS["sqrt_cf_period"].proof_domain
    assert domain.with_int
    for other in ("scf_recur", "scf_float64_decoy", "scf_halfwindow_decoy"):
        assert acl.prove_equivalent(lib("scf_float"), lib(other), domain, 4).status == "unsupported"


def test_pell_min_x_proof_reports_unsupported_not_vacuous():
    # both while loops are unbounded: the replacement and the decoys report
    # unsupported, never proved
    domain = acl.SPECS["pell_min_x"].proof_domain
    assert domain.with_int
    for other in ("pell_convergents", "pell_even_decoy", "pell_extra_decoy"):
        assert acl.prove_equivalent(lib("pell_scan"), lib(other), domain, 4).status == "unsupported"


def test_tetration_mod_proof_reports_unsupported_not_vacuous():
    # three integer arguments: no domain fills the arity, an honest unsupported
    domain = acl.SPECS["tetration_mod"].proof_domain
    assert domain.nested
    for other in ("tm_phi", "tm_exponent_decoy", "tm_modphi_decoy"):
        assert acl.prove_equivalent(lib("tm_exact"), lib(other), domain, 4).status == "unsupported"


def test_digit_sum_constrained_count_proof_reports_unsupported_not_vacuous():
    # two integer arguments and a 10^digits scan: no domain fills the arity,
    # an honest unsupported
    domain = acl.SPECS["digit_sum_constrained_count"].proof_domain
    assert domain.nested
    for other in ("dsc_dp", "dsc_leadingzero_decoy", "dsc_lastwindow_decoy"):
        assert acl.prove_equivalent(lib("dsc_scan"), lib(other), domain, 4).status == "unsupported"


def test_closest_pair_points_proof_reports_unsupported_not_vacuous():
    # a list of point lists: integer lists cannot reach it, an honest unsupported
    domain = acl.SPECS["closest_pair_points"].proof_domain
    assert domain.nested
    for other in ("cpp_dc", "cpp_halves_decoy", "cpp_adjacent_decoy"):
        assert acl.prove_equivalent(lib("cpp_brute"), lib(other), domain, 4).status == "unsupported"


def test_graph_specs_proof_reports_unsupported_not_vacuous():
    # adjacency lists and preference profiles: integer lists cannot reach them
    for spec, slow, others in (
        (
            "is_bipartite",
            "bip_colourings",
            ("bip_bfs", "bip_greedy_decoy", "bip_firstcomponent_decoy"),
        ),
        ("longest_dag_path", "ldp_paths", ("ldp_topo", "ldp_bfs_decoy", "ldp_nodes_decoy")),
        ("stable_matching", "gs_perms", ("gs_rankdict", "gs_firstfit_decoy", "gs_flipped_decoy")),
    ):
        domain = acl.SPECS[spec].proof_domain
        assert domain.nested
        for other in others:
            assert acl.prove_equivalent(lib(slow), lib(other), domain, 4).status == "unsupported", (
                spec,
                other,
            )


def test_from_chunks_proof_is_not_vacuous():
    # the list domain fills the one argument: the fold is proved equal to the
    # divide-and-conquer over every integer list up to the bound, and both
    # decoys are refuted
    domain = acl.SPECS["from_chunks"].proof_domain
    fold = lib("chunks_fold")
    p = acl.prove_equivalent(fold, lib("chunks_divide"), domain, 4)
    assert p.status == "proved" and p.proved_up_to == 4
    for decoy in ("chunks_msb_decoy", "chunks_shift_decoy"):
        assert acl.prove_equivalent(fold, lib(decoy), domain, 4).status == "counterexample"


def test_pairwise_gap_sum_decoys_are_refuted_not_vacuous():
    domain = acl.SPECS["pairwise_gap_sum"].proof_domain
    pairs = lib("gap_pairs")
    assert acl.prove_equivalent(pairs, pairs, domain, 3).status == "proved"
    assert acl.prove_equivalent(pairs, lib("gap_unsorted_decoy"), domain, 3).status == (
        "counterexample"
    )


def test_fuzzer_ports_2_proof_reports_unsupported_not_vacuous():
    # nested rows, strings and spans: integer lists cannot reach the inputs
    for spec, slow, others in (
        ("column_agreement_pairs", "agree_pairs", ("agree_counts", "agree_rows_decoy")),
        ("shortest_cover_length", "cover_scan", ("cover_online", "cover_period_decoy")),
        ("interval_coloring", "color_rescan", ("color_heap", "color_touching_decoy")),
    ):
        domain = acl.SPECS[spec].proof_domain
        assert domain.nested
        for other in others:
            p = acl.prove_equivalent(lib(slow), lib(other), domain, 3)
            assert p.status == "unsupported", (spec, other)


def test_affine_prefix_proof_proves_the_anchor_and_refutes_the_decoy():
    # the list domain fills both arguments: one carried anchor equals the
    # per-prefix refit, and the skipped-x decoy is refuted on a real input
    domain = acl.SPECS["affine_prefix"].proof_domain
    assert domain.with_list
    proved = acl.prove_equivalent(lib("ap_refit"), lib("ap_anchor"), domain, 5, timeout=10)
    assert proved.status == "proved"
    refuted = acl.prove_equivalent(lib("ap_refit"), lib("ap_skipx_decoy"), domain, 5, timeout=10)
    assert refuted.status == "counterexample"


def test_van_eck_proof_times_out_not_vacuous():
    # `while len(seq) < n` branches on the symbolic n at every term: the search never
    # ends, and the honest answer is a timeout, never "proved"
    domain = acl.SPECS["van_eck"].proof_domain
    assert domain.with_int
    slow = lib("vaneck_scan")
    for other in ("vaneck_last", "vaneck_first_decoy", "vaneck_shift_decoy"):
        p = acl.prove_equivalent(slow, lib(other), domain, 5, timeout=2.0)
        assert p.status == "timeout", (other, p.summary())


def test_self_numbers_proof_reports_unsupported_not_vacuous():
    # range(n) needs a concrete n: never a vacuous equivalence that hides the decoys
    domain = acl.SPECS["self_numbers"].proof_domain
    assert domain.with_int
    slow = lib("self_scan")
    for other in ("self_sieve", "self_lastdigit_decoy", "self_inverse_decoy"):
        assert acl.prove_equivalent(slow, lib(other), domain, 4).status == "unsupported", other


def test_modular_inverse_proof_reports_unsupported_not_vacuous():
    # two integer arguments: no prover domain fills the arity, never vacuous
    domain = acl.SPECS["modular_inverse"].proof_domain
    assert domain.nested
    slow = lib("modinv_scan")
    for other in ("modinv_egcd", "modinv_fermat_decoy", "modinv_nogcd_decoy"):
        assert acl.prove_equivalent(slow, lib(other), domain, 4).status == "unsupported", other


def test_min_swaps_proof_reports_unsupported_not_vacuous():
    # a symbolic item as a dict key or index is outside the prover: the rewrite is
    # unsupported and the decoys are refuted or unsupported, never "proved"
    domain = acl.SPECS["min_swaps"].proof_domain
    slow = lib("swaps_selection")
    p = acl.prove_equivalent(slow, lib("swaps_cycles"), domain, 4, timeout=5.0)
    assert p.status == "unsupported"
    for decoy in ("swaps_inversions_decoy", "swaps_cycles_decoy"):
        p = acl.prove_equivalent(slow, lib(decoy), domain, 4, timeout=5.0)
        assert p.status != "proved", (decoy, p.summary())


def test_pslq_proof_reports_unsupported_not_vacuous():
    # data-dependent lattice reductions over a symbolic list are outside the
    # prover: the rewrite is unsupported and the decoys are refuted or
    # unsupported, never "proved"
    domain = acl.SPECS["pslq"].proof_domain
    slow = lib("relation_scan")
    p = acl.prove_equivalent(slow, lib("relation_pslq"), domain, 3, timeout=5.0)
    assert p.status == "unsupported"
    for decoy in ("relation_first_decoy", "relation_sign_decoy", "relation_pair_decoy"):
        p = acl.prove_equivalent(slow, lib(decoy), domain, 3, timeout=5.0)
        assert p.status != "proved", (decoy, p.summary())


def test_pairwise_xor_sum_proof_reports_unsupported_not_vacuous():
    # XOR on symbolic items is outside the prover: never a vacuous proof
    domain = acl.SPECS["pairwise_xor_sum"].proof_domain
    assert domain.with_list
    slow = lib("xor_pairs")
    for other in ("xor_bits", "xor_or_decoy", "xor_same_decoy"):
        assert acl.prove_equivalent(slow, lib(other), domain, 4).status == "unsupported", other


def test_repeated_item_proof_reports_unsupported_not_vacuous():
    # short lists take the replacement's list scan, so they are proved; the decoys
    # hash every item, which the prover cannot model: never "proved"
    domain = acl.SPECS["repeated_item"].proof_domain
    slow = lib("repeated_item_seen")
    assert acl.prove_equivalent(slow, lib("repeated_item_hashed"), domain, 4).status == "proved"
    for decoy in ("repeated_item_nan_decoy", "repeated_item_set_decoy"):
        assert acl.prove_equivalent(slow, lib(decoy), domain, 4).status == "unsupported", decoy


def test_connected_components_proof_reports_unsupported_not_vacuous():
    # a size and a list of pairs: no prover domain fills both, so never a
    # vacuous equivalence
    domain = acl.SPECS["connected_components"].proof_domain
    assert domain == acl.ProofDomain()
    slow = lib("components_quickfind")
    for other in ("components_unionfind", "components_nofind_decoy"):
        assert acl.prove_equivalent(slow, lib(other), domain, 4).status == "unsupported", other


def test_remove_occurrences_proof_covers_the_second_list():
    domain = acl.SPECS["remove_occurrences"].proof_domain
    slow = lib("remove_occurrences_scan")
    assert acl.prove_equivalent(slow, slow, domain, 3).status == "proved"  # control
    assert (
        acl.prove_equivalent(slow, lib("remove_occurrences_count"), domain, 3).status
        == "unsupported"
    )  # hashing
    proof = acl.prove_equivalent(slow, lib("remove_occurrences_once_decoy"), domain, 3)
    assert proof.status == "counterexample"
    a, b = proof.counterexample
    assert acl.run_safe(slow, (list(a), list(b))) != acl.run_safe(
        lib("remove_occurrences_once_decoy"), (list(a), list(b))
    )


def test_bfs_distances_proof_reports_unsupported_not_vacuous():
    domain = acl.SPECS["bfs_distances"].proof_domain
    slow = lib("bfs_distances_relax")
    for other in ("bfs_distances_deque", "bfs_distances_dfs_decoy", "bfs_distances_zero_decoy"):
        assert acl.prove_equivalent(slow, lib(other), domain, 3).status == "unsupported", other


def test_like_match_proof_reports_unsupported_not_vacuous():
    domain = acl.SPECS["like_match"].proof_domain
    slow = lib("like_match_dp")
    for other in ("like_match_greedy", "like_match_case_decoy"):
        assert acl.prove_equivalent(slow, lib(other), domain, 3).status == "unsupported", other


def test_order_rows_proof_reports_unsupported_not_vacuous():
    domain = acl.SPECS["order_rows"].proof_domain
    slow = lib("order_rows_bubble")
    for other in ("order_rows_sorted", "order_rows_none_first_decoy"):
        assert acl.prove_equivalent(slow, lib(other), domain, 3).status == "unsupported", other


def test_first_true_proof_reports_unsupported_not_vacuous():
    domain = acl.SPECS["first_true"].proof_domain
    slow = lib("first_true_scan")
    for other in ("first_true_bisect", "first_true_last_decoy"):
        assert acl.prove_equivalent(slow, lib(other), domain, 3).status == "unsupported", other


def test_group_rows_proof_reports_unsupported_not_vacuous():
    domain = acl.SPECS["group_rows"].proof_domain
    slow = lib("group_rows_scan")
    for other in ("group_rows_dict", "group_rows_sort_decoy"):
        assert acl.prove_equivalent(slow, lib(other), domain, 3).status == "unsupported", other
