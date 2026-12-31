"""Regressions from the Sourcery review of PRs #6 and #8 (library implementations)."""

from __future__ import annotations

from fractions import Fraction

import pytest

import quadfix.acl as acl

NAN = float("nan")


def lib(name):
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)
    return acl.load(src, f"test:{name}")


def impls(spec):
    return [n for n, s, d, _src in acl.LIBRARY_SOURCES if s == spec and not d]


def oracle(spec, *args):
    return acl.SPECS[spec].oracle(*acl.copy_args(args))


class Off(int):
    """An int whose + and - are off by one: hashing/subtraction tricks diverge."""

    def __add__(self, other):
        return Off(int(self) + int(other) + 1)

    __radd__ = __add__

    def __sub__(self, other):
        return Off(int(self) - int(other) + 1)

    def __rsub__(self, other):
        return Off(int(other) - int(self) + 1)

    __hash__ = int.__hash__


@pytest.mark.parametrize(
    "spec, args",
    [
        ("two_sum", ([Off(1), Off(2), Off(5)], Off(4))),
        ("window_sum", ([Off(1), Off(2), Off(3)], 2)),
    ],
)
def test_regression_int_subclass_takes_the_exact_path(spec, args):
    expected = oracle(spec, *args)
    assert oracle(spec, *args) == expected  # control
    for name in impls(spec):
        assert lib(name)(*acl.copy_args(args)) == expected, name


@pytest.mark.parametrize(
    "spec, args",
    [
        ("range_sum_queries", ([Off(1), Off(2), Off(3)], [(1, 3)] * 9)),
        ("four_sum_count", ([Off(1)], [Off(-1)], [Off(0)], [Off(-2)])),
    ],
)
def test_regression_int_subclass_skips_the_table(spec, args):
    # a prefix or pair-sum table assumes int +: an int subclass keeps the scan
    expected = oracle(spec, *args)
    assert oracle(spec, *args) == expected  # control
    for name in impls(spec):
        assert lib(name)(*acl.copy_args(args)) == expected, name


def test_regression_unique_keeps_generator_prefix():
    def gen():
        yield 1
        yield [2]
        yield 3

    for name in impls("unique"):
        assert lib(name)(gen()) == [1, [2], 3], name


class Poison:
    def __radd__(self, other):
        raise RuntimeError("poison")


@pytest.mark.parametrize("pos", [0, 2, 3])
def test_regression_drain_error_consumes_like_pop0(pos):
    def queue():
        q = [1, 2, 3, 4]
        q[pos] = Poison()
        return q

    reference = queue()
    with pytest.raises(RuntimeError):
        lib("drain_pop0")(reference)
    for name in impls("drain"):
        q = queue()
        with pytest.raises(RuntimeError):
            lib(name)(q)
        assert len(q) == len(reference), name


@pytest.mark.parametrize(
    "spec, a, b",
    [
        ("levenshtein", [NAN], [NAN]),
        ("levenshtein", [1, NAN], [2, NAN]),
        ("levenshtein_similarity", [1, NAN], [2, NAN]),
        ("levenshtein", [[1]], [[2]]),
        ("levenshtein", [[1], 2], [[1], 3]),
        ("levenshtein_similarity", [[1]], [[1], [2]]),
    ],
)
def test_regression_myers_matches_oracle_on_nan_and_unhashable(spec, a, b):
    expected = oracle(spec, a, b)
    for name in impls(spec):
        assert acl.run_safe(lib(name), (a, b)) == ("ok", expected), name


@pytest.mark.parametrize("a, b", [([None], []), ([], [None]), ([None, None], [None])])
def test_regression_coarse_missing_is_not_none(a, b):
    expected = oracle("levenshtein_coarse", a, b)
    assert expected == 1
    for name in impls("levenshtein_coarse"):
        assert lib(name)(a, b) == expected, name


def test_regression_majority_counts_like_list_count():
    for a in ([NAN] * 3, [NAN, NAN, 1], [NAN, float("nan"), NAN]):
        expected = oracle("majority_vote", a)
        for name in impls("majority_vote"):
            got = lib(name)(list(a))
            assert got is expected or got == expected, (name, a)


# -- a regression's buggy shape, kept as a decoy: each fails on the input that
#    exposed the bug, stated in its library.toml comment ----------------------
DECOY_CEX = [
    ("two_sum_isinstance_decoy", "two_sum", ([1, Off(1)], 3)),
    ("wsum_isinstance_decoy", "window_sum", ([Off(1), Off(1)], 1)),
    ("rsq_isinstance_decoy", "range_sum_queries", ([1, Off(1)], [(0, 2)] * 3)),
    ("foursum_isinstance_decoy", "four_sum_count", ([Off(1)], [-1], [-1], [-2])),
    ("majority_eq_decoy", "majority_vote", ([NAN],)),
    ("majority_boyer_eq_decoy", "majority_vote", ([NAN],)),
    ("lev_myers_unguarded_decoy", "levenshtein", ([NAN], [NAN])),
    ("sim_myers_unguarded_decoy", "levenshtein_similarity", ([NAN], [NAN])),
    ("lev_coarse_sentinel_decoy", "levenshtein_coarse", ([None], [])),
    ("components_nofind_decoy", "connected_components", (2, [[1, 0]])),
    ("components_lastlabel_decoy", "connected_components", (2, [[0, 1]])),
    ("components_rawroot_decoy", "connected_components", (2, [[1, 0]])),
    ("repeated_item_nan_decoy", "repeated_item", ([NAN, NAN],)),
    ("repeated_item_set_decoy", "repeated_item", ([[0]],)),
    ("remove_occurrences_set_decoy", "remove_occurrences", ([1, 1, 2], [1])),
    ("remove_occurrences_once_decoy", "remove_occurrences", ([1, 1, 2], [1, 1])),
]


@pytest.mark.parametrize("name, spec, args", DECOY_CEX, ids=[c[0] for c in DECOY_CEX])
def test_regression_decoys_fail_on_their_counterexample(name, spec, args):
    expected = oracle(spec, *args)
    control = ("ok", expected)
    assert acl.same_behaviour(control, control)  # the comparison can say "same"
    assert not acl.same_behaviour(acl.run_safe(lib(name), args), control)


# -- every oracle against values derived by hand, not by the oracle itself ----
# (the Rule-19 self-check verifies the oracle against its own cases; a broken
# oracle would pass it, so each spec also gets independent expectations)
HAND = [
    ("nearest", ([3, 1, 4, 1, 5],), [-1, -1, 1, -1, 3]),
    ("window", ([1, 3, 2, 5], 2), [3, 3, 5]),
    ("histogram", ([2, 1, 5, 6, 2, 3],), 10),
    ("duplicate", ([1, 2, True],), True),
    ("duplicate", ([NAN, NAN],), False),
    ("sliding_window_min", ([4, 2, 3, 1], 2), [2, 2, 1]),
    ("levenshtein", (b"kitten", b"sitting"), 3),
    ("levenshtein_similarity", (b"ab", b"ac"), 0.5),
    ("levenshtein_coarse", (bytes(65), bytes(64) + b"\x01"), 1),
    ("hamming_distance", (b"karolin", b"kathrin"), 3),
    ("ascii_valid", (b"ab\x80",), False),  # 0x80 is the first non-ASCII byte
    ("subtree_shapes", ([-1, 0, 0], ["a", "b", "b"]), [0, 1, 1]),
    ("unique", ([1, True, 2, 1.0],), [1, 2]),
    ("filter_notin", ([3, 1, 3, 2], [1]), [3, 3, 2]),
    ("unique_intersection", ([3, 1, 3, 2], [2, 3]), [3, 2]),  # first appearance in a, no repeats
    ("euler_quadratic_primes", (4,), (3, -2, 3)),  # b = 3, a = -2: 3, 2, 3, then 6
    ("integer_period", ([1, 2, 1, 2, 1],), 2),  # partial last cycle allowed
    ("concat_reversed", ([[1, 2], [3], [4, 5]],), [4, 5, 3, 1, 2]),
    ("next_greater_element", ([2, 1, 3],), [3, 3, -1]),
    ("tri_pairs", (10,), 55),  # 1 + 2 + ... + 10
    ("tri_pairs", (-2,), 0),  # range(-2) is empty
    ("tri_pairs_incl", (4,), 15),  # 5 + 4 + 3 + 2 + 1
    ("tri_pairs_incl", (-1,), 0),  # no pair with 0 <= k <= j <= -1
    ("prefix_sums", ([3, -1, 2],), [3, 2, 4]),
    ("suffix_max", ([1, 3, 2],), [3, 3, 2]),  # the 1 sees the 3 to its right
    ("prefix_min", ([3, 1, 2],), [3, 1, 1]),
    ("filter_in", ([3, 1, 3, 2], [3]), [3, 3]),  # order and repeats kept
    ("subset_check", ([1, 1], [1]), True),  # a repeat in a is no problem
    ("subset_check", ([1, 2], [1]), False),
    ("count_each", ([5, 6, 5],), [2, 1, 2]),
    ("normalized", ([1, 3],), [0.25, 0.75]),  # 1/4 and 3/4
    ("min_shifted", ([4, 6, 5],), [0, 2, 1]),
    ("max_scaled", ([2, 4],), [0.5, 1.0]),
    ("single_sum", (4, acl.stair_gapped, acl.term_count), 6),  # rows k % 3 != 0 hold 3 terms
    ("convolution", (2, 1, acl.conv_ramp, acl.conv_shift), 4),  # f(3) g(-1) + f(2) g(0) + f(1) g(1)
    ("convolution_delta", (7, 1, acl.conv_ramp, acl.conv_shift), 3),  # g(-1) + g(0) + g(1)
    ("max_profit", ([7, 1, 5, 3, 6, 4],), 5),  # buy at 1, sell at 6
    ("max_profit", ([7, 6, 4, 3, 1],), 0),  # falling: no trade
    ("max_subarray", ([-2, 1, -3, 4, -1, 2, 1, -5, 4],), 6),  # 4, -1, 2, 1
    ("max_subarray", ([-3, -1, -2],), -1),  # non-empty: the least bad element
    ("subarray_sum_k", ([1, -1, 1, -1], 0), 4),  # negatives: runs overlap
    ("pair_count_diff", ([1, 5, 3, 4, 2], 2), 1),  # (1, 3); (5, 3) runs the wrong way
    ("longest_consecutive", ([100, 4, 200, 1, 3, 2],), 4),  # 1, 2, 3, 4
    ("longest_consecutive", ([1, 2, 2, 3],), 3),  # a repeat counts once
    ("prepend_build", (["ab", "c", "de"],), "decab"),
    ("lis_length", ([10, 9, 2, 5, 3, 7, 101, 18],), 4),  # 2, 3, 7, 18
    ("lis_length", ([2, 2, 2],), 1),  # strict: ties do not extend
    ("count_inversions", ([2, 4, 1, 3, 5],), 3),  # (2, 1) (4, 1) (4, 3)
    ("min_pair_diff", ([4, 9, 1, 8],), 1),  # 9 and 8, not neighbours in the list
    ("min_pair_diff", ([7],), None),  # no pair
    ("substring_all", ("aaaa", "aa"), [0, 1, 2]),  # overlapping matches
    ("longest_palindrome", ("babad",), 3),  # bab or aba
    ("longest_palindrome", ("cbbd",), 2),  # even length
    ("ncr", (4, 2), 6),
    ("ncr", (52, 5), 2598960),  # poker hands
    ("factorial", (0,), 1),  # empty product
    ("factorial", (20,), 2432902008176640000),
    ("fibonacci", (0,), 0),  # F(0) = 0, F(1) = 1
    ("fibonacci", (20,), 6765),
    ("min_coins", ([1, 3, 4], 6), 2),  # 3 + 3; greedy takes 3 coins
    ("min_coins", ([2], 3), -1),  # impossible
    ("activity_selection", ([[0, 10], [1, 2], [3, 4]],), 2),  # the two short ones
    ("activity_selection", ([[1, 2], [2, 3]],), 2),  # touching is compatible
    ("weighted_interval_scheduling", ([[1, 3, 5], [2, 4, 6], [3, 5, 2]],), 7),  # first + third
    ("weighted_interval_scheduling", ([[0, 1, 1], [0, 2, 5]],), 5),  # profit beats earliest finish
    ("min_rotation", ("baba",), 1),  # abab starts at index 1
    ("min_rotation", ("aa",), 0),  # every rotation ties: the smallest index
    ("suffix_array", ("banana",), [5, 3, 1, 0, 4, 2]),  # a, ana, anana, banana, na, nana
    ("suffix_array", ("aa",), [1, 0]),  # "a" is a prefix of "aa": the shorter suffix first
    ("lcp_array", ("banana",), [1, 3, 0, 0, 2]),  # a/ana, ana/anana, then mismatches
    ("lcp_array", ("aaa",), [1, 2]),  # "a" vs "aa", "aa" vs "aaa"
    ("longest_repeating_substring", ("banana",), "ana"),  # positions 1 and 3 overlap
    ("longest_repeating_substring", ("aaa",), "aa"),  # 0 and 1 overlap
    ("longest_common_substring", ("banana", "ananas"), "anana"),  # banana[1:6] = ananas[0:5]
    ("longest_common_substring", ("abc", "acb"), "a"),  # the subsequence "ab" is not a substring
    ("wildcard_match", ("aab", "*b"), True),  # the star eats "aa"
    ("wildcard_match", ("", "*"), True),  # the star matches the empty run
    ("burrows_wheeler_transform", ("banana",), "nnbaaa"),  # the classic textbook column
    ("burrows_wheeler_transform", ("baa",), "baa"),  # rotation order 1, 2, 0
    (
        "multi_pattern_search",
        ("abcbabc", ["abc", "b"]),
        [(0, "abc"), (1, "b"), (3, "b"), (4, "abc"), (5, "b")],
    ),  # both patterns, sorted by start
    ("multi_pattern_search", ("aaa", ["aa"]), [(0, "aa"), (1, "aa")]),  # the occurrences overlap
    ("median_pairwise_product", ([1, 2, 3],), 3),  # [1, 2, 2, 3, 3, 4, 6, 6, 9]: the exact middle
    (
        "median_pairwise_product",
        ([0, 1, 2, 3],),
        2,
    ),  # index 8 of the 16 products; the decoy's index 7 is 1
    ("hybrid_integer_count", (72,), 1),  # 2^3 * 3^2 counts at the boundary
    ("hybrid_integer_count", (800,), 2),  # Euler 800's given value: 72 and 800
    (
        "hybrid_integer_count",
        (3502727631,),
        12,
    ),  # 3^13 * 13^3: the float decoy drops it and gives 11
    ("assignment_max", ([[3, 2], [3, 1]],), 5),  # 3 + 2; the greedy-by-row takes 3 + 1
    (
        "assignment_max",
        ([[1, 2, 3], [6, 5, 4], [7, 8, 9]],),
        17,
    ),  # 2 + 6 + 9
    ("missing_number", ([0, 1, 3, 4],), 2),
    ("missing_number", ([],), 0),  # the range 0..0 holds only 0
    ("binary_search", ([1, 1, 2], 1), 0),  # first occurrence
    ("binary_search", ([0, 5, 7, 10, 15], 6), -1),  # absent
    ("max_non_adjacent_sum", ([2, 7, 9, 3, 1],), 12),  # 2 + 9 + 1
    ("max_non_adjacent_sum", ([5, 9, 6],), 11),  # 5 + 6; greedy takes 9
    ("word_break", ("aaaa", ["aaa", "aa"]), True),  # aa + aa; longest-first strands one a
    ("word_break", ("catsandog", ["cats", "dog", "sand", "and", "cat"]), False),
    ("subset_sum", ([6, 5, 5], 10), True),  # 5 + 5; greedy takes 6
    ("subset_sum", ([2, 4, 6, 8], 5), False),
    ("is_isomorphic", ("egg", "add"), True),
    ("is_isomorphic", ("ab", "aa"), False),  # one-way dict says True
    ("h_index", ([3, 0, 6, 1, 5],), 3),
    ("h_index", ([1, 1],), 1),  # strict scan falls through to 2
    ("mode", ([1, 1, 2, 3],), [1]),  # median decoy gives [2]
    ("mode", ([2, 4],), [2, 4]),
    ("search_sorted_matrix", ([[1, 3], [2, 4]], 2), (1, 0)),  # flat bisect misses
    ("search_sorted_matrix", ([[1, 3], [2, 4]], 5), (-1, -1)),
    ("josephus", (2, 1), 2),  # off-by-one decoy gives 1
    ("josephus", (7, 3), 4),
    (
        "sudoku",
        ([[1, 2, 3, 4], [3, 4, 1, 2], [2, 3, 4, 1], [4, 1, 2, 3]],),
        [[1, 2, 3, 4], [3, 4, 1, 2], [2, 3, 4, 1], [4, 1, 2, 3]],
    ),
    (
        "sudoku",
        ([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],),
        None,
    ),  # box dup; no-box decoy completes it
    ("remove_digit", (152,), 52),  # delete-last decoy gives 15
    ("remove_digit", (112,), 12),  # decoy gives 11
    ("largest_divisible_chain_length", ([2, 3, 4, 8, 9],), 3),  # greedy decoy gives 2
    ("largest_divisible_chain_length", ([6, 10, 15],), 1),
    ("minimum_cost_path", ([[1, 1, 1], [2, 2, 3], [1, 1, 1]],), 6),  # greedy decoy gives 7
    ("minimum_cost_path", ([[2, 1, 4], [2, 1, 3], [3, 2, 1]],), 7),
    ("osa_distance", ("ab", "ba"), 1),  # plain-levenshtein decoy gives 2
    ("osa_distance", ("CA", "ABC"), 3),  # OSA, not true Damerau (would be 2)
    ("min_palindrome_cuts", ("abba",), 0),  # unequal-neighbour decoy gives 2
    ("min_palindrome_cuts", ("aab",), 1),
    ("partition_count", (5,), 7),  # no-ones decoy gives 2
    ("partition_count", (0,), 1),
    ("longest_palindromic_subsequence_length", ("bbbab",), 4),  # substring decoy gives 3
    ("optimal_merge_cost", ([1, 2, 3, 4],), 19),  # in-order pairwise gives 20
    ("optimal_merge_cost", ([8, 8, 8, 8, 8],), 96),
    ("is_prime", (49,), False),  # 7^2; the {2,3,5} decoy says True
    ("is_prime", (97,), True),
    ("discrete_log", (3, 13, 17), 4),  # 81 = 4 * 17 + 13
    ("discrete_log", (1, 1, 2), 0),  # x from 1 and overwritten baby steps give 1
    ("remove_all", ([1, 2, 1], 1), [2]),
    ("remove_all", ([1, 1], 1), []),  # removing once leaves [1]
    ("first_positions", ([5, 6, 5], [5, 7]), [0, -1]),
    ("partition_labels", ("abac",), [3, 1]),  # "aba" holds both a's
    ("pivot_index", ([1, 7, 3, 6, 5, 6],), 3),  # 1 + 7 + 3 == 5 + 6
    ("subarray_min_sum", ([3, 1, 2],), 9),  # 3 + 1 + 2 + 1 + 1 + 1
    ("max_width_ramp", ([6, 0, 8, 2, 1, 5],), 4),  # 0 at index 1, 5 at index 5
    ("distinct_in_windows", ([1, 2, 1, 3], 2), [2, 2, 2]),
    ("anagram_starts", ("cbaebabacd", "abc"), [0, 6]),
    ("group_anagrams", (["eat", "tea", "tan"],), [["eat", "tea"], ["tan"]]),
    ("kth_largest", ([3, 2, 3, 1], 2), 3),  # duplicates count
    ("subarray_sums_total", ([1, 2, 3],), 20),  # 1 + 2 + 3 + 3 + 5 + 6
    ("odd_sum_subarrays", ([1, 3, 5],), 4),  # [1], [3], [5], [1, 3, 5]
    ("multiples_sum", (10,), 23),  # 3 + 5 + 6 + 9
    ("figurate_intersection", (40755,), [1, 40755]),  # T(285) = P(165) = H(143)
    ("streak_count", (3, 14), 1),  # only n = 7: 7, 8, 9 by 1, 2, 3; 10 not by 4
    ("eulercoin_sum", (3, 7), 6),  # 3, 6, 2, 5, 1, 4: coins 3, 2, 1
    ("prime_pair_connection", (19, 23), 1219),  # 23 * 53
    ("totient", (12,), 4),  # 1, 5, 7, 11
    ("binom_prime_factor_sum", (10, 3), 14),  # 120 = 2^3 * 3 * 5
    ("totient_chain_lengths", (5,), [0, 1, 2, 3, 3, 4]),  # 5, 4, 2, 1
    ("reciprocal_pair_count", (4,), 3),  # 1/5 + 1/20, 1/6 + 1/12, 1/8 + 1/8
    ("divisor_power_summatory", (6, 2, 10**9), 113),  # 1 + 5 + 10 + 21 + 26 + 50
    ("floor_div_sum", (4,), 8),  # tau(1..4) = 1, 2, 2, 3
    ("block_fill_count", (7,), 17),  # Euler 114: a row of seven
    ("aliquot_sums_upto", (6,), [0, 0, 1, 1, 3, 1, 6]),  # 6 = 1 + 2 + 3
    ("divisor_counts_upto", (6,), [0, 1, 2, 2, 3, 2, 4]),  # 6: 1, 2, 3, 6
    ("divisor_square_sums_upto", (4,), [0, 1, 5, 10, 21]),  # 4: 1 + 4 + 16
    ("totients_upto", (6,), [0, 1, 1, 2, 2, 4, 2]),  # 6: 1, 5
    ("mobius_upto", (6,), [0, 1, -1, -1, 0, -1, 1]),  # 4 = 2^2, 6 = 2 * 3
    ("smallest_factor_upto", (6,), [0, 1, 2, 3, 2, 5, 2]),  # 6 = 2 * 3
    ("radicals_upto", (6,), [0, 1, 2, 3, 2, 5, 6]),  # rad(4) = 2
    ("first_n_primes", (6,), [2, 3, 5, 7, 11, 13]),  # Euler 7: the 6th prime is 13
    ("smallest_prime_factor_sum", (6,), 14),  # 2 + 3 + 2 + 5 + 2
    ("squarefree_count", (10,), 7),  # all but 4, 8, 9
    ("semiprime_count", (10,), 4),  # 4, 6, 9, 10
    ("smooth_count", (15, 3), 8),  # 1, 2, 3, 4, 6, 8, 9, 12
    ("cube_full_divisor_count", (16,), 19),  # Euler 694: 1, 8, 16
    ("eight_divisor_count", (100,), 10),  # Euler 501: f(100) = 10
    ("gcd_pair_sum", (10,), 122),  # Euler 625: G(10) = 122
    ("coprime_pair_count", (10,), 31),  # phi(2) + ... + phi(10)
    ("range_lcm_sum", (4,), 60),  # 1+2+3+4 + 2+6+12 + 6+12 + 12
    ("sum_two_squares", (25,), 2),  # 0^2 + 5^2, 3^2 + 4^2
    ("right_triangle_count", (120,), 3),  # Euler 39: (20,48,52) (24,45,51) (30,40,50)
    ("max_window_product", ([3, 0, 2, 5], 2), 10),  # windows 0, 0, 10
    ("power_of_two_with_prefix", (12, 2, 100), 80),  # Euler 686: p(12, 2) = 80
    ("binom_sum_incl", (3,), 15),  # 4 + 6 + 4 + 1
    ("binom_sum_excl", (3,), 7),  # rows 0..2: 1 + 2 + 4
    ("binom_sum_pos", (3,), 11),  # 6 + 4 + 1
    ("primes_upto", (1,), []),  # no prime below 2
    ("primes_upto", (30,), [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]),
    ("transitive_closure", ([[0, 1], [1, 0]],), [[1, 1], [1, 1]]),  # a 2-cycle reaches itself
    ("transitive_closure", ([[0]],), [[0]]),  # no self loop, no path
    ("floyd_warshall", ([[0, 4, 1], [9, 0, 9], [9, 2, 0]],), [[0, 3, 1], [9, 0, 9], [9, 2, 0]]),
    ("matrix_multiply", ([[1, 2], [3, 4]], [[1, 2], [3, 4]]), [[7, 10], [15, 22]]),
    ("gcd", (12, 18), 6),
    ("mult", (3, 4), 12),
    ("powmod", (3, 4, 5), 1),  # 81 mod 5
    ("mulmod", (3, 4, 5), 2),  # 12 mod 5
    ("tree_eval", ([0, 1], [[[0, 0], [1, 1]]]), 0),  # table[left][right], not swapped
    ("clean_interpolation_sum", ([3, 2, 1], 4, 2, 7), 6),  # 3 + 8 + 16 = 27 mod 7
    ("clean_product_roots", ([2, 3], [1, 1], 5), 1),  # 6 mod 5, taus ignored
    ("sub_mod", (3, 10), 1),
    ("sub_divmod", (3, 10), (3, 1)),
    ("legendre", (2, 7), 1),  # 3^2 = 9 = 2 mod 7
    ("legendre", (2, 5), -1),  # no square is 2 mod 5
    ("prime_factors", (12,), [2, 2, 3]),
    ("pow10", (7, 3), 700),
    ("tchoukaillon", (4,), 285),  # OEIS A382454: M(9, 4) = 285
    ("tchoukaillon", (5,), 1717),
    ("max_subarray_ninf", ([-3, -1, -2],), -1),  # non-empty: the best single element
    ("max_product", ([-2, 3, -4],), 24),  # two negatives
    ("a352881", (1,), 2),  # k=2: 4 has divisors {1, 2} in range; no k < 10 beats 2
    ("a352881", (2,), 12),  # k=12: 144 has 7 divisors in [2, 12]; no k < 100 beats 7
    ("closest_pair", ([4, 9, 1, 8],), 1),  # 9 and 8, not neighbours in the list
    ("longest_palindrome_str", ("babad",), "bab"),  # bab or aba: the leftmost
    ("pascal_table", (3,), [[1, 0, 0, 0], [1, 1, 0, 0], [1, 2, 1, 0], [1, 3, 3, 1]]),
    ("coprime_pairs", (4,), [(1, 2), (1, 3), (1, 4), (2, 3), (3, 4)]),  # (2, 4) shares 2
    ("congruent_pairs", ([5, 1, 9, 2], 4), [(0, 1), (0, 2), (1, 2)]),
    ("goldbach_pairs", (10,), [(3, 7), (5, 5)]),
    ("power_swap_pairs", (4,), 1),  # only (2, 4): 2 ** 4 and 4 ** 2 are both 0 mod 4
    ("power_swap_ordered", (4,), 6),  # the four (x, x) and both orders of (2, 4)
    ("convex_hull", ([(0, 0), (4, 0), (4, 4), (0, 4), (1, 2)],), [(0, 0), (4, 0), (4, 4), (0, 4)]),
    ("distance_matrix", ([(0, 0), (3, 4)],), [[0, 25], [25, 0]]),
    ("knapsack", ([1, 3, 4, 5], [1, 4, 5, 7], 7), 9),  # the 3 and the 4
    ("milp", ([2, 2], [[2, 2]], [3]), 2),  # the relaxation's 3 is not integral
    ("digit_multiply", ([3, 2, 1], [6, 5, 4], 10), [8, 8, 0, 6, 5, 0]),  # 123 * 456 = 56088
    ("trapping_rain_water", ([0, 1, 0, 2, 1, 0, 1, 3, 2, 1, 2, 1],), 6),
    ("min_window", ("ADOBECODEBANC", "ABC"), "BANC"),
    ("product_except_self", ([1, 2, 3, 4],), [24, 12, 8, 6]),
    ("candy", ([1, 0, 2],), 5),  # 2, 1, 2
    ("gas_station", ([1, 2, 3, 4, 5], [3, 4, 5, 1, 2]), 3),
    ("rotate_array", ([1, 2, 3, 4, 5, 6, 7], 3), [5, 6, 7, 1, 2, 3, 4]),
    ("merge_intervals", ([[1, 3], [2, 6], [8, 10], [15, 18]],), [[1, 6], [8, 10], [15, 18]]),
    ("jump_game", ([3, 2, 1, 0, 4],), False),  # every road ends at the 0
    ("longest_unique", ("pwwkew",), 3),  # "wke"
    ("container_water", ([1, 8, 6, 2, 5, 4, 8, 3, 7],), 49),
    ("falling_path_sum", ([[1, 2, 3], [4, 5, 6]],), 5),  # 1 then 4
    ("falling_path_sum", ([[-4, -3], [-3, -5]],), -9),  # -4 then -5; -3 -> -5 takes two steps
    ("z_array", ("aabcaabxaa",), [0, 1, 0, 0, 3, 1, 0, 0, 2, 1]),  # prefix matches per start
    ("prefix_function", ("ababaca",), [0, 0, 1, 2, 3, 0, 1]),  # longest proper borders
    ("palindrome_radii", ("abba",), ([1, 1, 1, 1], [0, 0, 2, 0])),  # Manacher d1/d2 counts
    ("lcs_length", ("abcde", "ace"), 3),  # "ace", a subsequence not a substring of it
    ("distinct_substrings", ("aba",), 5),  # a, b, ab, ba, aba
    ("minimax", ([[1, 9], [2, 3]],), 2),  # max(min(1,9), min(2,3))
    ("alpha_beta", ([5, [1, 2], 3], 0, 3), 3),  # value 5 clamped to beta
    ("daily_temperatures", ([73, 74, 75, 71, 69, 72, 76, 73],), [1, 1, 4, 2, 1, 1, 0, 0]),
    ("valid_parentheses", ("([)]",), False),  # closed in the wrong order
    ("first_missing_positive", ([3, 4, -1, 1],), 2),
    ("move_zeroes", ([0, 1, 0, 3, 12],), [1, 3, 12, 0, 0]),
    ("min_subarray_len", ([2, 3, 1, 2, 4, 3], 7), 2),  # [4, 3]
    ("first_unique", ([2, 3, 2, 1, 3],), 3),
    ("expectiminimax", ([((1, [3, 0]), (1, [1, 2]))],), Fraction(1, 2)),  # max(avg(min, min))
    ("three_sum", ([-1, 0, 1, 2, -1, -4],), [(-1, -1, 2), (-1, 0, 1)]),  # distinct value triples
    ("three_sum", ([0, 0, 0, 0],), [(0, 0, 0)]),  # duplicates count once
    ("rod_cutting", ([1, 5, 8, 9], 4), 10),  # two pieces of 2: 5 + 5; uncut is 9
    ("rod_cutting", ([1, 5, 8, 9], 0), 0),  # the empty rod sells for nothing
    ("max_square_remainder", (4,), 8),  # Euler 120: even a, a(a - 2)
    ("max_square_remainder", (7,), 42),  # Euler 120: odd a, a(a - 1)
    ("triple_with_sum", (12,), (3, 4, 5)),  # Euler 9: the 3-4-5 perimeter
    ("triple_with_sum", (1000,), (200, 375, 425)),  # Euler 9: the perimeter-1000 answer
    ("abundant_sum_free", (24,), 23),  # Euler 23: only 24 = 12 + 12 is a sum below 25
    ("abundant_sum_free", (30,), 28),  # Euler 23: 24 and 30 = 12 + 18 covered
    ("balanced_mobius_ranges", (10,), -39),  # Euler 464: the interval balances of mu
    ("longest_prime_run_sum", ([2, 3, 5], 10), 5),  # Euler 50: [2, 3], not the composite whole
    (
        "longest_prime_run_sum",
        ([0, 0, 2, 1], 3),
        3,
    ),  # Euler 50: the whole run [0, 0, 2, 1] sums to the prime 3
    ("mtf", (b"\x05\x05\x05",), b"\x05\x00\x00"),  # rank 5 once, then it is at the front
    ("mtf", (b"\x00\x01\x00",), b"\x00\x01\x01"),  # 1 moves ahead of 0, so 0 is now second
    ("unmtf", (b"\x00\x01\x01",), b"\x00\x01\x00"),  # the inverse of the line above
    ("unmtf", (b"\x03\x00\x03",), b"\x03\x03\x02"),  # 3 moves to the front: the old 2 is third
    # the BWT of "banana" is "nnbaaa"; the inverse returns the smallest rotation
    ("inverse_burrows_wheeler_transform", ("nnbaaa",), "abanan"),
    # every rotation has the same BWT, so "ba" only tells us "ab" or "ba"
    ("inverse_burrows_wheeler_transform", ("ba",), "ab"),
    ("inverse_burrows_wheeler_transform", ("",), ""),
    ("run_length_encode", ([1, 1, 1, 2, 3],), [[3, 1], [1, 2], [1, 3]]),
    # runs do not merge across a gap: 0, 1, 0 is three runs
    ("run_length_encode", ([0, 1, 0],), [[1, 0], [1, 1], [1, 0]]),
    ("weighted_sums", ([2, 3], [5, 7]), [10, 31]),  # 2*5; 2*5 + 3*7
    ("weighted_window_sum", ([1, 2, 3], 2), [5, 8]),
    ("difference_array", (4, [[0, 2, 1], [1, 4, -2]]), [1, -1, -2, -2]),
    ("k_way_merge", ([[1, 4], [2, 3], [5]],), [1, 2, 3, 4, 5]),
    ("sum_over_subsets", ([1, 2, 3, 4],), [1, 3, 4, 10]),
    ("walsh_hadamard_transform", ([1, 2, 3, 4],), [10, -2, -4, 0]),  # Sylvester H_4 rows
    ("max_points_on_line", ([(0, 0), (1, 1), (2, 2), (0, 1)],), 3),
    ("coin_change_ways", ([1, 2, 5], 5), 4),
    ("stock_k_transactions", ([1, 4, 2, 5], 2), 6),
    ("min_jumps", ([2, 3, 0, 0],), 2),
    ("longest_common_prefix", (["abc", "abd", "ab"],), "ab"),
    ("count_palindromic_substrings", ("abba",), 6),
    ("topological_order", ([[1, 2], [], []],), [0, 1, 2]),
    ("decode_string", ("3[a]2[bc]",), "aaabcbc"),
    ("max_xor_subset", ([3, 5],), 6),
    ("median_two_sorted", ([1, 3], [2]), 2),
    ("dijkstra", ([[[1, 10], [2, 1]], [], [[1, 1]]],), [0, 2, 1]),
    ("spiral_diagonal_sum", (3,), 25),  # 9 2 3 / 8 1 4 / 7 6 5: 9 + 1 + 5 + 3 + 7
    ("spiral_diagonal_sum", (2,), 10),  # 4 1 / 3 2: no shared centre
    ("proper_divisors", (12,), [1, 2, 3, 4, 6]),
    ("proper_divisors", (1,), []),
    ("multiplicative_order", (2, 7), 3),  # 2, 4, 1
    ("multiplicative_order", (2, 6), None),  # gcd 2: not a unit
    ("count_smaller_after", ([5, 2, 6, 1],), [2, 1, 1, 0]),
    ("running_median", ([3, 1, 2, 4],), [3, 2.0, 2, 2.5]),
    ("range_sum_queries", ([1, 2, 3], [(0, 2), (-1, 9)]), [3, 3]),
    ("maximal_rectangle", ([[1, 1, 0], [1, 1, 1]],), 4),
    ("subarray_xor_k", ([1, 2, 3], 3), 2),  # [1, 2] and [3]
    ("longest_valid_parentheses", (")()())",), 4),
    ("celebrity", ([[0, 0], [1, 0]],), 0),
    ("four_sum_count", ([1, -1], [0], [0], [-1, 1]), 2),
    ("auc", ([1, 0], [1, 0]), 1.0),  # the positive is above the negative
    ("auc", ([0, 0], [1, 0]), 0.5),  # a tie counts half
    ("auc", ([], []), None),  # no class pair to compare
    ("drop_columns", (["abc", "de"], [1]), ["ac", "d"]),
    ("drop_columns", (["abc"], [-1, 5]), ["abc"]),  # out of range removes nothing
    ("benjamini_hochberg", ([0.01, 0.04, 0.03],), [0.03, 0.04, 0.04]),
    ("benjamini_hochberg", ([0.5, 0.01],), [0.5, 0.02]),
    ("max_bipartite_matching", ([[0, 1], [0]],), 2),  # left 0 must reroute to 1
    ("max_bipartite_matching", ([[0], [0]],), 1),  # both only reach right 0
    ("comparison_sort", (["b", "", "a"],), ["", "a", "b"]),  # str order, not ints
    ("comparison_sort", ([10**12, 0, 0.5],), [0, 0.5, 10**12]),  # wide range, floats
    # ties keep their order: the second row with a = 0 stays after the first
    (
        "sort_by_key",
        ([{"a": 1, "b": 0}, {"a": 0, "b": 1}, {"a": 0, "b": 2}], "a"),
        [{"a": 0, "b": 1}, {"a": 0, "b": 2}, {"a": 1, "b": 0}],
    ),
    ("matrix_trace", ([[1, 2], [3, 4]],), 5),
    ("matrix_trace", ([[1], [2]],), 1),  # tall: one diagonal cell
    ("set_matrix_zeroes", ([[0, 1], [1, 1]],), [[0, 0], [0, 1]]),
    ("submatrix_sum_k", ([[1, -1], [-1, 1]], 0), 5),  # two rows, two columns, the whole
    ("matrix_power", ([[1, 1], [1, 0]], 5), [[8, 5], [5, 3]]),
    ("matrix_power", ([[2]], 0), [[1]]),  # A^0 is the identity
    ("determinant", ([[1, 2], [3, 4]],), -2),
    ("determinant", ([],), 1),  # the empty product
    ("travelling_salesman", ([[0, 1, 9], [9, 0, 1], [1, 9, 0]],), 3),  # 0->1->2->0, not 27
    ("linear_solve", ([[2, 1], [1, 3]], [3, 5]), [Fraction(4, 5), Fraction(7, 5)]),
    ("linear_solve", ([[1, 2], [2, 4]], [1, 2]), None),  # singular
    ("tridiagonal_solve", ([0, 1], [2, 2], [1, 0], [3, 3]), [1.0, 1.0]),
    ("nth_permutation", ([0, 1, 2], 3), (1, 2, 0)),  # 012 021 102 120
    ("count_larger_perms", (2021,), 4),  # 2102 2120 2201 2210
    ("restricted_strings_count", (4,), 43),  # Euler 191's example
    ("subset_sum_counts", ([1, 2, 3],), [1, 1, 1, 2, 1, 1, 1]),  # 3 = {3} = {1, 2}
    ("prime_partition_count", (10,), 5),  # Euler 77
    ("permutation_rank", ([1, 2, 0],), 3),  # 012 021 102 120
    ("inverse_permutation", ([1, 2, 0],), [2, 0, 1]),
    ("is_permutation", ([0, 0, 1], [0, 1, 1]), False),  # same items, other counts
    ("permutation_parity", ([1, 2, 0],), 1),  # 3-cycle: two inversions
    ("triangle_max_path", ([[3], [7, 4], [2, 4, 6], [8, 5, 9, 3]],), 23),  # Euler 18 example
    ("collatz_longest", (10,), 9),  # Euler 14 example: 20 terms
    ("square_digit_chain_count", (10,), 7),  # 2..9 but 7
    ("digit_count_upto", (13, 1), 6),  # Euler 156: 1, 10, 11, 11, 12, 13
    ("next_poly_terms", ([1, 8, 27, 64],), [1, 15, 58, 125]),  # Euler 101: OP(k, k + 1) for n^3
    ("cube_roots_of_unity_count", (91,), 9),  # Euler 272: C(91) = 8, plus x = 1
    ("farey_count_between", (8,), 3),  # Euler 73: 3/8, 2/5, 3/7
    ("largest_idempotent", (6,), 4),  # Euler 407: idempotents 0, 1, 3, 4
    ("banded_solve", ([[2, 1], [1, 2]], [3, 3]), [1.0, 1.0]),
    ("chinese_remainder", ([1, 2], [3, 5]), 7),  # x = 7 mod 15
    ("sqrt_cf_period", (23,), 4),  # Euler 64: sqrt(23) = [4; overline{1,3,1,8}]
    ("pell_min_x", (7,), 8),  # Euler 66: 8^2 - 7*3^2 = 1
    ("tetration_mod", (2, 3, 3), 1),  # 2^2^2 = 16, 16 mod 3
    ("digit_sum_constrained_count", (3, 2), 4),  # 100, 101, 110, 200
    ("closest_pair_points", ([[0, 0], [3, 4]],), 25),  # 3-4-5 triangle squared
    ("is_bipartite", ([[1, 3], [0, 2], [1, 3], [0, 2]],), True),  # a 4-cycle
    ("longest_dag_path", ([[1, 2], [2], []],), 2),  # 0->1->2 beside 0->2
    (
        "stable_matching",
        ([[0, 1], [0, 1]], [[1, 0], [0, 1]]),
        [1, 0],
    ),  # recipient 0 prefers donor 1
    ("continued_fraction", (415, 93), [4, 2, 6, 7]),
    ("continued_fraction", (-1, 2), [-1, 2]),  # floor division, not truncation
    ("strongly_connected_components", ([[1], [0], []],), [0, 0, 2]),
    ("bridges", ([[1], [0, 2], [1]],), [[0, 1], [1, 2]]),  # a path: both edges
    ("articulation_points", ([[1, 2, 3], [0], [0], [0]],), [0]),  # a star's centre
    ("eulerian_trail", ([[1, 2], [0, 2], [0, 1]],), True),  # a triangle circuit
    ("eulerian_trail", ([[1, 2, 3], [0], [0], [0]],), False),  # four odd vertices
    ("minimum_spanning_tree", (3, [[0, 1, 1], [1, 2, 1], [0, 2, 5]]), 2),
    ("minimum_spanning_tree", (4, [[0, 1, 1], [2, 3, 1]]), None),  # disconnected
    ("max_flow", ([[[1, 1], [2, 1]], [[2, 1]], []], 0, 2), 2),
    ("max_flow", ([[[1, 5]], []], 0, 1), 5),
    ("from_chunks", ([1, 2, 3],), 321),  # 1 + 20 + 300
    ("from_chunks", ([0, 0, 1],), 100),  # leading zeros cost nothing
    ("column_agreement_pairs", ([[1, 2], [1, 3], [1, 2]],), 4),  # 3 pairs + 1 pair
    ("pairwise_gap_sum", ([3, 0, 1],), 6),  # 3 + 2 + 1
    ("shortest_cover_length", ("ababa",), 3),  # aba at 0 and 2
    ("interval_coloring", ([(0, 4), (2, 6), (8, 12)],), [0, 1, 0]),
    ("affine_prefix", ([0, 1, 2, 3], [1, 3, 5, 8]), 2),  # 8 leaves y = 2x + 1
    ("affine_prefix", ([0, 0, 1], [0, 1, 2]), 0),  # same x, different y
    ("affine_prefix", ([], []), -1),
    # A181391: each term is the distance to the previous occurrence of the last one
    ("van_eck", (10,), [0, 0, 1, 0, 2, 0, 2, 2, 1, 6]),
    # A003052 below 100: no j + digitsum(j) among them
    ("self_numbers", (100,), [1, 3, 5, 7, 9, 20, 31, 42, 53, 64, 75, 86, 97]),
    ("modular_inverse", (3, 10), 7),  # 3 * 7 = 21 = 1 (mod 10)
    ("modular_inverse", (2, 4), None),  # gcd 2: no inverse
    ("pairwise_xor_sum", ([1, 2, 3],), 6),  # 3 + 2 + 1
    ("min_swaps", ([2, 1, 0],), 1),  # swap 0 and 2
    ("min_swaps", ([1, 2, 0],), 2),  # a 3-cycle
    ("pslq", ([2, 3],), [3, -2]),  # 3*2 - 2*3 = 0; any relation is a multiple
    ("pslq", ([1, 2, 3],), [1, 1, -1]),  # 1 + 2 - 3; norm 3 beats [2, -1, 0], norm 5
    ("pslq", ([0, 0],), [0, 1]),  # many shortest: the lexicographically smallest
    ("connected_components", (4, [[0, 1], [2, 3]]), [0, 0, 2, 2]),  # two pairs
    ("connected_components", (4, [[3, 2], [2, 1], [1, 0]]), [0, 0, 0, 0]),  # all linked
    ("repeated_item", ([1, 2, True],), True),
    ("repeated_item", ([NAN, NAN],), True),  # one object: found by identity
    ("repeated_item", ([[0], [1]],), False),
    ("remove_occurrences", ([1, 1, 2], [1]), [1, 2]),  # one copy only
    ("remove_occurrences", ([1, 2, 1], [1, 1]), [2]),  # multiplicity in b counts
    ("bfs_distances", ([[1, 2], [2], [], []],), [0, 1, 1, -1]),
    ("bfs_distances", ([[1, 3], [2], [3], []],), [0, 1, 2, 1]),
    ("like_match", ("a\nb", "A%B"), True),  # case-insensitive and across a newline
    ("like_match", ("abc", "a_c"), True),
    ("like_match", (None, "%"), False),
    ("order_rows", ([{"a": 2}, {"a": 1}], [("a", False)]), [{"a": 1}, {"a": 2}]),
    (
        "order_rows",
        ([{"a": None}, {"a": 1}], [("a", True)]),
        [{"a": 1}, {"a": None}],
    ),  # NULL last even descending
    ("first_true", (0, 5, lambda x: x >= 3), 3),
    ("first_true", (5, 4, lambda x: True), None),
    ("group_rows", ([{"a": 1, "b": 1}, {"a": 1, "b": 2}], ["a"]), [{"a": 1, "count": 2}]),
    (
        "group_rows",
        ([{"a": 1, "b": 1}, {"a": 1, "b": 2}], ["a", "b"]),
        [{"a": 1, "b": 1, "count": 1}, {"a": 1, "b": 2, "count": 1}],
    ),
]


@pytest.mark.parametrize("spec, args, expected", HAND)
def test_oracle_matches_hand_derived_values(spec, args, expected):
    assert acl.SPECS[spec].oracle(*args) == expected


def test_every_spec_has_a_hand_derived_case():
    covered = {s for s, _a, _e in HAND}
    by_hand = {
        "two_sum",
        "drain",
        "window_sum",
        "interleave",
        "merge_two_sorted_lists",
        "prefix_max",
        "majority_vote",
        "cycle_detection",
        "counting_sort",
        "reversal_distance",
        "edge_components",
        "tree_distance_sums",
        "paint_spans",
        "overlap_count",
        "centered",
        "pareto_front",
    }  # hand-checked in test_problems.py / test_patterns.py / test_fuzzer_ports.py
    assert set(acl.SPECS) <= covered | by_hand


def test_regression_identify_array_return():
    """A function returning a numpy array must be 'not identified', not crash."""
    np = pytest.importorskip("numpy")

    def arr_fn(xs):
        return np.asarray(xs)

    assert acl.identify(arr_fn, 10_000)[0] is None
    spec = next(s for s in acl.SPECS.values() if s.arity == 1)
    cex, checked = spec.verify(arr_fn)
    assert cex is not None and checked == 0


def test_regression_same_behaviour_control():
    """Control: the comparison still accepts equal values and rejects unequal ones."""
    same = acl.same_behaviour
    assert same(("ok", [1, 2]), ("ok", [1, 2]))
    assert not same(("ok", [1, 2]), ("ok", [2, 1]))
    assert not same(("raise", "ValueError"), ("ok", 0))


def test_regression_library_impl_names_are_unique():
    """A repeated [[impl]] name is shadowed: name lookups find only the first."""
    names = [n for n, _s, _d, _src in acl.LIBRARY_SOURCES]
    assert len(names) == len(set(names))
