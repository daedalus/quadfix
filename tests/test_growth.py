"""Unit tests for cost growth from line counts (growth.py)."""

import math

import pytest

from quadfix.growth import bound_rank, degree, fit_slope


def test_regression_fit_slope_is_nan_for_one_size_or_repeated_sizes():
    assert math.isnan(fit_slope([50], [10]))
    assert math.isnan(fit_slope([50, 50, 50], [1, 2, 3]))
    assert fit_slope([1, 2, 4], [1, 4, 16]) == pytest.approx(2.0)


def test_regression_fit_slope_accepts_a_zero_size():
    # math.log(0) used to raise ValueError
    assert fit_slope([0, 1, 2], [0, 1, 2]) == pytest.approx(1.0)


def test_regression_bound_rank_orders_log_above_constant():
    assert bound_rank("O(log n)") > bound_rank("O(1)")
    assert bound_rank("O(n log n)") > bound_rank("O(n)")


def test_regression_between_n_and_n_squared_rounds_up():
    assert degree("between n and n^2") == 2
