"""A counterexample prints the same text on every run.

Dogfooding: two `--json` reports of one file differed in `<function conv_ramp at 0x7f...>`.
"""

from __future__ import annotations

from quadfix.specs import Counterexample


def shift(x):
    return x


def test_regression_counterexample_text_has_no_address():
    assert " at 0x" in repr(shift)  # control
    text = str(Counterexample((shift, [shift]), {"f": shift}, ("ok", shift)))
    assert text == (
        "f(<function shift>, [<function shift>]) expected {'f': <function shift>}, "
        "got <function shift>"
    )
    assert str(Counterexample((shift,), 0, ("unknown", 0), "timed out")) == (
        "f(<function shift>) inconclusive: timed out"
    )


def test_other_hex_text_is_kept():
    """Falsification: only the address of an object's repr goes."""
    assert str(Counterexample(("at 0x1f",), "0x2", ("ok", " at 0x3"))) == (
        "f('at 0x1f') expected '0x2', got ' at 0x3'"
    )
