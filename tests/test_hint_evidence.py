"""Tests for library-evidence hint suffixes, the machine-readable AIR pattern
tags, and the fast-form certificate."""

from __future__ import annotations

import quadfix.acl as acl


def air(src):
    return acl.extract_air(src)


def test_membership_hint_carries_library_evidence():
    src = "def f(a):\n    seen = []\n    for x in a:\n        if x in seen:\n            return True\n        seen.append(x)\n    return False\n"
    hints = air(src).hints
    assert any("keep a set alongside" in h for h in hints)
    assert any("library corpus:" in h and "set/dict" in h for h in hints)


def test_generic_pairwise_hint_names_no_direction():
    src = (
        "def g(a):\n    n = len(a)\n    best = 0\n"
        "    for i in range(n):\n        for j in range(i + 1, n):\n            if a[i] < a[j]:\n                best = a[i] + a[j]\n    return best\n"
    )
    hints = [h for h in air(src).hints if "pairwise loops" in h]
    assert hints and all("library corpus:" not in h for h in hints)


def test_tags_match_the_patterns_present():
    membership = "def f(a):\n    seen = []\n    for x in a:\n        if x in seen:\n            return True\n        seen.append(x)\n    return False\n"
    assert air(membership).tags == ["membership"]
    counting = "def h(xs):\n    total = 0\n    i = 0\n    while i < len(xs):\n        total += xs[i]\n        i += 1\n    return total\n"
    assert air(counting).tags == ["counting_while"]
    backward = (
        "def b(a):\n    out = []\n    for i in range(len(a)):\n        j = i - 1\n"
        "        while j >= 0 and a[j] >= a[i]:\n            j -= 1\n        out.append(j)\n    return out\n"
    )
    assert "backward_scan" in air(backward).tags


def test_tags_carry_the_line_level_patterns_together():
    src = (
        "def f(a):\n    seen = []\n    for x in a:\n        if x in seen:\n            return True\n"
        "        seen.append(x)\n    i = 0\n    while i < len(a):\n        i += 1\n    return False\n"
    )
    assert air(src).tags == ["counting_while", "membership"]


def fast_form(src):
    return acl.fast_form_certificate(air(src))


def test_fast_form_certificate_holds_for_amortized_container_state():
    src = (
        "def f(a):\n    st = []\n    out = []\n    for i, x in enumerate(a):\n"
        "        while st and a[st[-1]] > x:\n            st.pop()\n"
        "        out.append(st[-1] if st else -1)\n        st.append(i)\n    return out\n"
    )
    assert fast_form(src)


def test_fast_form_certificate_never_holds_with_a_hidden_cost():
    # the certificate must skip dynamic work only, never suppress a finding:
    # a hidden cost on the same shape still means full analysis
    src = (
        "def f(a):\n    st = []\n    out = []\n    for i, x in enumerate(a):\n"
        "        while st and a[st[-1]] > x:\n            st.pop()\n"
        "        if x in out:\n            return None\n"
        "        out.append(st[-1] if st else -1)\n        st.append(i)\n    return out\n"
    )
    assert not fast_form(src)


def test_fast_form_certificate_requires_amortized_state():
    src = "def f(a):\n    for x in a:\n        if x in a:\n            return True\n    return False\n"
    assert not fast_form(src)


def test_control_certificate_never_fires_on_slow_library_impls():
    # rule 19: the measured control (0 of 98 rewritten-slow library impls in
    # the signal analysis) as a regression test on known-slow forms. If one
    # of these ever carries the certificate, the dynamic skip would hide a
    # real finding. (Static classes are no proxy here: an amortized fast form
    # like interleave_stack also has an O(n^2)-looking bound, and fires.)
    slow_forms = [
        (name, src)
        for name, spec, decoy, src in acl.LIBRARY_SOURCES
        if not decoy and name in ("pmax_scan", "profit_pairs", "nearest_scan", "psum_pairs")
    ]
    assert slow_forms  # the control must have something to check
    for name, src in slow_forms:
        assert not fast_form(src), name


def test_control_no_reference_library_impl_carries_the_certificate():
    # the corpus-wide control: per spec, the first non-decoy impl is the
    # reference. If one carried the certificate, its dynamic work would be
    # skipped and a real finding could be hidden.
    first = {}
    for name, spec, decoy, src in acl.LIBRARY_SOURCES:
        if not decoy and spec not in first:
            first[spec] = (name, src)
    assert len(first) > 100  # the control must have something to check
    assert not [name for name, src in first.values() if fast_form(src)]
