"""Regression guard: a decoy its spec's exhaustive cases miss is caught only by
random cases. It must be caught under any seed, not by luck of seed 1234, so a
later spec edit cannot leave it alive behind one lucky draw."""

from __future__ import annotations

import random

import pytest

import quadfix.acl as acl
from quadfix.common import copy_args, load, run_safe, same_behaviour
from quadfix.specs import Spec

SEEDS = range(1, 21)  # alternative seeds for the random cases; the spec uses 1234


def first_failure(spec: Spec, fn, cases) -> tuple | None:
    """First case where fn differs from the oracle, or None."""
    for args in cases:
        expected = ("ok", spec.oracle(*copy_args(args)))
        if not same_behaviour(run_safe(fn, args), expected):
            return args
    return None


def surviving_seeds(spec: Spec, fn) -> list[int]:
    """Seeds whose random cases all agree with the oracle on fn."""
    return [s for s in SEEDS if first_failure(spec, fn, spec._random(random.Random(s))) is None]


def random_only_decoys() -> list[tuple[str, str, str]]:
    """(name, spec, src) of every decoy no exhaustive case catches."""
    out = []
    for name, spec_name, decoy, src in acl.LIBRARY_SOURCES:
        if not decoy:
            continue
        spec = acl.SPECS[spec_name]
        if first_failure(spec, load(src, f"seeds:{name}"), spec._exhaustive()) is None:
            out.append((name, spec_name, src))
    return out


RANDOM_ONLY = random_only_decoys()
REFERENCE = {spec: src for _n, spec, decoy, src in acl.LIBRARY_SOURCES if not decoy}

# toy spec: identity on small lists; exhaustive cases are short, random ones long
TOY_LONG = 10  # random lists have this many items; exhaustive ones fewer
TOY_SPEC = Spec(
    "toy_identity",
    1,
    "identity",
    lambda a: list(a),
    lambda: [([],), ([1],), ([1, 2],)],
    lambda rng: [([rng.randint(0, 9) for _ in range(TOY_LONG)],)],
    lambda n, rng: [(list(range(n)),)],
)
IDENTITY = "def ident(a):\n    return list(a)\n"
LONG_ONLY = f"def ident(a):\n    return list(a) if len(a) < {TOY_LONG} else []\n"
# wrong only when the first item is 0: some seeds draw it, others do not
ZERO_FIRST = "def ident(a):\n    return [] if a and a[0] == 0 else list(a)\n"


def test_control_reference_survives_every_seed():
    # the oracle's own copy agrees under every seed: the check can pass
    assert surviving_seeds(TOY_SPEC, load(IDENTITY, "toy:ident")) == list(SEEDS)


def test_falsification_random_only_decoy_dies_under_every_seed():
    fn = load(LONG_ONLY, "toy:long")
    assert first_failure(TOY_SPEC, fn, TOY_SPEC._exhaustive()) is None
    assert surviving_seeds(TOY_SPEC, fn) == []


def test_adversarial_seed_dependent_decoy_is_reported():
    # caught by some seeds only: the seeds that miss it must be listed
    fn = load(ZERO_FIRST, "toy:zero")
    rngs = {s: random.Random(s).randint(0, 9) for s in SEEDS}
    expected = [s for s in SEEDS if rngs[s] != 0]
    assert surviving_seeds(TOY_SPEC, fn) == expected
    assert 0 < len(expected) < len(SEEDS)


def test_library_has_random_only_decoys():
    # if none remain the parametrized test below checks nothing
    assert len(RANDOM_ONLY) >= 1


@pytest.mark.parametrize("name,spec_name,src", RANDOM_ONLY, ids=[r[0] for r in RANDOM_ONLY])
def test_random_only_decoy_dies_under_every_seed(name, spec_name, src):
    spec = acl.SPECS[spec_name]

    # control: a non-decoy impl of the same spec survives every seed
    reference = load(REFERENCE[spec_name], f"seeds:ref:{spec_name}")
    assert surviving_seeds(spec, reference) == list(SEEDS)

    assert surviving_seeds(spec, load(src, f"seeds:{name}")) == []
