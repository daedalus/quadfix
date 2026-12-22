"""Known problems in another calling convention: parameters in another order, the
result in another format. An adapted Spec is a view of one in SPECS, so every
check (identify, guards, re-verification) runs on it as on any other."""

from __future__ import annotations

import functools
import itertools
import re
from collections.abc import Callable, Iterable

from .air import ts_function, ts_parse, ts_text
from .common import copy_args, same_behaviour
from .specs import SPECS, ProofDomain, Spec

SAME = "same"
RESULT = "_found"  # the wrapper's local: the unconverted result

# format name -> the caller's result from the spec's, as an expression over
# RESULT. The same text is evaluated here and spliced into the rewrite. One that
# raises (list(5)) does not apply. Order matters: the first that fits is taken.
CONVERSIONS: dict[str, str] = {
    SAME: "_found",
    # the same number in another type: a flag returned as 1 or 0, a total as 6.0
    "int": "int(_found)",
    "float": "float(_found)",
    "ints": "[int(_x) for _x in _found]",
    "floats": "[float(_x) for _x in _found]",
    "list": "None if _found is None else list(_found)",
    "tuple": "None if _found is None else tuple(_found)",
    "lists": "[list(_x) for _x in _found]",
    "tuples": "[tuple(_x) for _x in _found]",
    "one-based": "None if _found is None else _found + 1",
    "one-based list": "None if _found is None else [_i + 1 for _i in _found]",
    "one-based tuple": "None if _found is None else tuple(_i + 1 for _i in _found)",
    # nothing found is told by another value than None
    "or -1": "-1 if _found is None else _found",
    "or (-1, -1)": "(-1, -1) if _found is None else _found",
    "or ()": "() if _found is None else _found",
    "or []": "[] if _found is None else _found",
    "or False": "False if _found is None else _found",
    "list or [-1, -1]": "[-1, -1] if _found is None else list(_found)",
    "list or []": "[] if _found is None else list(_found)",
    "one-based list or []": "[] if _found is None else [_i + 1 for _i in _found]",
    "None for -1": "None if _found == -1 else _found",
    # whether, not what
    "found": "_found is not None",
    "not found": "_found is None",
    "not -1": "_found != -1",
    "negated": "not _found",
    "nonzero": "bool(_found)",
    "length": "len(_found)",
}
_CONVERT: dict[str, Callable] = {
    name: eval(f"lambda {RESULT}: {text}")  # noqa: S307 - the constants above
    for name, text in CONVERSIONS.items()
}
SAME_ANSWER_LIMIT = 200  # cases with one answer so far before a spec is given up
MAX_ORDERED_ARITY = 3  # 4 arguments have 24 orders: not worth the probes
_NAME_RE = re.compile(r"(?P<base>\w+)\[(?:args (?P<order>[\d,]+))?(?:; )?(?P<conversion>.*)\]")


def same_types(got, want) -> bool:
    """Equal results of the same types: `==` calls 1 and True equal, a caller of
    the rewrite can tell. Lists and tuples are compared item by item. Equal numbers
    that print alike (3 and Fraction(3, 1)) pass."""
    if type(got) is not type(want):
        return got == want and str(got) == str(want)
    if type(got) not in (list, tuple):
        return True
    return len(got) == len(want) and all(map(same_types, got, want))


def has_bool(x) -> bool:
    """Is there a bool in x or its lists and tuples?"""
    if type(x) in (list, tuple):
        return any(map(has_bool, x))
    return isinstance(x, bool)


def types_agree(args: tuple, got, want) -> bool:
    """same_types, except where the input holds a bool: of two equal items, True
    and 1, either may be the median, and == is all a specification fixes."""
    return same_types(got, want) or has_bool(args)


class AdaptedSpec(Spec):
    """`base` with its cases reordered and its expected values converted.
    order[i] is the base argument the caller passes i-th."""

    def __init__(self, base: Spec, order: tuple[int, ...], conversion: str):
        self.base = base
        self.order = order
        # base argument i is the caller's inverse[i]-th
        self.inverse = sorted(range(len(order)), key=order.__getitem__)
        self.conversion = conversion
        self.swapped = order != tuple(range(base.arity))
        parts = [f"args {','.join(map(str, order))}"] if self.swapped else []
        parts += [conversion] if conversion != SAME else []
        super().__init__(
            f"{base.name}[{'; '.join(parts)}]",
            base.arity,
            base.description,
            self._answer,
            None,
            None,
            self._worst,
            base.proof_domain,
            base.timed,
            base.guarded,
            min_len=base.min_len,
        )
        # the prover fills (list, second) in that order: proof_view undoes a swap
        # of two; for more, no domain fits
        if self.swapped and base.arity != 2:
            self.proof_domain = ProofDomain(nested=True)

    def reorder(self, args: tuple) -> tuple:
        """Base arguments -> the caller's."""
        return tuple(args[i] for i in self.order)

    def convert(self, result):
        return _CONVERT[self.conversion](result)

    def _answer(self, *args):
        base_args = [args[i] for i in self.inverse]
        return self.convert(self.base.oracle(*base_args))

    def _worst(self, n, rng):
        return [self.reorder(args) for args in self.base.worst(n, rng)]

    def cases(self):
        if self._cases is None:
            self._cases = tuple(
                [(self.reorder(args), self.convert(copy_args((want,))[0])) for args, want in part]
                for part in self.base.cases()
            )
        return self._cases

    def iter_cases(self):
        yield from itertools.chain(*self.cases())

    def proof_view(self, fn: Callable) -> Callable:
        if not self.swapped or self.arity != 2:
            return fn
        return lambda first, second: fn(second, first)

    def wrap(self, src: str) -> str:
        """A base replacement, in the caller's convention: one function, with the
        replacement nested in it. The outer names cannot clash with its own."""
        inner = ts_text(ts_function(ts_parse(src)).child_by_field_name("name"))
        outer = [f"_arg{i}" for i in range(self.arity)]
        call = ", ".join(outer[i] for i in self.inverse)
        body = "\n".join(f"    {line}".rstrip() for line in src.strip("\n").split("\n"))
        return (
            f"def adapted({', '.join(outer)}):\n{body}\n\n"
            f"    {RESULT} = {inner}({call})\n"
            f"    return {CONVERSIONS[self.conversion]}\n"
        )


@functools.cache
def adapted_spec(base: Spec, order: tuple[int, ...], conversion: str) -> AdaptedSpec:
    return AdaptedSpec(base, order, conversion)


def spec_named(name: str) -> Spec:
    """The spec a report names: one of SPECS, or a view of one, e.g.
    `two_sum[args 1,0; found]`."""
    if name in SPECS:
        return SPECS[name]
    match = _NAME_RE.fullmatch(name)
    if match is None:
        raise KeyError(name)
    base = SPECS[match["base"]]
    order = tuple(map(int, match["order"].split(","))) if match["order"] else range(base.arity)
    return adapted_spec(base, tuple(order), match["conversion"] or SAME)


def argument_orders(arity: int) -> Iterable[tuple[int, ...]]:
    """The caller's own order first."""
    # quadfix false positive: reports O(n^2) for the permutations of at most
    # MAX_ORDERED_ARITY arguments.
    if arity > MAX_ORDERED_ARITY:
        return [tuple(range(arity))]
    return itertools.permutations(range(arity))


def _fits(args: tuple, got, expected, conversion: str) -> bool:
    try:
        want = _CONVERT[conversion](expected)
    except (TypeError, ValueError, OverflowError):  # list(5), "ab" + 1: no such format
        return False
    return same_behaviour(got, ("ok", want)) and types_agree(args, got[1], want)


def match_conversion(
    run: Callable[[tuple], object], base: Spec, order: tuple[int, ...]
) -> str | None:
    """The first format in which `run` gives base's result on every case, with
    arguments in `order`; None if there is none. One call per case, whatever the
    number of formats, and most specs end at the first case."""
    # quadfix false positive: reports O(n^2) for cases x formats; the formats are the
    # fixed CONVERSIONS and the cases a spec's own fixed set.
    left = list(CONVERSIONS)
    answers: set[str] = set()
    for tried, (args, expected) in enumerate(base.iter_cases()):
        # one answer for every case ("is not None" of a spec that never gives None)
        # is no evidence, and running every case to learn so took a minute
        if tried >= SAME_ANSWER_LIMIT and len(answers) < 2:
            return None
        got = run(tuple(args[i] for i in order))
        left = [c for c in left if _fits(args, got, expected, c)]
        if not left:
            return None
        if len(answers) < 2:
            answers.add(repr(_CONVERT[left[0]](expected)))
    return left[0] if len(answers) > 1 else None


def typed_spec(run: Callable[[tuple], object], spec: Spec) -> Spec:
    """The view of a matched spec whose results have run's types: identify()
    compares with ==, so `return 1` matches a spec that says True. The spec itself
    if no format fits."""
    order = tuple(range(spec.arity))
    conversion = match_conversion(run, spec, order)
    return spec if conversion is None else adapted_spec(spec, order, conversion)
