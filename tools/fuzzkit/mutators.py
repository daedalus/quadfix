"""Generic text/byte mutators and the oracles of the mutation targets.

Ported from daedalus/impactguard's fuzzkit: the text and byte operators are the
same; the interesting tokens and the targets are quadfix's.
"""

from __future__ import annotations

import hashlib
import json
import re
import traceback
from pathlib import Path
from typing import TYPE_CHECKING, Any

from .corpus import static_opts

if TYPE_CHECKING:
    import random

# ── mutate: seeded mutation-based fuzzing ────────────────────────────────────
#
# Start from valid programs (samples/, the library implementations), apply
# random byte/text mutations and check oracles. Runs are deterministic for a
# given --seed; failing inputs are written to --crash-dir and re-run with
# --replay.

# Tokens that break parsers, loop discovery or line accounting.
INTERESTING_TEXT = [
    "\x00",
    "\f",
    "\v",
    "\r",
    "\r\n",
    "\x85",
    "\u2028",
    "\ufeff",
    "\t",
    '"',
    "'",
    '"""',
    "\\",
    "(",
    ")",
    "[",
    "]",
    "{",
    "}",
    ":",
    ";",
    ",",
    "#",
    "\n\n",
    "é",
    "\U0001f600",
    "# quadfix false positive: fuzz\n",
    "def ",
    "async ",
    "await ",
    "class ",
    "lambda ",
    "for x in a:\n    ",
    "while q:\n    ",
    "i += 1\n",
    ".pop(0)",
    ".pop()",
    ".append(",
    ".index(",
    " in ",
    " not in ",
    "range(",
    "len(",
    "sorted(",
    "max (",
    "[::-1]",
    "[--3:]",
    ":=",
    "yield ",
    "return ",
    "break\n",
    "continue\n",
    "*",
    "**",
    "@",
]


def _rand_span(rng: random.Random, n: int) -> tuple[int, int]:
    if n == 0:
        return 0, 0
    start = rng.randrange(n)
    return start, min(n, start + rng.randint(1, max(1, min(64, n - start))))


def _op_insert(rng: random.Random, text: str, _seeds: list[str], _n: int, pos: int) -> str | None:
    """Insert an interesting token."""
    return text[:pos] + rng.choice(INTERESTING_TEXT) + text[pos:]


def _op_delete(rng: random.Random, text: str, _seeds: list[str], n: int, _pos: int) -> str | None:
    """Delete a random span."""
    if not n:
        return None
    a, b = _rand_span(rng, n)
    return text[:a] + text[b:]


def _op_duplicate_span(
    rng: random.Random, text: str, _seeds: list[str], n: int, _pos: int
) -> str | None:
    """Repeat a random span a few times."""
    if not n:
        return None
    a, b = _rand_span(rng, n)
    return text[:b] + text[a:b] * rng.randint(1, 8) + text[b:]


def _op_bracket_run(
    rng: random.Random, text: str, _seeds: list[str], _n: int, pos: int
) -> str | None:
    """Insert a run of brackets or operators (deep nesting / long chains)."""
    tok = rng.choice(["(", "[", "{", "(" * 2 + ")", " + 1", ".a()", "-", "    "])
    return text[:pos] + tok * rng.randint(2, 400) + text[pos:]


def _op_truncate(
    _rng: random.Random, text: str, _seeds: list[str], _n: int, pos: int
) -> str | None:
    """Cut the text off at a random position."""
    return text[:pos]


def _op_swap_lines(
    rng: random.Random, text: str, _seeds: list[str], _n: int, _pos: int
) -> str | None:
    """Swap two random lines."""
    lines = text.split("\n")
    if len(lines) > 1:
        i, j = rng.randrange(len(lines)), rng.randrange(len(lines))
        lines[i], lines[j] = lines[j], lines[i]
    return "\n".join(lines)


def _op_repeat_line(
    rng: random.Random, text: str, _seeds: list[str], _n: int, _pos: int
) -> str | None:
    """Duplicate one line many times."""
    lines = text.split("\n")
    if lines:
        i = rng.randrange(len(lines))
        lines[i:i] = [lines[i]] * rng.randint(1, 200)
    return "\n".join(lines)


def _op_indent_line(
    rng: random.Random, text: str, _seeds: list[str], _n: int, _pos: int
) -> str | None:
    """Indent or dedent one line by a level (moves statements between blocks)."""
    lines = text.split("\n")
    i = rng.randrange(len(lines))
    lines[i] = "    " + lines[i] if rng.random() < 0.5 else lines[i].removeprefix("    ")
    return "\n".join(lines)


def _op_splice(rng: random.Random, text: str, seeds: list[str], _n: int, pos: int) -> str | None:
    """Splice the tail of another seed onto this one."""
    if not seeds:
        return None
    other = rng.choice(seeds)
    return text[:pos] + other[rng.randint(0, len(other)) :]


def _op_codepoint(rng: random.Random, text: str, _seeds: list[str], n: int, pos: int) -> str | None:
    """Replace one character with a random code point."""
    if not n:
        return None
    cp = rng.choice(
        [rng.randint(0, 0x7F), rng.randint(0x80, 0xFFFF), rng.randint(0x10000, 0x10FFFF)]
    )
    ch = chr(cp) if not 0xD800 <= cp <= 0xDFFF else "?"
    return text[: pos % n] + ch + text[pos % n + 1 :]


def _op_line_endings(
    rng: random.Random, text: str, _seeds: list[str], _n: int, _pos: int
) -> str | None:
    """Swap line endings for CRLF, CR, form feeds or U+2028."""
    return text.replace("\n", rng.choice(["\r\n", "\r", "\n\f", "\u2028"]))


def _op_strip_whitespace(
    rng: random.Random, text: str, _seeds: list[str], _n: int, _pos: int
) -> str | None:
    """Remove indentation / whitespace."""
    return text.replace(rng.choice(["    ", "\t", " "]), "", rng.randint(1, 50))


def _op_clobber(rng: random.Random, text: str, _seeds: list[str], _n: int, pos: int) -> str:
    """Insert an identifier or number (also the fallback for inapplicable ops)."""
    return text[:pos] + rng.choice(["0", "9" * 40, "_", "a" * 300, "self", "None"]) + text[pos:]


_TEXT_OPS = [
    _op_insert,
    _op_delete,
    _op_duplicate_span,
    _op_bracket_run,
    _op_truncate,
    _op_swap_lines,
    _op_repeat_line,
    _op_indent_line,
    _op_splice,
    _op_codepoint,
    _op_line_endings,
    _op_strip_whitespace,
    _op_clobber,
]


def mutate_text(rng: random.Random, text: str, seeds: list[str]) -> str:
    """Apply one random text-level mutation."""
    n = len(text)
    op = _TEXT_OPS[rng.randrange(len(_TEXT_OPS))]
    pos = rng.randint(0, n)
    result = op(rng, text, seeds, n, pos)
    return result if result is not None else _op_clobber(rng, text, seeds, n, pos)


def _mutate_bytes(rng: random.Random, data: bytes) -> bytes:
    """Apply one raw byte mutation (bit flip / bad encoding / random byte)."""
    if not data:
        return bytes([rng.randrange(256)])
    buf = bytearray(data)
    op = rng.randrange(3)
    i = rng.randrange(len(buf))
    if op == 0:
        buf[i] ^= 1 << rng.randrange(8)
    elif op == 1:
        buf[i:i] = rng.choice(
            [b"\xff", b"\xc3", b"\xe2\x80", b"\xed\xa0\x80", b"\x00", b"\xef\xbb\xbf"]
        )
    else:
        buf[i] = rng.randrange(256)
    return bytes(buf)


def mutate_source(rng: random.Random, text: str, seeds: list[str]) -> bytes:
    """One to four text mutations, then a byte mutation one time in four."""
    for _ in range(rng.randint(1, 4)):
        text = mutate_text(rng, text, seeds)
    data = text.encode("utf-8", errors="surrogatepass")
    if rng.random() < 0.25:
        data = _mutate_bytes(rng, data)
    return data


# ── oracles ──────────────────────────────────────────────────────────────────

BOUND_RE = re.compile(r"O\(.+\)|suppressed")
SARIF_VERSION = "2.1.0"


def _line_ok(line: object, n_lines: int) -> bool:
    return isinstance(line, int) and 1 <= line <= n_lines


def _check_function(fn: Any, n_lines: int) -> str | None:
    """Oracle: one function entry keeps the shape the text, short and SARIF writers read.
    The defect goes before the colon, the function after it: campaign.problem_key."""
    if not isinstance(fn, dict) or not isinstance(fn.get("name"), str) or not fn["name"]:
        return f"malformed function entry {fn!r:.80}"
    name = fn["name"]
    if not _line_ok(fn.get("line"), n_lines):
        return f"function line outside the file: {name} line {fn.get('line')!r}, 1..{n_lines}"
    for key in ("estimated_bound", "nested_loop_bound"):
        if not isinstance(fn.get(key), str) or not BOUND_RE.fullmatch(fn[key]):
            return f"malformed {key}: {name} {fn.get(key)!r}"
    if not all(isinstance(h, str) for h in fn.get("hints", ())):
        return f"non-string hint: {name}"
    for hidden in fn.get("hidden_costs", ()):
        if not _line_ok(hidden.get("line"), n_lines):
            line = hidden.get("line")
            return f"hidden cost line outside the file: {name} line {line!r}, 1..{n_lines}"
    return None


def check_report(report: Any, src: str) -> str | None:
    """Oracle: analyze_program's report is well formed, JSON-serialisable and
    exports to SARIF with every result at a real line."""
    from quadfix.analysis import FailOn, blocking_findings
    from quadfix.sarif import to_sarif_many

    n_lines = len(src.splitlines()) + 1  # splitlines counts every line break Python knows
    if not isinstance(report, dict) or not isinstance(report.get("functions"), list):
        return f"malformed report {report!r:.80}"
    for fn in report["functions"]:
        problem = _check_function(fn, n_lines)
        if problem:
            return problem
    json.dumps(report, default=str)
    sarif = to_sarif_many([report])
    if sarif.get("version") != SARIF_VERSION or len(sarif.get("runs", ())) != 1:
        return f"malformed SARIF envelope {sarif.get('version')!r}"
    for result in sarif["runs"][0]["results"]:
        line = result["locations"][0]["physicalLocation"]["region"]["startLine"]
        if not _line_ok(line, n_lines):
            return f"SARIF result {result['ruleId']} at line {line} outside 1..{n_lines}"
    findings = blocking_findings([report], set(FailOn))
    if not all(isinstance(f, str) and f.startswith(report["file"]) for f in findings):
        return f"malformed short finding in {findings[:2]!r:.120}"
    return None


def run_analyze_target(path: Path) -> str | None:
    """Static analysis of one file, read as `quadfix analyze` reads it."""
    from quadfix.analysis import analyze_program

    try:
        src = path.read_text(encoding="utf-8")
    except UnicodeDecodeError:
        return None  # documented rejection: _read_source reports it, exit 2
    return check_report(analyze_program(str(path), src, static_opts()), src)


FEW_EDITS = 3  # up to this many, splicing each edit is cheaper than one join (interleaved min-of-9)


def _splice(data: bytes, ordered: list) -> str:
    # quadfix false positive: reports O(n^2), and it is O(len * edits), but apply_edits calls it
    # only for at most FEW_EDITS edits or for overlapping ones.
    # One buffer copy per edit, last start first.
    for e in ordered:
        data = data[: e.start] + e.text.encode() + data[e.end :]
    return data.decode("utf-8", errors="surrogatepass")


def apply_edits(src: str, edits: list) -> str:
    """Apply byte-range edits (tree-sitter offsets) back to front."""
    data = src.encode("utf-8", errors="surrogatepass")
    # by end too, as in analysis._spliced: an insert goes in after the replacement at its start
    ordered = sorted(edits, key=lambda e: (e.start, e.end), reverse=True)
    if len(ordered) <= FEW_EDITS:
        return _splice(data, ordered)

    # quadfix false positive: reports O(n^2) for the slices in the loop, but they are disjoint
    # pieces of data: together one copy of it.
    # last piece first: one join instead of a copy per edit, as in analysis._rewritten_source
    pieces, pos = [], len(data)
    for e in ordered:
        if e.end > pos:  # overlapping edits: apply one at a time on the shifting buffer
            return _splice(data, ordered)
        pieces += [data[e.end : pos], e.text.encode()]
        pos = e.start
    pieces.append(data[:pos])
    pieces.reverse()
    return b"".join(pieces).decode("utf-8", errors="surrogatepass")


def _compiles(src: str) -> bool:
    try:
        compile(src, "<fuzz>", "exec")
    except (SyntaxError, ValueError, MemoryError, RecursionError):
        # ValueError: NUL bytes; the last two: nested too deep for CPython's compiler
        return False
    return True


def _check_edit_ranges(edits: list, size: int) -> str | None:
    end = 0
    for e in sorted(edits, key=lambda e: (e.start, e.end)):
        if not 0 <= e.start <= e.end <= size:
            return f"edit {e.pattern} range {e.start}..{e.end} outside 0..{size}"
        if e.start < end:
            return f"edit {e.pattern} at {e.start} overlaps the previous edit ending at {end}"
        end = e.end
    return None


def run_mechanical_target(src: str) -> str | None:
    """Oracle: mechanical edits stay in range, never overlap, and keep a
    compiling program compiling."""
    # quadfix false positive: reports O(n*src), but each function's edits come from its own body
    # (own_walk; nested defs are their own targets): one pass over the program.
    from quadfix.air import ts_parse
    from quadfix.mechanical import mechanical_edits
    from quadfix.targets import discover_functions

    edits = [
        e for t in discover_functions(ts_parse(src, strict=False)) for e in mechanical_edits(t.node)
    ]
    if not edits:
        return None
    problem = _check_edit_ranges(edits, len(src.encode("utf-8", errors="surrogatepass")))
    if problem:
        return problem
    rewritten = apply_edits(src, edits)
    if _compiles(src) and not _compiles(rewritten):
        patterns = ", ".join(sorted({e.pattern for e in edits}))
        return f"{patterns} rewrite broke a compiling program"
    return None


def crash_key(exc: BaseException) -> str:
    """Deduplicate crashes by exception type and innermost quadfix frame."""
    frames = [f for f in traceback.extract_tb(exc.__traceback__) if "quadfix" in f.filename]
    where = f"{Path(frames[-1].filename).name}:{frames[-1].lineno}" if frames else "?"
    return f"{type(exc).__name__}@{where}"


def save_crash(crash_dir: Path, target: str, ext: str, data: bytes) -> Path:
    crash_dir.mkdir(parents=True, exist_ok=True)
    digest = hashlib.sha256(data).hexdigest()[:12]
    path = crash_dir / f"{target}__{digest}{ext}"
    path.write_bytes(data)
    return path
