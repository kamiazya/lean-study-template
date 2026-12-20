#!/usr/bin/env python3
"""Check the axioms that the theorems of a Lean study depend on.

The study keeps a file (by default ``axioms.lean``) that imports the library
and runs ``#print axioms NAME`` for every theorem it claims. This script runs
that file with ``lake env lean``, parses Lean's answers, and fails when

* the file contains anything but the allowed forms (see below), checked
  before Lean runs,
* the file lists no theorem,
* Lean exits with an error,
* a listed theorem has no answer in Lean's output,
* a theorem depends on ``sorryAx``, or
* a theorem depends on an axiom outside the allowed list.

Only the Python standard library is used.
"""

from __future__ import annotations

import argparse
import re
import subprocess
import sys
from dataclasses import dataclass

SORRY = "sorryAx"

# Lean wraps long lists, so the list may span several lines. Names may contain
# `'` (for example `foo'`), so the name ends at the first `' depends` / `' does`.
# The name never crosses a line break; otherwise a match could start at an
# earlier `does not depend` line and swallow it into the next name.
# A line may start with `FILE:LINE:COL: info: `.
_PREFIX = r"^(?:\S+:\d+:\d+: info: )?"
_DEPENDS = re.compile(_PREFIX + r"'([^\n]+?)' depends on axioms:\s*\[(.*?)\]", re.DOTALL | re.MULTILINE)
_NONE = re.compile(_PREFIX + r"'(.+?)' does not depend on any axioms", re.MULTILINE)

# --- Allowed forms of the axioms file -------------------------------------------------
#
# The answers are trusted only if the file does nothing but ask for them, so the
# file is read with a small grammar before Lean runs, and anything else is
# rejected. Each line, after comments are removed, is exactly one of
#
#   (blank)
#   import IDENT             only before every other command
#   open IDENT               one namespace, no `in`, `hiding`, `renaming`, `(...)`
#   #print axioms IDENT
#   /-! ... -/               a module doc comment, alone on its lines
#
# Comments are `-- ...` to the end of the line and `/- ... -/`, which nest as in
# Lean. `/-- ... -/` (a declaration doc comment) is rejected. Outside comments
# only the space and the newline separate tokens. A tab, a carriage return and
# any other control character are rejected anywhere, comments included; any other
# Unicode space is rejected outside comments.
# IDENT is a Lean identifier: dot-separated parts, each either `«...»` on one
# line or a Lean atomic name (the character classes of Lean's `isIdFirst` and
# `isIdRest`).

_MODULE_DOC = "\x01"  # stands for a module doc comment; raw control characters are rejected

_LETTER_LIKE = (
    "\u03b1-\u03ba\u03bc-\u03c9"  # lower Greek except lambda
    "\u0391-\u039f\u03a1\u03a2\u03a4-\u03a9"  # upper Greek except Pi and Sigma
    "\u03ca-\u03fb"  # Coptic
    "\u1f00-\u1ffe"  # polytonic Greek
    "\u2100-\u214f"  # letterlike symbols
    "\U0001d49c-\U0001d59f"  # script, double-struck, Fraktur
    "\u00c0-\u00d6\u00d8-\u00f6\u00f8-\u00ff"  # Latin-1 letters except multiplication and division signs
    "\u0100-\u017f"  # Latin Extended-A
)
_SUBSCRIPT = "\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c"
_ID_FIRST = "A-Za-z_" + _LETTER_LIKE
_ID_REST = "A-Za-z0-9_'!?" + _LETTER_LIKE + _SUBSCRIPT
_PART = rf"(?:[{_ID_FIRST}][{_ID_REST}]*|«[^»\n]+»)"
_IDENT = rf"{_PART}(?:\.{_PART})*"
_IMPORT_LINE = re.compile(rf" *import +({_IDENT}) *")
_OPEN_LINE = re.compile(rf" *open +({_IDENT}) *")
_PRINT_LINE = re.compile(rf" *#print +axioms +({_IDENT}) *")
_DOC_LINE = re.compile(rf" *{_MODULE_DOC} *")


class FormError(ValueError):
    """The axioms file contains something other than the allowed forms."""

    def __init__(self, line: int, message: str) -> None:
        super().__init__(f"line {line}: {message}")
        self.line = line


def _code_only(source: str) -> str:
    """Blank out comments (keeping newlines), the way Lean's scanner reads them.

    A module doc comment becomes `_MODULE_DOC` at its start. `«...»` is copied
    as it is, since `--` or `/-` inside it do not start a comment.
    """
    for number, text in enumerate(source.split("\n"), start=1):
        for ch in text:
            if ch == "\t":
                raise FormError(number, "tab character (use spaces)")
            if ch == "\r":
                raise FormError(number, "carriage return (use LF line endings)")
            if ord(ch) < 0x20 or ord(ch) == 0x7F:
                raise FormError(number, f"control character U+{ord(ch):04X}")
    out: list[str] = []
    i, n = 0, len(source)
    line = 1
    while i < n:
        if source.startswith("--", i):
            j = source.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
        elif source.startswith("/-", i):
            start = line
            if source.startswith("/--", i):
                raise FormError(line, "declaration doc comment `/--` (use `--` or `/- -/`)")
            out.append(_MODULE_DOC if source.startswith("/-!", i) else " ")
            out.append(" ")
            # Lean's `whitespace` reads the character after `/-` only to rule out
            # `/--` and `/-!`, then skips it unread, so `/-/-` opens ONE level.
            # For `/-!` the skipped character is the `!` itself.
            if i + 2 >= n:
                raise FormError(start, "unterminated block comment")
            out.append("\n" if source[i + 2] == "\n" else " ")
            line += source[i + 2] == "\n"
            k, depth = i + 3, 1
            while depth:
                if k >= n:
                    raise FormError(start, "unterminated block comment")
                if source.startswith("-/", k):
                    depth -= 1
                    step = 2
                elif source.startswith("/-", k):
                    depth += 1
                    step = 2
                else:
                    step = 1
                for ch in source[k : k + step]:
                    out.append("\n" if ch == "\n" else " ")
                    line += ch == "\n"
                k += step
            i = k
        elif source[i] == "«":
            j = source.find("»", i)
            newline = source.find("\n", i)
            if j < 0 or 0 <= newline < j:
                raise FormError(line, "unterminated `«`")
            out.append(source[i : j + 1])
            i = j + 1
        else:
            out.append(source[i])
            line += source[i] == "\n"
            i += 1
    return "".join(out)


def parse_axioms_file(source: str) -> list[str]:
    """Return the names passed to `#print axioms`, or raise FormError.

    Fails closed: a line that is not exactly one allowed form is rejected.
    """
    names: list[str] = []
    seen_command = False
    for number, line in enumerate(_code_only(source).split("\n"), start=1):
        if not line.strip(" "):
            continue
        if m := _IMPORT_LINE.fullmatch(line):
            if seen_command:
                raise FormError(number, "`import` after a command")
            continue
        seen_command = True
        if m := _PRINT_LINE.fullmatch(line):
            names.append(m.group(1))
        elif _OPEN_LINE.fullmatch(line) or _DOC_LINE.fullmatch(line):
            pass
        else:
            odd = [c for c in line if not (c.isascii() and c.isprintable()) and c != _MODULE_DOC]
            hint = f" (character U+{ord(odd[0]):04X})" if odd and odd[0].isspace() else ""
            raise FormError(
                number,
                "not an allowed form (import, open, #print axioms, comment, blank)"
                + hint
                + ": "
                + line.strip(" ").replace(_MODULE_DOC, "/-!"),
            )
    return names


@dataclass
class Row:
    name: str
    axioms: list[str] | None  # None: no answer found in Lean's output
    bad: list[str]

    @property
    def ok(self) -> bool:
        return self.axioms is not None and not self.bad


def requested_names(source: str) -> list[str]:
    """Names passed to `#print axioms`, ignoring comments. Raises FormError."""
    return parse_axioms_file(source)


def parse_output(output: str) -> dict[str, list[str]]:
    """Map each theorem name in Lean's output to its axioms.

    When a name has more than one answer (for example one printed by the file
    itself), the axioms of all of them are kept, so a later line can add an
    axiom but never hide one.
    """
    result: dict[str, list[str]] = {}

    def add(name: str, axioms: list[str]) -> None:
        known = result.setdefault(name, [])
        known.extend(a for a in axioms if a not in known)

    for match in _DEPENDS.finditer(output):
        items = [a.strip() for a in match.group(2).replace("\n", " ").split(",")]
        add(match.group(1), [a for a in items if a])
    for match in _NONE.finditer(output):
        add(match.group(1), [])
    return result


def _lookup(name: str, answers: dict[str, list[str]]) -> list[str] | None:
    # `#print axioms foo` inside an opened namespace prints the full name.
    suffixed = [v for k, v in answers.items() if k.endswith("." + name)]
    if name not in answers:
        return suffixed[0] if len(suffixed) == 1 else None
    # An exact key does not hide an answer under a full name that ends in it:
    # their axioms are judged together, so either one can only add axioms.
    merged = list(answers[name])
    for axioms in suffixed:
        merged.extend(a for a in axioms if a not in merged)
    return merged


def check(names: list[str], answers: dict[str, list[str]], allowed: set[str]) -> list[Row]:
    rows = []
    for name in names:
        axioms = _lookup(name, answers)
        bad = [] if axioms is None else [a for a in axioms if a == SORRY or a not in allowed]
        rows.append(Row(name, axioms, bad))
    return rows


def render(rows: list[Row]) -> str:
    width = max([len("theorem")] + [len(r.name) for r in rows])
    lines = [f"{'theorem':<{width}}  status  axioms", f"{'-' * width}  ------  ------"]
    for r in rows:
        if r.axioms is None:
            status, axioms = "MISS", "(no answer from Lean)"
        else:
            status = "ok" if r.ok else "FAIL"
            axioms = ", ".join(r.axioms) if r.axioms else "(none)"
            if r.bad:
                axioms += "   not allowed: " + ", ".join(r.bad)
        lines.append(f"{r.name:<{width}}  {status:<6}  {axioms}")
    return "\n".join(lines)


def evaluate(source: str, output: str, returncode: int, allowed: set[str]) -> tuple[bool, str]:
    """Return (passed, report). Pure function, used by the tests."""
    allowed = set(allowed) - {SORRY}
    try:
        names = requested_names(source)
    except FormError as e:
        return False, f"error: the axioms file is not in the allowed forms: {e}"
    if not names:
        return False, "error: the axioms file lists no theorem (`#print axioms NAME`)."
    rows = check(names, parse_output(output), allowed)
    report = render(rows)
    problems = []
    if returncode != 0:
        problems.append(f"error: Lean exited with status {returncode}.")
    missing = [r.name for r in rows if r.axioms is None]
    if missing:
        problems.append("error: no answer from Lean for: " + ", ".join(missing))
    failing = [r.name for r in rows if r.bad]
    if failing:
        problems.append("error: disallowed axioms in: " + ", ".join(failing))
    summary = f"{len(rows)} theorem(s) checked; allowed axioms: {', '.join(sorted(allowed)) or '(none)'}"
    text = "\n".join([report, "", summary] + problems)
    return not problems, text


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--file", default="axioms.lean", help="file with `#print axioms` lines")
    parser.add_argument(
        "--allowed",
        default="propext Classical.choice Quot.sound",
        help="space-separated list of allowed axioms (sorryAx is never allowed)",
    )
    args = parser.parse_args(argv)

    try:
        # newline="" keeps a carriage return visible to the form check.
        with open(args.file, encoding="utf-8", newline="") as f:
            source = f.read()
    except OSError as e:
        print(f"error: cannot read {args.file}: {e}", file=sys.stderr)
        return 1

    # Reject the file before Lean runs it, not only after.
    try:
        parse_axioms_file(source)
    except FormError as e:
        print(f"error: {args.file} is not in the allowed forms: {e}", file=sys.stderr)
        return 1

    proc = subprocess.run(
        ["lake", "env", "lean", args.file],
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        check=False,
    )
    print(proc.stdout)
    passed, report = evaluate(source, proc.stdout, proc.returncode, set(args.allowed.split()))
    print(report)
    return 0 if passed else 1


if __name__ == "__main__":
    sys.exit(main())
