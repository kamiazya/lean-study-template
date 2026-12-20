#!/usr/bin/env python3
"""Check the axioms that the theorems of a Lean study depend on.

The study keeps a file (by default ``axioms.lean``) that imports the library
and runs ``#print axioms NAME`` for every theorem it claims. This script runs
that file with ``lake env lean``, parses Lean's answers, and fails when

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

# `#print axioms NAME` at the start of a line (after optional spaces).
_REQUEST = re.compile(r"^[ \t]*#print[ \t]+axioms[ \t]+(\S+)", re.MULTILINE)
# Lean wraps long lists, so the list may span several lines. Names may contain
# `'` (for example `foo'`), so the name ends at the first `' depends` / `' does`.
# The name never crosses a line break; otherwise a match could start at an
# earlier `does not depend` line and swallow it into the next name.
# A line may start with `FILE:LINE:COL: info: `.
_PREFIX = r"^(?:\S+:\d+:\d+: info: )?"
_DEPENDS = re.compile(_PREFIX + r"'([^\n]+?)' depends on axioms:\s*\[(.*?)\]", re.DOTALL | re.MULTILINE)
_NONE = re.compile(_PREFIX + r"'(.+?)' does not depend on any axioms", re.MULTILINE)
_LINE_COMMENT = re.compile(r"--[^\n]*")
_BLOCK_COMMENT = re.compile(r"/-.*?-/", re.DOTALL)


@dataclass
class Row:
    name: str
    axioms: list[str] | None  # None: no answer found in Lean's output
    bad: list[str]

    @property
    def ok(self) -> bool:
        return self.axioms is not None and not self.bad


def requested_names(source: str) -> list[str]:
    """Names passed to `#print axioms`, ignoring commented-out lines."""
    text = _BLOCK_COMMENT.sub("", source)
    text = _LINE_COMMENT.sub("", text)
    return _REQUEST.findall(text)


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
    names = requested_names(source)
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
        with open(args.file, encoding="utf-8") as f:
            source = f.read()
    except OSError as e:
        print(f"error: cannot read {args.file}: {e}", file=sys.stderr)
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
