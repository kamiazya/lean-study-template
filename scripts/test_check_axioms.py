"""Tests for check_axioms.py on sample Lean outputs (no Lean needed)."""

import itertools
import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from check_axioms import (  # noqa: E402
    FormError,
    check,
    evaluate,
    parse_axioms_file,
    parse_output,
    requested_names,
)

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

SOURCE = """import Study
-- #print axioms Study.commented_out
/- #print axioms Study.also_commented_out -/
#print axioms Study.a
#print axioms Study.b
"""


class RequestedNames(unittest.TestCase):
    def test_ignores_comments(self):
        self.assertEqual(requested_names(SOURCE), ["Study.a", "Study.b"])

    def test_empty(self):
        self.assertEqual(requested_names("import Study\n"), [])


class ParseOutput(unittest.TestCase):
    def test_single_line_and_none(self):
        out = (
            "axioms.lean:4:0: info: 'Study.a' depends on axioms: [propext, Quot.sound]\n"
            "axioms.lean:5:0: info: 'Study.b' does not depend on any axioms\n"
        )
        self.assertEqual(
            parse_output(out), {"Study.a": ["propext", "Quot.sound"], "Study.b": []}
        )

    def test_primed_names(self):
        out = (
            "'Study.f'' depends on axioms: [propext]\n"
            "axioms.lean:6:0: info: 'Study.g''' does not depend on any axioms\n"
        )
        self.assertEqual(parse_output(out), {"Study.f'": ["propext"], "Study.g''": []})

    def test_multi_line_list(self):
        out = (
            "'Study.a' depends on axioms: [propext,\n"
            "  Classical.choice,\n"
            "  Quot.sound]\n"
        )
        self.assertEqual(
            parse_output(out), {"Study.a": ["propext", "Classical.choice", "Quot.sound"]}
        )


class Evaluate(unittest.TestCase):
    def test_pass(self):
        out = (
            "'Study.a' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
            "'Study.b' does not depend on any axioms\n"
        )
        ok, report = evaluate(SOURCE, out, 0, ALLOWED)
        self.assertTrue(ok, report)
        self.assertIn("2 theorem(s) checked", report)

    def test_sorry_fails_even_if_allowed(self):
        out = (
            "'Study.a' depends on axioms: [propext, sorryAx]\n"
            "'Study.b' does not depend on any axioms\n"
        )
        ok, report = evaluate(SOURCE, out, 0, ALLOWED | {"sorryAx"})
        self.assertFalse(ok)
        self.assertIn("sorryAx", report)

    def test_disallowed_axiom_fails(self):
        out = (
            "'Study.a' depends on axioms: [propext, Lean.ofReduceBool]\n"
            "'Study.b' does not depend on any axioms\n"
        )
        ok, report = evaluate(SOURCE, out, 0, ALLOWED)
        self.assertFalse(ok)
        self.assertIn("Lean.ofReduceBool", report)

    def test_no_theorem_listed_fails(self):
        ok, report = evaluate("import Study\n", "", 0, ALLOWED)
        self.assertFalse(ok)
        self.assertIn("lists no theorem", report)

    def test_missing_answer_fails(self):
        out = "'Study.a' does not depend on any axioms\n"
        ok, report = evaluate(SOURCE, out, 0, ALLOWED)
        self.assertFalse(ok)
        self.assertIn("Study.b", report)

    def test_lean_error_fails(self):
        out = (
            "'Study.a' does not depend on any axioms\n"
            "'Study.b' does not depend on any axioms\n"
            "axioms.lean:6:0: error: unknown constant\n"
        )
        ok, _ = evaluate(SOURCE, out, 1, ALLOWED)
        self.assertFalse(ok)

    def test_short_name_matches_full_name(self):
        src = "import Study\nopen Study\n#print axioms a\n"
        out = "'Study.a' does not depend on any axioms\n"
        ok, report = evaluate(src, out, 0, ALLOWED)
        self.assertTrue(ok, report)


# (name, Lean's answer for it, axioms). Mixes the `FILE:LINE:COL: info:` prefix,
# names with `'` and dots, a wrapped list, and theorems with and without axioms.
MIXED = [
    ("Study.a", "axioms.lean:3:0: info: 'Study.a' does not depend on any axioms\n", []),
    ("Study.b", "'Study.b' does not depend on any axioms\n", []),
    ("Study.f'", "axioms.lean:5:0: info: 'Study.f'' depends on axioms: [propext]\n", ["propext"]),
    (
        "Study.Nat.g''",
        "'Study.Nat.g''' depends on axioms: [propext,\n  Classical.choice,\n  Quot.sound]\n",
        ["propext", "Classical.choice", "Quot.sound"],
    ),
    ("Study.bad", "axioms.lean:7:0: info: 'Study.bad' depends on axioms: [sorryAx]\n", ["sorryAx"]),
]
GOOD = [m for m in MIXED if m[0] != "Study.bad"]


def _source(items):
    return "import Study\n" + "".join(f"#print axioms {name}\n" for name, _, _ in items)


class Order(unittest.TestCase):
    """The answer must not depend on the order of the theorems."""

    def test_parse_every_order(self):
        expected = {name: axioms for name, _, axioms in MIXED}
        for order in itertools.permutations(MIXED):
            out = "".join(text for _, text, _ in order)
            with self.subTest(order=[name for name, _, _ in order]):
                self.assertEqual(parse_output(out), expected)

    def test_pass_every_order(self):
        for order in itertools.permutations(GOOD):
            out = "".join(text for _, text, _ in order)
            with self.subTest(order=[name for name, _, _ in order]):
                ok, report = evaluate(_source(order), out, 0, ALLOWED)
                self.assertTrue(ok, report)

    def test_fail_names_only_the_bad_theorem_in_every_order(self):
        for order in itertools.permutations(MIXED):
            out = "".join(text for _, text, _ in order)
            with self.subTest(order=[name for name, _, _ in order]):
                ok, report = evaluate(_source(order), out, 0, ALLOWED)
                self.assertFalse(ok)
                self.assertIn("error: disallowed axioms in: Study.bad\n", report + "\n")
                self.assertNotIn("no answer from Lean for", report)

    def test_no_axioms_then_axioms(self):
        out = (
            "axioms.lean:2:0: info: 'Study.a' does not depend on any axioms\n"
            "axioms.lean:3:0: info: 'Study.b' depends on axioms: [propext]\n"
        )
        self.assertEqual(parse_output(out), {"Study.a": [], "Study.b": ["propext"]})


class Attribution(unittest.TestCase):
    """A missing or misread answer is reported, never borrowed from another theorem."""

    def test_missing_theorem_detected_in_every_order(self):
        for dropped in MIXED:
            rest = [m for m in MIXED if m is not dropped]
            for order in itertools.permutations(rest):
                out = "".join(text for _, text, _ in order)
                with self.subTest(dropped=dropped[0], order=[name for name, _, _ in order]):
                    rows = check([name for name, _, _ in MIXED], parse_output(out), ALLOWED)
                    got = {r.name: r.axioms for r in rows}
                    expected = {name: axioms for name, _, axioms in rest}
                    expected[dropped[0]] = None
                    self.assertEqual(got, expected)
                    ok, report = evaluate(_source(MIXED), out, 0, ALLOWED)
                    self.assertFalse(ok)
                    self.assertIn("error: no answer from Lean for: " + dropped[0], report)

    def test_sorry_answer_stays_with_its_theorem(self):
        out = (
            "'Study.a' does not depend on any axioms\n"
            "'Study.bad' depends on axioms: [sorryAx]\n"
        )
        rows = check(["Study.a", "Study.bad"], parse_output(out), ALLOWED)
        self.assertEqual([(r.name, r.axioms, r.ok) for r in rows],
                         [("Study.a", [], True), ("Study.bad", ["sorryAx"], False)])

    def test_second_answer_for_a_name_cannot_hide_sorry(self):
        # A line printed by the file itself can look like an answer.
        for out in (
            "'Study.bad' depends on axioms: [sorryAx]\n'Study.bad' does not depend on any axioms\n",
            "'Study.bad' does not depend on any axioms\n'Study.bad' depends on axioms: [sorryAx]\n",
            "'Study.bad' depends on axioms: [sorryAx]\n'Study.bad' depends on axioms: [propext]\n",
        ):
            with self.subTest(out=out):
                rows = check(["Study.bad"], parse_output(out), ALLOWED)
                self.assertIn("sorryAx", rows[0].axioms)
                self.assertFalse(rows[0].ok)

    def test_exact_short_name_cannot_hide_the_full_name_answer(self):
        # Under `open S`, Lean answers for `S.bad`; a line printed by the file
        # itself supplies an exact key `bad`.
        out = (
            "'S.bad' depends on axioms: [sorryAx]\n"
            "'bad' does not depend on any axioms\n"
        )
        rows = check(["bad"], parse_output(out), ALLOWED)
        self.assertIn("sorryAx", rows[0].axioms)
        self.assertFalse(rows[0].ok)

    def test_short_name_with_two_full_names_is_missing(self):
        out = (
            "'X.foo' does not depend on any axioms\n"
            "'Y.foo' depends on axioms: [sorryAx]\n"
        )
        rows = check(["foo"], parse_output(out), ALLOWED)
        self.assertIsNone(rows[0].axioms)

    def test_short_name_is_not_a_partial_component(self):
        out = "'X.foobar' does not depend on any axioms\n"
        rows = check(["bar"], parse_output(out), ALLOWED)
        self.assertIsNone(rows[0].axioms)


class AllowedForms(unittest.TestCase):
    """axioms.lean may only import, open, comment, and ask `#print axioms`."""

    def test_repository_file_accepted(self):
        # A study replaces the template's axioms.lean, so this compares with a plain reading of
        # the same file rather than with the template's one name.
        with open(os.path.join(ROOT, "axioms.lean"), encoding="utf-8", newline="") as f:
            source = f.read()
        asked = [
            line[len("#print axioms "):].strip()
            for line in source.split("\n")
            if line.startswith("#print axioms ")
        ]
        self.assertTrue(asked)
        self.assertEqual(parse_axioms_file(source), asked)

    def test_legitimate_forms_accepted(self):
        cases = {
            "import Study\n#print axioms Study.a\n": ["Study.a"],
            "import Study\nimport Study.Basic\n\n#print axioms Study.a\n": ["Study.a"],
            "-- top\nimport Study -- the library\n#print axioms Study.a -- why\n": ["Study.a"],
            "import Study\n  #print   axioms   Study.a   \n": ["Study.a"],
            "import Study\n/- one\n   two -/\n#print axioms Study.a\n": ["Study.a"],
            "import Study\n/- a /- nested -/ #print axioms Study.x -/\n#print axioms Study.a\n": ["Study.a"],
            "import Study\n/-! Module doc.\n-/\n#print axioms Study.a\n": ["Study.a"],
            "import Study\nopen Study\n#print axioms a\n": ["a"],
            "import Study\n#print axioms Study.f'\n#print axioms Study.g?!\n": ["Study.f'", "Study.g?!"],
            "import Study\n#print axioms Study.«odd name».x\n": ["Study.«odd name».x"],
            "import Study\n#print axioms Study.α₁\n": ["Study.α₁"],
            "import Study\n#print axioms Study.a": ["Study.a"],  # no final newline
            "import Study\n-- comment with «, /-, -/ and a unicode\u00a0space\n": [],
            "": [],
        }
        for source, names in cases.items():
            with self.subTest(source=source):
                self.assertEqual(parse_axioms_file(source), names)

    def assertRejected(self, source, line, fragment):
        with self.assertRaises(FormError) as ctx:
            parse_axioms_file(source)
        self.assertEqual(ctx.exception.line, line, str(ctx.exception))
        self.assertIn(fragment, str(ctx.exception))

    def test_other_commands_rejected(self):
        for cmd in (
            "#eval IO.println \"'Study.a' does not depend on any axioms\"",
            "set_option pp.all true",
            "macro \"x\" : term => `(1)",
            "notation \"x\" => 1",
            "syntax \"x\" : term",
            "elab \"x\" : command => pure ()",
            "open Study in",
            "open Study in #print axioms a",
            "open Study hiding a",
            "open Study (a)",
            "open Study Other",
            "attribute [simp] Study.a",
            "instance : Inhabited Nat := ⟨0⟩",
            "theorem Study.a : True := trivial",
            "namespace Study",
            "#print Study.a",
            "#check Study.a",
        ):
            with self.subTest(cmd=cmd):
                self.assertRejected(f"import Study\n{cmd}\n#print axioms Study.a\n", 2, "not an allowed form")

    def test_second_command_on_a_print_line_rejected(self):
        for line in (
            "#print axioms Study.a #eval 1",
            "#print axioms Study.a #print axioms Study.b",
            "#print axioms Study.a; #eval 1",
            "#print axioms Study.a set_option pp.all true",
            "#print axioms Study.a Study.b",
            "#print axioms Study.a /-! doc -/",
            "#print axioms Study.a.",
            "#print axioms",
            "#print axioms Study.a -/",
            "#print axioms «x/-» #eval 1 -/»",
        ):
            with self.subTest(line=line):
                self.assertRejected(f"import Study\n{line}\n", 2, "not an allowed form")

    def test_comment_cannot_hide_a_command_that_lean_runs(self):
        # Nested comments close where Lean closes them, so the tail is code.
        self.assertRejected("import Study\n/- /- -/ -/ #eval 1\n#print axioms Study.a\n", 2, "#eval")
        self.assertRejected("import Study\n/- a -/ #eval 1\n#print axioms Study.a\n", 2, "#eval")
        self.assertRejected("import Study\n/-\n-/ #eval 1\n#print axioms Study.a\n", 3, "#eval")

    def test_character_after_comment_opener_is_skipped_as_in_lean(self):
        # Lean skips the character after `/-` unread, so `/-/-` opens one level,
        # and the first `-/` closes it.
        self.assertRejected(
            '/-/- -/ #eval IO.println "x" -- -/\n#print axioms Nat.add_comm\n', 1, "#eval"
        )
        self.assertRejected("/-/-/ -/\n#print axioms Nat.add_comm\n", 1, "-/")
        self.assertEqual(parse_axioms_file("/-/- -/\n#print axioms Nat.add_comm\n"), ["Nat.add_comm"])
        self.assertEqual(
            parse_axioms_file("/-\n/- -/ #eval 1 -- -/\n#print axioms Nat.add_comm\n"), ["Nat.add_comm"]
        )
        self.assertEqual(
            parse_axioms_file("/-!/- -/ #eval 1 -/\n#print axioms Nat.add_comm\n"), ["Nat.add_comm"]
        )
        self.assertRejected("/--/\n#print axioms Nat.add_comm\n", 1, "/--")
        self.assertRejected("#print axioms Nat.add_comm\n/-/", 2, "unterminated block comment")
        self.assertRejected("#print axioms Nat.add_comm\n/-", 2, "unterminated block comment")

    def test_latin_letters_in_names(self):
        self.assertEqual(
            parse_axioms_file("import Study.é\n#print axioms Study.café\n#print axioms Study.Ā\n"),
            ["Study.café", "Study.Ā"],
        )
        for sign in ("×", "÷"):
            with self.subTest(sign=sign):
                self.assertRejected(f"#print axioms Study.a{sign}b\n", 1, "not an allowed form")

    def test_main_rejects_before_running_lean(self):
        import tempfile
        from unittest import mock

        import check_axioms

        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "axioms.lean")
            with open(path, "w", encoding="utf-8", newline="") as f:
                f.write("import Study\n#eval 1\n#print axioms Study.a\n")
            with mock.patch.object(
                check_axioms.subprocess, "run", side_effect=AssertionError("Lean was run")
            ) as run, mock.patch("sys.stderr"), mock.patch("sys.stdout"):
                self.assertEqual(check_axioms.main(["--file", path]), 1)
            run.assert_not_called()

    def test_unterminated_block_comment_rejected(self):
        self.assertRejected("import Study\n#print axioms Study.a\n/- open\n", 3, "unterminated block comment")
        self.assertRejected("import Study\n/- /- -/\n#print axioms Study.a\n", 2, "unterminated block comment")
        self.assertRejected("import Study\n#print axioms «Study.a\n", 2, "unterminated `«`")

    def test_declaration_doc_comment_rejected(self):
        self.assertRejected("import Study\n/-- doc -/\n#print axioms Study.a\n", 2, "/--")

    def test_import_after_a_command_rejected(self):
        self.assertRejected("import Study\n#print axioms Study.a\nimport Other\n", 3, "`import` after a command")
        self.assertRejected("/-! doc -/\nimport Study\n", 2, "`import` after a command")
        self.assertRejected("import Study Other\n", 1, "not an allowed form")

    def test_whitespace_other_than_space_and_newline_rejected(self):
        self.assertRejected("import Study\r\n#print axioms Study.a\r\n", 1, "carriage return")
        self.assertRejected("import Study\n#print\taxioms Study.a\n", 2, "tab")
        self.assertRejected("import Study\n-- a\ttab in a comment\n", 2, "tab")
        self.assertRejected("import Study\n#print\u00a0axioms Study.a\n", 2, "U+00A0")
        self.assertRejected("import Study\n#print axioms\u3000Study.a\n", 2, "U+3000")
        self.assertRejected("import Study\n#print axioms Study.a\u200b\n", 2, "not an allowed form")
        self.assertRejected("\ufeffimport Study\n", 1, "not an allowed form")
        self.assertRejected("import Study\n#print axioms Study.a\x00\n", 2, "control character")

    def test_evaluate_fails_closed_with_the_line(self):
        out = "'Study.a' does not depend on any axioms\n"
        ok, report = evaluate("import Study\n#eval 1\n#print axioms Study.a\n", out, 0, ALLOWED)
        self.assertFalse(ok)
        self.assertIn("not in the allowed forms: line 2", report)


if __name__ == "__main__":
    unittest.main()
