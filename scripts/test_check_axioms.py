"""Tests for check_axioms.py on sample Lean outputs (no Lean needed)."""

import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from check_axioms import evaluate, parse_output, requested_names  # noqa: E402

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


if __name__ == "__main__":
    unittest.main()
