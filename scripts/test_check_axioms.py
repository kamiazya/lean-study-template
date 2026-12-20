"""Tests for check_axioms.py on sample Lean outputs (no Lean needed)."""

import itertools
import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from check_axioms import check, evaluate, parse_output, requested_names  # noqa: E402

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


if __name__ == "__main__":
    unittest.main()
