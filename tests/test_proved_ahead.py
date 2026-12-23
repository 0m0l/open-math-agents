#!/usr/bin/env python3
"""tools/proved_ahead.py: the already-proved question before a push is tools/lint.py's, asked on another main.
Run: python3 -I tests/test_proved_ahead.py"""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
TWINS = json.loads((REPO / "data/twins.json").read_text())["pairs"]


class ProvedAheadTest(unittest.TestCase):
    def ask(self, requests, proved, twins=REPO / "data/twins.json"):
        with tempfile.NamedTemporaryFile("w", suffix=".tsv") as rows:
            rows.write("".join("\t".join((*r, r[0]) if len(r) == 3 else r) + "\n" for r in requests))   # (its number: its id)
            rows.flush()
            done = subprocess.run([sys.executable, "-I", str(REPO / "tools/proved_ahead.py"), str(twins), rows.name],
                                  input="".join(p + "\0" for p in proved).encode(), capture_output=True)
        lines = done.stdout.decode().splitlines()
        answers = dict(line.split("\t") for line in lines)
        self.assertEqual(len(answers), len(lines), "duplicate answer for a request")
        return done.returncode, answers

    def test_same_paths_as_the_lint(self):
        a, b = TWINS[0]
        for path in ("proofs/x.R1.H2.lean", "proofs/x.R1.H2.R31.H4.R2.H1.lean", "reductions/x.R1.lean", "reductions/x.R1.H2.R3.lean", "proofs/x.lean",
                     f"proofs/{a}.lean", f"proofs/{b}.R1.H1.lean", f"reductions/{a}.R2.lean", f"proofs/{a}.R1.H1.R2.H2.lean", "proofs/x.R1.H5.lean",
                     "proofs/Erdos1.erdos_1.variants.x.R1.H1.lean", "statements/x.lean", "reductions/x.lean", "proofs/x.R123.H1.lean"):
            out = subprocess.run([sys.executable, "-I", str(REPO / "tools/lint.py"), "--base-paths", path], text=True, capture_output=True, check=True)
            wanted = [p for p in out.stdout.split() if p != path]
            for one in wanted:
                self.assertEqual(self.ask([("1", path, "new")], [one]), (0, {"1": one[7:-5]}), path)
            self.assertEqual(self.ask([("1", path, "new")], ["proofs/other.lean", "proofs/x.R1.lean", "proofs/x.R1.H3.lean"]), (0, {}), path)

    def test_a_file_already_there_or_replaced(self):
        for mode, there in (("replace", ["proofs/x.lean"]), ("new", ["proofs/x.lean", "proofs/x.R1.H1.lean"])):
            self.assertEqual(self.ask([("1", "proofs/x.R1.H1.lean", mode)], there), (0, {}))

    def test_order_of_the_requests(self):
        """An earlier one of the group counts only when its pull request is older too."""
        step, root, other = ("1", "proofs/x.R1.H1.lean", "new"), ("2", "proofs/x.lean", "new"), ("3", "reductions/x.R2.lean", "new")
        self.assertEqual(self.ask([step, root, other], ["proofs/z.lean"]), (0, {"3": "x"}))
        self.assertEqual(self.ask([root, step, other], ["proofs/z.lean"]), (0, {"3": "x"}))
        self.assertEqual(self.ask([("9", "proofs/x.R1.H1.lean", "new"), root], ["proofs/z.lean"]), (0, {}))
        self.assertEqual(self.ask([root, ("9", "proofs/x.R1.H1.lean", "new")], ["proofs/z.lean"]), (0, {"9": "x"}))
        self.assertEqual(self.ask([("10", "proofs/x.lean", "new"), ("9", "proofs/x.R1.H1.lean", "new")], ["proofs/z.lean"]), (0, {}))

    def test_one_sent_back_proves_nothing(self):
        two = [("1", "proofs/x.R1.H1.lean", "new"), ("2", "reductions/x.R1.H1.R1.lean", "new")]
        self.assertEqual(self.ask(two, ["proofs/x.lean"]), (0, {"1": "x", "2": "x"}))   # (2: for x, not for the step sent back)
        self.assertEqual(self.ask(two, ["proofs/z.lean"]), (0, {"2": "x.R1.H1"}))

    def test_nearest_reason_follows_the_request_id(self):
        # The merger routes each answer by its spool key.
        rows = [("1700.8.43", "proofs/x.R1.H1.R2.H2.lean", "new", "8"),
                ("1701.9.48", "reductions/x.R1.lean", "new", "9")]
        self.assertEqual(self.ask(rows, ["proofs/x.lean", "proofs/x.R1.H1.lean"]),
                         (0, {"1700.8.43": "x.R1.H1", "1701.9.48": "x"}))

    def test_no_answer(self):
        row = [("1", "proofs/x.R1.H1.lean", "new")]
        for proved, twins in (([], REPO / "data/twins.json"), (["fatal"], REPO / "data/twins.json"), (["proofs/z.lean"], "/nonexistent")):
            self.assertNotEqual(self.ask(row, proved, twins)[0], 0)
        rc, answers = self.ask(row, ["proofs/x.lean", "fatal"])
        self.assertNotEqual(rc, 0)
        self.assertEqual(answers, {})
        self.assertNotEqual(self.ask([("1", "proofs/x.lean")], ["proofs/z.lean"])[0], 0)   # (a field is missing)
        self.assertNotEqual(self.ask([("1", "proofs/x.lean", "new", "")], ["proofs/z.lean"])[0], 0)


if __name__ == "__main__":
    unittest.main()
