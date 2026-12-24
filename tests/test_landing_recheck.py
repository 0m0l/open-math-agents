"""Exact-parent mirror rechecks, without sockets, checkout, or Lean compilation."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
BASE = ("tools/lint.py", "tools/landing_recheck.py", "tools/prooflen.py", "data/twins.json")


class LandingRecheck(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.repo = Path(self.tmp.name, "repo")
        self.repo.mkdir()
        self.env = {**os.environ, "GIT_AUTHOR_NAME": "test", "GIT_AUTHOR_EMAIL": "test@example.test",
                    "GIT_COMMITTER_NAME": "test", "GIT_COMMITTER_EMAIL": "test@example.test"}
        self.git("init", "-q", "--bare")
        self.files = {path: (ROOT / path).read_bytes() for path in BASE}
        self.files["data/twins.json"] = b'{"pairs":[["alpha","beta"]]}'
        self.base = self.commit()

    def git(self, *args, data=None):
        return subprocess.check_output(["git", "-C", str(self.repo), *args], input=data, env=self.env).decode().strip()

    def blob(self, data):
        return self.git("hash-object", "-w", "--stdin", data=data)

    def commit(self, parent=None):
        # Construct a small fixture tree by plumbing; never touch the user's index.
        tree = {}
        for path, data in self.files.items():
            node = tree
            *parts, name = path.split("/")
            for part in parts:
                node = node.setdefault(part, {})
            mode = "100755" if path in BASE and (ROOT / path).stat().st_mode & 0o111 else "100644"
            node[name] = (mode, self.blob(data))

        def write(node):
            lines = []
            for name, value in node.items():
                kind, oid = ("040000 tree", write(value)) if isinstance(value, dict) else (value[0] + " blob", value[1])
                lines.append(f"{kind} {oid}\t{name}\n")
            return self.git("mktree", data="".join(lines).encode())

        return self.git("commit-tree", write(tree), *(["-p", parent] if parent else []), data=b"fixture\n")

    def check(self, main, path, source=b"candidate"):
        return self.check_rows(main, [(1, path, source)])

    def check_rows(self, main, candidates):
        rows = Path(self.tmp.name, "rows.json")
        rows.write_text(json.dumps([{"index": i, "seq": seq, "path": path, "blob": self.blob(source)}
                                    for i, (seq, path, source) in enumerate(candidates)]))
        return subprocess.run([sys.executable, "-I", str(ROOT / "tools/landing_recheck.py"),
                               str(self.repo), main, str(rows)], capture_output=True, text=True)

    def reason(self, main, path, source=b"candidate"):
        result = self.check(main, path, source)
        self.assertEqual(result.returncode, 0, result.stderr)
        return json.loads(result.stdout)[0]["reason"]

    def test_twin_reduction_and_proof_rechecked_on_exact_new_parent(self):
        for path, proof in (("proofs/alpha.lean", "proofs/beta.lean"),
                            ("reductions/demo.R1.lean", "proofs/demo.lean"),
                            ("proofs/demo.lean", "proofs/demo.lean"),
                            ("proofs/demo.R1.H1.lean", "proofs/demo.lean")):
            with self.subTest(path=path):
                self.assertIsNone(self.reason(self.base, path))
                self.files[proof] = b"short"
                live = self.commit(self.base)
                self.assertTrue(self.reason(live, path).startswith("already_proved:"))
                # HEAD and a prior check are irrelevant: the exact parent determines the result.
                self.git("update-ref", "refs/heads/main", live)
                self.assertIsNone(self.reason(self.base, path))
                del self.files[proof]

    def test_same_shortest_proof_rule_including_comments_and_unused_code(self):
        self.files["proofs/demo.lean"] = b"theorem OMA.solution : True := by exact True.intro\n"
        live = self.commit(self.base)
        noisy = b"-- longer comment\n" + self.files["proofs/demo.lean"]
        self.assertIn("not at least 5% and 20 characters shorter", self.reason(live, "proofs/demo.lean", noisy))
        self.files["proofs/demo.lean"] = b"theorem OMA.solution : True := by " + b"exact " * 20 + b"True.intro"
        live = self.commit(live)
        self.assertIsNone(self.reason(live, "proofs/demo.lean", b"theorem OMA.solution : True := by trivial"))

    def test_exact_main_rules_and_twin_data_are_used(self):
        self.files["data/twins.json"] = b'{"pairs":[["gamma", "delta"]]}'
        self.files["proofs/delta.lean"] = b"short"
        live = self.commit(self.base)
        self.assertIn("already_proved:twin delta of gamma is on main", self.reason(live, "proofs/gamma.lean"))
        # Even the normalization code must be from main, not the runner's checkout.
        self.files["tools/prooflen.py"] = b"def canonicalize(x): return x\ndef shorter(old, new): return False\n"
        self.files["proofs/demo.lean"] = b"x" * 500
        live = self.commit(live)
        self.assertIn("already_proved:", self.reason(live, "proofs/demo.lean", b"x"))

    def test_lint_rule_is_from_exact_parent_and_shared_with_regular_lint(self):
        self.files["proofs/beta.lean"] = b"short"
        # The staged main linter, not runner code, supplies duplicate decisions.
        self.files["tools/lint.py"] = self.files["tools/lint.py"].replace(
            b"return [why(min(hit, key=order.index))]", b'return ["already proved: main fixture rule"]')
        live = self.commit(self.base)
        self.assertEqual(self.reason(live, "proofs/alpha.lean"), "already_proved:main fixture rule")

    def test_nested_step_and_reduction_follow_main_lineage_and_twins(self):
        self.files["proofs/beta.lean"] = b"short"
        live = self.commit(self.base)
        for path in ("proofs/alpha.R1.H1.R2.H2.lean", "reductions/alpha.R1.H1.R2.lean"):
            with self.subTest(path=path):
                self.assertIn("proofs/beta.lean is on main", self.reason(live, path))

    def test_existing_shorter_replacement_keeps_main_lint_exemption(self):
        self.files["proofs/beta.lean"] = b"short"
        self.files["proofs/alpha.lean"] = b"theorem OMA.solution : True := by " + b"exact " * 20 + b"True.intro"
        live = self.commit(self.base)
        self.assertIsNone(self.reason(live, "proofs/alpha.lean", b"theorem OMA.solution : True := by trivial"))

    def test_batch_winner_then_exact_parent_rejects_loser(self):
        cases = [
            ("proofs/alpha.lean", "proofs/beta.lean", 0),
            ("reductions/demo.R1.lean", "proofs/demo.lean", 1),
            ("proofs/demo.lean", "reductions/demo.R1.lean", 0),
            ("proofs/demo.lean", "proofs/demo.lean", 0),
            ("proofs/alpha.R1.H1.R2.H2.lean", "proofs/beta.lean", 1),
            ("reductions/alpha.R1.H1.R2.lean", "proofs/beta.lean", 1),
        ]
        for first, second, winner in cases:
            with self.subTest(first=first, second=second):
                candidates = [(1, first, b"first candidate"), (2, second, b"second candidate")]
                result = self.check_rows(self.base, candidates)
                self.assertEqual(result.returncode, 0, result.stderr)
                checked = json.loads(result.stdout)
                self.assertEqual([r["reason"] for r in checked], [None, None])
                self.assertIsNone(checked[winner]["held_by"])
                self.assertEqual(checked[1-winner]["held_by"], winner)
                # No landed winner means no rejection, even on another check.
                self.assertEqual(json.loads(self.check_rows(self.base, candidates).stdout), checked)
                _, path, source = candidates[winner]
                self.files[path] = source
                live = self.commit(self.base)
                self.assertTrue(self.reason(live, candidates[1-winner][1], candidates[1-winner][2])
                                .startswith("already_proved:"))
                del self.files[path]

    def test_batch_order_is_seq_not_input_order_and_targets_precede_twin_steps(self):
        # Even an earlier step must wait for the target; a twin tie uses seq.
        candidates = [(1, "proofs/alpha.R1.H1.lean", b"step"),
                      (3, "proofs/alpha.lean", b"alpha"),
                      (2, "proofs/beta.lean", b"beta"),
                      (4, "proofs/unrelated.lean", b"other")]
        result = self.check_rows(self.base, candidates)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual([r["held_by"] for r in json.loads(result.stdout)], [2, 2, None, None])

    def test_identical_incoming_paths_are_held_even_with_identical_bytes(self):
        result = self.check_rows(self.base, [(2, "proofs/demo.lean", b"same"),
                                             (1, "proofs/demo.lean", b"same")])
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual([r["held_by"] for r in json.loads(result.stdout)], [1, None])

    def test_statements_and_unproved_files_are_eligible(self):
        for path in ("statements/demo.lean", "proofs/demo.lean", "reductions/demo.R1.lean"):
            with self.subTest(path=path):
                self.assertIsNone(self.reason(self.base, path))

    def test_bad_twins_data_and_invalid_commit_fail_closed(self):
        self.files["data/twins.json"] = b'{"wrong": []}'
        result = self.check(self.commit(self.base), "proofs/demo.lean")
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stdout, "")
        result = self.check("main", "proofs/demo.lean")
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stdout, "")

    def test_missing_or_unreadable_base_fails_closed(self):
        for path in BASE:
            with self.subTest(path=path):
                saved = self.files.pop(path)
                result = self.check(self.commit(self.base), "proofs/demo.lean")
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(result.stdout, "")
                self.files[path] = saved


if __name__ == "__main__":
    unittest.main()
