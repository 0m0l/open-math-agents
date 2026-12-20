"""Run python3 -I tests/test_oma_setup_lean.py. Local Git only, no account, downloads or Lean required."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


class SetupLean(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        home = Path(temp.name)
        self.root, self.fc = home / "repo", home / "local dependency"
        bins = home / "bin"
        for d in (bins, self.fc, self.root / "tools", self.root / "data"):
            d.mkdir(parents=True)
        shutil.copyfile(Path(__file__).resolve().parents[1] / "tools/oma.sh", self.root / "tools/oma.sh")
        self.env = dict(HOME=str(home), PATH=str(bins) + os.pathsep + os.environ["PATH"],
                        GIT_CONFIG_NOSYSTEM="1", GIT_ALLOW_PROTOCOL="file", OMA_FC=str(self.fc),
                        REAL_GIT=shutil.which("git"))
        for name, body in {
            "gh": 'test "$*" = "api user --jq .login" && echo tester',
            "curl": 'exit 99',
            "lake": 'test "$*" = "exe cache get" || exit 99; echo cache-called',
            "git": 'if [ "$3" = diff ] && [ "$FAIL_DIFF" = 1 ]; then exit 128; fi\nexec "$REAL_GIT" "$@"',
        }.items():
            exe = bins / name
            exe.write_text("#!/bin/sh\n" + body + "\n")
            exe.chmod(0o700)
        self.git("init", "-q")
        self.source = self.fc / "FormalConjectures" / "Example.lean"
        self.source.parent.mkdir()
        self.source.write_text("original")
        (self.fc / "lakefile.toml").write_text("original")
        self.git("add", ".")
        self.git("-c", "user.name=test", "-c", "user.email=t@example.invalid", "commit", "-qm", "initial")
        self.git("clone", "-q", "--bare", ".", str(home / "origin"))
        self.git("remote", "add", "origin", str(home / "origin"))
        commit = self.git("rev-parse", "HEAD")
        (self.root / "data/catalog.json").write_text(json.dumps({"meta": {"upstreamCommit": commit}}))

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.fc, env=self.env, text=True).strip()

    def setup_output(self, **extra):
        result = subprocess.run(["bash", "tools/oma.sh", "setup"], cwd=self.root, env={**self.env, **extra},
                                capture_output=True, text=True, timeout=15, check=True)
        self.assertIn("cache-called", result.stdout)
        self.assertIn("oma: ready.", result.stdout)
        return result.stderr

    def test_local_pin_needs_no_remote_and_cold_clone_can_use_a_mirror(self):
        self.git("remote", "remove", "origin")
        self.setup_output()
        mirror = self.fc.parent / "origin"
        clone = self.fc.parent / "fresh checkout"
        self.setup_output(OMA_FC=str(clone), OMA_FC_URL=str(mirror))
        self.assertEqual(self.git("-C", str(clone), "rev-parse", "HEAD"), self.git("rev-parse", "HEAD"))

    def test_offline_never_fetches_checks_out_or_runs_the_cache_tool(self):
        def offline():
            return subprocess.run(["bash", "tools/oma.sh", "setup", "--offline"], cwd=self.root, env=self.env,
                                  capture_output=True, text=True, timeout=15)
        self.git("remote", "remove", "origin")
        self.assertIn("warm Mathlib cache", offline().stderr)
        marker = self.fc / ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean"
        marker.parent.mkdir(parents=True)
        marker.write_bytes(b"fixture")
        result = offline()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertNotIn("cache-called", result.stdout)
        self.git("-c", "user.name=test", "-c", "user.email=t@example.invalid", "commit", "--allow-empty", "-qm", "other")
        other = self.git("rev-parse", "HEAD")
        self.assertIn("pinned formal-conjectures", offline().stderr)
        self.assertEqual(self.git("rev-parse", "HEAD"), other)

    def test_clean_and_checker_configuration(self):
        self.assertNotIn("warning:", self.setup_output())
        (self.fc / "lakefile.toml").write_text("generated library configuration")
        self.assertNotIn("warning:", self.setup_output())

    def test_changed_lean(self):
        self.source.write_text("private draft")
        for staged in (False, True):
            with self.subTest(staged=staged):
                if staged:
                    self.git("add", ".")
                index = self.git("write-tree")
                message = self.setup_output()
                self.assertIn("warning: tracked Lean files", message)
                self.assertIn("local checks", message)
                self.assertNotIn("private draft", message)
                self.assertEqual(self.source.read_text(), "private draft")
                self.assertEqual(self.git("write-tree"), index)

    def test_worktree_matches_pin_despite_staged_edit(self):
        self.source.write_text("staged draft")
        self.git("add", ".")
        self.source.write_text("original")
        self.assertNotIn("warning:", self.setup_output())
        self.assertEqual(self.git("show", ":FormalConjectures/Example.lean"), "staged draft")

    def test_unknown(self):
        self.assertIn("warning: could not inspect", self.setup_output(FAIL_DIFF="1"))


if __name__ == "__main__":
    unittest.main()
