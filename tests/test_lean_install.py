#!/usr/bin/env python3
"""check-proof without a saved Lean copy: Lean is installed, and an install that fails is a fault, never a verdict on the
submission. Runs the workflow's own steps, in its order, with stand-ins for curl, elan and lake.
Usage: python3 tests/test_lean_install.py"""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

import yaml

ROOT = Path(__file__).resolve().parents[1]
JOBS = yaml.safe_load((ROOT / ".github/workflows/check-proof.yml").read_text(encoding="utf-8"))["jobs"]
STEPS = JOBS["check"]["steps"]
NAMES = [step.get("name") for step in STEPS]
INSTALL = "Lean toolchain and Mathlib cache"
# Each stand-in fails as often as its file under $FAIL says ("curl 2": twice), and notes each call in $CALLS.
FAILS = r'''
name=${NAME:-$(basename "$0")}; echo "$name $*" >> "$CALLS"
left=$(cat "$FAIL/$name" 2>/dev/null || echo 0)
if [ "$left" -gt 0 ]; then echo $((left - 1)) > "$FAIL/$name"; echo "$name: refused" >&2; exit 1; fi
'''
# (`lake env lean --version` fails when $FAIL/start is there)
LAKE = "#!/bin/bash\n" + "if [ \"$1\" = env ]; then echo \"start $*\" >> \"$CALLS\"; [ ! -e \"$FAIL/start\" ]; exit; fi\n" + FAILS + "[ \"$PWD\" = \"$OMA_FC\" ] || exit 9\nmkdir -p .lake/packages && touch .lake/packages/mathlib\n"
ELAN = "#!/bin/bash\nNAME=elan\n" + FAILS + "mkdir -p \"$ELAN_HOME/bin\" && cp \"$STANDINS/lake\" \"$ELAN_HOME/bin/lake\"\n"
CURL = "#!/bin/bash\n" + FAILS + "while [ $# -gt 0 ]; do [ \"$1\" != -o ] || out=$2; shift; done; cp \"$STANDINS/elan.tar.gz\" \"$out\"\n"
PINNED = re.compile(r"[0-9a-f]{64}")


def named(name):
    found, = [step for step in STEPS if step.get("name") == name]
    return found


class LeanInstall(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.tmp = Path(scratch.name)
        for folder in ("bin", "fail", "work/tools", "mnt/fc"):
            (self.tmp / folder).mkdir(parents=True)
        for name, text in (("curl", CURL), ("lake", LAKE), ("elan-init", ELAN)):
            (self.tmp / "bin" / name).write_text(text)
            (self.tmp / "bin" / name).chmod(0o755)
        subprocess.run(["tar", "-czf", "elan.tar.gz", "elan-init"], cwd=self.tmp / "bin", check=True)
        self.digest = hashlib.sha256((self.tmp / "bin/elan.tar.gz").read_bytes()).hexdigest()
        self.calls = self.tmp / "calls"
        # The compile step's own tools, reduced to a mark: it ran.
        self.check = self.tmp / "work/tools/check.sh"
        self.check.write_text("#!/bin/bash\necho check >> \"$CALLS\"\necho '{\"verdict\":\"accepted\",\"reason\":\"compiled\"}' > \"$2\"\n")
        self.check.chmod(0o755)
        (self.tmp / "check-source").mkdir()
        (self.tmp / "check-source/check_source.py").write_text("")

    def step(self, name, **env):
        code = re.sub(r"\$\{\{ github\.event\.pull_request\.number \}\}", "7", named(name)["run"])
        self.assertNotIn("${{", code)
        code = PINNED.sub(self.digest, code).replace("sleep ", "echo sleep >> \"$CALLS\"; : ")
        # as GitHub runs a step that names no shell: bash -e
        done = subprocess.run(["bash", "-e", "-c", code], cwd=self.tmp / "work", capture_output=True, text=True, timeout=60, env={
            "PATH": f"{self.tmp / 'bin'}:{os.environ['PATH']}", "GITHUB_PATH": str(self.tmp / "path"), "LC_ALL": "C.UTF-8",
            "ELAN_HOME": str(self.tmp / "mnt/elan"), "OMA_FC": str(self.tmp / "mnt/fc"), "RUNNER_TEMP": str(self.tmp),
            "CALLS": str(self.calls), "FAIL": str(self.tmp / "fail"), "STANDINS": str(self.tmp / "bin"),
            "FILE": "proofs/a.lean", **env})
        self.log = done.stdout + done.stderr
        return done.returncode

    def job(self, hit="", **failures):
        """The steps from the install on, as GitHub runs them: after a failed one, only those that say !cancelled().
        The verdict, and whether the job is green."""
        self.calls.write_text("")
        for path in [*(self.tmp / "fail").iterdir(), self.tmp / "work/verdict.json"]:
            path.unlink(missing_ok=True)
        for name, count in failures.items():
            (self.tmp / "fail" / name).write_text(str(count))
        failed, first = False, NAMES.index(INSTALL)
        for step in STEPS[first:]:
            if "run" not in step or (failed and "!cancelled()" not in step.get("if", "")):
                continue
            self.assertNotIn("continue-on-error", step)
            if self.step(step["name"], **({"HIT": hit} if step["name"] == INSTALL else {})):
                failed = True
        return json.loads((self.tmp / "work/verdict.json").read_text())["verdict"], not failed

    def saved_copy(self):
        (self.tmp / "mnt/elan/bin").mkdir(parents=True, exist_ok=True)
        (self.tmp / "mnt/elan/bin/lake").write_text(LAKE)
        (self.tmp / "mnt/elan/bin/lake").chmod(0o755)

    def count(self, name):
        return sum(line.split()[0] == name for line in self.calls.read_text().splitlines())

    def test_a_saved_copy_installs_nothing(self):
        self.saved_copy()
        self.assertEqual(self.job(hit="1"), ("accepted", True))
        self.assertEqual([self.count(name) for name in ("curl", "elan", "lake", "start", "check")], [0, 0, 0, 1, 1])
        self.assertEqual((self.tmp / "path").read_text(), f"{self.tmp}/mnt/elan/bin\n")

    def test_without_a_copy_lean_is_installed(self):
        for hit in ("", "0"):
            with self.subTest(hit=hit):
                self.assertEqual(self.job(hit=hit), ("accepted", True))
                self.assertEqual(self.count("lake"), 1)
                self.assertIn("lake exe cache get", self.calls.read_text())
                self.assertEqual(self.count("check"), 1)
        self.assertTrue((self.tmp / "mnt/fc/.lake/packages/mathlib").exists())

    def test_a_refused_download_is_asked_again(self):
        for name in ("curl", "elan", "lake"):
            with self.subTest(name=name):
                (self.tmp / "mnt/elan/bin/lake").unlink(missing_ok=True)
                self.assertEqual(self.job(**{name: 3}), ("accepted", True))
                self.assertEqual((self.count(name), self.count("sleep"), self.count("check")), (4, 3, 1))

    def test_an_install_that_fails_is_a_fault(self):
        for name in ("curl", "elan", "lake"):
            with self.subTest(name=name):
                (self.tmp / "mnt/elan/bin/lake").unlink(missing_ok=True)
                self.assertEqual(self.job(**{name: 99}), ("fault", False))
                self.assertEqual((self.count(name), self.count("check")), (4, 0))

    def test_another_installer_is_never_run(self):
        self.digest = "0" * 64
        self.assertEqual(self.job(), ("fault", False))
        self.assertEqual([self.count(name) for name in ("curl", "elan", "lake", "check")], [4, 0, 0, 0])

    def test_both_workflows_pin_the_same_installer(self):
        warm = yaml.safe_load((ROOT / ".github/workflows/warm-lean-cache.yml").read_text(encoding="utf-8"))["jobs"]["warm"]["steps"]
        saver, = [step["run"] for step in warm if step.get("id") == "build"]
        pins = [re.search(r"(?ms)^elan\(\) \{\n.*?^\}$", code)[0] for code in (saver, named(INSTALL)["run"])]
        self.assertEqual(pins[0], pins[1])
        self.assertEqual(len(PINNED.findall(pins[0])), 1)
        self.assertRegex(pins[0], r"/releases/download/v\d+\.\d+\.\d+/")

    def test_a_lean_that_does_not_start_is_a_fault(self):
        self.assertEqual(self.job(hit="1"), ("fault", False))  # no lake at all
        self.saved_copy()
        for hit in ("1", ""):
            with self.subTest(hit=hit):
                self.assertEqual(self.job(hit=hit, start=1), ("fault", False))
                self.assertEqual((self.count("start"), self.count("check")), (1, 0))

    def test_the_next_steps(self):
        """What the stand-ins above take for granted of the workflow."""
        first = NAMES.index(INSTALL)
        self.assertEqual(NAMES[first + 1], "Compile and audit axioms")
        lint = "steps.lint.outputs.ok == '1'"
        self.assertEqual([STEPS[first]["if"], STEPS[first + 1]["if"]], [lint, lint])  # not after a failed step
        for step in (STEPS[first], STEPS[first + 1]):
            self.assertNotIn("shell", step)
        self.assertNotIn("defaults", JOBS["check"])
        for name in ("Record PR number", "Fail unless accepted"):
            self.assertEqual(named(name)["if"], "${{ !cancelled() }}")


if __name__ == "__main__":
    unittest.main()
