"""Offline veto tests. Set OMA_REPLAY_REAL=1 with pinned Lean on PATH for kernel coverage."""
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
FAKE = runpy.run_path(str(ROOT / "tests/test_check.py"))
SOURCE = "import FormalConjectures.Foo\ntheorem OMA.solution : type_of% @Foo.x := by exact?\n"
SUB = "proofs/Foo.x.lean"
MODULE = ".lake/build/lib/lean/OMAHZSubmission.olean"
LAKE = r"""#!/usr/bin/env python3
from pathlib import Path
import os, subprocess, sys
args = sys.argv[1:]
with open("../calls", "a") as out:
    print(" ".join(args), file=out)
if args[0] == "build":
    sys.exit(0)
if args[:2] == ["env", "leanchecker"]:
    assert args[2:] == ["OMAHZSubmission"]
    sys.exit(int(os.environ["CHECKER_RC"]))
assert args[:3] == ["env", "lean", "--json"]
src = args[-1]
Path("../instrumented").write_bytes(Path(src).read_bytes())
if "-o" in args and os.environ["OUTPUT"] != "missing":
    Path(args[args.index("-o") + 1]).write_text(os.environ["OUTPUT"])
subprocess.check_call([sys.executable, "-I", "../fake_lean.py", src, "../log"])
sys.exit(int(os.environ["LEAN_RC"]))
"""


class Replay(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.fc = self.root / "fc"
        for name in ("bin", "tools", "data", "proofs", "fc/.lake/build/lib/lean"):
            (self.root / name).mkdir(parents=True)
        for name in ("check.sh", "lint.py", "oma_guard.lean", "oma_audit.lean"):
            shutil.copyfile(ROOT / "tools" / name, self.root / "tools" / name)
        git = ["git", "-C", self.fc]
        subprocess.run(git + ["init", "-q", "--template="], check=True)
        subprocess.run(git + ["-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                              "commit", "--allow-empty", "--no-gpg-sign", "-qm", "pin"], check=True)
        pin = subprocess.check_output(git + ["rev-parse", "HEAD"], text=True).strip()
        (self.fc / "lakefile.toml").write_text('name = "fixture"\n')
        problem = dict(id="Foo.x", decl="Foo.x", module="FormalConjectures.Foo", kind="open")
        (self.root / "data/catalog.json").write_text(json.dumps(dict(meta=dict(upstreamCommit=pin), problems=[problem])))
        (self.root / SUB).write_text(SOURCE)
        (self.root / "fake_lean.py").write_text(FAKE["FAKE_LEAN_JSON"])
        lake = self.root / "bin/lake"
        lake.write_text(LAKE)
        lake.chmod(0o700)

    def check(self, expected, *, log=None, mode="1", output="compiled", rc=0, lean_rc=0):
        (self.root / "log").write_text(FAKE["NO_AXIOMS"] if log is None else log)
        (self.root / "calls").write_text("")
        env = dict(os.environ, PATH=str(self.root / "bin") + os.pathsep + os.environ["PATH"],
                   OMA_FC=str(self.fc), OMA_REPLAY=mode, OUTPUT=output, CHECKER_RC=str(rc), LEAN_RC=str(lean_rc))
        result = subprocess.run(["bash", "tools/check.sh", SUB], cwd=self.root, env=env,
                                capture_output=True, text=True, timeout=30)
        self.assertEqual(result.returncode, {"accepted": 0, "rejected": 1, "fault": 2}[expected],
                         (result.stderr, result.stdout))
        report = json.loads(result.stdout)
        self.assertEqual(report["verdict"], expected, report)
        self.assertEqual(report.get("replayed"), True if expected == "accepted" and mode == "1" else None)
        self.calls = (self.root / "calls").read_text()
        return report["reason"]

    def test_instrumented_once_then_replay(self):
        self.check("accepted")
        src = (self.root / "instrumented").read_text()
        self.assertLess(src.index("def elabOmaGuard"), src.index("theorem OMA.solution"))
        self.assertLess(src.index("theorem OMA.solution"), src.index("#oma_guard proof OMA.solution @Foo.x"))
        self.assertIn("#print axioms _root_.OMA.solution", src)
        self.assertEqual(self.calls.count("env lean --json"), 1)
        self.assertTrue(self.calls.endswith("env leanchecker OMAHZSubmission\n"), self.calls)

    def test_default_path_does_not_need_replay(self):
        self.check("accepted", mode="0", rc=1)
        self.assertNotIn("leanchecker", self.calls)
        self.assertNotIn(" -o ", self.calls)
        self.assertEqual(self.check("rejected", mode="0", log="", lean_rc=1), "does not compile")

    def test_guard_marker_and_axiom_failures_precede_replay(self):
        ok = FAKE["NO_AXIOMS"]
        for log, reason in (("@NOGUARD@\n" + ok, "statement guard"),
                            (ok + "@NONCE@\n", "no axiom report"),
                            ("@NONCE@\n@NONCE@\n" + ok, "no axiom report"),
                            (ok.replace("OMA.solution", "Other.solution"), "no axiom report"),
                            ("'OMA.solution' depends on axioms: [sorryAx]\n", "forbidden axioms")):
            with self.subTest(log=log):
                self.assertIn(reason, self.check("rejected", log=log))
                self.assertNotIn("leanchecker", self.calls)
                (self.fc / MODULE).unlink()

    def test_missing_empty_stale_and_failed_replay(self):
        self.assertIn("inconsistent compiler diagnostics",
                      self.check("fault", log="@RAW@invalid-json\n" + FAKE["NO_AXIOMS"]))
        self.assertNotIn("leanchecker", self.calls)
        (self.fc / MODULE).unlink()
        for output in ("missing", ""):
            with self.subTest(output=output):
                self.assertIn("missing compiled", self.check("fault", output=output))
                self.assertNotIn("leanchecker", self.calls)
                (self.fc / MODULE).unlink(missing_ok=True)
        for rc in (1, 124, 127, 137):
            with self.subTest(rc=rc):
                self.assertIn("kernel replay failed", self.check("fault", rc=rc))
                self.assertIn("non-empty replay", self.check("fault"))
                self.assertFalse(self.calls)
                (self.fc / MODULE).unlink()
        self.assertIn("invalid OMA_REPLAY", self.check("fault", mode="yes"))
        (self.fc / MODULE).symlink_to(self.fc / "missing")
        self.assertIn("non-empty replay", self.check("fault"))
        self.assertFalse(self.calls)

    def test_replay_requires_positive_source_evidence_for_exit_one(self):
        error = "@SUB@:2:1: error: type mismatch\n"
        for log in ("", "@ERR@failed to write compiled module\n", "Other.lean:2:1: error: mismatch\n",
                    "@SUB@:2:1: warning: unrelated lint\n", error + "Other.lean:1:1: error: unrelated\n",
                    "@SUB@:0:0: error: invalid position\n", "@RAW@not-json\n" + error,
                    "@ERR@worker interrupted\n" + error, "@RAW@{}\n" + error,
                    '@RAW@{"severity":"error","fileName":"OMAHZSubmission.lean","data":"bad"}\n',
                    '@RAW@{"fileName":"Other.lean","fileName":"OMAHZSubmission.lean",'
                    '"pos":{"line":2,"column":1},"severity":"error","data":"bad"}\n'):
            with self.subTest(log=log):
                self.check("fault", log=log, lean_rc=1)
                self.assertNotIn("leanchecker", self.calls)
                (self.fc / MODULE).unlink()
        self.assertEqual(self.check("rejected", log=error, lean_rc=1), "does not compile")

    def test_shared_lint_rules_before_execution(self):
        merged = self.fc / "OMAReductions/R_test.lean"
        merged.parent.mkdir()
        for token in ("initialize", "macro", "syntax", "elab", "notation", "attribute", "@[unapproved]"):
            with self.subTest(token=token):
                (self.root / SUB).write_text(SOURCE + token + "\n")
                self.assertIn(token, self.check("rejected"))
                self.assertFalse(self.calls)
                merged.write_text(token + "\n")
                result = subprocess.run([sys.executable, "-I", "tools/lint.py", "--merged", self.fc,
                                         "OMAReductions.R_test"], cwd=self.root, capture_output=True, text=True)
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertIn(token, " ".join(json.loads(result.stdout)["errors"]))


@unittest.skipUnless(os.environ.get("OMA_REPLAY_REAL") == "1", "requires pinned Lean and Lake")
class Kernel(unittest.TestCase):
    def setUp(self):
        staging = runpy.run_path(str(ROOT / "tests/test_check_staging.py"))
        self.sub = staging["SUBMISSION"]
        self.fixture = staging["CheckStagingTest"]()
        self.addCleanup(self.fixture.doCleanups)
        self.fixture.setUp()

    def test_compiler_write_failure(self):
        # Obstruct the output after the freshness check, even when running as root.
        lake = self.fixture.repo / "lake"
        lake.write_text(f"""#!/bin/bash
if [[ $1 == env && $2 == lean && $3 == --json ]]; then mkdir {MODULE} || exit 99; fi
exec "$REAL_LAKE" "$@"
""")
        lake.chmod(0o700)
        report = self.compile_failure(2, "fault", REAL_LAKE=shutil.which("lake"),
                                      PATH=str(self.fixture.repo) + os.pathsep + os.environ["PATH"])
        self.assertIn("failed to write", report["log"])

    def test_source_error(self):
        target = self.fixture.repo / self.sub
        target.write_text(target.read_text().replace("exact Nat.zero_add _", "exact True.intro"))
        report = self.compile_failure(1, "rejected")
        self.assertEqual(report["reason"], "does not compile")

    def compile_failure(self, code, verdict, **options):
        env = dict(os.environ, OMA_FC=str(self.fixture.fc), OMA_REPLAY="1", **options)
        result = subprocess.run(["bash", "tools/check.sh", self.sub], cwd=self.fixture.repo, env=env,
                                capture_output=True, text=True, timeout=120)
        report = json.loads(result.stdout)
        self.assertEqual((result.returncode, report["verdict"]), (code, verdict), report)
        return report

    def test_nested_imports(self):
        fixture = self.fixture
        fixture.check_proof(OMA_REPLAY="1")
        self.assertIs(json.loads((fixture.repo / "verdict.json").read_text())["replayed"], True)
        self.assertGreater((fixture.fc / MODULE).stat().st_size, 0)


if __name__ == "__main__":
    unittest.main()
