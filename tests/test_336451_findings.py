#!/usr/bin/env python3
"""One test per finding of the review of #336451 (7c4224a), numbered as in that review.
Run: OMA_TREE=<a full checkout of the branch> python3 -B test_336451_findings.py -v
It uses the fixtures of that tree's own tests/test_batch_round.py: real Git repositories, no network."""
import importlib.util
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tempfile
import time
import unittest

TREE = Path(os.environ["OMA_TREE"]).resolve()
spec = importlib.util.spec_from_file_location("fixtures", TREE / "tests/test_batch_round.py")
fixtures = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fixtures)
git = fixtures.git


class Base(fixtures.Round):
    """Main holds the check's real tools, and can move between the read of main and the choice of the round."""

    def setUp(self):
        super().setUp()
        for source in sorted((TREE / "tools").rglob("*")):
            name = str(source.relative_to(TREE))
            if source.is_file() and source.suffix in (".py", ".sh", ".lean", ".txt") and not (self.hub / name).exists():
                self.put(name, source.read_text(errors="replace"))
        self.put("data/twins.json", json.dumps({"pairs": [["TwinA.t", "TwinB.t"]]}))
        for name in ("statements/P1.lean", "statements/TwinA.t.lean"):
            self.put(name, "-- the text the census read\n")
        self.put("proofs/P1.lean", "theorem OMA.solution : P := by\n" + "  have h : True := trivial\n" * 30 + "  exact p\n")
        git(self.hub, "add", "-A")
        git(self.hub, "commit", "-qm", "tools")
        self.moves = None

    def step(self, name):
        text = super().step(name)
        if name.startswith("Read main") and self.moves:
            return f"trap 'bash {self.moves}' EXIT\n{text}"   # main moves once the census has read it
        return text

    def meanwhile(self, path, text, rebuilt):
        """After the census read main, `path` lands there. rebuilt: GitHub made refs/pull/*/merge again on the new main."""
        new = self.t / "landed"
        new.write_text(text)
        self.moves = self.t / "moves.sh"
        again = "".join(
            f"git checkout -q --detach main && git merge -q --no-ff --no-edit {head} && "
            f"git update-ref refs/pull/{number}/merge HEAD\n" for number, head in self.heads.items()) if rebuilt else ""
        env = "".join(f"export {key}='{value}'\n" for key, value in fixtures.ENV.items() if key != "PATH")
        self.moves.write_text(f"set -e\n{env}git() {{ {fixtures.GIT} -C {self.hub} \"$@\"; }}\ngit checkout -q main\n"
                              f"mkdir -p $(dirname {self.hub}/{path})\ncp {new} {self.hub}/{path}\ngit add -A\n"
                              f"export GIT_COMMITTER_DATE='{int(time.time()) + 60} +0000'\ngit commit -qm landed\n"
                              f"{again}git checkout -q main\n")

    def taken(self):
        code, output, log = self.run_round()
        self.assertEqual(code, 0, log)
        return self.numbers() if output["count"] != "0" else []


def moved(name, pull, path, text, deferred, rebuilt):
    # The current main is read with the refs, whether GitHub rebuilt the merge ref or not.
    def test(self):
        self.pull(1, pull, "import OMAStatements.S_Deep_a\ntheorem OMA.solution : Q := trivial\n" if "Imports" in pull else
                  "theorem OMA.solution : Q := trivial\n")
        self.meanwhile(path, text, rebuilt)
        self.census()
        self.assertEqual(self.taken(), [] if deferred else [1])
        self.assertEqual(self.main_reads, 1)
        self.assertEqual(sum("ls-remote" in read and "refs/heads/main" in read for read in self.reads), 1)
        self.assertEqual(sum("--depth 1" in read for read in self.reads), 1)
        self.assertEqual(len(self.diffs), 1)
    test.__name__ = f"test_1_{name}_{'merge_ref_rebuilt' if rebuilt else 'merge_ref_as_before'}"
    test.__doc__ = f"(1) {pull}; {path} lands after the census read main: {'deferred' if deferred else 'still checked'}"
    return test


class Finding1(Base):
    """Defer when current main and the census snapshot disagree on checker inputs."""


STEP, REDUCTION = "proofs/Deep.a.R1.H1.lean", "reductions/Deep.a.R1.lean"
for case in (
        ("own_statement_changed", "proofs/Q1.lean", "statements/Q1.lean", "-- new text\n", True),
        ("statement_changed_in_place", "proofs/TwinA.t.lean", "statements/TwinA.t.lean", "-- new text\n", True),
        ("reduction_above_a_step_changed", STEP, REDUCTION, "import OMAStatements.S_Deep_a\ndef H1 : Prop := False\n", True),
        ("statement_above_a_step_changed", STEP, "statements/Deep.a.lean", "import OMAStatements.S_Base_b\n-- new\n", True),
        ("imported_module_changed", "proofs/Imports.lean", "statements/Base.b.lean", "-- new\n", True),
        ("twin_proved", "proofs/TwinA.t.lean", "proofs/TwinB.t.lean", "theorem OMA.solution : P := p\n", True),
        ("ancestor_proved", STEP, "proofs/Deep.a.lean", "theorem OMA.solution : P := p\n", True),
        ("same_path_shorter_proof", "proofs/P1.lean", "proofs/P1.lean", "theorem OMA.solution : P := p\n", True),
        ("lint_changed", "proofs/Q1.lean", "tools/lint.py", "# new\n", True),
        ("check_changed", "proofs/Q1.lean", "tools/check.sh", "# new\n", True),
        ("guard_changed", "proofs/Q1.lean", "tools/oma_guard.lean", "-- new\n", True),
        ("audit_changed", "proofs/Q1.lean", "tools/oma_audit.lean", "-- new\n", True),
        ("large_proofs_changed", "proofs/Q1.lean", "tools/large_proofs.txt", "# new\n", True),
        ("data_changed", "proofs/Q1.lean", "data/extra.json", '{"problems": []}\n', True),
        # main receives some 35 proofs every four minutes: these must not stop anyone
        ("unrelated_proof", "proofs/Q1.lean", "proofs/Elsewhere.lean", "theorem OMA.solution : P := p\n", False),
        ("unrelated_statement", "proofs/Q1.lean", "statements/Elsewhere.lean", "-- s\n", False),
        ("unrelated_reduction", STEP, "reductions/Elsewhere.R1.lean", "-- r\n", False)):
    for rebuilt in (False, True):
        if case[0] == "same_path_shorter_proof" and rebuilt:
            continue   # (both change the one file: GitHub has no merge commit then)
        one = moved(*case, rebuilt)
        setattr(Finding1, one.__name__, one)


class Finding2(unittest.TestCase):
    def test_2_merging_starts_no_round(self):
        """(2) .github/batch-check-round is committed as 0"""
        number = re.search(r"^\s*(\d+)", (TREE / ".github/batch-check-round").read_text(), re.M)
        self.assertEqual(int(number[1]) if number else 0, 0)


class Finding3(unittest.TestCase):
    """Legacy census may recover, but incomplete state never authorizes a round or publication."""
    A, B, C = "a" * 40, "b" * 40, "c" * 40

    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        self.addCleanup(self.dir.cleanup)
        self.t = Path(self.dir.name)
        (self.t / "bin").mkdir()
        prior = self.t / "prior"
        prior.mkdir()
        now = int(time.time())
        stamp = time.strftime("%FT%TZ", time.gmtime(now))
        for name, text in {"done.tsv": f"1\t{self.A}\t{now - 9000}\tproofs/A.lean\n", "tried.tsv": f"2\t{self.B}\t2\t{now - 9000}\n",
                           "round-at": f"{now - 1800}\n", "rej.tsv": "", "verdicts.jsonl": "", "cursor": f"{stamp}\n"}.items():
            (prior / name).write_text(text)
        shutil.make_archive(str(self.t / "prior"), "zip", prior)
        (self.t / "markers").write_text(f"pr.3.{self.C}\n")
        gh = self.t / "bin/gh"
        gh.write_text(f"""#!/bin/bash
case "$*" in
  *'artifacts?name=bcensus'*) [[ $FAIL != *list* ]] || {{ echo 'HTTP 502' >&2; exit 1; }}; printf '1\\t42\\n' ;;
  *'actions/runs/42 '*) echo 42 ;;
  *'artifacts/1/zip'*) [[ $FAIL != *zip* ]] || {{ echo 'HTTP 502' >&2; exit 1; }}; cat {self.t}/prior.zip ;;
  *'branches/merger-state '*) [[ $FAIL != *state* ]] || {{ echo 'HTTP 429' >&2; exit 1; }}; printf '{"1" * 40}\\t{stamp}\\n' ;;
  *'contents/done.list?'*) cat {self.t}/markers ;;
  *'contents/flaghold.tsv?'*|*'contents/queue.tsv?'*) : ;;
  *'check-proof.yml/runs?'*|*'search/issues?'*|*'artifacts?name=bv-'*) : ;;
  *) echo "unexpected: $*" >&2; exit 1 ;;
esac
""")
        gh.chmod(0o755)

    def census(self, fail=""):
        out = self.t / "out"
        shutil.rmtree(out, ignore_errors=True)
        env = {**fixtures.ENV, "PATH": f"{self.t}/bin:{os.environ['PATH']}", "GH_TOKEN": "x", "REPO": "o/r", "OUT": str(out),
               "MAX_SHARDS": "1", "CENSUS_RETRY_PAUSE": "0", "GITHUB_SERVER_URL": f"file://{self.t}/nowhere", "FAIL": fail}
        done = subprocess.run(["bash", str(TREE / "tools/batch_census.sh")], env=env, capture_output=True, text=True, timeout=300)
        read = lambda name: (out / name).read_text() if (out / name).exists() else ""
        return done.returncode, read, done.stdout + done.stderr

    def assert_incomplete(self, fail, marker):
        code, read, log = self.census(fail)
        self.assertEqual(code, 0, log)  # BATCH_CENSUS_STRICT defaults to 0 for legacy callers
        self.assertEqual(read(marker), "", log)
        round_script = runpy.run_path(str(TREE / ".github/batch_round.py"))
        with self.assertRaisesRegex(round_script["Failed"], marker):
            round_script["complete_census"](self.t / "out")

    def test_3_control_everything_readable(self):
        """(3) control: everything readable, nothing is lost"""
        code, read, log = self.census()
        self.assertEqual(code, 0, log)
        self.assertIn(self.C, read("reviewed.tsv"))
        self.assertIn(self.A, read("done.tsv"))
        self.assertIn(self.B, read("tried.tsv"))
        self.assertTrue(read("round-at"))
        runpy.run_path(str(TREE / ".github/batch_round.py"))["complete_census"](self.t / "out")

    def test_3_merger_state_unreadable(self):
        """(3) the merger's receipts cannot be read: no round, rather than an empty reviewed.tsv"""
        self.assert_incomplete("state", "checkpoint-ok")

    def test_3_previous_census_not_listed(self):
        """(3) the list of earlier censuses cannot be read: done.tsv, tried.tsv and round-at are not silently emptied"""
        self.assert_incomplete("list", "prev-ok")

    def test_3_previous_census_not_downloaded(self):
        """(3) the same when the earlier census is listed and its download fails"""
        self.assert_incomplete("zip", "prev-ok")


class Finding4(Base):
    def test_4_a_large_proof_the_rules_allow(self):
        """(4) a proof over 1.9 MB that tools/large_proofs.txt allows gets its check"""
        self.put("tools/large_proofs.txt", "Big.b 2560   # allowed\n")
        git(self.hub, "commit", "-qam", "allowed")
        self.pull(1, "proofs/Big.b.lean", "-- a long line of a proof\n" * 77_000)   # 2.0 MB
        self.census()
        self.assertEqual(self.taken(), [1])

    def test_4_a_fault_after_prepare_is_a_fault(self):
        """(4) a check that ended in a fault, its file known, is taken again by a later round"""
        head, state, work = self.pull(1, "proofs/P9.lean"), self.t / "state", self.t / "result"
        state.mkdir(), work.mkdir()
        (state / "done.tsv").write_text("")
        (work / "file").write_text("proofs/P9.lean")
        (work / "verdict.json").write_text('{"verdict": "fault", "reason": "checker produced no verdict: out of memory"}')
        script = (TREE / "tools/batch_check.sh").read_text().split('\ncase "$CMD" in', 1)[0]
        (self.t / "shard.sh").write_text(script)
        env = {**fixtures.ENV, "BC": str(state), "WS": str(self.hub), "SHARD": "0", "SHARDS": "1", "REPO": "o/r",
               "OUT": str(state), "BATCH_ROUND": str(state / "round.tsv")}
        done = subprocess.run(["bash", "-c", f"source {self.t}/shard.sh; for t in 1 2 3; do record {work} 1 {'1' * 40} {head}; done"],
                              env=env, capture_output=True, text=True)
        row = (state / "done.tsv").read_text().split()
        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertEqual(row[:2], ["1", head], done.stderr)
        self.assertEqual(row[3:], ["fault"], done.stderr)
        self.census(done=[row])
        (self.out / "tried.tsv").write_text(f"1\t{head}\t1\t{int(time.time()) - 9000}\n")
        self.assertEqual(self.taken(), [1], f"recorded as {row[3:]}, which reads as an answer")


class Finding5(Base):
    def test_5_only_submissions(self):
        """(5) a pull request that touches none of proofs/, statements/, reductions/ is not taken, so never rejected"""
        self.pull(1, "README.md")
        self.pull(2, ["docs/a.md", "tools/new.py"])
        self.pull(3, "proofs/Q3.lean")
        self.census()
        self.assertEqual(self.taken(), [3])

    def test_5_two_files_still_get_their_answer(self):
        """(5) as check-proof: one that touches proofs/ and something else is taken (and told to send one file)"""
        self.pull(1, ["proofs/Q1.lean", "docs/a.md"])
        self.census()
        self.assertEqual(self.taken(), [1])


for name in [n for n in dir(fixtures.Round) if n.startswith("test_")]:   # that tree's own tests run from its own file
    for group in (Base, Finding1, Finding4, Finding5):
        setattr(group, name, None)
del group

if __name__ == "__main__":
    unittest.main()
