#!/usr/bin/env python3
"""A batch-check run reads this repository in its census job only (.github/batch_round.py): which pull requests a round
takes and in which order, the pause when GitHub answers 429, and that a job checks them with nothing but the artifact.
Real Git repositories; `git` on PATH is a stub that counts the reads of the remote and refuses some with a 429.
Run: python3 tests/test_batch_round.py"""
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
import zipfile

ROOT = Path(__file__).resolve().parents[1]
GIT = shutil.which("git")
STUB = f"""#!/bin/bash
# counts the reads of the remote, and refuses the ones listed in $REFUSE (1 2 ...)
if [[ " $* " == *" diff-tree "* && " $* " == *" --raw "* ]]; then echo "$*" >> "$DIFFS"; fi
for word in "$@"; do case $word in fetch|ls-remote) read=1; break ;; esac; done
if [[ -n ${{read:-}} ]]; then
  echo "$*" >> "$READS"
  n=$(( $(wc -l < "$READS") ))
  if [[ " $REFUSE " == *" $n "* || $REFUSE == all ]]; then
    echo "fatal: unable to access 'https://github.com/o/r/': The requested URL returned error: 429" >&2; exit 128
  fi
fi
exec {GIT} "$@"
"""
GH = f"""#!/bin/bash
if [[ $2 == graphql ]]; then
  cat >> "$HUB/../queries"; echo >> "$HUB/../queries"
  [[ $GRAPH != 429 ]] || {{ echo "HTTP 429" >&2; exit 1; }}
  echo "$ANSWER"; exit
fi
# GitHub's description of a file: repos/hub/contents/<path>?ref=<commit>
[[ ${{NO_API:-}} != 1 ]] || {{ echo "gh: API rate limit exceeded (HTTP 403)" >&2; exit 1; }}
if [[ $2 == rate_limit ]]; then echo "${{SPARE:-15000}}"; exit; fi
if [[ $4 == repos/hub/git/blobs/* ]]; then
  echo "${{4##*/}}" >> "$ASKED.blobs"
  {GIT} -C "$HUB" cat-file blob "${{4##*/}}"; [[ ${{WRONG:-}} != 1 ]] || echo wrong
  exit
fi
if [[ -n ${{ONCE:-}} && ! -e $ASKED.once ]]; then touch "$ASKED.once"; echo "gh: secondary rate limit (HTTP 429)" >&2; exit 1; fi
file=${{2#repos/*/contents/}} commit=${{2#*?ref=}}
file=$(python3 -c 'import sys, urllib.parse as u; print(u.unquote(sys.argv[1]))' "${{file%?ref=*}}")
echo "$file" >> "$ASKED"
printf '%s\\t%s\\n' "$({GIT} -C "$HUB" cat-file -s "$commit:$file")" "$({GIT} -C "$HUB" rev-parse "$commit:$file")"
"""

ENV = {"PATH": os.environ["PATH"], "HOME": "/nonexistent", "GIT_CONFIG_NOSYSTEM": "1", "GIT_AUTHOR_NAME": "t",
       "GIT_AUTHOR_EMAIL": "t@t", "GIT_COMMITTER_NAME": "t", "GIT_COMMITTER_EMAIL": "t@t",
       # the fixtures are read from this disk, as a partial clone
       "GIT_CONFIG_COUNT": "2", "GIT_CONFIG_KEY_0": "protocol.file.allow", "GIT_CONFIG_VALUE_0": "always",
       "GIT_CONFIG_KEY_1": "gc.auto", "GIT_CONFIG_VALUE_1": "0"}


def git(where, *args, **more):
    return subprocess.run([GIT, "-C", where, *args], env={**ENV, **more}, check=True, stdout=subprocess.PIPE,
                          text=True).stdout.strip()


class Round(unittest.TestCase):
    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        self.addCleanup(self.dir.cleanup)
        self.t = Path(self.dir.name)
        self.hub, self.work, self.out = self.t / "hub", self.t / "work", self.t / "out"
        self.out.mkdir()
        git("/", "init", "-q", "-b", "main", self.hub)
        git(self.hub, "config", "uploadpack.allowFilter", "true")
        git(self.hub, "config", "uploadpack.allowAnySHA1InWant", "true")
        for name in ("tools/batch_routes.py", "tools/batch_check.sh", "tools/lint.py", "tools/prooflen.py", "tools/proof_checkout.py",
                     "tools/large_proofs.txt", "tools/verify_writer_head.py", ".github/batch_round.py"):
            self.put(name, (ROOT / name).read_text())
        for name, text in {"data/catalog.json": "{}", "statements/Other.lean": "x", "reductions/Other.R1.lean": "x",
                           # a step's reduction, the statement it reduces, and a statement that one imports
                           "reductions/Deep.a.R1.lean": "import OMAStatements.S_Deep_a\ndef H1 : Prop := True\n",
                           "statements/Deep.a.lean": "import OMAStatements.S_Base_b\n", "statements/Base.b.lean": "-- b\n",
                           "proofs/Done.p.lean": "theorem OMA.solution : P := by\n  exact proof_of_p\n",
                           "content/open_review.json": "{}", "content/community_review.json": "{}",
                           ".github/batch-check-round": "20\n", ".github/batch-check-first.tsv": "# none\n"}.items():
            self.put(name, text)
        git(self.hub, "add", "-A")
        git(self.hub, "commit", "-qm", "main")
        self.heads = {}
        (self.t / "bin").mkdir()
        for name, text in (("git", STUB), ("gh", GH)):
            stub = self.t / "bin" / name
            stub.write_text(text)
            stub.chmod(0o755)

    def put(self, name, text):
        path = self.hub / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def change_main(self, **files):
        for name, text in files.items():
            self.put({"first": ".github/batch-check-first.tsv", "pace": ".github/batch-check-round"}[name], text)
        git(self.hub, "commit", "-qam", "control")

    def pull(self, number, name, text="theorem OMA.solution : Q := trivial\n", merge=True, mode="100644"):
        """Opens (or updates) a pull request as GitHub keeps it: refs/pull/<n>/head and refs/pull/<n>/merge."""
        # Build refs with plumbing: arbitrary Git path bytes also work on filesystems that cannot create them.
        index = {"GIT_INDEX_FILE": str(self.t / "pull.index")}
        git(self.hub, "read-tree", "main", **index)
        for one in [name] if isinstance(name, str) else name:
            blob = subprocess.run([GIT, "-C", self.hub, "hash-object", "-w", "--stdin"],
                                  input=f"-- {number}\n{text}", env=ENV, text=True,
                                  capture_output=True, check=True).stdout.strip()
            if mode == "160000":
                blob = git(self.hub, "rev-parse", "main")
            git(self.hub, "update-index", "--add", "--cacheinfo", mode, blob, one, **index)
        tree = git(self.hub, "write-tree", **index)
        head = self.heads[number] = git(self.hub, "commit-tree", tree, "-p", "main", "-m", f"pr {number}")
        git(self.hub, "update-ref", f"refs/pull/{number}/head", head)
        if merge:
            merged = git(self.hub, "commit-tree", tree, "-p", "main", "-p", head, "-m", f"merge {number}")
            git(self.hub, "update-ref", f"refs/pull/{number}/merge", merged)
        return head

    def census(self, **files):
        for name in ("prev-ok", "artifacts-ok", "checkpoint-ok", "rejections-ok"):
            (self.out / name).write_text("ok\n")
        for name, value in (("tried.tsv", ""), ("round-at", "0\n"), ("memory.tsv", "")):
            if not (self.out / name).exists():
                (self.out / name).write_text(value)
        for name in ("done", "rej", "reviewed", "recheck", "green-queue"):
            rows = files.get(name.replace("-", "_"), ())
            (self.out / f"{name}.tsv").write_text("".join("\t".join(map(str, row)) + "\n" for row in rows))

    def step(self, name):
        """The bash of one step of the workflow."""
        text = (ROOT / ".github/workflows/batch-check.yml").read_text()
        block = re.search(r"      - name: " + re.escape(name) + r"\n(.*?)(?=\n      - |\n  \w+:\n)", text, re.S)[1]
        return "\n".join(line[10:] for line in block.split("        run: |\n", 1)[1].split("\n"))

    def run_round(self, refuse="", checkout_refuse="", hold="", no_api="", main_after=None, **more):
        """The census job's two steps that read Git. Returns (exit status, outputs, log)."""
        shutil.rmtree(self.work, ignore_errors=True)
        self.work.mkdir()
        fast = self.t / "bin/sleep"
        fast.write_text(f"#!/bin/bash\necho \"$1\" >> {self.t}/slept\n")
        fast.chmod(0o755)
        reads, output, diffs = self.t / "reads", self.t / "output", self.t / "diffs"
        page = self.t / "summary"
        for file in (reads, output, page, diffs, self.t / "slept"):
            file.write_text("")
        env = {**ENV, "PATH": f"{self.t}/bin:{ENV['PATH']}", "GH_TOKEN": "secret-token", "READS": str(reads), "DIFFS": str(diffs),
               "REFUSE": checkout_refuse, "GITHUB_SERVER_URL": f"file://{self.t}", "GITHUB_REPOSITORY": "hub",
               "RUNNER_TEMP": str(self.t), "GITHUB_RUN_ID": "7"}
        (self.t / "met429").unlink(missing_ok=True)
        # (the step's own GIT_CONFIG_* replaces the fixtures' settings)
        main = self.step("Read main, once for every job of the run")
        done = subprocess.run(["bash", "-e", "-c", main], cwd=self.work, env=env, capture_output=True, text=True)
        self.main_reads = len(reads.read_text().splitlines())
        if done.returncode:
            return done.returncode, {}, done.stdout + done.stderr
        if main_after:
            git(self.hub, "update-ref", "refs/heads/main", main_after)
        reads.write_text("")
        # No waiting in the test: the pauses are recorded instead.
        starter = ("import sys, runpy, time\nslept, real = sys.argv[1], time.sleep\n"
                   "def sleep(s):\n    open(slept, 'a').write(f'{s}\\n') if s >= 1 else real(s)\n"
                   "time.sleep = sleep\nsys.argv = sys.argv[2:]\nrunpy.run_path(sys.argv[0], run_name='__main__')")
        env.update(REFUSE=refuse, OUT=str(self.out), SOURCE=str(self.t / "source"), GITHUB_OUTPUT=str(output),
                   BATCH_HF_HOLD=hold, GITHUB_STEP_SUMMARY=str(page), HUB=str(self.hub), ASKED=str(self.t / "asked"), NO_API=no_api, **more)
        done = subprocess.run([sys.executable, "-IBc", starter, str(self.t / "slept"), ".github/batch_round.py"],
                              cwd=self.work, env=env, capture_output=True, text=True)
        self.reads = reads.read_text().splitlines()
        self.diffs = diffs.read_text().splitlines()
        self.summary = page.read_text()
        self.slept = [float(row) for row in (self.t / "slept").read_text().split()]
        return done.returncode, dict(row.split("=", 1) for row in output.read_text().splitlines()), done.stdout + done.stderr

    def rows(self):
        return [row.split("\t") for row in (self.out / "round.tsv").read_text().splitlines()]

    def numbers(self):
        return [int(row[1]) for row in self.rows()]

    def test_order_and_who_is_left_out(self):
        for number in range(1, 13):
            self.pull(number, f"proofs/P{number}.lean", merge=number != 9)
        h = self.heads
        self.census(done=[(2, h[2], 5, "proofs/P2.lean"), (3, h[3], 5, "fault"), (11, h[11], 5, "failed")],
                    rej=[(4, h[4], "2026-12-21T00:00:00Z"), (5, h[5], "2026-12-21T00:00:00Z")],
                    reviewed=[(6, h[6])], green_queue=[("1766000000",), (7, h[7])], recheck=[(2, h[2], 5)])
        # 12, 4 and 3 are listed (4 stands as rejected, 3 as a fault); 6 too, but the merger answered it; 10 at an old
        # head; 11 was rejected by a complete check.
        listed = [(12, h[12]), (4, h[4]), (3, h[3]), (6, h[6]), (10, "f" * 40), (11, h[11])]
        self.change_main(first="# c\n" + "".join(f"{n}\t{s}\n" for n, s in listed))
        code, output, log = self.run_round(hold=f"|8@{h[8]}|")
        self.assertEqual(code, 0, log)
        # listed first and as listed; then oldest first. Out: 5 rejected, 6 answered, 7 queued, 8 held, 9 no merge
        # commit, 11 rejected; 10 comes in its own place, at its present head.
        self.assertEqual(self.numbers(), [12, 4, 3, 1, 2, 10])
        self.assertEqual(output["count"], "6")
        self.assertEqual(json.loads(output["shards"]), [0, 1, 2, 3, 4, 5])
        self.assertEqual([row[2] for row in self.rows()], [h[n] for n in (12, 4, 3, 1, 2, 10)])
        again = [int(row.split()[0]) for row in (self.out / "recheck.tsv").read_text().splitlines()]
        self.assertEqual(sorted(again), [2, 3, 4, 12])   # these verdicts need an id of their own

    def test_pace(self):
        for number in range(1, 31):
            self.pull(number, f"proofs/P{number}.lean")
        self.census()
        self.assertEqual(self.run_round()[1]["count"], "20")   # the first round: a whole hour's number
        self.assertEqual(sorted({int(row[0]) for row in self.rows()}), list(range(20)))
        code, output, _ = self.run_round()                     # again at once: nothing, and no read either
        self.assertEqual((code, output["count"], self.reads), (0, "0", []))
        (self.out / "round-at").write_text(f"{int(time.time()) - 1800}\n")
        self.assertEqual(self.run_round()[1]["count"], "10")   # half an hour later
        self.assertEqual(self.numbers(), list(range(21, 31)))  # the untried ones before those taken without an answer
        (self.out / "round-at").write_text("0\n")
        self.change_main(pace="0\nstopped\n")
        self.assertEqual(self.run_round()[1]["count"], "0")

    def test_taken_three_times_at_most(self):
        head = self.pull(1, "proofs/P1.lean")
        for times in range(1, 5):
            self.census()
            (self.out / "round-at").write_text("0\n")
            code, output, log = self.run_round()
            self.assertEqual(output["count"], "1" if times < 4 else "0", log)
        self.assertIn("1 pull requests taken 3 times or more with no verdict, tried once a day only: #1", log)
        self.assertIn("tried once a day only: #1", self.summary)
        (self.out / "tried.tsv").write_text(f"1\t{head}\t3\t{int(time.time()) - 90000}\n")   # a day later: once more
        self.assertEqual(self.run_round()[1]["count"], "1")
        # one answered since it was taken is not taken again; one whose answer is a fault is
        for mark, count in (("proofs/P1.lean", "0"), ("failed", "0"), ("", "0"), ("fault", "1")):
            (self.out / "tried.tsv").write_text(f"1\t{head}\t1\t100\n")
            (self.out / "round-at").write_text("0\n")
            self.census(done=[(1, head, 200, mark)])
            self.assertEqual(self.run_round()[1]["count"], count, mark)

    def test_one_that_ran_out_of_memory_is_set_aside(self):
        old = self.pull(1, "proofs/P1.lean")
        large = self.pull(2, "proofs/P2.lean")
        self.pull(3, "proofs/P3.lean")
        untried = self.pull(4, "proofs/P4.lean")
        self.put(".github/batch-check-first.tsv", f"1\t{old}\n2\t{large}\n4\t{untried}\n")   # even when listed first
        now = int(time.time())
        self.put(".github/batch-check-heavy.tsv", f"# number, head\n2\t{large}\t2\t{now}\t3427\n")
        self.put(".github/batch-check-large.tsv", f"# number, head\n4\t{untried}\t0\t{now}\t2049\n")
        git(self.hub, "add", "-A")
        git(self.hub, "commit", "-qm", "lists")
        (self.out / "memory.tsv").write_text(f"1\t{old}\t1\t{now - 90000}\n")
        self.census(done=[(1, old, 100, "fault")], recheck=[(1, old, 100)])
        (self.out / "tried.tsv").write_text(f"1\t{old}\t1\t{now - 80000}\n")
        code, output, log = self.run_round()
        self.assertEqual((code, output["count"]), (0, "1"), log)
        self.assertEqual((self.out / "round.tsv").read_text().split()[1], "3")
        self.assertEqual(self.tries(), {1: 1, 3: 1})   # no try is counted
        self.assertIn("2 pull requests wait for a checker with more memory: #1 #2", self.summary)
        self.assertIn("1 pull requests large, to check alone: #4", self.summary)
        turn = lambda since: time.strftime("%Y-%m-%dT%H:%MZ", time.gmtime(since + 7 * 86400))
        self.assertEqual({*(self.out / "deferred.tsv").read_text().splitlines()}, {      # why, times tried, next turn
            f"1\t{old}\tits check ran out of memory\t1\t{turn(now - 80000)}",
            f"2\t{large}\tits check ran out of memory\t2\t{turn(now)}",
            f"4\t{untried}\tlarge, to check alone\t0\t{turn(now)}"})
        self.pull(1, "proofs/P1.lean", text="shorter")                                # another head: as any other
        (self.out / "round-at").write_text("0\n")
        self.assertEqual(self.run_round()[1]["count"], "2")
        self.assertEqual({row.split()[1] for row in (self.out / "round.tsv").read_text().splitlines()}, {"1", "3"})
        self.assertIn("1 pull requests wait for a checker with more memory: #2", self.summary)

    def test_each_one_set_aside_has_its_turn_after_a_week(self):
        """One a round here, whatever the resume point, the one that has waited longest first: none is forgotten."""
        now, week = int(time.time()), 7 * 86400
        waits = {number: self.pull(number, f"proofs/P{number}.lean") for number in range(1, 6)}
        for number in range(6, 12):
            self.pull(number, f"proofs/P{number}.lean")
        since = {1: now - week, 2: now - 2 * week, 3: now - 3 * week, 4: now - week + 9999, 5: now - week}
        self.put(".github/batch-check-heavy.tsv", "".join(f"{n}\t{waits[n]}\t1\t{since[n]}\t3000\n" for n in (1, 2, 4)))
        self.put(".github/batch-check-large.tsv", "".join(f"{n}\t{waits[n]}\t0\t{since[n]}\t3000\n" for n in (3, 5)))
        self.put(".github/batch-check-round", "2\n")
        git(self.hub, "add", "-A")
        git(self.hub, "commit", "-qm", "lists")
        self.census()
        order = []
        for _ in range(5):                                         # no verdict ever comes
            (self.out / "round-at").write_text("0\n")
            code, output, log = self.run_round()
            self.assertEqual((code, output["count"]), (0, "2"), log)
            order.append({int(row[1]) for row in self.rows()})
            self.assertFalse({f"{n}" for n in order[-1]} & {row.split("\t")[0] for row in (
                self.out / "deferred.tsv").read_text().splitlines()})
        self.assertEqual([taken & {*waits} for taken in order], [{3}, {2}, {1}, {5}, set()])
        self.census(done=[(3, waits[3], now + 99, "accepted")])         # answered: it waits no longer
        (self.out / "round-at").write_text("0\n")
        self.assertEqual(self.run_round()[0], 0)
        self.assertNotIn(waits[3], (self.out / "deferred.tsv").read_text())
        self.assertIn(waits[2], (self.out / "deferred.tsv").read_text())
        self.assertEqual({n for taken in order for n in taken} - {*waits}, {*range(6, 12)})     # the others go on

    def test_one_handed_on_by_a_job_is_first_and_alone(self):
        now = int(time.time())
        for number in range(1, 13):
            self.pull(number, f"proofs/P{number}.lean")
        h = self.heads
        # 7 and 9 were handed on; 9 ran out of memory once, 7 was taken three times today: neither waits for that. 8 was
        # handed on and taken again since, 10 answered since, 11 changed since, 12 is with the merger.
        (self.out / "alone.tsv").write_text("".join(f"{n}\t{head}\t{when}\n" for n, head, when in (
            (11, "f" * 40, now - 50), (8, h[8], now - 50), (10, h[10], now - 50), (12, h[12], now - 50), (9, h[9], now - 40), (7, h[7], now - 30))))
        (self.out / "memory.tsv").write_text(f"9\t{h[9]}\t1\t{now - 9000}\n")
        tried = {7: (3, now - 60), 8: (1, now - 20), 9: (1, now - 60), 10: (1, now - 60), 12: (1, now - 60)}
        (self.out / "tried.tsv").write_text("".join(f"{n}\t{h[n]}\t{times}\t{when}\n" for n, (times, when) in tried.items()))
        self.census(done=[(10, h[10], now - 10, "proofs/P10.lean")], reviewed=[(12, h[12])])
        self.limits(SHARDS=3)
        code, output, log = self.run_round()
        self.assertEqual((code, output["count"]), (0, "10"), log)
        rows = [[row[0], int(row[1]), *row[5:]] for row in self.rows()]
        self.assertEqual(rows[:3], [["0", 9, "alone"], ["1", 7, "alone"], ["2", 1]])
        self.assertEqual([row[1] for row in rows[2:]], [1, 2, 3, 4, 5, 6, 11, 8])
        self.assertEqual([row[0] for row in rows[2:]], ["2"] * 6 + ["0", "1"])     # a job with one alone gets fewer others
        self.assertEqual(self.tries(), {**{n: 1 for n in range(1, 7)}, 7: 4, 8: 2, 9: 2, 10: 1, 11: 1, 12: 1})
        # taken, so no longer handed on, whatever became of it; the row itself stays in the census for a week
        (self.out / "round-at").write_text("0\n")
        self.run_round()
        self.assertFalse([row for row in self.rows() if row[5:]])

    def test_more_handed_on_than_places(self):
        now = int(time.time())
        for number in range(1, 13):
            self.pull(number, f"proofs/P{number}.lean")
        self.census()
        h = self.heads
        (self.out / "alone.tsv").write_text("".join(f"{n}\t{h[n]}\t{now - 100 + n}\n" for n in range(5, 10)))
        (self.out / "tried.tsv").write_text("".join(f"{n}\t{h[n]}\t1\t{now - 200}\n" for n in range(5, 10)))
        self.change_main(pace="8\n")                                # a quarter of a round's places at most
        self.assertEqual(self.run_round()[0], 0)
        self.assertEqual([(int(row[1]), row[5:]) for row in self.rows()], [(5, ["alone"]), (6, ["alone"])] + [(n, []) for n in (1, 2, 3, 4, 10, 11)])
        waits = [row for row in (self.out / "deferred.tsv").read_text().splitlines() if "to check alone, first in a round" in row]
        self.assertEqual([row.split("\t")[0] for row in waits], ["7", "8", "9"])
        (self.out / "round-at").write_text("0\n")
        self.assertEqual(self.run_round()[0], 0)
        self.assertEqual([(int(row[1]), row[5:]) for row in self.rows()][:3], [(7, ["alone"]), (8, ["alone"]), (12, [])])
        # a place of its own even in a round of one, unless one set aside for a week is due
        self.change_main(pace="1\n")
        (self.out / "round-at").write_text("0\n")
        self.assertEqual(self.run_round()[0], 0)
        self.assertEqual([(int(row[1]), row[5:]) for row in self.rows()], [(9, ["alone"])])

    def test_the_lists_set_aside_can_be_read(self):
        kept = {}
        for name in ("heavy", "large"):
            rows = [row for row in (ROOT / f".github/batch-check-{name}.tsv").read_text().splitlines() if row[:1] != "#"]
            for row in rows:
                self.assertRegex(row, r"\A[1-9]\d*\t[0-9a-f]{40}\t\d+\t\d{10}\t\d+\Z")
            kept[name] = {row.split("\t")[0] for row in rows}
        listed = {row.split("\t")[0] for row in (ROOT / ".github/batch-check-first.tsv").read_text().splitlines()}
        self.assertFalse(kept["heavy"] & kept["large"] or listed & (kept["heavy"] | kept["large"]))

    def test_a_round_goes_on_in_the_list_where_the_last_one_stopped(self):
        """At the place of the saved one, also when that one is gone: by numbers a round would leave the list."""
        listed = {number: self.pull(number, f"proofs/P{number}.lean") for number in (3, 8, 5)}
        gone = self.pull(4, "proofs/P4.lean")
        for number in (6, 9):
            self.pull(number, f"proofs/P{number}.lean")
        self.put(".github/batch-check-first.tsv", "".join(f"{n}\t{head}\n" for n, head in listed.items()))
        self.put(".github/batch-check-large.tsv", f"4\t{gone}\t0\t{int(time.time())}\t2049\n")
        self.put(".github/batch-check-round", "1\n")
        git(self.hub, "add", "-A")
        git(self.hub, "commit", "-qm", "lists")

        def taken(resume, **census):
            self.census(**census)
            (self.out / "tried.tsv").write_text("")
            (self.out / "round-at").write_text("0\n")
            (self.out / "round-next").write_text(f"{resume}\n")
            code, output, log = self.run_round()
            self.assertEqual((code, output["count"]), (0, "1"), log)
            return self.rows()[0][1], (self.out / "round-next").read_text().strip()

        for resume, wanted in ((3, ("3", "8")), (8, ("8", "5")), (5, ("5", "6")), (6, ("6", "9")), (9, ("9", "3")),
                               (4, ("3", "8")),                              # set aside since: from the top
                               (7, ("3", "8"))):                             # on no list and gone: from the top too
            self.assertEqual(taken(resume), wanted, resume)
        self.assertEqual(taken(8, reviewed=[(8, listed[8])]), ("5", "6"))    # answered: the next one of the list, not 9
        self.pull(8, "proofs/P8.lean", text="another head")
        self.assertEqual(taken(8), ("5", "6"))
        git(self.hub, "update-ref", "-d", "refs/pull/8/merge")               # closed, or in conflict
        self.assertEqual(taken(8), ("5", "6"))
        answered = [(n, listed[n]) for n in (3, 5)]
        self.assertEqual(taken(7, reviewed=answered), ("9", "6"))            # the list is done: by numbers, as before
        self.assertEqual(taken(3, reviewed=answered), ("6", "9"))

    def test_one_whose_turn_came_does_not_stay_first_when_it_is_left_out(self):
        now, week = int(time.time()), 7 * 86400
        waits = {number: self.pull(number, name) for number, name in ((2, "README.md"), (3, "proofs/P3.lean"), (4, "proofs/P1.lean"))}
        answered = self.pull(1, "proofs/P1.lean")                                   # its answer is not published yet
        for number in range(5, 16):
            self.pull(number, f"proofs/P{number}.lean")
        since = {2: now - 4 * week, 4: now - 3 * week, 3: now - 2 * week}
        self.put(".github/batch-check-large.tsv", "".join(f"{n}\t{head}\t0\t{since[n]}\t3000\n" for n, head in waits.items()))
        self.put(".github/batch-check-round", "2\n")
        git(self.hub, "add", "-A")
        git(self.hub, "commit", "-qm", "lists")
        self.census(done=[(1, answered, now, "proofs/P1.lean")])

        def taken():
            (self.out / "round-at").write_text("0\n")
            code, output, log = self.run_round()
            self.assertEqual((code, output["count"]), (0, "2"), log)            # its place goes to another
            return {int(row[1]) for row in self.rows()}, (self.out / "deferred.tsv").read_text()

        rows, waiting = taken()
        self.assertEqual(rows, {5, 6})
        self.assertRegex(waiting, rf"(?m)^2\t{waits[2]}\tits merge changes no proof")
        rows, waiting = taken()
        self.assertEqual(rows, {7, 8})
        self.assertRegex(waiting, rf"(?m)^4\t{waits[4]}\tits file has an earlier pending filing")
        self.assertRegex(waiting, rf"(?m)^2\t{waits[2]}\tlarge, to check alone\t1\t")
        self.assertEqual(taken()[0], {3, 9})
        self.assertEqual({n: self.tries()[n] for n in waits}, {2: 1, 3: 1, 4: 1})

    def test_main_that_moved_on_costs_no_week(self):
        now = int(time.time())
        head = self.pull(1, "proofs/P1.lean")
        self.pull(2, "proofs/P2.lean")
        self.put(".github/batch-check-large.tsv", f"1\t{head}\t0\t{now - 8 * 86400}\t3000\n")
        self.put(".github/batch-check-round", "2\n")
        git(self.hub, "add", "-A")
        git(self.hub, "commit", "-qm", "lists")
        self.census()
        (self.out / "round-at").write_text("0\n")
        before = git(self.hub, "rev-parse", "main").strip()
        self.put("data/more.txt", "new")
        git(self.hub, "add", "-A")
        git(self.hub, "commit", "-qm", "data")
        after = git(self.hub, "rev-parse", "main").strip()
        git(self.hub, "update-ref", "refs/heads/main", before)
        code, output, log = self.run_round(main_after=after)
        self.assertEqual((code, output["count"], self.tries()), (0, "0", {2: 1}), log)
        self.assertRegex((self.out / "deferred.tsv").read_text(), rf"(?m)^1\t{head}\tchecker inputs differ")

    def test_a_round_of_one_takes_one_set_aside_every_other_time(self):
        now = int(time.time())
        heads = [(number, self.pull(number, f"proofs/P{number}.lean")) for number in (1, 2, 3)]
        for number in range(4, 8):
            self.pull(number, f"proofs/P{number}.lean")
        self.put(".github/batch-check-large.tsv", "".join(f"{n}\t{head}\t0\t{now - 8 * 86400}\t3000\n" for n, head in heads))
        self.put(".github/batch-check-round", "1\n")
        git(self.hub, "add", "-A")
        git(self.hub, "commit", "-qm", "lists")
        self.census()
        order = []
        for _ in range(5):
            code, output, log = self.run_round()
            self.assertEqual((code, output["count"]), (0, "1"), log)
            order.append(int(self.rows()[0][1]))
            for name in ("tried.tsv", "round-at"):                          # an hour later
                path = self.out / name
                path.write_text(re.sub(r"(?m)\b\d{10}$", lambda at: str(int(at[0]) - 3600), path.read_text()))
        self.assertEqual(order, [1, 4, 2, 5, 3])

    def test_a_long_file_is_set_aside_before_its_check(self):
        text = "theorem OMA.solution : P := trivial\n"
        head = self.pull(1, "proofs/P1.lean", text=text + "-- more\n" * 1999)         # 2,001 lines
        self.pull(2, "proofs/P2.lean", text=text + "-- more\n" * 1998)          # 2,000
        self.pull(3, "proofs/P3.lean", text=text + "-- more\n" * 1999)         # as long, and its problem may have a larger file
        self.pull(4, "proofs/P4.lean")
        self.put("tools/large_proofs.txt", "P3 1024\n")
        self.put(".github/batch-check-round", "2\n")
        git(self.hub, "add", "-A")
        git(self.hub, "commit", "-qm", "2")
        self.census()
        code, output, log = self.run_round()
        self.assertEqual((code, output["count"], {row[1] for row in self.rows()}), (0, "2", {"2", "3"}), log)   # its place is filled
        self.assertRegex((self.out / "memory.tsv").read_text(), rf"\A1\t{head}\t0\t\d+\n\Z")
        self.assertRegex((self.out / "deferred.tsv").read_text(), rf"(?m)^1\t{head}\tlarge, to check alone\t0\t\d{{4}}-")
        self.assertEqual(self.tries(), {2: 1, 3: 1})
        self.assertIn("1 more with over 2,000 lines set aside: #1", self.summary)
        self.assertEqual(sum("--depth 2" in row for row in self.reads), 2)
        (self.out / "round-at").write_text("0\n")
        (self.out / "round-next").unlink(missing_ok=True)
        self.census(done=[(n, git(self.hub, "rev-parse", f"refs/pull/{n}/head").strip(), int(time.time()) + 9, "accepted") for n in (2, 3)])
        code, output, log = self.run_round()
        self.assertEqual((code, output["count"], self.rows()[0][1]), (0, "1", "4"), log)     # not read again
        self.assertIn("1 pull requests large, to check alone: #1", self.summary)
        (self.out / "memory.tsv").write_text(f"1\t{head}\t0\t{int(time.time()) - 8 * 86400}\n")
        (self.out / "round-at").write_text("0\n")
        code, output, log = self.run_round()
        self.assertIn("1", {row[1] for row in self.rows()}, log)                             # its turn: however long

    def test_retry_long_file_returns_after_week_without_resetting_attempts(self):
        self.put('.github/merger-retry', '')
        self.put('tools/merger_retry.py', (ROOT / 'tools/merger_retry.py').read_text())
        git(self.hub, 'add', '-A'); git(self.hub, 'commit', '-qm', 'enable retries')
        head = self.pull(1, 'proofs/P1.lean', text='-- long\n' * 2000)  # 2,001 lines with fixture header
        now = int(time.time())
        key = f'1:{head}:proofs/P1.lean'
        row = dict(key=key, pr=1, head=head, file='proofs/P1.lean', run='91', observed=1,
                   attempts=1, due=now - 1, queued_at=now - 300, status='batch_wait', failures=0, links=[], seen=[])
        self.census()
        (self.out / 'merger-retry.jsonl').write_text(json.dumps(row) + '\n')
        code, output, log = self.run_round()
        self.assertEqual((code, output.get('count')), (0, '0'), log)
        self.assertIn('2,001 lines, set aside', log)
        for age, count in ((6, '0'), (8, '1')):
            (self.out / 'memory.tsv').write_text(f'1\t{head}\t0\t{now - age * 86400}\n')
            (self.out / 'round-at').write_text('0\n')
            code, output, log = self.run_round()
            self.assertEqual((code, output.get('count')), (0, count), f'day {age}: {log}')
        self.assertEqual(self.numbers(), [1])
        self.assertEqual(json.loads((self.out / 'merger-retry.jsonl').read_text()), row)
        reservation = json.loads((self.out / 'retry-batches.jsonl').read_text())
        self.assertEqual((reservation['key'], reservation['attempt']), (key, 2))

    def test_refused_reads_are_asked_again(self):
        self.pull(1, "proofs/P1.lean")
        self.census()
        code, output, log = self.run_round(checkout_refuse="1 2", refuse="1 2 4")
        self.assertEqual((code, output.get("count")), (0, "1"), log)
        self.assertIn("refused", log)
        self.assertEqual(self.main_reads, 3)                   # (Git reads main's files by itself, not through the stub)
        self.assertEqual(len(self.reads), 6)                   # the list, the merge commits, their files; three refused
        self.assertEqual(len(self.slept), 5)                   # two pauses in the checkout, three here
        first, second, third = self.slept[-3:]
        self.assertTrue(15 <= first <= 22.5 and 30 <= second <= 45 and 15 <= third <= 22.5, self.slept)

    def test_relisting_refreshes_the_main_diff(self):
        read = git(self.hub, "rev-parse", "main")
        head = self.pull(1, "proofs/Other.lean")
        merge = git(self.hub, "rev-parse", "refs/pull/1/merge")
        self.put("statements/Other.lean", "corrected statement\n")
        git(self.hub, "commit", "-qam", "correct statement")
        current = git(self.hub, "rev-parse", "main")
        new_head = self.pull(1, "proofs/Other.lean")
        new_merge = git(self.hub, "rev-parse", "refs/pull/1/merge")
        for ref, value in (("heads/main", read), ("pull/1/head", head), ("pull/1/merge", merge)):
            git(self.hub, "update-ref", f"refs/{ref}", value)
        # The first merge fetch fails after main and the PR's refs move. The next listing sees both changes.
        retry = f'''if [[ " $* " == *" --depth 2 "* && ! -e "$HUB/relisted" ]]; then
  touch "$HUB/relisted"
  {GIT} -C "$HUB" update-ref refs/heads/main {current}
  {GIT} -C "$HUB" update-ref refs/pull/1/head {new_head}
  {GIT} -C "$HUB" update-ref refs/pull/1/merge {new_merge}
  echo 'merge no longer available' >&2; exit 128
fi
'''
        (self.t / "bin/git").write_text(STUB.replace(f'exec {GIT} "$@"', retry + f'exec {GIT} "$@"'))
        self.census()
        code, output, log = self.run_round()
        self.assertEqual((code, output.get("count")), (0, "0"), log)
        self.assertIn("checker inputs differ", (self.out / "deferred.tsv").read_text())
        self.assertEqual(self.main_reads, 1)
        self.assertEqual(sum("ls-remote" in row for row in self.reads), 2)
        self.assertEqual(sum("--depth 2" in row for row in self.reads), 2)
        self.assertEqual(sum("--depth 1" in row for row in self.reads), 1)
        self.assertEqual([row.split()[-1] for row in self.diffs], [f"HEAD..{read}", f"HEAD..{current}"])

    def test_no_round_when_github_goes_on_refusing(self):
        self.pull(1, "proofs/P1.lean")
        self.census()
        code, output, log = self.run_round(refuse="all")
        self.assertEqual((code, output), (1, {}), log)         # the job fails: no other job starts, so no verdict at all
        self.assertLessEqual(sum(self.slept), 720)
        self.assertFalse((self.out / "round.tsv").exists())
        self.assertEqual((self.out / "tried.tsv").read_text(), "")
        self.assertNotIn("secret-token", log)

    def test_few_reads_whatever_the_size(self):
        for number in range(1, 41):
            self.pull(number, f"proofs/P{number}.lean")
        self.change_main(pace="40\n")
        self.census()
        self.assertEqual(self.run_round()[1]["count"], "40")
        self.assertEqual((self.main_reads, len(self.reads)), (1, 3))

    def test_one_file_once_and_odd_changes(self):
        self.pull(1, "proofs/Same.lean")
        self.pull(2, "proofs/Same.lean")
        self.pull(3, ["proofs/A.lean", "tools/evil.sh"])
        self.pull(4, "README.md")
        self.census()
        self.assertEqual(self.run_round()[1]["count"], "2")
        self.assertEqual([(int(r[1]), r[4]) for r in self.rows()], [(1, "proofs/Same.lean"), (3, "-")])
        self.assertEqual({row.split()[0] for row in (self.out / "tried.tsv").read_text().splitlines()}, {"1", "3"})
        # Item 5: the malformed submission is handed to prepare(), which gives an
        # explicit answer. Only the unrelated README PR is silently filtered out.
        script = self.t / "prepare.sh"
        script.write_text((ROOT / "tools/batch_check.sh").read_text().split('\ncase "$CMD" in', 1)[0])
        result = self.t / "prepared"
        result.mkdir()
        merge = next(row[3] for row in self.rows() if row[1] == "3")
        done = subprocess.run(["bash", "-c", 'source "$1"; prepare "$2" 3 "$3"', "test", str(script), str(result), merge],
                              env={**ENV, "WS": str(self.work), "BC": str(self.t / "worker"),
                                   "BATCH_ROUND": str(self.out / "round.tsv")}, capture_output=True, text=True)
        self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
        verdict = json.loads((result / "verdict.json").read_text())
        self.assertEqual(verdict["verdict"], "rejected")
        self.assertIn("exactly one file", verdict["reason"])

    def test_unrelated_pull_requests_do_not_spend_the_round(self):
        for number, name in enumerate(("README.md", "app/page.tsx", "content/proposals/example.json",
                                       "content/physics/problems/example.json", "tools/example.sh"), 1):
            self.pull(number, name)
        self.pull(6, "statements/New.lean")
        self.pull(7, ["reductions/New.R1.lean", "README.md"])
        self.change_main(pace="3\n")
        self.census()
        code, _, log = self.run_round()
        self.assertEqual((code, self.numbers()), (0, [6, 7]), log)

    def test_duplicate_filter_backfills_before_spending_allowance(self):
        for number in range(1, 6):
            self.pull(number, "proofs/Same.lean")
        self.pull(6, "proofs/Other.lean")
        self.change_main(pace="3\n")
        self.census()
        code, _, log = self.run_round()
        self.assertEqual((code, self.numbers()), (0, [1, 6]), log)
        self.assertEqual(self.tries(), {1: 1, 6: 1})
        have = git(self.work, "cat-file", "--batch-check", "--batch-all-objects")
        for number in range(2, 6):
            self.assertNotIn(git(self.hub, "rev-parse", f"refs/pull/{number}/head:proofs/Same.lean"), have)

    def test_pending_earlier_answer_keeps_its_file_turn(self):
        head = self.pull(1, "proofs/Same.lean")
        self.pull(2, "proofs/Same.lean")
        self.pull(3, "proofs/Other.lean")
        when = int(time.time())
        self.census(done=[(1, head, when, "proofs/Same.lean")])
        code, _, log = self.run_round()
        self.assertEqual((code, self.numbers()), (0, [3]), log)
        self.census(done=[(1, head, when, "proofs/Same.lean")], reviewed=[(1, head)])
        (self.out / "round-at").write_text("0\n")
        self.assertEqual(self.run_round()[1]["count"], "2")
        self.assertIn(2, self.numbers())

    def test_closed_or_expired_unreported_answer_cannot_reserve_a_path(self):
        head = self.pull(1, "proofs/Same.lean")
        self.pull(2, "proofs/Same.lean")
        for closed in (False, True):
            with self.subTest(closed=closed):
                if closed:
                    git(self.hub, "update-ref", "-d", "refs/pull/1/merge")
                when = int(time.time()) - (0 if closed else 6 * 3600)
                self.census(done=[(1, head, when, "proofs/Same.lean")])
                (self.out / "round-at").write_text("0\n")
                code, _, log = self.run_round()
                self.assertEqual((code, self.numbers()), (0, [2]), log)

    def test_backfill_fetches_are_bounded_and_unexamined_heads_keep_their_turns(self):
        for number in range(1, 13):
            self.pull(number, "proofs/Same.lean")
        self.change_main(pace="2\n")
        self.limits(BACKFILL=3)
        self.census()
        code, _, log = self.run_round()
        self.assertEqual((code, self.numbers()), (0, [1]), log)
        self.assertEqual(sum("--depth 2" in read for read in self.reads), 3)
        self.assertEqual(self.tries(), {1: 1})
        self.assertEqual((self.t / "asked").read_text().splitlines(), ["proofs/Same.lean"])

    def test_bounded_backfill_reaches_later_prs_across_rounds(self):
        for number in range(1, 15):
            self.pull(number, f"proofs/P{number}.lean" if number in (7, 14) else "README.md")
        self.change_main(pace="2\n")
        self.limits(BACKFILL=3)
        done = []
        for turn, expected in enumerate(([], [7], [14], [], [1])):
            if turn == 3:
                # A skipped PR becomes eligible behind the cursor; the saved next PR closes. Still wrap fairly.
                self.pull(1, "proofs/P1.lean")
                for kind in ("head", "merge"):
                    git(self.hub, "update-ref", "-d", f"refs/pull/2/{kind}")
            self.census(done=done)
            (self.out / "round-at").write_text("0\n")
            code, output, log = self.run_round()
            self.assertEqual((code, output.get("count")), (0, str(len(expected))), log)
            if expected:
                self.assertEqual(self.numbers(), expected)
            elif turn == 0:
                self.assertEqual((self.out / "round-next").read_text(), "7\n")
                self.assertEqual(self.tries(), {})
            self.assertLessEqual(sum("--depth 2" in read for read in self.reads), 3)
            done.extend((n, self.heads[n], int(time.time()), f"proofs/P{n}.lean") for n in expected)
        self.assertEqual(self.tries(), {1: 1, 7: 1, 14: 1})

    def test_backfill_stops_after_aggregate_budget_eviction(self):
        self.change_main(pace="2\n")
        for limit in ("ROUND_BYTES", "ALL"):
            with self.subTest(limit=limit):
                self.limits(ROUND_BYTES=80 if limit == "ROUND_BYTES" else 40_000_000, ALL=2)
                text = "x" * 45 if limit == "ROUND_BYTES" else "S_M0 S_M1"
                self.pull(1, "proofs/P1.lean", text)
                self.pull(2, "proofs/P2.lean", text if limit == "ROUND_BYTES" else "S_M2 S_M3")
                self.pull(3, "proofs/P3.lean")
                self.census()
                (self.out / "round-at").write_text("0\n")
                (self.out / "tried.tsv").write_text("")
                (self.out / "round-next").unlink(missing_ok=True)  # independent budget scenarios
                code, output, log = self.run_round()
                self.assertEqual((code, output["count"]), (0, "1"), log)
                self.assertEqual(sum("--depth 2" in read for read in self.reads), 1)
                self.assertEqual(self.tries(), {1: 1, 2: 1})

    def test_only_a_verified_merge_only_recheck_enters_the_round(self):
        head = self.pull(1, "proofs/P1.lean")
        merge = git(self.hub, "rev-parse", "refs/pull/1/merge")
        git(self.hub, "update-ref", "-d", "refs/pull/1/head")
        self.pull(2, "proofs/P2.lean")
        git(self.hub, "update-ref", "-d", "refs/pull/2/head")
        self.pull(3, "proofs/P3.lean")
        self.census(recheck=[(1, head, 0)])
        answer = {"nameWithOwner": "o/r",
                  "p1": dict(number=1, state="OPEN", isDraft=False, baseRefName="main",
                             headRefOid=head, headRefName="branch", headRepository={"nameWithOwner": "u/r"},
                             headRef=dict(name="branch", repository={"nameWithOwner": "u/r"}, target={"oid": head})),
                  "m1": dict(oid=merge, parents=dict(totalCount=2, nodes=[{}, {"oid": head}]))}
        for case in ("429", "malformed", "fork", "parent", "ok"):
            (self.out / "round-at").write_text("0\n")
            (self.out / "tried.tsv").write_text("")
            reply = json.loads(json.dumps(answer))
            if case == "fork":
                reply["p1"]["headRef"]["target"]["oid"] = "0" * 40
            if case == "parent":
                reply["m1"]["parents"]["nodes"][1]["oid"] = "0" * 40
            code, out, log = self.run_round(GITHUB_REPOSITORY="o/r", GRAPH=case,
                                             ANSWER="[]" if case == "malformed" else json.dumps({"data": {"repository": reply}}))
            self.assertEqual(code, 0, log)
            self.assertEqual(self.numbers(), [1, 3] if case == "ok" else [3], log)
            self.assertEqual((self.t / "queries").read_text().splitlines()[-1].count("pullRequest("), 1)
        self.assertEqual(len((self.t / "queries").read_text().splitlines()), 5)
        self.assertEqual(self.rows()[0][1:4], ["1", head, merge])

    def test_head_without_merge_ref_gets_a_deferred_record(self):
        head = self.pull(1, "proofs/P1.lean", merge=False)
        self.census()
        code, output, log = self.run_round()
        self.assertEqual((code, output["count"]), (0, "0"), log)
        self.assertIn(f"1\t{head}\tno merge ref;", (self.out / "deferred.tsv").read_text())
        self.assertEqual(self.tries(), {})
        self.assertIn("1 pull requests with no merge ref", self.summary)      # counted on the page, not named:
        self.assertNotIn("#1:", self.summary)                                   # there are 230,000 of them

    def test_a_stretch_of_stale_merge_commits_does_not_empty_the_round(self):
        for number in range(1, 13):
            self.pull(number, f"proofs/P{number}.lean")
        for number in range(1, 11):     # GitHub made no merge commit for their last heads
            git(self.hub, "update-ref", f"refs/pull/{number}/merge", "refs/pull/12/merge")
        self.change_main(pace="2\n")
        self.limits(NAMED=4)
        self.census()
        code, _, log = self.run_round()
        self.assertEqual((code, self.numbers()), (0, [11, 12]), log)
        self.assertIn("10 pull requests left out of this round:", self.summary)
        self.assertEqual(self.summary.count("its merge commit is of another head"), 4)
        self.assertIn("and 6 more", self.summary)

    def test_stale_merge_commits_are_screened_in_one_small_read(self):
        for number in range(1, 14):
            self.pull(number, f"proofs/P{number}.lean")
        for number in (1, 2, 3, 5, 6, 9, 13):
            git(self.hub, "update-ref", f"refs/pull/{number}/merge", "refs/pull/12/merge")
        self.change_main(pace="2\n")
        path = self.hub / ".github/batch_round.py"
        path.write_text(path.read_text().replace("if len(candidates) <= 500:", "if len(candidates) <= 5:"))
        git(self.hub, "commit", "-qam", "screen short lists too")
        self.census()
        code, _, log = self.run_round()
        self.assertEqual((code, self.numbers()), (0, [4, 7]), log)
        self.assertEqual(sum("--filter=tree:0" in read for read in self.reads), 1)
        self.assertEqual(sum("--depth 2" in read for read in self.reads), 1)    # no place of the round went to a stale one
        self.assertEqual((self.out / "round-next").read_text(), "8\n")
        # 6 good ones (3 a place) are 4, 7, 8, 10, 11, 12: every stale one before the last of them counts as tried, 13 keeps its turn
        self.assertEqual(self.tries(), {n: 1 for n in (1, 2, 3, 4, 5, 6, 7, 9)})
        self.assertIn("6 pull requests left out of this round:", self.summary)
        # The small read refused: the round finds them itself, as before.
        (self.out / "tried.tsv").write_text("")
        (self.out / "round-at").write_text("0\n")
        (self.out / "round-next").unlink()
        small = next(place for place, read in enumerate(self.reads, 1) if "--filter=tree:0" in read)
        code, _, log = self.run_round(refuse=f"{small} {small + 1}")
        self.assertEqual((code, self.numbers()), (0, [4, 7]), log)
        self.assertIn("merge commits not read first", log)

    def test_a_stale_one_with_a_turn_of_its_own_does_not_stay_first(self):
        now = int(time.time())
        for number in range(1, 13):
            self.pull(number, f"proofs/P{number}.lean")
        h = self.heads
        for number in (5, 6):
            git(self.hub, "update-ref", f"refs/pull/{number}/merge", "refs/pull/12/merge")
        self.change_main(pace="4\n")
        path = self.hub / ".github/batch_round.py"
        path.write_text(path.read_text().replace("if len(candidates) <= 500:", "if len(candidates) <= 5:"))
        git(self.hub, "commit", "-qam", "screen short lists too")
        self.census()
        (self.out / "alone.tsv").write_text(f"5\t{h[5]}\t{now - 40}\n")          # handed on by a job
        (self.out / "tried.tsv").write_text(f"5\t{h[5]}\t1\t{now - 60}\n")
        (self.out / "memory.tsv").write_text(f"6\t{h[6]}\t1\t{now - 8 * 86400}\n")   # its week is over
        code, _, log = self.run_round()
        self.assertEqual((code, self.numbers()), (0, [1, 2, 3, 4]), log)
        self.assertTrue(any("maintenance.auto=false" in read and "--filter=tree:0" in read for read in self.reads))
        self.assertEqual(self.tries(), {1: 1, 2: 1, 3: 1, 4: 1, 5: 2, 6: 1})
        (self.out / "round-at").write_text("0\n")
        code, _, log = self.run_round()
        self.assertEqual((code, self.numbers()), (0, [7, 8, 9, 10]), log)
        self.assertEqual(self.tries()[6], 1)        # (waits a week again)

    def test_a_late_refusal_keeps_the_pull_requests_already_read(self):
        for number in range(1, 6):
            self.pull(number, f"proofs/P{number}.lean")
        git(self.hub, "update-ref", "refs/pull/2/merge", "refs/pull/1/merge")
        self.change_main(pace="2\n")
        self.census()
        code, _, log = self.run_round()
        self.assertEqual((code, self.numbers()), (0, [1, 3]), log)
        merges = [place for place, read in enumerate(self.reads, 1) if "--depth 2" in read]
        self.assertEqual(len(merges), 2)
        # the second merge fetch, then the contents of its files (the REST API gives none), refused to the end
        for first in (merges[1], merges[1] + 1):
            with self.subTest(first=first):
                (self.out / "tried.tsv").write_text("")
                (self.out / "round-at").write_text("0\n")
                (self.out / "round-next").unlink(missing_ok=True)
                code, output, log = self.run_round(refuse=" ".join(map(str, range(first, 60))), SPARE="0")
                self.assertEqual((code, output["count"], self.numbers()), (0, "1", [1]), log)
                self.assertEqual(self.tries(), {1: 1, 2: 1})        # (3 was not read: no try, and the next in line)
                self.assertEqual((self.out / "round-next").read_text(), "3\n")
                self.assertIn("The round stops at 1 of 2 pull requests", self.summary)
                self.assertLessEqual(sum(self.slept), 720)
        (self.out / "round-at").write_text("0\n")
        code, _, log = self.run_round()
        self.assertEqual((code, self.numbers()), (0, [3, 4]), log)
        (self.out / "round-at").write_text("0\n")
        (self.out / "tried.tsv").write_text("")
        (self.out / "round-next").unlink(missing_ok=True)
        output = self.run_round(refuse=" ".join(map(str, range(merges[1], 60))), SPARE="0")[1]
        self.assertEqual(self.numbers(), [1])
        self.unpack(output)     # the jobs' checkout is whole after a stopped round

    def test_incomplete_census_never_makes_a_round_or_changes_history(self):
        self.pull(1, "proofs/P1.lean")
        for name, value in (("prev-ok", None), ("artifacts-ok", None), ("checkpoint-ok", None),
                            ("rejections-ok", None), ("reviewed.tsv", None), ("reviewed.tsv", "1\tbad\n"),
                            ("reviewed.tsv", "1\t" + "a" * 40), ("rejection-gaps.tsv", ""),
                            ("rej-partial.tsv", ""), ("tried.tsv", "partial"), ("round-at", ""),
                            ("memory.tsv", None), ("memory.tsv", "1\tbad\n")):
            with self.subTest(name=name, value=value):
                shutil.rmtree(self.out)
                self.out.mkdir()
                self.census()
                if value is None:
                    (self.out / name).unlink()
                else:
                    (self.out / name).write_text(value)
                before = {p.name: p.read_bytes() for p in self.out.iterdir()}
                code, output, log = self.run_round()
                self.assertEqual((code, output), (1, {}), log)
                self.assertEqual(self.reads, [])
                self.assertEqual(before, {p.name: p.read_bytes() for p in self.out.iterdir()})

    def test_changed_existing_and_already_proved_inputs_defer_despite_clock_skew(self):
        for name in ("statements/Base.b.lean", "reductions/Deep.a.R1.lean",
                     "proofs/Deep.a.lean", "data/twins.json", "tools/lint.py",
                     "content/physics/problems/Deep.a.json", "data/catalog.json"):
            with self.subTest(name=name):
                read = git(self.hub, "rev-parse", "main")
                self.put(name, "changed\n")
                git(self.hub, "add", "-A")
                git(self.hub, "commit", "-qm", "changed input", GIT_COMMITTER_DATE="2000-01-01T00:00:00Z")
                current = git(self.hub, "rev-parse", "main")
                self.pull(1, "proofs/Deep.a.R1.H1.lean")
                git(self.hub, "update-ref", "refs/heads/main", read)
                shutil.rmtree(self.out)
                self.out.mkdir()
                self.census()
                code, output, log = self.run_round(main_after=current)
                self.assertEqual((code, output["count"]), (0, "0"), log)
                self.assertIn("checker inputs differ", (self.out / "deferred.tsv").read_text())
                git(self.hub, "update-ref", "refs/heads/main", read)
                git(self.hub, "reset", "-q", "--hard", "main")

    def test_unrelated_base_change_does_not_defer(self):
        read = git(self.hub, "rev-parse", "main")
        for name in ("README.md", "proofs/Unrelated.lean", "proofs/Done.p.lean", "statements/Unrelated.lean",
                     "reductions/Unrelated.R1.lean", "tools/unrelated.py", "content/proposals/Unrelated.json",
                     "content/physics/problems/Unrelated.json"):
            self.put(name, "unrelated change\n")
        git(self.hub, "add", "-A")
        git(self.hub, "commit", "-qm", "docs")
        current = git(self.hub, "rev-parse", "main")
        self.pull(1, "proofs/P1.lean")
        git(self.hub, "update-ref", "refs/heads/main", read)
        self.census()
        code, output, log = self.run_round(main_after=current)
        self.assertEqual((code, output["count"]), (0, "1"), log)

    def changed_main_round(self, changes, submissions):
        """Advance main after checkout and before the ref listing, without network or timestamp comparisons."""
        read = git(self.hub, "rev-parse", "main")
        for name, text in changes.items():
            if text is None:
                (self.hub / name).unlink()
            else:
                self.put(name, text)
        git(self.hub, "add", "-A")
        git(self.hub, "commit", "-qm", "main advanced")
        current = git(self.hub, "rev-parse", "main")
        for number, submission in enumerate(submissions, 1):
            self.pull(number, *submission)
        git(self.hub, "update-ref", "refs/heads/main", read)
        git(self.hub, "reset", "-q", "--hard", "main")
        shutil.rmtree(self.out)
        self.out.mkdir()
        self.census()
        try:
            return self.run_round(main_after=current)
        finally:
            git(self.hub, "update-ref", "refs/heads/main", read)
            git(self.hub, "reset", "-q", "--hard", "main")

    def test_old_merge_refs_are_checked_against_newer_census_inputs(self):
        self.pull(1, "proofs/P1.lean")
        self.put("data/extra.json", '{}\n')
        tool = self.hub / "tools/proof_checkout.py"
        tool.write_text(tool.read_text() + "\n# a checker change already read by the census\n")
        git(self.hub, "add", "-A")
        git(self.hub, "commit", "-qm", "inputs landed before census")
        self.census()
        code, _, log = self.run_round()
        self.assertEqual((code, self.numbers()), (0, [1]), log)
        self.assertEqual(len(self.diffs), 1)
        self.assertFalse(any("--depth 1" in read for read in self.reads))

    def test_global_input_change_stops_backfill(self):
        self.change_main(pace="2\n")
        code, output, log = self.changed_main_round({"data/extra.json": '{}\n'},
                                                  [(f"proofs/P{n}.lean",) for n in range(1, 9)])
        self.assertEqual((code, output["count"]), (0, "0"), log)
        self.assertEqual(sum("--depth 2" in read for read in self.reads), 1)
        self.assertEqual(self.tries(), {1: 1, 2: 1})

    def test_same_name_proof_blob_change_defers(self):
        code, output, log = self.changed_main_round(
            {"proofs/Done.p.lean": "theorem OMA.solution : P := trivial\n"}, [("proofs/Done.p.lean",)])
        self.assertEqual((code, output["count"]), (0, "0"), log)
        self.assertIn("checker inputs differ", (self.out / "deferred.tsv").read_text())

    def test_statement_submission_own_blob_change_defers(self):
        code, output, log = self.changed_main_round(
            {"statements/Other.lean": "changed statement\n"}, [("statements/Other.lean",)])
        self.assertEqual((code, output["count"]), (0, "0"), log)
        self.assertIn("checker inputs differ", (self.out / "deferred.tsv").read_text())

    def test_prerequisite_removal_defers(self):
        code, output, log = self.changed_main_round(
            {"reductions/Deep.a.R1.lean": None}, [("proofs/Deep.a.R1.H1.lean",)])
        self.assertEqual((code, output["count"]), (0, "0"), log)
        self.assertIn("checker inputs differ", (self.out / "deferred.tsv").read_text())

    def test_added_or_removed_import_defers(self):
        for name, text, submission in (
            ("statements/New.module.lean", "new module\n",
             "import OMAStatements.S_New_module\n"),
            ("statements/Base.b.lean", None, "import OMAStatements.S_Deep_a\n"),
        ):
            with self.subTest(name=name):
                code, output, log = self.changed_main_round({name: text}, [("statements/Import.lean", submission)])
                self.assertEqual((code, output["count"]), (0, "0"), log)
                self.assertIn("checker inputs differ", (self.out / "deferred.tsv").read_text())

    def test_twin_and_ancestor_twin_proofs_defer_only_their_dependents(self):
        self.put("data/twins.json", json.dumps({"pairs": [["Deep.a", "Twin.a"]]}))
        git(self.hub, "add", "-A")
        git(self.hub, "commit", "-qm", "twins")
        code, _, log = self.changed_main_round({"proofs/Twin.a.lean": "proof\n"}, [
            ("proofs/Deep.a.lean",), ("proofs/Deep.a.R1.H1.lean",),
            ("reductions/Deep.a.R1.H1.R2.lean",), ("proofs/Unrelated.lean",),
        ])
        self.assertEqual((code, self.numbers()), (0, [4]), log)
        deferred = (self.out / "deferred.tsv").read_text().splitlines()
        self.assertEqual([row.split("\t")[0] for row in deferred], ["1", "2", "3"])
        self.assertEqual(len(self.diffs), 1, self.diffs)

    def test_one_blob_diff_shared_across_backfill_chunks(self):
        self.change_main(pace="2\n")
        code, _, log = self.changed_main_round({"statements/Other.lean": "changed\n"}, [
            ("proofs/Other.lean",), ("proofs/P2.lean",), ("proofs/P3.lean",),
        ])
        self.assertEqual((code, self.numbers()), (0, [2, 3]), log)
        self.assertEqual(len(self.diffs), 1, self.diffs)
        self.assertIn(" --raw ", self.diffs[0])
        self.assertNotIn("--name-only", self.diffs[0])
        self.assertEqual(self.tries(), {1: 1, 2: 1, 3: 1})

    def test_all_checker_inputs_defer(self):
        for name in ("tools/lint.py", "tools/prooflen.py", "tools/proof_checkout.py", "tools/check.sh",
                     "tools/large_proofs.txt", "oma_stage.lean", "tools/oma_guard.lean", "nested/oma_audit.lean",
                     "data/new-input.json"):
            with self.subTest(name=name):
                code, output, log = self.changed_main_round({name: "changed\n"}, [("proofs/P1.lean",)])
                self.assertEqual((code, output["count"]), (0, "0"), log)
                self.assertIn("checker inputs differ", (self.out / "deferred.tsv").read_text())

    def test_fault_after_prepare_records_fault_for_every_submission_kind(self):
        names = ("proofs/P1.lean", "statements/P1.lean", "reductions/P1.R1.lean")
        for number, name in enumerate(names, 1):
            self.pull(number, name)
        self.census()
        code, output, log = self.run_round()
        self.assertEqual((code, output["count"]), (0, "3"), log)
        job = self.unpack(output)
        prefix = (ROOT / "tools/batch_check.sh").read_text().split('\ncase "$CMD" in')[0]
        script = prefix + '''
prepare "$BC/prepared" "$PR" "$MERGE"
[[ -s "$BC/prepared/file" && $(<"$BC/prepared/file") == "$FILE" ]] || exit 1
echo '{"verdict":"fault","reason":"out of memory after prepare"}' > "$BC/prepared/verdict.json"
for attempt in 1 2 3; do record "$BC/prepared" "$PR" "$MERGE" "$HEAD"; done
'''
        for _, number, head, merge, name in self.rows():
            with self.subTest(name=name):
                bc = self.t / "faults" / number
                result = subprocess.run(["bash", "-c", script], env={**ENV, "BC": str(bc), "WS": str(job),
                    "GIT_NO_LAZY_FETCH": "1", "BATCH_ROUND": "enabled", "FILE": name,
                    "PR": number, "MERGE": merge, "HEAD": head},
                    capture_output=True, text=True, timeout=20)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertEqual((bc / "done.tsv").read_text().split()[3], "fault")
                self.assertEqual(len((bc / "verdicts.jsonl").read_text().splitlines()), 1)

    def test_only_the_merged_files_a_check_reads(self):
        self.pull(1, "proofs/Deep.a.R1.H1.lean", "import OMAReductions.R_Deep_a_R1\nimport OMAStatements.S_Not_there\n")
        self.census()
        code, output, log = self.run_round()
        self.assertEqual((code, output["count"]), (0, "1"), log)
        self.assertEqual((self.work / ".git/round-files").read_text().split(),
                         ["reductions/Deep.a.R1.lean", "statements/Base.b.lean", "statements/Deep.a.lean"])
        self.assertEqual(len(self.reads), 4)                   # one more than usual: a module only another file names
        have = git(self.work, "cat-file", "--batch-check", "--batch-all-objects")
        self.assertNotIn(git(self.hub, "rev-parse", "main:reductions/Other.R1.lean"), have)
        job = self.unpack(output)
        self.assertEqual((job / "statements/Base.b.lean").read_text(), "-- b\n")
        self.assertFalse((job / "reductions/Other.R1.lean").exists())

    def tries(self):
        return {int(row.split()[0]): int(row.split()[2]) for row in (self.out / "tried.tsv").read_text().splitlines()}

    def limits(self, **values):
        path = self.hub / ".github/batch_round.py"
        for name, value in values.items():
            path.write_text(re.sub(rf"(?m)^{name} = [\d_]+", f"{name} = {value}", path.read_text()))
        for number in range(30):
            self.put(f"statements/M{number}.lean", f"-- {number}\n")
        git(self.hub, "add", "-A")
        git(self.hub, "commit", "-qm", "limits")

    def test_a_file_name_that_is_not_utf8_stops_nobody(self):
        odd = os.fsdecode(b"proofs/caf\xe9.lean")
        self.pull(1, odd)
        self.pull(2, "proofs/P2.lean")
        self.pull(3, [odd, "proofs/P3.lean"])
        self.census()
        code, output, log = self.run_round()
        self.assertEqual((code, output["count"]), (0, "3"), log)   # (1 and 3 get the check's own answer, a rejection)
        self.assertEqual([(int(r[1]), r[4]) for r in self.rows()], [(1, "-"), (2, "proofs/P2.lean"), (3, "-")])

    def test_a_pull_request_that_cannot_be_prepared_stops_nobody(self):
        for number in (1, 2, 3):
            self.pull(number, f"proofs/P{number}.lean")
        tool = self.hub / "tools/proof_checkout.py"
        tool.write_text(tool.read_text() + "\nreal = lint_prerequisites\ndef lint_prerequisites(name):\n"
                        "    if 'P1' in name: raise ValueError('caf\\udce9')\n    return real(name)\n")
        git(self.hub, "commit", "-qam", "a fault for one name")
        git(self.hub, "update-ref", "refs/pull/3/merge", "refs/pull/2/merge")   # GitHub has not made its new one yet
        self.census()
        code, output, log = self.run_round()
        self.assertEqual((code, output["count"], self.numbers()), (0, "1", [2]), log)
        self.assertEqual(self.tries(), {1: 1, 2: 1, 3: 1})     # so that each waits behind the untried ones next time
        self.assertIn("2 pull requests left out of this round:", self.summary)
        self.assertRegex(self.summary, r"#1: not prepared[^\n]*\n- #3: its merge commit is of another head|"
                                       r"#3: its merge commit is of another head\n- #1: not prepared")

    def test_non_blob_submission_is_deferred_before_sizing(self):
        self.pull(1, "proofs/Link.lean", mode="160000")
        self.pull(2, "proofs/P2.lean")
        self.census()
        code, _, log = self.run_round()
        self.assertEqual((code, self.numbers()), (0, [2]), log)
        self.assertIn("not a blob", (self.out / "deferred.tsv").read_text())

    def test_what_reached_main_after_it_was_read(self):
        """main is read before the refs: without this, the linter would ask for a statement that is merged, or not know
        the problem."""
        why = "checker inputs differ between the census snapshot and current main"
        for landed, names in (("statements/Fresh.x.lean", ["proofs/Fresh.x.lean", "reductions/Fresh.x.R1.lean"]),
                              ("reductions/Base.b.R7.lean", ["proofs/Base.b.R7.H1.lean"]),
                              ("content/proposals/Fresh.x.json", ["statements/Fresh.x.lean"]),
                              ("content/physics/problems/Fresh.x.json", ["statements/Fresh.x.lean"]),
                              ("data/catalog.json", ["statements/Fresh.x.lean"])):
            with self.subTest(landed=landed):
                shutil.rmtree(self.out)
                self.out.mkdir()
                self.pull(9, "proofs/None.y.lean")      # merged with the main that is read: checked
                self.put(landed, '{"problems": ["new"]}\n')
                git(self.hub, "add", "-A")
                read = git(self.hub, "rev-parse", "main")
                git(self.hub, "commit", "-qm", "landed")
                current = git(self.hub, "rev-parse", "main")
                for number, name in enumerate(names, 1):
                    self.pull(number, name)
                git(self.hub, "update-ref", "refs/heads/main", read)
                self.census()
                code, output, log = self.run_round(main_after=current)
                self.assertEqual((code, self.numbers() if output["count"] != "0" else []),
                                 (0, [] if landed.startswith("data/") else [9]), log)
                for number in range(1, len(names) + 1):
                    self.assertIn(f"#{number}: {why}", self.summary)
                    git(self.hub, "update-ref", "-d", f"refs/pull/{number}/head")
                    git(self.hub, "update-ref", "-d", f"refs/pull/{number}/merge")
                git(self.hub, "update-ref", "refs/heads/main", read)
                git(self.hub, "reset", "-q", "--hard", "main")

    def test_a_round_with_nothing_left_counts_its_tries(self):
        self.pull(1, "proofs/P1.lean")
        self.pull(2, "proofs/P2.lean")
        git(self.hub, "update-ref", "-d", "refs/pull/2/head")
        git(self.hub, "update-ref", "refs/pull/1/merge", "refs/pull/2/merge")
        self.census()
        code, output, log = self.run_round()
        self.assertEqual((code, output["count"], output["shards"], self.tries()), (0, "0", "[]", {1: 1}), log)

    def test_sizes_use_metadata_and_checker_limits(self):
        self.put("tools/large_proofs.txt", "P2 2048\nP3 2048\n")
        self.limits(ROUND_BYTES=2_500_000)
        for number, size in ((1, 1_900_001), (2, 1_500_000), (3, 1_200_000), (4, 10)):
            self.pull(number, f"proofs/P{number}.lean", "-" * (size - 5))
        self.pull(5, ["proofs/A.lean", "proofs/B.lean"], "-" * 2_000_000)
        self.census()
        code, output, log = self.run_round()
        self.assertEqual((code, self.numbers()), (0, [3, 4, 5]), log)
        self.assertIn("#1: its file has 1,900,001 bytes, more than the checker limit of 524,288", self.summary)
        self.assertIn("#2: the round's files have more than 2,500,000 bytes together", self.summary)
        self.assertEqual(self.tries(), {n: 1 for n in (1, 2, 3, 4, 5)})
        self.assertIn("1\t", (self.out / "deferred.tsv").read_text())
        self.assertEqual(sorted((self.t / "asked").read_text().splitlines()), [f"proofs/P{n}.lean" for n in range(1, 5)])
        have = git(self.work, "cat-file", "--batch-check", "--batch-all-objects")
        for number, name, there in ((1, "P1", False), (2, "P2", False), (3, "P3", True), (5, "A", False)):
            blob = git(self.hub, "rev-parse", f"refs/pull/{number}/head:proofs/{name}.lean")
            (self.assertIn if there else self.assertNotIn)(blob, have)
        (self.out / "round-at").write_text("0\n")
        (self.out / "tried.tsv").write_text("")
        code, output, log = self.run_round(no_api="1")
        self.assertEqual((code, output), (1, {}), log)
        self.assertEqual(self.tries(), {})

    def test_explicitly_permitted_large_proof_is_checked(self):
        name = "Erdos743.erdos_743.variants.almost_linear_degree"
        self.pull(1, f"proofs/{name}.lean", "-" * (2550 * 1024))
        self.pull(2, f"statements/{name}.lean", "-" * (2550 * 1024))
        self.census()
        code, output, log = self.run_round()
        self.assertEqual((code, self.numbers()), (0, [1]), log)
        self.assertIn("2\t", (self.out / "deferred.tsv").read_text())

    def test_one_file_cannot_ask_for_all_of_main(self):
        self.limits(OWN=10, ALL=15)
        self.pull(1, "proofs/P1.lean", " ".join(f"S_M{n}" for n in range(11)))
        self.pull(2, "proofs/P2.lean", " ".join(f"S_M{n}" for n in range(10)))
        self.pull(3, "proofs/P3.lean", " ".join(f"S_M{n}" for n in range(10, 19)))
        self.pull(4, "proofs/P4.lean", "S_M29")
        self.census()
        code, output, log = self.run_round()
        self.assertEqual((code, self.numbers()), (0, [3, 4]), log)   # 1: over its own limit; 2: the most of a round over its
        self.assertIn("#1: its checks would read more than 10 merged files", log)
        self.assertIn("#2: the round's checks would read more than 15 merged files, 10 of them for it", log)
        self.assertEqual(self.tries(), {n: 1 for n in (1, 2, 3, 4)})
        self.assertEqual(len((self.work / ".git/round-files").read_text().split()), 10)
        have = git(self.work, "cat-file", "--batch-check", "--batch-all-objects")
        self.assertNotIn(git(self.hub, "rev-parse", "main:statements/M5.lean"), have)   # never asked of GitHub

    def unpack(self, output):
        """The step that gives a job its checkout, with the remote gone. Returns the checkout."""
        self.hub.rename(self.t / "gone")
        job, temp = self.t / "job", self.t / "temp"
        job.mkdir()
        shutil.copytree(self.t / "source", temp / "bsource")
        env = {**ENV, "GIT_NO_LAZY_FETCH": "1", "RUNNER_TEMP": str(temp), "GITHUB_WORKSPACE": str(job),
               "COMMIT": output["commit"], "SHA256": output["sha256"]}
        script = self.step("Main and the round's pull requests, as the census read them")
        subprocess.run(["bash", "-e", "-c", script], cwd=job, env=env, check=True, stdout=subprocess.DEVNULL)
        return job

    def test_jobs_check_with_the_artifact_alone(self):
        self.pull(1, "proofs/New.q.lean")
        self.pull(2, "proofs/Done.p.lean", "theorem OMA.solution : P := by\n  exact proof_of_p_by_another_name\n")
        self.pull(3, ["proofs/A.lean", "proofs/B.lean"])
        self.pull(4, os.fsdecode(b"proofs/caf\xe9.lean"))
        self.census()
        code, output, log = self.run_round()
        self.assertEqual((code, output["count"]), (0, "4"), log)
        self.assertNotIn(b"secret-token", (self.t / "source/source.tar").read_bytes())
        job, bc = self.unpack(output), self.t / "bc"
        bc.mkdir()
        self.assertTrue((job / "tools/batch_check.sh").exists() and not (job / "proofs").exists())
        # The worker of the workflow, for all the jobs of this round in turn; the Lean check itself is a stub that
        # accepts, except that it faults the first time (a round takes such a pull request again itself).
        script = (ROOT / "tools/batch_check.sh").read_text().split('\ncase "$CMD" in')[0] + """
sandbox() { echo "$(<"$1/file")" >> "$BC/sandboxed"
  if (( $(wc -l < "$BC/sandboxed") == 1 )); then echo '{"verdict":"fault","reason":"checker produced no verdict"}' > "$1/verdict.json"
  else echo '{"verdict":"accepted","reason":"","problem":"New.q"}' > "$1/verdict.json"; fi; }
sleep() { command sleep 0.1; }
worker
"""
        (bc / "worker.sh").write_text(script)
        for shard in json.loads(output["shards"]):
            work = bc / str(shard)
            work.mkdir()
            shutil.copy(self.out / "recheck.tsv", work)
            subprocess.run(["bash", bc / "worker.sh", "worker"], check=True, stdout=subprocess.DEVNULL, timeout=60, env={
                **ENV, "GIT_NO_LAZY_FETCH": "1", "BC": str(work), "WS": str(job), "SHARD": str(shard), "SHARDS": "32", "LANES": "2", "BATCH_REMOTE": "1",
                "BATCH_DEADLINE": str(int(time.time()) + 50), "BATCH_ROUND": str(self.out / "round.tsv"),
                "GH_TOKEN": ""})
        verdicts = {}
        for file in bc.glob("*/verdicts.jsonl"):
            for row in map(json.loads, file.read_text().splitlines()):
                self.assertNotIn(row["pr"], verdicts)          # one verdict each
                verdicts[row["pr"]] = row
        self.assertEqual({n: v["verdict"] for n, v in verdicts.items()}, {1: "accepted", 2: "rejected", 3: "rejected",
                                                                             4: "rejected"})
        self.assertIn("already proved: proofs/Done.p.lean is on main", verdicts[2]["reason"])
        self.assertIn("must add exactly one file", verdicts[3]["reason"])
        self.assertEqual({n: v["head"] for n, v in verdicts.items()}, self.heads)

    def test_the_contents_come_from_the_rest_api_when_git_is_refused_twice(self):
        self.pull(1, "proofs/New.q.lean")
        blobs = self.t / "asked.blobs"
        for more, reads, asked in (({}, 4, True), ({"WRONG": "1"}, 5, True), ({"SPARE": "5000"}, 5, False), ({"SPARE": "?"}, 5, False)):
            with self.subTest(**more):
                blobs.write_text("")
                self.census()
                (self.out / "round-at").write_text("0\n")
                (self.out / "tried.tsv").write_text("")
                code, output, log = self.run_round(refuse="3 4", **more)     # (the listing, the merge commits, the contents)
                self.assertEqual((code, output.get("count"), len(self.reads)), (0, "1", reads), log)
                self.assertEqual(bool(blobs.read_text()), asked)
        blobs.write_text("")
        (self.out / "round-at").write_text("0\n")
        (self.out / "tried.tsv").write_text("")
        output = self.run_round(refuse="3 4")[1]
        job = self.unpack(output)                                               # everything a job needs, by its own id
        head = self.heads[1]
        text = git(job, "--no-lazy-fetch", "show", f"{head}:proofs/New.q.lean")
        self.assertIn("OMA.solution", text)

    def test_a_refused_description_is_asked_again(self):
        for number in range(1, 10):
            self.pull(number, f"proofs/P{number}.lean")
        self.census()
        code, output, log = self.run_round(ONCE="1")
        self.assertEqual((code, output["count"]), (0, "9"), log)
        self.assertEqual({*(self.t / "asked").read_text().split()}, {f"proofs/P{n}.lean" for n in range(1, 10)})

    def test_the_429_answers_are_counted(self):
        self.pull(1, "proofs/P1.lean")
        self.census()
        page, env = self.t / "page", {**ENV, "RUNNER_TEMP": str(self.t), "GITHUB_RUN_ID": "7", "OUT": str(self.out)}
        count = lambda: subprocess.run(["bash", "-e", "-c", self.step("Count the 429 answers")], check=True,
                                       env={**env, "GITHUB_STEP_SUMMARY": str(page)}, stderr=subprocess.DEVNULL)
        code, _, log = self.run_round(refuse="1 3", checkout_refuse="1", ONCE="1")
        count()
        self.assertEqual((code, (self.out / "met.tsv").read_text()), (0, "7\t3\t1\n"), log)
        self.assertEqual(page.read_text(), "- GitHub 429 answers in this census: Git 3, REST 1\n")
        (self.t / "met429").unlink()
        count()
        self.assertFalse((self.out / "met.tsv").exists())
        self.assertIn("in this census: unknown\n", page.read_text())

    def test_a_check_alone_does_not_start_late(self):
        """The first round's job has no time left for it: no verdict, handed on. The next one starts with it, alone."""
        script = (ROOT / "tools/batch_check.sh").read_text().split('\ncase "$CMD" in')[0] + """
sandbox() { echo "$(<"$1/file") $CHECK_MEM" >> "$BC/sandboxed"
  if [[ $(<"$1/file") == *Slow* && ${FAULTS:-} == 1 ]]; then command sleep 13; echo '{"verdict":"fault","reason":"checker produced no verdict: out of memory"}' > "$1/verdict.json"
  elif [[ $(<"$1/file") == *Slow* ]]; then echo '{"verdict":"rejected","reason":"timeout: over 30 minutes"}' > "$1/verdict.json"
  else echo '{"verdict":"accepted","reason":""}' > "$1/verdict.json"; fi; }
sleep() { command sleep 0.1; }
worker
"""
        self.pull(1, "proofs/Slow.lean")
        self.pull(2, "proofs/Quick.lean")
        self.pull(3, "proofs/Other.lean")
        self.census()
        self.limits(SHARDS=1)
        output = self.run_round()[1]
        job, now = self.unpack(output), int(time.time())
        (self.t / "worker.sh").write_text(script)

        def work(name, until, deadline=50, **more):
            bc = self.t / name
            bc.mkdir()
            shutil.copy(self.out / "recheck.tsv", bc)
            subprocess.run(["bash", self.t / "worker.sh", "worker"], check=True, stdout=subprocess.DEVNULL, timeout=80, env={
                **ENV, "GIT_NO_LAZY_FETCH": "1", "BC": str(bc), "WS": str(job), "SHARD": "0", "SHARDS": "32", "LANES": "2",
                "CHECK_MEM": "6G", "BATCH_DEADLINE": str(int(time.time()) + deadline), "BATCH_ALONE_UNTIL": str(int(time.time()) + until),
                "BATCH_ROUND": str(self.out / "round.tsv"), "GH_TOKEN": "", **more})
            lines = lambda file: file.read_text().splitlines() if file.exists() else []
            answers = {row["pr"]: row["verdict"] for row in map(json.loads, lines(bc / "verdicts.jsonl"))}
            return lines(bc / "sandboxed"), answers, [row.split("\t") for row in lines(bc / "pub/alone.tsv")], lines(bc / "done.tsv")

        ran, answers, handed, done = work("late", 0)
        self.assertEqual(sorted(ran), ["proofs/Other.lean 6G", "proofs/Quick.lean 6G", "proofs/Slow.lean 6G"])     # each once
        self.assertEqual(answers, {2: "accepted", 3: "accepted"})
        self.assertEqual([row[:2] for row in handed], [["1", self.heads[1]]])
        self.assertTrue(now <= int(handed[0][2]) <= time.time())
        self.assertFalse([row for row in done if row.startswith("1\t")])
        # in time: checked alone in the same round, as before
        ran, answers, handed, _ = work("early", 50)
        self.assertEqual((sorted(ran)[-2:], answers[1], handed), (["proofs/Slow.lean 13G", "proofs/Slow.lean 6G"], "rejected", []))
        # handed on: first and at once alone, with the memory of a check alone; then the others
        rows = [row + ["alone"] * (row[1] == "1") for row in self.rows()]
        (self.out / "round.tsv").write_text("".join("\t".join(row) + "\n" for row in rows))
        ran, answers, handed, _ = work("next", 50)
        self.assertEqual((ran[0], len(ran)), ("proofs/Slow.lean 13G", 3))
        self.assertEqual((answers, handed), ({1: "rejected", 2: "accepted", 3: "accepted"}, []))
        # no verdict from its first turn, and it is late again: not handed on a second time, nor checked on and on
        ran, answers, handed, done = work("again", 12, FAULTS="1")
        self.assertEqual([row for row in ran if "Slow" in row], ["proofs/Slow.lean 13G", "proofs/Slow.lean 6G"])
        self.assertEqual((answers, handed), ({2: "accepted", 3: "accepted"}, []))
        self.assertFalse([row for row in done if row.startswith("1\t")])

    def test_the_artifact_is_the_one_the_census_made(self):
        self.pull(1, "proofs/New.q.lean")
        self.census()
        output = self.run_round()[1]
        temp = self.t / "temp"
        shutil.copytree(self.t / "source", temp / "bsource")
        with open(temp / "bsource/source.tar", "ab") as tar:
            tar.write(b"x")
        done = subprocess.run(["bash", "-e", "-c", self.step("Main and the round's pull requests, as the census read them")],
                              cwd=self.t, capture_output=True, env={**ENV, "RUNNER_TEMP": str(temp), "GITHUB_WORKSPACE": str(self.t),
                                                                    "COMMIT": output["commit"], "SHA256": output["sha256"]})
        self.assertNotEqual(done.returncode, 0)

    def test_one_number_of_jobs(self):
        text = (ROOT / "tools/batch_check_yml.py").read_text()
        self.assertEqual(re.search(r"^SHARDS = (\d+)", text, re.M)[1],
                         re.search(r"^SHARDS = (\d+)", (ROOT / ".github/batch_round.py").read_text(), re.M)[1])
        workflow = (ROOT / ".github/workflows/batch-check.yml").read_text()
        self.assertNotIn("actions/checkout", workflow)


class Census(unittest.TestCase):
    """Run the actual census with every external read stubbed, including the Git checkpoint fallback."""
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.t = Path(self.temp.name)
        self.bin = self.t / "bin"
        self.bin.mkdir()
        self.out = self.t / "out"
        self.previous = {"done.tsv": "1\t" + "a" * 40 + "\t100\tproofs/P1.lean\n",
                         "verdicts.jsonl": "", "rej.tsv": "", "cursor": "2026-12-21T23:00:00Z\n"}
        self.env = {**ENV, "PATH": f"{self.bin}:{ENV['PATH']}", "FIXTURE": str(self.t), "REPO": "fixture/repo",
                    "OUT": str(self.out), "MAX_SHARDS": "1", "BATCH_CENSUS_STRICT": "1",
                    "CENSUS_RETRY_PAUSE": "0", "CENSUS_SPLIT_BUDGET": "-1", "GITHUB_WORKSPACE": str(self.t)}
        scripts = {
            "git": "#!/bin/bash\nexit 1\n",  # no real remote can be reached, even on checkpoint fallback
            "sleep": "#!/bin/bash\nexit 0\n",
            "date": '#!/bin/bash\nif [[ $* == "-u +%s" ]]; then echo 1797897600; else exec "'
                    + (shutil.which("gdate") or shutil.which("date")) + '" "$@"; fi\n',
            "gh": '''#!/usr/bin/env python3
import os, sys
from pathlib import Path
args = sys.argv[1:]
url = next(a for a in args if a.startswith(('repos/', 'search/')))
with (Path(os.environ['FIXTURE']) / 'api-reads').open('a') as log:
    print(url, file=log)
mode = os.environ.get('FAIL_READ', '')
if 'artifacts?name=bcensus' in url:
    if mode == 'prev-list': sys.exit(1)
    print('1\\t7')
elif 'artifacts?name=bv-' in url:
    if mode == 'shard': sys.exit(1)
    shard = url.split('name=bv-')[1].split('&')[0]
    if (Path(os.environ['FIXTURE']) / f'bv-{shard}.zip').exists(): print(f'5{shard}\\t7')
    if mode in ('expired', 'expired-after-page', 'page-limit'):
        expired = mode == 'expired' or (mode == 'expired-after-page' and not url.endswith('page=1'))
        for i in range(10): print(f'{100 + i}\\t8\\t{str(expired).lower()}')
elif url.endswith('/actions/runs/8'):
    pass  # an untrusted artifact cannot replace a trusted shard's history
elif url.endswith('/actions/runs/7'):
    if mode == 'trust': sys.exit(1)
    print('7')
elif url.endswith('/artifacts/1/zip'):
    if mode == 'prev-zip': sys.exit(1)
    sys.stdout.buffer.write((Path(os.environ['FIXTURE']) / 'prev.zip').read_bytes())
elif '/artifacts/5' in url:
    sys.stdout.buffer.write((Path(os.environ['FIXTURE']) / f"bv-{url.split('/artifacts/5')[1][0]}.zip").read_bytes())
elif url.endswith('/branches/merger-state'):
    if mode == 'checkpoint': sys.exit(1)
    print('b' * 40 + '\\t2026-12-21T23:59:00Z')
elif '/contents/done.list?' in url:
    if mode == 'partial-done':
        print('pr.2.' + 'c' * 40, end=''); sys.exit(0)
    print('fault.1.' + 'a' * 40)
    print('pr.2.' + 'c' * 40)
elif '/contents/queue.tsv?' in url:
    if mode == 'queue': sys.exit(1)
    if mode == 'partial-queue': print('truncated')
    sys.stdout.write(os.environ.get('BATCH_QUEUE', ''))
elif '/contents/flaghold.tsv?' in url:
    if mode == 'holds': sys.exit(1)
elif 'check-proof.yml/runs?' in url:
    if mode == 'rejections':
        print('check-proof #3\\t' + 'd' * 40 + '\\t2026-12-21T23:30:00Z\\tfailure')
        sys.exit(1)  # first page arrived, second page failed
    if 'status=failure' in url and 'created=2026-12-21T16:00:00Z..' in url:
        print('check-proof #4\\t' + 'e' * 40 + '\\t2026-12-21T16:05:00Z\\tfailure')
elif not url.startswith('search/'):
    raise AssertionError(url)
''',
        }
        for name, text in scripts.items():
            path = self.bin / name
            path.write_text(text)
            path.chmod(0o755)

    def run_census(self, fail=""):
        shutil.rmtree(self.out, ignore_errors=True)
        (self.t / "api-reads").write_text("")
        with zipfile.ZipFile(self.t / "prev.zip", "w") as archive:
            for name, value in self.previous.items():
                archive.writestr(name, value)
        return subprocess.run(["bash", str(ROOT / "tools/batch_census.sh")], env={**self.env, "FAIL_READ": fail},
                              capture_output=True, text=True, timeout=40)

    def test_complete_reads_emit_markers_and_recover_old_fault_marks(self):
        self.previous["verdicts.jsonl"] = json.dumps(
            {"pr": 1, "head": "a" * 40, "t": 100, "verdict": "fault"}) + "\n"
        result = self.run_census()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        for name in ("prev-ok", "artifacts-ok", "checkpoint-ok", "rejections-ok"):
            self.assertEqual((self.out / name).read_text(), "ok\n")
        self.assertIn("1\t" + "a" * 40 + "\t100\tfault\n", (self.out / "done.tsv").read_text())
        self.assertEqual((self.out / "reviewed.tsv").read_text(), "2\t" + "c" * 40 + "\n")

    def test_out_of_memory_is_kept_when_its_verdict_is_gone(self):
        a, b, c = "a" * 40, "b" * 40, "c" * 40
        memory = "checker produced no verdict: out of memory (over 13G)"
        self.previous["memory.tsv"] = f"1\t{a}\t1\t100\n5\t{c}\t2\t90\n"
        self.previous["verdicts.jsonl"] = "".join(json.dumps(dict(pr=pr, head=head, t=t, verdict=verdict, reason=reason)) + "\n"
            for pr, head, t, verdict, reason in (
                (1, a, 100, "fault", memory), (1, a, 200, "fault", memory), (1, a, 200, "fault", memory),   # one new, twice
                (2, b, 300, "fault", memory), (3, c, 300, "fault", "timeout: over 3400 s"), (4, c, 300, "rejected", memory),
                (6, c, 300, "fault", None)))
        kept = {f"1\t{a}\t2\t200", f"5\t{c}\t2\t90", f"2\t{b}\t1\t300"}
        result = self.run_census()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual({*(self.out / "memory.tsv").read_text().splitlines()}, kept)
        self.assertEqual((self.out / "verdicts.jsonl").read_text(), "")     # (over three hours old)
        self.previous.update({"memory.tsv": (self.out / "memory.tsv").read_text(), "verdicts.jsonl": ""})
        self.assertEqual(self.run_census().returncode, 0)
        self.assertEqual({*(self.out / "memory.tsv").read_text().splitlines()}, kept)
        choose = runpy.run_path(str(ROOT / ".github/batch_round.py"))["choose"]
        self.assertEqual(choose(self.out, {("1", a), ("2", b), ("2", a)}, {("2", b): 0}, {}, "", 400), [("2", a)])

    def test_what_a_job_handed_on_is_kept_for_a_week(self):
        a, now = "a" * 40, 1797897600
        self.previous["alone.tsv"] = (f"3\t{a}\t{now - 100}\n2\t{a}\t{now - 300}\n3\t{a}\t{now - 200}\n3\t{a}\t{now - 100}\n"
                                      f"4\t{a}\t{now - 700000}\n5\tshort\t{now}\n6\t{a}\n")
        self.assertEqual(self.run_census().returncode, 0)
        kept = [f"2\t{a}\t{now - 300}", f"3\t{a}\t{now - 200}", f"3\t{a}\t{now - 100}"]
        self.assertEqual((self.out / "alone.tsv").read_text().splitlines(), kept)
        del self.previous["alone.tsv"]                       # (a census of before)
        self.assertEqual(self.run_census().returncode, 0)
        self.assertEqual((self.out / "alone.tsv").read_text(), "")

    def test_the_page_says_what_the_last_round_met_and_gave(self):
        a, since, page = "a" * 40, 1797890000, self.t / "page"
        self.env.update(MAX_SHARDS="3", GITHUB_STEP_SUMMARY=str(page), RUNNER_TEMP=str(self.t))
        verdict = lambda pr, t, word="accepted": json.dumps(dict(pr=pr, head=a, t=t, verdict=word)) + "\n"

        def job(number, **files):
            with zipfile.ZipFile(self.t / f"bv-{number}.zip", "w") as archive:
                for name, text in {"done.tsv": "", "verdicts.jsonl": "", "killed": "", "met.tsv": "9\t0\t0\n", **files}.items():
                    archive.writestr(name, text)

        def last():
            page.write_text("")
            result = self.run_census()
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            return page.read_text().split("jobs): ")[-1]
        self.assertIn("(run unknown, 0 pull requests, 0 jobs)", last() and page.read_text())        # (a census of before)
        self.assertEqual(page.read_text().count("unknown ("), 5)
        self.previous.update({"tried.tsv": "", "round-at": f"{since}\n", "met.tsv": "9\t4\t2\n", "round.tsv": "".join(
            f"{n % 3}\t{n}\t{a}\t{a}\tproofs/P{n}.lean\n" for n in range(6))})
        # Published again from before, a fault, one twice, one of another job: no verdict of this job in this round.
        full = {"verdicts.jsonl": verdict(3, since - 5) + verdict(3, since + 5, "fault") + verdict(3, since + 9, "rejected")
                + verdict(3, since + 10) + verdict(77, since + 9), "killed": "6G\n13G\n", "alone.tsv": f"3\t{a}\t{since + 9}\n", "ended": ""}
        job(0, **full)
        job(1, **{"met.tsv": "9\t1\t0\n", "verdicts.jsonl": verdict(4, since + 5), "ended": ""})
        job(2, ended="")
        self.assertEqual(last(), "GitHub 429 answers: Git 5, REST 2; checks killed for memory: 2; "
                                 "checks handed to the next round: 1; verdicts given: 2\n")
        # Job 1 is lost after an upload; then job 2 before its first one: its newest artifact is an older round's.
        job(1, **{"met.tsv": "9\t1\t0\n", "verdicts.jsonl": verdict(4, since + 5)})
        lost = "1 of 3 jobs did not report)"
        self.assertEqual(last(), f"GitHub 429 answers: Git 5, REST 2; checks killed for memory: unknown (at least 2, {lost}; "
                                 f"checks handed to the next round: unknown (at least 1, {lost}; verdicts given: unknown (at least 2, {lost}\n")
        job(1, ended="")
        job(2, **{**full, "met.tsv": "8\t0\t0\n"})
        self.assertIn("Git unknown (at least 4, 1 of 4 jobs did not report), REST unknown (at least 2, 1 of 4", last())
        self.assertIn(f"verdicts given: unknown (at least 1, {lost}\n", page.read_text())

    def check_fault_receipt(self, mark, age, *, queued=False, other_head=False, strict="1"):
        head, when = "a" * 40, int(time.time())
        fault_head = "d" * 40 if other_head else head
        answer = {"pr": 1, "head": head, "t": when,
                  "verdict": "rejected" if mark == "failed" else "accepted"}
        self.previous["done.tsv"] = f"1\t{head}\t{when}\t{mark}\n"
        self.previous["tried.tsv"] = f"1\t{head}\t1\t{when - 10}\n"
        self.previous["round-at"] = f"{when - 10}\n"
        self.previous["verdicts.jsonl"] = json.dumps(answer) + "\n"
        if age is not None:
            self.previous["verdicts.jsonl"] += json.dumps(
                {"pr": 1, "head": fault_head, "t": when + age, "verdict": "fault"}) + "\n"
        self.env["BATCH_CENSUS_STRICT"] = strict
        self.env["BATCH_QUEUE"] = (f"b1-{head[:12]}\t{head}\t3\t"
            f"https://github.com/fixture/repo/actions/runs/7\t2026-12-21T23:59:00Z\t"
            f"{'failure' if mark == 'failed' else 'success'}\tbatch #1\tbatch\n") if queued else ""
        result = self.run_census()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        retry = strict == "1" and age is not None and age >= 0 and not other_head
        row = next(row for row in (self.out / "done.tsv").read_text().splitlines()
                   if row.startswith(f"1\t{head}\t"))
        self.assertEqual(row, f"1\t{head}\t{when}\t{'fault' if retry else mark}")
        self.assertNotIn(f"1\t{head}\t", (self.out / "recheck.tsv").read_text())
        choose = runpy.run_path(str(ROOT / ".github/batch_round.py"))["choose"]
        self.assertEqual(choose(self.out, {("1", head)}, {}, {}, "", when),
                         [("1", head)] if retry else [])
        if not retry:
            verdicts = [json.loads(row) for row in (self.out / "verdicts.jsonl").read_text().splitlines()]
            self.assertEqual([v for v in verdicts if v["head"] == head], [answer])

    def test_historical_fault_receipts_preserve_newer_completed_answers(self):
        for mark in ("proofs/P1.lean", "failed"):
            for queued in (False, True):
                with self.subTest(mark=mark, queued=queued):
                    self.check_fault_receipt(mark, -1, queued=queued)
            for age, other_head in ((None, False), (1, True)):
                with self.subTest(mark=mark, age=age, other_head=other_head):
                    self.check_fault_receipt(mark, age, other_head=other_head)

    def test_latest_fault_receipts_retry_only_in_strict_mode(self):
        for mark in ("proofs/P1.lean", "failed"):
            for age, strict in ((0, "1"), (1, "1"), (1, "0")):
                with self.subTest(mark=mark, age=age, strict=strict):
                    self.check_fault_receipt(mark, age, strict=strict)

    def test_failed_or_partial_reads_cannot_authorize_a_round(self):
        for fail, marker in (("prev-list", "prev-ok"), ("prev-zip", "prev-ok"), ("trust", "prev-ok"),
                             ("shard", "artifacts-ok"), ("checkpoint", "checkpoint-ok"),
                             ("queue", "checkpoint-ok"), ("partial-done", "checkpoint-ok"),
                             ("partial-queue", "checkpoint-ok"), ("holds", "checkpoint-ok"),
                             ("rejections", "rejections-ok")):
            with self.subTest(fail=fail):
                result = self.run_census(fail)
                self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertFalse((self.out / marker).exists())

    def test_legacy_rejection_gap_recovers_before_strict_publication(self):
        self.previous["rej-partial.tsv"] = "3\t" + "d" * 40 + "\t2026-12-21T15:00:00Z\n"
        del self.previous["rej.tsv"]
        self.previous["rejection-gaps.tsv"] = "failure\t1797868800\t1797869700\n"
        for fail in ("rejections", ""):
            with self.subTest(fail=fail):
                result = self.run_census(fail)
                if fail:
                    self.assertNotEqual(result.returncode, 0)
                    self.assertFalse((self.out / "rejections-ok").exists())
                    self.assertTrue((self.out / "rejection-gaps.tsv").exists())
                else:
                    self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                    self.assertEqual((self.out / "prev-ok").read_text(), "ok\n")
                    self.assertEqual((self.out / "rejections-ok").read_text(), "ok\n")
                    self.assertFalse((self.out / "rejection-gaps.tsv").exists())
                    self.assertIn("3\t" + "d" * 40, (self.out / "rej.tsv").read_text())
                    self.assertIn("4\t" + "e" * 40, (self.out / "rej.tsv").read_text())

    def test_hold_read_requires_successful_git_fallback_in_strict_mode(self):
        for available in (False, True):
            with self.subTest(available=available):
                (self.bin / "git").write_text(f'''#!/bin/bash
case "$*" in
  'init '*|*' fetch '*) exit 0 ;;
  *' rev-parse '*) echo {'b' * 40} ;;
  *' cat-file blob '*':done.list') echo pr.2.{'c' * 40} ;;
  *' cat-file blob '*':queue.tsv') exit 0 ;;
  *' cat-file blob '*':flaghold.tsv') exit {0 if available else 1} ;;
  *' show '*) echo 1797897540 ;;
  *) exit 1 ;;
esac
''')
                result = self.run_census("holds")
                self.assertEqual(result.returncode == 0, available, result.stdout + result.stderr)
                self.assertEqual((self.out / "checkpoint-ok").exists(), available)

    def hold_fixture(self):
        head = "d" * 40
        self.previous["done.tsv"] += f"3\t{head}\t1797870000\tproofs/P3.lean\n"
        hold = f"3.{head}\tP3\tv1 3 {head} P3 {'e' * 40} - - 1797897000\n"
        gh = self.bin / "gh"
        gh.write_text(gh.read_text().replace("if mode == 'holds': sys.exit(1)",
            "if mode == 'holds': sys.exit(1)\n    "
            "sys.stdout.write((Path(os.environ['FIXTURE']) / 'holds').read_text())"))
        # All checkpoint downloads succeed; failure is in validating those holds against trusted main.
        (self.bin / "git").write_text('''#!/usr/bin/env python3
import os, sys
mode = os.environ.get('HOLD_FAILURE', '')
if 'rev-parse' in sys.argv: print('f' * 40)
elif 'ls-tree' in sys.argv: pass
elif 'show' in sys.argv:
    if mode == 'read': sys.exit(1)
    print('{"flagged": []}' if mode == 'flags' else '{"flagged": {"P3": {}}}')
else: sys.exit(1)
''')
        return head, hold

    def test_fault_receipts_respect_newer_flagged_holds(self):
        head, hold = self.hold_fixture()
        when, stamp = 1797870000, 1797897000
        self.assertLess(when, time.time() - 6 * 3600)
        (self.t / "holds").write_text(hold)
        gh = self.bin / "gh"
        gh.write_text(gh.read_text().replace("print('fault.1.' + 'a' * 40)",
                                            "print('fault.3.' + 'd' * 40)"))
        selector = runpy.run_path(str(ROOT / ".github/batch_round.py"))
        for strict in ("1", "0"):
            self.env["BATCH_CENSUS_STRICT"] = strict
            for fault in (None, when - 1, stamp - 1, stamp, stamp + 1):
                with self.subTest(strict=strict, fault=fault):
                    self.previous = {
                        "done.tsv": f"3\t{head}\t{when}\tproofs/P3.lean\n",
                        "verdicts.jsonl": (json.dumps({"pr": 3, "head": head, "t": fault,
                                                     "verdict": "fault"}) + "\n") if fault is not None else "",
                        "rej.tsv": "", "cursor": "2026-12-21T23:00:00Z\n",
                        "tried.tsv": f"3\t{head}\t1\t{when - 10}\n", "round-at": f"{when - 10}\n",
                    }
                    result = self.run_census()
                    self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                    selector["complete_census"](self.out)
                    current = fault is not None and fault >= stamp
                    retry = strict == "0" or current
                    mark = "fault" if strict == "1" and current else "proofs/P3.lean"
                    self.assertEqual((self.out / "done.tsv").read_text(), f"3\t{head}\t{when}\t{mark}\n")
                    self.assertEqual((self.out / "recheck.tsv").read_text(),
                                     f"3\t{head}\t{when}\n" if retry else "")
                    self.assertEqual(selector["choose"](self.out, {("3", head)}, {}, {}, "", int(time.time())),
                                     [("3", head)] if retry else [])
                    if not retry:
                        # Fault evidence ages out; its undated marker must stay harmless next time too.
                        self.previous = {path.name: path.read_text() for path in self.out.iterdir() if path.is_file()}
                        again = self.run_census()
                        self.assertEqual(again.returncode, 0, again.stdout + again.stderr)
                        selector["complete_census"](self.out)
                        self.assertEqual((self.out / "done.tsv").read_text(), f"3\t{head}\t{when}\t{mark}\n")
                        self.assertEqual((self.out / "recheck.tsv").read_text(), "")
                        self.assertEqual(selector["choose"](self.out, {("3", head)}, {}, {}, "", int(time.time())), [])

    def test_fault_receipts_respect_newer_queued_revisions(self):
        head, when = "a" * 40, 1797897000
        choose = runpy.run_path(str(ROOT / ".github/batch_round.py"))["choose"]
        for mark in ("proofs/P1.lean", "failed"):
            for updated, queue_head in (("2026-12-21T23:59:00Z", head),
                                       ("2026-12-21T23:50:00Z", head),
                                       ("2026-12-21T23:59:00Z", "d" * 40)):
                with self.subTest(mark=mark, updated=updated, queue_head=queue_head):
                    self.previous["done.tsv"] = f"1\t{head}\t{when}\t{mark}\n"
                    self.previous["verdicts.jsonl"] = json.dumps(
                        {"pr": 1, "head": head, "t": when + 1, "verdict": "fault"}) + "\n"
                    self.previous["tried.tsv"] = f"1\t{head}\t1\t{when - 10}\n"
                    self.previous["round-at"] = f"{when - 10}\n"
                    self.env["BATCH_QUEUE"] = (f"b1-{queue_head[:12]}\t{queue_head}\t3\t"
                        f"https://github.com/fixture/repo/actions/runs/7\t{updated}\tsuccess\tbatch #1\tbatch\n")
                    result = self.run_census()
                    self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                    retry = updated.endswith("23:50:00Z") or queue_head != head
                    self.assertEqual((self.out / "done.tsv").read_text(),
                                     f"1\t{head}\t{when}\t{'fault' if retry else mark}\n")
                    self.assertEqual(choose(self.out, {("1", head)}, {}, {}, "", int(time.time())),
                                     [("1", head)] if retry else [])

    def check_successive_hold_censuses(self, head):
        saved = None
        for _ in range(2):
            result = self.run_census()
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            for marker in ("prev-ok", "artifacts-ok", "checkpoint-ok", "rejections-ok"):
                self.assertEqual((self.out / marker).read_text(), "ok\n")
            row = next(row.split("\t") for row in (self.out / "done.tsv").read_text().splitlines()
                       if row.startswith(f"3\t{head}\t"))
            self.assertGreater(int(row[2]), 1797897540)  # observation follows the merger checkpoint
            self.assertNotIn(f"3\t{head}\t", (self.out / "recheck.tsv").read_text())
            if saved is not None:
                self.assertEqual(row, saved)  # observing the hold again never resets its wait
            saved = row
            self.previous = {path.name: path.read_text() for path in self.out.iterdir() if path.is_file()}
        return saved

    def test_first_observed_green_hold_survives_two_strict_censuses(self):
        head, hold = self.hold_fixture()
        self.previous["done.tsv"] = ""
        (self.t / "holds").write_text(hold)
        gh = self.bin / "gh"
        gh.write_text(gh.read_text().replace("elif 'check-proof.yml/runs?' in url:",
            "elif 'check-proof.yml/runs?' in url:\n"
            "    if 'status=success' in url:\n"
            f"        print('check-proof #3\\t{head}\\t2026-12-21T23:30:00Z\\tsuccess')"))
        self.assertEqual(self.check_successive_hold_censuses(head)[3], "green")

    def test_fresh_batch_hold_survives_two_strict_censuses(self):
        head, hold = self.hold_fixture()
        self.previous["done.tsv"] = f"3\t{head}\t{int(time.time())}\tproofs/P3.lean\n"
        (self.t / "holds").write_text(hold)
        self.assertEqual(self.check_successive_hold_censuses(head)[3], "proofs/P3.lean")

    def test_context_free_hold_survives_two_strict_censuses(self):
        head, _ = self.hold_fixture()
        self.previous["done.tsv"] = f"3\t{head}\t{int(time.time())}\tproofs/P3.lean\n"
        (self.t / "holds").write_text(f"3.{head}\tP3\t\n")
        self.assertEqual(self.check_successive_hold_censuses(head)[3], "proofs/P3.lean")

    def test_hold_verification_fails_closed_only_in_strict_mode(self):
        head, hold = self.hold_fixture()
        done = self.previous["done.tsv"]
        for strict in ("0", "1"):
            self.env["BATCH_CENSUS_STRICT"] = strict
            for failure in ("", "read", "flags", "row", "context-free-truncated", "context-free-duplicate",
                            "duplicate", "time", "zero-stamp", "zero-observation", "success"):
                with self.subTest(strict=strict, failure=failure):
                    self.env["HOLD_FAILURE"] = failure
                    self.previous["done.tsv"] = done.replace("proofs/P3.lean", "green") if failure == "success" else done
                    if failure == "zero-observation":
                        self.previous["done.tsv"] = done.replace("1797870000", "0")
                    self.previous["rej.tsv"] = f"3\t{head}\tnot-a-date\tgreen\n" if failure == "success" else ""
                    (self.t / "holds").write_text("truncated\n" if failure == "row" else
                                                 f"3.{head}\tP3\t" if failure == "context-free-truncated" else
                                                 f"3.{head}\tP3\t\n" * 2 if failure == "context-free-duplicate" else
                                                 hold.replace("1797897000", "9999999999") if failure == "time" else
                                                 hold.replace("1797897000", "0000000000") if failure == "zero-stamp" else
                                                 hold * (2 if failure == "duplicate" else 1))
                    result = self.run_census()
                    failed = strict == "1" and bool(failure)
                    self.assertEqual(result.returncode != 0, failed, result.stdout + result.stderr)
                    self.assertEqual((self.out / "checkpoint-ok").exists(), not failed)
                    if not failed:
                        self.assertEqual(f"3\t{head}\t" in (self.out / "recheck.tsv").read_text(), bool(failure))

    def test_round_scan_progress_survives_the_next_census(self):
        self.previous.update({"tried.tsv": "", "round-at": "0\n", "round-next": "7\n"})
        result = self.run_census()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual((self.out / "round-next").read_text(), "7\n")

    def test_retired_shards_stop_at_expired_pages(self):
        for mode, pages in (("expired", 1), ("expired-after-page", 2)):
            with self.subTest(mode=mode):
                result = self.run_census(mode)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertEqual((self.out / "artifacts-ok").read_text(), "ok\n")
                reads = (self.t / "api-reads").read_text().splitlines()
                self.assertEqual(sum('artifacts?name=bv-' in url for url in reads), pages)
                self.assertFalse(any('/artifacts/10' in url for url in reads))

    def test_artifact_page_limit_fails_closed_when_live_history_is_unresolved(self):
        result = self.run_census("page-limit")
        self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertFalse((self.out / "artifacts-ok").exists())
        reads = (self.t / "api-reads").read_text().splitlines()
        self.assertEqual(sum('artifacts?name=bv-' in url for url in reads), 3)

    def test_partial_previous_artifact_is_not_replaced_with_empty_history(self):
        self.previous["tried.tsv"] = "1\t" + "a" * 40 + "\t3\t100\n"
        # round-at is missing: this is not a pre-round census.
        result = self.run_census()
        self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertFalse((self.out / "prev-ok").exists())


if __name__ == "__main__":
    unittest.main()
