#!/usr/bin/env python3
"""A batch-check run reads this repository in its census job only (.github/batch_round.py): which pull requests a round
takes and in which order, the pause when GitHub answers 429, and that a job checks them with nothing but the artifact.
Real Git repositories; `git` on PATH is a stub that counts the reads of the remote and refuses some with a 429.
Run: python3 tests/test_batch_round.py"""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
import unittest

ROOT = Path(__file__).resolve().parents[1]
GIT = shutil.which("git")
STUB = f"""#!/bin/bash
# counts the reads of the remote, and refuses the ones listed in $REFUSE (1 2 ...)
for word in "$@"; do case $word in fetch|ls-remote) read=1; break ;; esac; done
if [[ -n ${{read:-}} ]]; then
  echo "$*" >> "$READS"
  n=$(wc -l < "$READS")
  if [[ " $REFUSE " == *" $n "* || $REFUSE == all ]]; then
    echo "fatal: unable to access 'https://github.com/o/r/': The requested URL returned error: 429" >&2; exit 128
  fi
fi
exec {GIT} "$@"
"""
GH = f"""#!/bin/bash
# GitHub's description of a file: repos/hub/contents/<path>?ref=<commit>
[[ ${{NO_API:-}} != 1 ]] || {{ echo "gh: API rate limit exceeded (HTTP 403)" >&2; exit 1; }}
file=${{2#repos/hub/contents/}} commit=${{2#*?ref=}}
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
        for name in ("tools/batch_routes.py", "tools/batch_check.sh", "tools/prooflen.py", "tools/proof_checkout.py",
                     ".github/batch_round.py"):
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

    def pull(self, number, name, text="theorem OMA.solution : Q := trivial\n", merge=True):
        """Opens (or updates) a pull request as GitHub keeps it: refs/pull/<n>/head and refs/pull/<n>/merge."""
        git(self.hub, "checkout", "-q", "--detach", "main")
        for one in [name] if isinstance(name, str) else name:
            self.put(one, f"-- {number}\n{text}")
        git(self.hub, "add", "-A")
        git(self.hub, "commit", "-qm", f"pr {number}")
        head = self.heads[number] = git(self.hub, "rev-parse", "HEAD")
        git(self.hub, "update-ref", f"refs/pull/{number}/head", head)
        git(self.hub, "checkout", "-q", "--detach", "main")
        if merge:
            git(self.hub, "merge", "-q", "--no-ff", "--no-edit", head)
            git(self.hub, "update-ref", f"refs/pull/{number}/merge", "HEAD")
        git(self.hub, "checkout", "-q", "main")
        return head

    def census(self, **files):
        for name in ("done", "rej", "reviewed", "recheck", "green-queue"):
            rows = files.get(name.replace("-", "_"), ())
            (self.out / f"{name}.tsv").write_text("".join("\t".join(map(str, row)) + "\n" for row in rows))

    def step(self, name):
        """The bash of one step of the workflow."""
        text = (ROOT / ".github/workflows/batch-check.yml").read_text()
        block = re.search(r"      - name: " + re.escape(name) + r"\n(.*?)(?=\n      - |\n  \w+:\n)", text, re.S)[1]
        return "\n".join(line[10:] for line in block.split("        run: |\n", 1)[1].split("\n"))

    def run_round(self, refuse="", checkout_refuse="", hold="", no_api=""):
        """The census job's two steps that read Git. Returns (exit status, outputs, log)."""
        shutil.rmtree(self.work, ignore_errors=True)
        self.work.mkdir()
        fast = self.t / "bin/sleep"
        fast.write_text(f"#!/bin/bash\necho \"$1\" >> {self.t}/slept\n")
        fast.chmod(0o755)
        reads, output = self.t / "reads", self.t / "output"
        page = self.t / "summary"
        for file in (reads, output, page, self.t / "slept"):
            file.write_text("")
        env = {**ENV, "PATH": f"{self.t}/bin:{ENV['PATH']}", "GH_TOKEN": "secret-token", "READS": str(reads),
               "REFUSE": checkout_refuse, "GITHUB_SERVER_URL": f"file://{self.t}", "GITHUB_REPOSITORY": "hub"}
        # (the step's own GIT_CONFIG_* replaces the fixtures' settings)
        main = self.step("Read main, once for every job of the run")
        done = subprocess.run(["bash", "-e", "-c", main], cwd=self.work, env=env, capture_output=True, text=True)
        self.main_reads = len(reads.read_text().splitlines())
        if done.returncode:
            return done.returncode, {}, done.stdout + done.stderr
        reads.write_text("")
        # No waiting in the test: the pauses are recorded instead.
        starter = ("import sys, runpy, time\nslept, real = sys.argv[1], time.sleep\n"
                   "def sleep(s):\n    open(slept, 'a').write(f'{s}\\n') if s >= 1 else real(s)\n"
                   "time.sleep = sleep\nsys.argv = sys.argv[2:]\nrunpy.run_path(sys.argv[0], run_name='__main__')")
        env.update(REFUSE=refuse, OUT=str(self.out), SOURCE=str(self.t / "source"), GITHUB_OUTPUT=str(output),
                   BATCH_HF_HOLD=hold, GITHUB_STEP_SUMMARY=str(page), HUB=str(self.hub), ASKED=str(self.t / "asked"), NO_API=no_api)
        done = subprocess.run([sys.executable, "-IBc", starter, str(self.t / "slept"), ".github/batch_round.py"],
                              cwd=self.work, env=env, capture_output=True, text=True)
        self.reads = reads.read_text().splitlines()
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
        self.assertEqual(sorted({int(row[0]) for row in self.rows()}), list(range(16)))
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

    def test_no_round_when_github_goes_on_refusing(self):
        self.pull(1, "proofs/P1.lean")
        self.census()
        code, output, log = self.run_round(refuse="all")
        self.assertEqual((code, output), (1, {}), log)         # the job fails: no other job starts, so no verdict at all
        self.assertLessEqual(sum(self.slept), 720)
        self.assertFalse((self.out / "round.tsv").exists() or (self.out / "tried.tsv").exists())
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
        self.assertEqual(self.run_round()[1]["count"], "3")
        self.assertEqual([(int(r[1]), r[4]) for r in self.rows()], [(1, "proofs/Same.lean"), (3, "-"), (4, "-")])
        self.assertEqual({row.split()[0] for row in (self.out / "tried.tsv").read_text().splitlines()}, {"1", "3", "4"})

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
        git(self.hub, "update-ref", "refs/pull/3/merge", "refs/pull/2/merge")   # GitHub has not made its new one yet
        tool = self.hub / "tools/proof_checkout.py"
        tool.write_text(tool.read_text() + "\nreal = lint_prerequisites\ndef lint_prerequisites(name):\n"
                        "    if 'P1' in name: raise ValueError('caf\\udce9')\n    return real(name)\n")
        git(self.hub, "commit", "-qam", "a fault for one name")
        self.census()
        code, output, log = self.run_round()
        self.assertEqual((code, output["count"], self.numbers()), (0, "1", [2]), log)
        self.assertEqual(self.tries(), {1: 1, 2: 1, 3: 1})     # so that each waits behind the untried ones next time
        self.assertIn("2 pull requests left out of this round:", self.summary)
        self.assertRegex(self.summary, r"#1: not prepared[^\n]*\n- #3: its merge commit is of another head|"
                                       r"#3: its merge commit is of another head\n- #1: not prepared")

    def test_what_reached_main_after_it_was_read(self):
        """main is read before the refs: without this, the linter would ask for a statement that is merged, or not know
        the problem."""
        why = "main received its problem, statement or reduction, or another catalogue, after this run read it"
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
                for number, name in enumerate(names, 1):
                    self.pull(number, name)
                git(self.hub, "update-ref", "refs/heads/main", read)
                self.census()
                code, _, log = self.run_round()
                self.assertEqual((code, self.numbers()), (0, [9]), log)
                for number in range(1, len(names) + 1):
                    self.assertIn(f"#{number}: {why}", self.summary)
                    git(self.hub, "update-ref", "-d", f"refs/pull/{number}/head")
                    git(self.hub, "update-ref", "-d", f"refs/pull/{number}/merge")
                git(self.hub, "reset", "-q", "--hard", "main")

    def test_a_round_with_nothing_left_counts_its_tries(self):
        self.pull(1, "proofs/P1.lean")
        self.pull(2, "proofs/P2.lean")
        git(self.hub, "update-ref", "-d", "refs/pull/2/head")
        git(self.hub, "update-ref", "refs/pull/1/merge", "refs/pull/2/merge")
        self.census()
        code, output, log = self.run_round()
        self.assertEqual((code, output["count"], output["shards"], self.tries()), (0, "0", "[]", {1: 1}), log)

    def test_a_file_too_large_is_never_downloaded(self):
        self.limits(ROUND_BYTES=2_500_000)
        for number, size in ((1, 1_900_001), (2, 1_500_000), (3, 1_200_000), (4, 10)):
            self.pull(number, f"proofs/P{number}.lean", "-" * (size - 5))   # ("-- 1\n" comes first)
        self.pull(5, ["proofs/A.lean", "proofs/B.lean"], "-" * 2_000_000)   # refused for its two files, neither read
        self.census()
        code, output, log = self.run_round()
        self.assertEqual((code, self.numbers()), (0, [3, 4, 5]), log)
        self.assertIn("#1: its file has 1,900,001 bytes, more than the 1,900,000 the site accepts", self.summary)
        self.assertIn("#2: the round's files have more than 2,500,000 bytes together, 1,500,000 of them in its own",
                      self.summary)
        self.assertEqual(self.tries(), {n: 1 for n in (1, 2, 3, 4, 5)})
        have = git(self.work, "cat-file", "--batch-check", "--batch-all-objects")
        for number, name, there in ((1, "P1", False), (2, "P2", False), (3, "P3", True), (5, "A", False)):
            blob = git(self.hub, "rev-parse", f"refs/pull/{number}/head:proofs/{name}.lean")
            (self.assertIn if there else self.assertNotIn)(blob, have)
        # the size of none is known: no round, no try
        shutil.rmtree(self.out)
        self.out.mkdir()
        self.census()
        code, output, log = self.run_round(no_api="1")
        self.assertEqual((code, output), (1, {}), log)
        self.assertFalse((self.out / "tried.tsv").exists())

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
  if [[ $(wc -l < "$BC/sandboxed") == 1 ]]; then echo '{"verdict":"fault","reason":"checker produced no verdict"}' > "$1/verdict.json"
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
                **ENV, "GIT_NO_LAZY_FETCH": "1", "BC": str(work), "WS": str(job), "SHARD": str(shard), "SHARDS": "16", "LANES": "2", "BATCH_REMOTE": "1",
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


if __name__ == "__main__":
    unittest.main()
