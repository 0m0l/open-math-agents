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
# GitHub's description of a file: repos/hub/contents/<path>?ref=<commit>
# and what a commit changes: repos/hub/commits/<sha>?per_page=100
if [[ $2 == rate_limit ]]; then
  [[ -n ${{LEFT:-}} ]] || {{ echo "gh: HTTP 502" >&2; exit 1; }}
  echo "$LEFT"; exit
fi
[[ ${{NO_API:-}} != 1 ]] || {{ echo "gh: API rate limit exceeded (HTTP 403)" >&2; exit 1; }}
if [[ $2 == graphql ]]; then
  [[ -n ${{POINTS_LEFT:-}} ]] || {{ echo "gh: API rate limit exceeded" >&2; exit 1; }}
  exec python3 -IB "$MANY_STUB"
fi
if [[ $2 == repos/hub/commits/* || $2 == repos/hub/pulls/* ]]; then
  [[ ${{NO_API:-}} != commits ]] || {{ echo "gh: API rate limit exceeded (HTTP 403)" >&2; exit 1; }}
  one=${{2#repos/hub/*/}} one=${{one%%[/?]*}}
  if [[ $2 == *commits* ]]; then
    echo "$one" >> "$ASKED.commits"
    said=$({GIT} -C "$HUB" rev-parse "$one^1" "$one^2") from=$one^1 to=$one
  else
    [[ " ${{NO_API:-}} " != *" $one "* ]] || {{ echo "gh: HTTP 502" >&2; exit 1; }}
    to=refs/pull/$one/head; said=$({GIT} -C "$HUB" rev-parse "$to") from=$({GIT} -C "$HUB" merge-base main "$to")
  fi
  {GIT} -C "$HUB" diff-tree -r --no-renames --name-only -z "$from" "$to" | SAID=$said python3 -c 'import json, os, sys
print(json.dumps([os.environ["SAID"].split(), sys.stdin.buffer.read().decode("utf-8", "replace").split("\\0")[:-1]]))'
  exit
fi
file=${{2#repos/hub/contents/}} commit=${{2#*?ref=}}
file=$(python3 -c 'import sys, urllib.parse as u; print(u.unquote(sys.argv[1]))' "${{file%?ref=*}}")
echo "$file" >> "$ASKED"
printf '%s\\t%s\\n' "$({GIT} -C "$HUB" cat-file -s "$commit:$file")" "$({GIT} -C "$HUB" rev-parse "$commit:$file")"
"""

# GitHub's answer to a query for many pull requests: what each head changes, its first 50 files (renames told apart)
MANY = f"""import json, os, re, subprocess, sys
def git(*args):
    return subprocess.run([{GIT!r}, "-C", os.environ["HUB"], *args], capture_output=True, text=True).stdout
query, rows = json.load(sys.stdin)["query"], {{}}
for number, commit in re.findall(r'm(\\d+):object\\(oid:"(\\w+)"', query):
    open(os.environ["ASKED"] + ".parents", "a").write(number + "\\n")
    rows["m" + number] = dict(parents=dict(nodes=[dict(oid=one) for one in git("rev-parse", commit + "^@").split()]))
    rows["p" + number] = dict(state=("CLOSED" if git("for-each-ref", f"refs/closed/{{number}}") else "OPEN"),
                              headRefOid=git("for-each-ref", "--format=%(objectname)", f"refs/api/{{number}}",
                                             f"refs/pull/{{number}}/head").split()[0])
for number in re.findall(r"p(\\d+):pullRequest\\(number:\\d+\\){{headRefOid files", query):
    open(os.environ["ASKED"] + ".many", "a").write(number + "\\n")
    head = f"refs/pull/{{number}}/head"
    if number in os.environ.get("NO_API", "").split():
        rows["p" + number] = None
        continue
    change = git("diff-tree", "-r", "-M", "--name-status", git("merge-base", "main", head).strip(), head).splitlines()
    nodes = [dict(path=row.split("\\t")[-1], changeType=dict(A="ADDED", R="RENAMED").get(row[0], "MODIFIED")) for row in change]
    rows["p" + number] = dict(headRefOid=os.environ.get("OLD_HEAD") or git("rev-parse", head).strip(),
                              files=dict(totalCount=len(nodes), nodes=nodes[:50]))
print(json.dumps(dict(data=dict(rateLimit=dict(remaining=int(os.environ["POINTS_LEFT"])), repository=rows))))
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
                     "tools/large_proofs.txt", ".github/batch_round.py"):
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
        (self.t / "many.py").write_text(MANY)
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
        for name, value in (("tried.tsv", ""), ("round-at", "0\n")):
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

    points, old_head = "", ""   # GraphQL points left (empty: no answer), and a head GitHub gives instead of today's
    left = ""   # API calls the token has left, as GitHub says (empty: it does not say)

    def run_round(self, refuse="", checkout_refuse="", hold="", no_api="", main_after=None):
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
               "REFUSE": checkout_refuse, "GITHUB_SERVER_URL": f"file://{self.t}", "GITHUB_REPOSITORY": "hub"}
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
                   BATCH_HF_HOLD=hold, GITHUB_STEP_SUMMARY=str(page), HUB=str(self.hub), ASKED=str(self.t / "asked"), NO_API=no_api,
                   LEFT=self.left, POINTS_LEFT=self.points, OLD_HEAD=self.old_head, MANY_STUB=str(self.t / "many.py"))
        done = subprocess.run([sys.executable, "-IBc", starter, str(self.t / "slept"), ".github/batch_round.py"],
                              cwd=self.work, env=env, capture_output=True, text=True)
        self.reads = reads.read_text().splitlines()
        self.diffs = diffs.read_text().splitlines()
        self.summary = page.read_text()
        self.slept = [float(row) for row in (self.t / "slept").read_text().split()]
        return done.returncode, dict(row.split("=", 1) for row in output.read_text().splitlines()), done.stdout + done.stderr

    def looked(self):
        """How many pull requests' files the last rounds asked the API for (then forgotten)."""
        path = self.t / "asked.commits"
        count = len(path.read_text().split()) if path.exists() else 0
        path.unlink(missing_ok=True)
        return count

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

    def catalogue(self):
        """P1 to P60, N1 to N60 and Q1 to Q60 are problems of the catalogue."""
        self.put("data/catalog.json", json.dumps({"problems": [{"id": f"{a}{n}"} for a in "PNQ" for n in range(1, 61)]}))
        git(self.hub, "add", "-A")
        git(self.hub, "commit", "-qm", "catalogue")

    def again(self, *answered):
        """Another round, half an hour's worth of time later; the merger answered `answered`."""
        with open(self.out / "reviewed.tsv", "a") as rows:
            rows.writelines(f"{number}\t{self.heads[number]}\n" for number in answered)
        (self.out / "round-at").write_text("0\n")
        (self.out / "round.tsv").unlink(missing_ok=True)
        code, _, log = self.run_round()
        self.assertEqual(code, 0, log)
        return self.numbers() if (self.out / "round.tsv").exists() else []

    def remade(self, number, *versions):
        """Pushes `versions` one after the other to one pull request whose merge commit stays that of the first.
        Returns what puts the last one in place."""
        commits = []
        for version in versions:
            self.pull(number, version)
            commits.append(git(self.hub, "rev-parse", f"refs/pull/{number}/merge"))
        git(self.hub, "update-ref", f"refs/pull/{number}/merge", commits[0])
        return lambda: git(self.hub, "update-ref", f"refs/pull/{number}/merge", commits[-1])

    def test_a_push_newer_than_the_merge_commit_is_not_read_from_it(self):
        self.catalogue()
        ready = self.remade(1, "README.md", "proofs/P1.lean")
        for number in range(2, 8):
            self.pull(number, f"proofs/P{number}.lean")
        self.change_main(pace="5\n")
        self.census()
        self.assertEqual(self.run_round()[0], 0)
        kinds = [row.split("\t") for row in (self.out / "kinds.tsv").read_text().splitlines()]
        self.assertIn(["1", self.heads[1], "proofs/P1.lean"], kinds)          # from the head's own list
        ready()
        self.assertIn(1, self.again() + self.again())

    def test_no_answer_is_not_an_answer(self):
        """Neither the merge commit nor the list of files is of this head: asked again, never `none`."""
        self.catalogue()
        ready = self.remade(1, "README.md", "proofs/P5.lean")
        for number in range(2, 8):
            self.pull(number, f"proofs/P{number}.lean")
        self.change_main(pace="5\n")
        self.census()
        code, _, log = self.run_round(no_api="1 none")                           # (/pulls/1/files fails)
        self.assertEqual(code, 0, log)
        self.assertNotIn("1", {row.split("\t")[0] for row in (self.out / "kinds.tsv").read_text().splitlines()})
        # what 1 holds is unknown: nothing filed after it is taken for a file meanwhile
        self.assertFalse((self.out / "round.tsv").exists(), log)
        ready()
        order = self.again()
        self.assertIn(1, order)
        self.assertNotIn(5, order)                                               # the same file, filed later

    def test_the_first_to_file_goes_first(self):
        """9 and 20 hold P1's file as 1 does: neither is taken before 1 has its answer, listed or not."""
        self.catalogue()
        ready = self.remade(1, ["proofs/P1.lean", "docs/a.md"], "proofs/P1.lean")
        for number in range(2, 21):
            self.pull(number, f"proofs/{'P1' if number in (9, 20) else f'Q{number}'}.lean")
        self.census()
        self.change_main(pace="4\n", first=f"20\t{self.heads[20]}\n")
        self.assertEqual(self.run_round()[0], 0)
        order = self.numbers()
        ready()
        while more := self.again(*order):
            order += more
        self.assertEqual(sorted(order), list(range(1, 21)))
        self.assertLess(order.index(1), order.index(9))
        self.assertLess(order.index(9), order.index(20))

    def test_none_is_taken_past_one_not_looked_at(self):
        """The allowance ends before every older one was looked at: the newer ones, even listed, wait."""
        self.catalogue()
        for number in range(1, 41):
            self.pull(number, [f"docs/{number}.md", f"proofs/A{number}.lean"] if number < 38 else f"proofs/P{number}.lean")
        self.pull(30, "proofs/P40.lean")                                         # the same file as 40, filed before
        self.census()
        self.limits(LOOKS=20)
        self.change_main(pace="4\n", first=f"40\t{self.heads[40]}\n")
        self.assertEqual(self.run_round()[0], 0)
        self.assertEqual((self.numbers(), self.looked()), ([1, 2, 3, 4], 20))
        order = self.again()
        self.assertEqual((order[0], self.looked()), (30, 20))
        self.assertNotIn(40, order)
        self.assertEqual(self.again(30)[0], 40)

    def test_a_silent_one_that_is_held_counts_too(self):
        """GitHub says nothing of 9, held for another lane's answer, nor of 12: 12, opened, turns out to hold a file."""
        self.catalogue()
        for number in (9, 12):
            self.pull(number, "proofs/P1.lean")
        self.census()
        self.change_main(pace="5\n")
        code, _, log = self.run_round(no_api="commits", hold=f"|9@{self.heads[9]}|")
        self.assertEqual(code, 0, log)
        self.assertFalse((self.out / "round.tsv").exists(), log)
        self.assertIn("an older pull request holds proofs/P1.lean, or may", log)
        self.assertEqual(self.again(), [9])                          # (no longer held)
        self.assertEqual(self.again(9), [12])

    def test_one_tried_before_waits_a_bounded_time(self):
        """An older one of the last group, taken once without an answer, and new ones filed for every place."""
        self.catalogue()
        self.pull(1, ["proofs/A.lean", "docs/a.md"])
        self.census()
        self.change_main(pace="5\n")
        (self.out / "tried.tsv").write_text(f"1\t{self.heads[1]}\t1\t1000\n")
        for number in range(2, 9):
            self.pull(number, f"proofs/N{number}.lean" if number < 6 else ["docs/b.md", f"proofs/M{number}.lean"])
        self.assertIn(1, self.again())

    def test_the_oldest_has_a_place_in_a_small_round(self):
        self.mixed()
        self.census()
        self.change_main(pace="3\n")
        self.assertEqual(self.run_round()[0], 0)
        self.assertEqual(self.numbers(), [9, 10, 1])

    def test_a_name_of_ours_only(self):
        """A name the catalogue does not have is no open problem; a problem that waits for its statement is one."""
        self.catalogue()
        self.put("data/extra2.json", json.dumps({"rows": [["oeis-a1", "x"]]}))
        self.put("statements/oeis-a2.lean", "-- s\n")
        git(self.hub, "add", "-A")
        git(self.hub, "commit", "-qm", "extra")
        names = ("proofs/Nothing.lean", "statements/Nothing.lean", "reductions/Nothing.R1.lean", "proofs/P3.R9.H1.lean",
                 "proofs/oeis-a1.lean", "statements/oeis-a1.lean", "proofs/oeis-a2.lean", "proofs/Deep.a.R1.H1.lean",
                 "reductions/P5.R1.lean")
        for number, name in enumerate(names, 1):
            self.pull(number, name)
        self.census()
        self.change_main(pace="4\n")
        self.assertEqual(self.run_round()[0], 0)
        self.assertEqual(self.numbers(), [6, 7, 8, 1])

    def test_one_allowance_for_all_the_tries_of_a_run(self):
        """The merge commits change twice after the listing: three listings, and no more looks than one may make."""
        for number in range(1, 41):
            self.pull(number, [f"proofs/A{number}.lean", "docs/a.md"])
        self.census()
        self.limits(LOOKS=12)
        real = self.t / "bin/git"
        real.write_text(STUB.replace("fatal: unable", "fatal: not our ref, unable").replace(
            "The requested URL returned error: 429", "gone").replace("unable to access", "no"))
        code, _, log = self.run_round(refuse="2 4")
        self.assertEqual(code, 0, log)
        self.assertIn("listed again", log)
        self.assertLessEqual(self.looked(), 12)

    def mixed(self):
        """Of problems P9-P12 and Q13, Q14 of the catalogue. 1-8: other changes and late copies; 9-14: one file still open; 15: a replacement; 16: no submission."""
        self.put("proofs/Late.lean", "theorem OMA.solution : P := by\n  exact proof_of_p\n")
        self.put("proofs/Up.a.lean", "theorem OMA.solution : P := p\n")
        self.put("data/twins.json", json.dumps({"pairs": [["TwinA.t", "Late"]]}))
        self.catalogue()
        for number in range(1, 5):
            self.pull(number, [f"proofs/Two{number}.lean", f"docs/{number}.md"])
        self.pull(5, "proofs/TwinA.t.lean")                 # its twin is proved
        self.pull(6, "proofs/Up.a.R1.H1.lean")              # its target is proved
        self.pull(7, "reductions/Up.a.R2.lean")
        self.pull(8, ["proofs/A.lean", "proofs/B.lean"])
        for number in range(9, 15):
            self.pull(number, f"proofs/P{number}.lean" if number < 13 else f"reductions/Q{number}.R1.lean")
        self.pull(15, "proofs/Done.p.lean", "short\n")
        self.pull(16, "README.md")

    def test_open_problems_first_then_replacements_then_the_rest(self):
        self.mixed()
        self.census()
        code, output, log = self.run_round()
        self.assertEqual(code, 0, log)
        # one place in five goes to the oldest left; 16 is never taken
        self.assertEqual(self.numbers(), [9, 10, 11, 12, 1, 13, 14, 15, 2, 3, 4, 5, 6, 7, 8])
        self.assertEqual((self.main_reads, len(self.reads)), (1, 3))     # no Git read more than before
        self.assertNotIn("16", {row.split()[0] for row in (self.out / "tried.tsv").read_text().splitlines()})

    def test_what_a_pull_request_holds_is_asked_once(self):
        self.mixed()
        self.census()
        self.change_main(pace="5\n")
        self.assertEqual(self.run_round()[0], 0)
        self.assertEqual(self.numbers(), [9, 10, 11, 12, 1])
        self.assertEqual(self.looked(), 13)                                          # enough for this round
        (self.out / "round-at").write_text("0\n")
        self.pull(17, "proofs/P17.lean")
        self.assertEqual(self.run_round()[0], 0)
        self.assertEqual((self.numbers(), self.looked()), ([13, 14, 17, 9, 1], 4))   # only those not asked yet
        kinds = {row.split("\t")[0]: row.split("\t")[2] for row in (self.out / "kinds.tsv").read_text().splitlines()}
        self.assertEqual((kinds["9"], kinds["1"], kinds["16"]), ("proofs/P9.lean", "several|proofs/Two1.lean", "none"))
        # one whose problem main proves meanwhile falls back; closed ones are forgotten
        (self.out / "round-at").write_text("0\n")
        (self.out / "tried.tsv").write_text("")
        self.put("proofs/P9.lean", "theorem OMA.solution : P := p\n")
        git(self.hub, "add", "-A")
        git(self.hub, "commit", "-qm", "P9 proved")
        git(self.hub, "update-ref", "-d", "refs/pull/1/merge")
        self.assertEqual(self.run_round()[0], 0)
        self.assertEqual((self.numbers(), self.looked()), ([10, 11, 12, 13, 2], 0))
        self.assertNotIn("1", {row.split("\t")[0] for row in (self.out / "kinds.tsv").read_text().splitlines()})

    def test_looks_are_limited_and_the_unknown_go_by_age(self):
        self.catalogue()
        for number in range(1, 41):
            self.pull(number, [f"proofs/A{number}.lean", "docs/a.md"] if number < 40 else "proofs/P40.lean")
        self.census()
        self.limits(LOOKS=20)
        self.change_main(pace="5\n")
        self.assertEqual(self.run_round()[0], 0)
        self.assertEqual((self.numbers(), self.looked()), ([1, 2, 3, 4, 5], 20))
        (self.out / "round-at").write_text("0\n")
        self.assertEqual(self.run_round()[0], 0)
        self.assertEqual((self.numbers()[0], self.looked()), (40, 20))                # found by the second round

    def test_the_first_reading_goes_faster_while_the_token_allows(self):
        """More than LOOKS never looked at: CATCH_UP calls a run, though the round has its number long before."""
        self.catalogue()
        for number in range(1, 41):
            self.pull(number, f"proofs/P{number}.lean")
        self.census()
        self.limits(LOOKS=10, CATCH_UP=26)
        self.change_main(pace="2\n")
        for left, looked in (("6000", 5), ("", 5), ("6001", 26)):   # (one batch is enough for the round's two)
            with self.subTest(left=left):
                self.left = left
                (self.out / "kinds.tsv").unlink(missing_ok=True)
                self.assertEqual(len(self.again()), 2)
                self.assertEqual(self.looked(), looked)
        self.assertEqual(len(self.again()), 2)
        self.assertEqual(self.looked(), 14)                         # the rest
        self.assertEqual(len(self.again()), 2)
        self.assertEqual(self.looked(), 0)                          # each is read once

    def test_a_second_call_for_one_pull_request_counts(self):
        """Merge commits older than the push: two calls each, and still no more than LOOKS in all."""
        self.catalogue()
        for number in range(1, 16):
            self.remade(number, "README.md", f"proofs/P{number}.lean")
        self.census()
        self.limits(LOOKS=12)
        self.change_main(pace="4\n", first=f"15\t{self.heads[15]}\n")
        self.assertEqual(self.run_round()[0], 0)
        self.assertLessEqual(self.looked(), 6)
        self.assertLessEqual(len((self.out / "kinds.tsv").read_text().splitlines()), 6)

    def test_the_order_never_stops_a_round(self):
        self.mixed()
        self.census()
        code, output, log = self.run_round(no_api="commits")
        self.assertEqual((code, self.numbers()), (0, list(range(1, 16))), log)      # by age, as before
        self.assertIn("16", (self.out / "kinds.tsv").read_text().split())           # seen when it was opened
        self.assertEqual(self.looked(), 0)

    def test_listed_ones_stay_first(self):
        self.mixed()
        self.census()
        self.change_main(first=f"8\t{self.heads[8]}\n3\t{self.heads[3]}\n", pace="4\n")
        self.assertEqual(self.run_round()[0], 0)
        self.assertEqual(self.numbers(), [8, 3, 9, 1])   # (fewer than five places left: the last is the oldest one's)

    # Many pull requests in one query.

    def many(self):
        path = self.t / "asked.many"
        rows = path.read_text().split() if path.exists() else []
        path.unlink(missing_ok=True)
        return len(rows)

    def test_all_are_looked_at_in_the_first_round(self):
        """The last to file is listed: it goes at once, since each older one is known, and nothing is asked twice."""
        self.catalogue()
        for number in range(1, 31):
            self.pull(number, f"proofs/P{number}.lean")
        self.pull(31, "proofs/P30.lean")
        self.limits(LOOKS=2, MANY=7)
        self.change_main(pace="2\n", first=f"31\t{self.heads[31]}\n30\t{self.heads[30]}\n")
        self.points = "900"
        self.census()
        self.assertEqual(self.run_round()[0], 0)
        self.assertEqual((self.many(), self.looked()), (31, 0))
        self.assertIn(30, self.numbers())
        self.assertNotIn(31, self.numbers())        # 30 filed that file first
        self.again()
        self.assertEqual((self.many(), self.looked()), (0, 0))

    def test_what_the_query_says_of_each(self):
        self.catalogue()
        self.pull(1, "proofs/P1.lean")
        self.pull(2, "README.md")
        self.pull(3, ["proofs/A.lean", "README.md"])
        self.pull(4, [f"docs/{n}.md" for n in range(60)])                  # 5 not said: opened, then known
        self.pull(5, "proofs/P5.lean")
        git(self.hub, "checkout", "-q", "--detach", "main")               # a statement of ours renamed out of its folder
        git(self.hub, "mv", "statements/Other.lean", "docs-old.lean")
        git(self.hub, "commit", "-qm", "moved")
        self.heads[6] = git(self.hub, "rev-parse", "HEAD")
        git(self.hub, "update-ref", "refs/pull/6/head", "HEAD")
        git(self.hub, "checkout", "-q", "--detach", "main")
        git(self.hub, "merge", "-q", "--no-ff", "--no-edit", self.heads[6])
        git(self.hub, "update-ref", "refs/pull/6/merge", "HEAD")
        git(self.hub, "checkout", "-q", "main")
        self.points = "900"
        self.census()
        self.change_main(pace="1\n")
        self.assertEqual(self.run_round(no_api="5")[0], 0)
        kinds = {row.split("\t")[0]: row.rstrip("\n").split("\t")[2] for row in (self.out / "kinds.tsv").open()}
        self.assertEqual({n: kinds.get(n) for n in "12346"},
                         {"1": "proofs/P1.lean", "2": "none", "3": "several|proofs/A.lean", "4": None, "6": None})   # not said whole

    def test_no_answer_to_the_query_asks_one_by_one(self):
        """Refused, too few points left, or an answer about another head: as before."""
        self.catalogue()
        for number in range(1, 4):
            self.pull(number, f"proofs/P{number}.lean")
        self.census()
        for points, old_head in (("", ""), ("399", ""), ("900", "f" * 40)):
            with self.subTest(points=points, old_head=old_head):
                self.points, self.old_head = points, old_head
                (self.out / "kinds.tsv").unlink(missing_ok=True)
                self.assertEqual(sorted(self.again()), [1, 2, 3])
                self.assertEqual(self.looked(), 3)

    # What several files count for, a catalogue with a bad row, and the merge commits GitHub lists alone or late.

    def landed_statement(self):
        """5 filed a statement and its proof. Main received that statement since: 5's merge commit, made again, adds the
        proof alone."""
        body = git(self.hub, "show", f"{self.heads[5]}:statements/P1.lean")
        self.put("statements/P1.lean", body + "\n")
        git(self.hub, "add", "-A")
        git(self.hub, "commit", "-qm", "the statement")
        tree = git(self.hub, "merge-tree", "--write-tree", "main", self.heads[5]).split("\n")[0]
        merge = git(self.hub, "commit-tree", tree, "-p", "main", "-p", self.heads[5], "-m", "merge 5")
        self.assertEqual(git(self.hub, "diff", "--name-only", "main", merge), "proofs/P1.lean")
        git(self.hub, "update-ref", "refs/pull/5/merge", merge)

    def older_with_several(self):
        self.catalogue()
        self.pull(5, ["statements/P1.lean", "proofs/P1.lean"])
        for number in range(1, 5):
            self.pull(number, ["docs/a.md", "docs/b.md", f"proofs/Q{number}.lean", f"proofs/R{number}.lean"])

    def test_several_files_count_as_the_one_main_lacks(self):
        for points in ("900", ""):
            with self.subTest(points=points):
                self.setUp()
                self.older_with_several()
                self.landed_statement()
                self.pull(20, "proofs/P1.lean")
                self.points = points
                self.census()
                self.change_main(pace="2\n")
                self.assertEqual(self.run_round()[0], 0)
                self.assertIn(5, self.numbers())
                self.assertNotIn(20, self.numbers())

    def test_what_was_several_is_judged_on_todays_main(self):
        """Looked at before the statement landed, and never asked about again."""
        self.older_with_several()
        self.census()
        self.change_main(pace="2\n")
        self.assertEqual(self.run_round()[0], 0)
        taken = self.numbers()
        self.assertNotIn(5, taken)
        self.landed_statement()
        self.pull(20, "proofs/P1.lean")
        for _ in range(3):
            taken += self.again(*taken)
        self.assertLess(taken.index(5), taken.index(20) if 20 in taken else 99)

    def test_a_bad_row_of_the_catalogue_stops_no_round(self):
        self.catalogue()
        for name, body in (("extra.json", {"problems": [{"name": "x"}, {"id": "P2"}]}), ("extra2.json", {"rows": [[], 3]}),
                           ("twins.json", {"pairs": [["one"], None]}), ("catalog.json", {"problems": [{}, [], {"id": []}]})):
            self.put(f"data/{name}", json.dumps(body))
        git(self.hub, "add", "-A")
        git(self.hub, "commit", "-qm", "data")
        self.pull(1, "proofs/P1.lean")
        self.pull(2, "statements/P2.lean")
        self.census()
        code, _, log = self.run_round()
        self.assertEqual((code, sorted(self.numbers())), (0, [1, 2]), log)
        self.assertIn("data/extra.json: 1 rows read, 1 not understood", log)

    def test_one_listed_without_a_head_is_said_and_not_taken(self):
        """tools/batch_verdicts.sh takes no verdict of a pull request whose head GitHub does not list."""
        for points in ("900", ""):
            with self.subTest(points=points):
                self.setUp()
                self.catalogue()
                for number in (1, 2):
                    self.pull(number, "proofs/P1.lean")
                git(self.hub, "update-ref", "refs/api/1", self.heads[1])
                git(self.hub, "update-ref", "-d", "refs/pull/1/head")
                self.pull(3, "proofs/P3.lean")
                self.points = points
                self.census()
                now = int(time.time())
                (self.out / "tried.tsv").write_text(f"3\t{self.heads[3]}\t3\t{now}\n")
                self.assertEqual(self.run_round()[0], 0)
                self.assertEqual(self.numbers(), [2])
                self.assertEqual(self.summary.count("1 pull requests that GitHub lists without a head"), 1)
                self.assertIn("1 pull requests taken 3 times or more with no verdict", self.summary)

    def test_one_listed_with_an_old_head_waits(self):
        """The list and the merge commit have the same old head; GitHub says a newer one, and says it again at each run."""
        self.catalogue()
        for number in (1, 2):
            self.pull(number, f"proofs/P{number}.lean")
        git(self.hub, "update-ref", "refs/api/1", self.heads[2])
        self.points = "900"
        self.census()
        self.assertEqual(self.run_round()[0], 0)
        self.assertEqual(self.numbers(), [2])
        self.assertEqual(self.again(2), [])
        git(self.hub, "update-ref", "-d", "refs/api/1")
        self.assertEqual(self.again(2), [1])

    def test_many_in_conflict_leave_no_empty_round(self):
        self.catalogue()
        for number in range(1, 31):
            self.pull(number, f"proofs/P{number}.lean")
        for number in range(1, 29):
            self.in_conflict(number)
        self.points = "900"
        self.census()
        self.change_main(pace="2\n")
        self.assertEqual(self.run_round()[0], 0)
        self.assertEqual(self.numbers(), [29, 30])

    def test_an_odd_row_kept_of_merge_commits_hides_nobody(self):
        self.catalogue()
        self.pull(1, "proofs/P1.lean")
        self.census()
        merge = git(self.hub, "rev-parse", "refs/pull/1/merge")
        (self.out / "merge-heads.tsv").write_text(f"odd\n{merge}\tzzz\n{merge}\n")
        self.assertEqual(self.run_round()[0], 0)
        self.assertEqual(self.numbers(), [1])

    def test_one_closed_since_the_list_takes_no_place(self):
        self.catalogue()
        for number in (1, 2):
            self.pull(number, f"proofs/P{number}.lean")
        git(self.hub, "update-ref", "refs/closed/1", self.heads[1])
        self.points = "900"
        self.census()
        self.assertEqual(self.run_round()[0], 0)
        self.assertEqual(self.numbers(), [2])
        # reopened with the same merge commit: seen again
        git(self.hub, "update-ref", "-d", "refs/closed/1")
        self.assertEqual(self.again(2), [1])

    def test_one_in_conflict_put_back_as_it_was_is_seen_again(self):
        for points in ("900", ""):
            with self.subTest(points=points):
                self.setUp()
                self.catalogue()
                for number in (1, 2):
                    self.pull(number, f"proofs/P{number}.lean")
                before = self.heads[1]
                self.in_conflict(1)
                self.points = points
                self.census()
                self.assertEqual(self.run_round()[0], 0)
                self.assertEqual(self.numbers(), [2])
                self.heads[1] = before
                git(self.hub, "update-ref", "refs/pull/1/head", before)
                self.assertEqual(self.again(2), [1])

    def in_conflict(self, number):
        """A later push of this one: GitHub keeps the merge commit of the head before it."""
        git(self.hub, "checkout", "-q", "--detach", self.heads[number])
        git(self.hub, "commit", "-q", "--allow-empty", "-m", "later push")
        self.heads[number] = git(self.hub, "rev-parse", "HEAD")
        git(self.hub, "update-ref", f"refs/pull/{number}/head", "HEAD")
        git(self.hub, "checkout", "-q", "main")

    def test_those_in_conflict_take_no_place_and_no_try(self):
        for points in ("900", ""):
            with self.subTest(points=points):
                self.setUp()
                self.catalogue()
                for number in range(1, 9):
                    self.pull(number, f"proofs/P{number}.lean")
                for number in (1, 2, 3, 4):
                    self.in_conflict(number)
                self.points = points
                self.census()
                self.change_main(pace="3\n")
                self.assertEqual(self.run_round()[0], 0)
                self.assertEqual(self.numbers(), [5, 6, 7])
                self.assertNotIn(self.heads[1], (self.out / "tried.tsv").read_text())
                fetches = [row for row in self.reads if "--depth 2" in row]
                self.assertEqual(len(fetches), 1 if points else 3, "told by the query, none of them is opened")
                self.points = ""        # what is known of them is kept: no question, and none opened again
                self.assertEqual(self.again(5, 6, 7), [8])
                self.assertEqual(len([row for row in self.reads if "--depth 2" in row]), 1)

    def test_the_list_is_read_again_after_long_looks(self):
        self.catalogue()
        for number in range(1, 4):
            self.pull(number, f"proofs/P{number}.lean")
        self.census()
        self.limits(RELIST=0)
        code, _, log = self.run_round()
        self.assertEqual((code, sorted(self.numbers())), (0, [1, 2, 3]), log)
        self.assertEqual(log.count("list is read again"), 1)

    # What a bounded backfill and the order do together.

    def test_the_first_to_file_keeps_its_turn_when_main_changed(self):
        """The older of two with one file is put off: no try is counted, the newer waits, and the older goes next."""
        self.catalogue()
        code, output, log = self.changed_main_round(
            {"statements/P1.lean": "-- corrected\n"}, [("proofs/P1.lean",), ("proofs/P1.lean",), ("proofs/P2.lean",)])
        self.assertEqual((code, self.numbers()), (0, [3]), log)
        self.assertEqual(self.tries(), {3: 1})
        self.assertIn("1\t" + self.heads[1] + "\tchecker inputs differ", (self.out / "deferred.tsv").read_text())
        self.assertEqual(self.again(3), [1])

    def test_a_round_put_off_whole_leaves_the_pace_and_the_tries(self):
        """Main received another catalogue during the census: the next round has this one's places as well."""
        for turn in range(4):   # (more than TIMES: none is sent to wait a day)
            code, output, log = self.changed_main_round({"data/extra.json": "{}\n"}, [("proofs/P1.lean",)])
            self.assertEqual((code, output["count"]), (0, "0"), log)
            self.assertFalse((self.out / "tried.tsv").exists() and self.tries())
            self.assertFalse((self.out / "round-at").exists() and (self.out / "round-at").read_text() != "0\n")
        self.assertEqual(self.again(), [1])

    def test_places_left_are_filled_from_the_order(self):
        """Some of the first fetch cannot be checked: the next ones are the order's, in one run."""
        self.catalogue()
        self.limits(OWN=1)
        for number in (1, 2):
            self.pull(number, f"proofs/P{number}.lean", "S_M0 S_M1 S_M2")
        self.pull(3, ["proofs/A.lean", "proofs/B.lean"])
        for number in (4, 5):
            self.pull(number, f"proofs/P{number}.lean")
        self.change_main(pace="2\n")
        self.census()
        code, _, log = self.run_round()
        self.assertEqual((code, len(self.numbers())), (0, 2), log)
        self.assertIn(4, self.numbers(), log)                       # an open problem before several files
        self.assertEqual({number: 1 for number in (1, 2, *self.numbers())}, self.tries())
        self.assertLessEqual(sum("--depth 2" in read for read in self.reads), 3)

    def test_one_allowance_for_all_the_fetches_of_a_run(self):
        self.catalogue()
        self.limits(LOOKS=4, CATCH_UP=9, OWN=1)
        for number in range(1, 21):
            self.pull(number, f"proofs/P{number}.lean", "S_M0 S_M1 S_M2")
        self.change_main(pace="2\n")
        for left, most in (("", 4), ("9000", 9)):
            with self.subTest(left=left):
                self.left = left
                self.census()
                (self.out / "kinds.tsv").unlink(missing_ok=True)
                self.again()
                self.assertGreater(sum("--depth 2" in read for read in self.reads), 1)
                self.assertLessEqual(self.looked(), most)

    def test_no_round_leaves_what_is_known_as_it_was(self):
        self.pull(1, "proofs/P1.lean")
        self.census()
        kept = {"kinds.tsv": f"9\t{'a' * 40}\tnone\n", "tried.tsv": f"9\t{'a' * 40}\t1\t5\n"}
        for name, text in kept.items():
            (self.out / name).write_text(text)
        (self.out / "checkpoint-ok").unlink()                        # the merger's answers or its holds: not read
        code, _, log = self.run_round()
        self.assertEqual(code, 1, log)
        self.assertEqual({name: (self.out / name).read_text() for name in kept}, kept)
        self.assertEqual((self.looked(), self.reads), (0, []))

    def test_those_without_a_merge_ref_are_counted_and_the_newest_named(self):
        self.limits(UNMERGED=2)
        for number in range(1, 6):
            self.pull(number, f"proofs/P{number}.lean", merge=number == 5)
        self.census()
        code, _, log = self.run_round()
        self.assertEqual((code, self.numbers()), (0, [5]), log)
        self.assertEqual([row.split("\t")[0] for row in (self.out / "deferred.tsv").read_text().splitlines()], ["4", "3"])
        self.assertIn("4 pull requests with no merge ref", self.summary)
        self.assertNotIn("#2:", self.summary)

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
        self.assertEqual(self.numbers(), [21, 22, 23, 24, 1, 25, 26, 27, 28, 2])  # the untried first, but the oldest have their places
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
        self.assertEqual((code, sorted(self.numbers())), (0, [1, 6]), log)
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
        self.assertNotIn("has an earlier pending filing", log)       # known before any fetch: it took no place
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
        self.census()
        code, _, log = self.run_round()
        self.assertEqual((code, self.numbers()), (0, [1]), log)
        self.assertLessEqual(sum("--depth 2" in read for read in self.reads), 3)
        self.assertEqual(self.tries(), {1: 1})

    def test_bounded_backfill_reaches_later_prs_across_rounds(self):
        """Without a place kept from one round to the next: what each holds is kept instead (kinds.tsv)."""
        for number in range(1, 41):
            self.pull(number, f"proofs/P{number}.lean" if number in (27, 40) else "README.md")
        self.change_main(pace="2\n")
        self.limits(LOOKS=8)
        self.census()
        found = []
        for turn in range(12):
            if turn == 6:
                self.pull(1, "proofs/P1.lean")      # one passed over becomes a submission
            found += self.again(*found)
            self.assertLessEqual(sum("--depth 2" in read for read in self.reads), 3)
        self.assertEqual(sorted(found), [1, 27, 40])
        self.assertEqual(self.tries(), {1: 1, 27: 1, 40: 1})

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
                code, output, log = self.run_round()
                self.assertEqual((code, output["count"]), (0, "1"), log)
                self.assertEqual(sum("--depth 2" in read for read in self.reads), 1)
                self.assertEqual(self.tries(), {1: 1, 2: 1})

    def test_head_without_merge_ref_gets_a_deferred_record(self):
        head = self.pull(1, "proofs/P1.lean", merge=False)
        self.census()
        code, output, log = self.run_round()
        self.assertEqual((code, output["count"]), (0, "0"), log)
        self.assertIn(f"1\t{head}\tno merge ref;", (self.out / "deferred.tsv").read_text())
        self.assertEqual(self.tries(), {})

    def test_incomplete_census_never_makes_a_round_or_changes_history(self):
        self.pull(1, "proofs/P1.lean")
        for name, value in (("prev-ok", None), ("artifacts-ok", None), ("checkpoint-ok", None),
                            ("rejections-ok", None), ("reviewed.tsv", None), ("reviewed.tsv", "1\tbad\n"),
                            ("reviewed.tsv", "1\t" + "a" * 40), ("rejection-gaps.tsv", ""),
                            ("rej-partial.tsv", ""), ("tried.tsv", "partial"), ("round-at", "")):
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
        self.assertFalse((self.out / "tried.tsv").exists() and self.tries())   # not at fault: no try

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
        self.assertEqual(self.tries(), {2: 1, 3: 1})     # (1 was put off: no try)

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

    def fault_for(self, name):
        tool = self.hub / "tools/proof_checkout.py"
        tool.write_text(tool.read_text() + "\nreal = lint_prerequisites\ndef lint_prerequisites(name):\n"
                        f"    if '{name}' in name: raise ValueError('caf\\udce9')\n    return real(name)\n")
        git(self.hub, "commit", "-qam", "a fault for one name")

    def test_a_pull_request_that_cannot_be_prepared_stops_nobody(self):
        for number in (1, 2, 3):
            self.pull(number, f"proofs/P{number}.lean")
        self.fault_for("P1")
        git(self.hub, "update-ref", "refs/pull/3/merge", "refs/pull/2/merge")   # GitHub has not made its new one yet
        self.census()
        code, output, log = self.run_round()
        self.assertEqual((code, output["count"], self.numbers()), (0, "1", [2]), log)
        # (1 waits behind the untried ones next time; 3 is left alone until GitHub makes its merge commit)
        self.assertEqual(self.tries(), {1: 1, 2: 1})
        self.assertEqual(self.again(2), [])
        self.assertEqual(self.tries(), {1: 2, 2: 1})
        self.pull(3, "proofs/P3.lean")
        self.assertEqual(self.again(2), [3])

    def test_a_late_merge_commit_is_left_out_by_name(self):
        for number in (1, 2, 3):
            self.pull(number, f"proofs/P{number}.lean")
        self.fault_for("P1")
        git(self.hub, "update-ref", "refs/pull/3/merge", "refs/pull/2/merge")
        self.census()
        self.assertEqual(self.run_round()[0], 0)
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
        self.fault_for("P1")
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
        self.assertEqual((self.t / "asked").read_text().splitlines(), [f"proofs/P{n}.lean" for n in range(1, 5)])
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

    def test_what_pull_requests_hold_survives_the_next_census(self):
        self.previous.update({"tried.tsv": "", "round-at": "0\n", "kinds.tsv": f"7\t{'a' * 40}\tproofs/P7.lean\n"})
        result = self.run_census()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual((self.out / "kinds.tsv").read_text(), f"7\t{'a' * 40}\tproofs/P7.lean\n")

    def test_a_download_that_fails_once_is_asked_again(self):
        """A strict round needs each of about 97 artifacts. One that goes on failing still stops it."""
        gh = self.bin / "gh"
        gh.write_text(gh.read_text().replace("    if mode == 'prev-zip': sys.exit(1)\n",
            "    tries = (Path(os.environ['FIXTURE']) / 'api-reads').read_text().count('/artifacts/1/zip')\n"
            "    if mode == 'prev-zip' or mode.startswith('zip-') and tries <= int(mode[4:]): sys.exit(1)\n"))
        for fail, code, reads in (("zip-1", 0, 2), ("zip-2", 0, 3), ("prev-zip", 1, 3)):
            with self.subTest(fail=fail):
                result = self.run_census(fail)
                self.assertEqual(int(result.returncode != 0), code, result.stdout + result.stderr)
                self.assertEqual((self.t / "api-reads").read_text().count("/artifacts/1/zip"), reads)
                self.assertEqual((self.out / "prev-ok").exists(), not code)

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
