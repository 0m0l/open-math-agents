"""tools/batch_handover.py again_sources, through tools/batch_verdicts.sh: an accept the merger set aside for its "[batch]"
title is given once more without a second Lean check, only when every condition holds; each refusal is tried here."""
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time
import unittest
import zipfile

REPO = Path(__file__).resolve().parents[1]
RUN = "501"
STEP, PROOF, RED = "proofs/oeis-a1.R1.H2.lean", "proofs/mo-9.lean", "reductions/oeis-a1.R1.H2.R3.lean"
GH = """#!/usr/bin/env python3
import json, os, sys
fx = os.environ["FX"]; a = sys.argv[1:]; e = a[1]; open(fx + "/gh.log", "a").write(e + "\\n")
if "actions/artifacts?" in e: print(""); sys.exit(0)
answers = json.load(open(fx + "/api.json"))
if e in answers:
    v = answers[e]
    if isinstance(v, str) and v.startswith("file:"): sys.stdout.buffer.write(open(v[5:], "rb").read())
    else: print(json.dumps(v))
    sys.exit(0)
if "?ref=" in e and "/contents/" in e:
    p, ref = e.split("/contents/")[1].split("?ref=")
    tree = answers["trees"].get(ref)
    if tree is None: sys.stderr.write("HTTP 502"); sys.exit(1)
    if p in ("tools", "data"): print(json.dumps([{"path": k, "sha": s} for k, s in tree.items() if k.startswith(p + "/")])); sys.exit(0)
    if p in tree: print(json.dumps({"path": p, "sha": tree[p]})); sys.exit(0)
if "commits?sha=main&until=" in e: print(json.dumps([{"sha": "PRHEAD"}])); sys.exit(0)   # (GitHub's list by date: often a contributor's own commit)
if "commits?sha=main&path=" in e:
    print(json.dumps(answers["touched"].get(e.split("&path=")[1].split("&")[0], []))); sys.exit(0)
if "actions/workflows/batch-check.yml/runs?branch=main&created=" in e:
    print(json.dumps({"total_count": len(answers["runs"]), "workflow_runs": answers["runs"]})); sys.exit(0)
sys.stderr.write("gh: Not Found (HTTP 404)"); sys.exit(1)
"""
GIT = """#!/bin/sh
if [ "$1" = ls-remote ]; then cat "$FX/refs"; exit 0; fi
exec %s "$@"
""" % shutil.which("git")


class OldAcceptsTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.fx = Path(temp.name)
        self.root, self.t = self.fx / "root", int(time.time()) - 86400
        self.base = self.root / "base"
        for d in ("done", "batch", "bin"):
            (self.root / d).mkdir(parents=True)
        self.write({"tools/check.sh": "check\n", "tools/oma_guard.lean": "g\n", "tools/oma_audit.lean": "a\n", "tools/oma_stage.lean": "s\n",
                    "tools/batch_check.sh": "b\n", "data/catalog.json": json.dumps({"meta": {"upstreamCommit": "a" * 40}}),
                    "data/status_overrides.json": '{"entries": []}', "data/settled_elsewhere.json": '{"entries": {}}',
                    "data/settled_elsewhere/oeis.json": '{"entries": {}}', "content/open_review.json": '{"flagged": {}}',
                    "content/community_review.json": '{"flagged": {}}', "statements/mo-9.lean": "st\n", "statements/oeis-a1.lean": "st1\n",
                    "reductions/oeis-a1.R1.lean": "r1\n", "proofs/other.lean": "p\n", ".github/merger-batch-recovery": "",
                    ".github/merger-one-file-batch": "proofs\n"})
        for f in ("batch_handover.py", "batch_verdicts.sh", "batch_check_yml.py"):
            source = REPO / "tools" / f
            if source.exists():
                shutil.copy(source, self.base / "tools" / f)
        given = self.base / "tools/batch_handover.py"   # (eight at a time here, whatever the live number is)
        text, n = re.subn(r"(?m)^AGAIN_OPEN = [0-9]+", "AGAIN_OPEN = 8", given.read_text())
        self.assertEqual(n, 1)
        given.write_text(text)
        self.git("init", "-q", "-b", "main")
        self.commit()
        for name, text in {"gh": GH, "git": GIT}.items():
            (self.root / "bin" / name).write_text(text)
            (self.root / "bin" / name).chmod(0o755)
        tree = self.tree()
        self.main, self.merge = dict(tree), dict(tree)
        self.trees, self.touched = {"PRHEAD": {**tree, "tools/check.sh": "9" * 40}}, {}
        self.runs = [self.a_run(-9 * 3600, "MAIN"), self.a_run(-3600, "MAIN"), self.a_run(1800, "MAIN")]
        self.verdicts, self.rows, self.extra, self.same = [], [], {}, []
        self.refs = {}

    def a_run(self, after, sha, **how):
        """A run of the batch checker on main, created that many seconds after the verdict."""
        return {"created_at": self.iso(after), "head_sha": sha, "path": ".github/workflows/batch-check.yml", "head_branch": "main", "event": "schedule",
                "repository": {"full_name": "o/r"}, "head_repository": {"full_name": "o/r"}, **how}

    def iso(self, after):
        return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(self.t + after))

    def git(self, *a):
        return subprocess.check_output(["git", "-C", str(self.base), "-c", "user.name=t", "-c", "user.email=t@t", *a], text=True)

    def write(self, files):
        for p, text in files.items():
            (self.base / p).parent.mkdir(parents=True, exist_ok=True)
            (self.base / p).write_text(text)

    def commit(self, files=()):
        self.write(dict(files))
        self.git("add", "-A")
        self.git("commit", "-qm", "main", "--allow-empty")

    def tree(self):
        return {line.split("\t")[1]: line.split()[2] for line in self.git("ls-tree", "-r", "HEAD").splitlines()}

    def add(self, pr, path=PROOF, listed=True, **v):
        head = f"{pr:040x}"
        self.verdicts.append({"pr": pr, "head": head, "merge": "c" * 40, "verdict": "accepted", "reason": "kernel accepted; axioms within propext",
                              "problem": path.split("/")[1][:-5], "kind": "open", "polarity": "proof", "t": self.t, **v})
        self.refs[pr] = head
        if listed:
            self.rows.append(f"{pr} {head} {RUN} {path} {int(time.time()) + 3600}")
        (self.root / "done" / f"pr.{pr}.{head}").touch()
        return head

    def go(self, run=None, artifact=None, conflict=()):
        self.commit({".github/merger-batch-again.tsv": "# list\n" + "\n".join(self.same + self.rows) + "\n"})
        data = io.BytesIO()
        with zipfile.ZipFile(data, "w") as z:
            z.writestr("verdicts.jsonl", "".join(json.dumps(v) + "\n" for v in self.verdicts))
        (self.fx / "a.zip").write_bytes(data.getvalue())
        meta = {"id": int(RUN), "path": ".github/workflows/batch-check.yml", "head_branch": "main", "event": "schedule", "status": "completed",
                "repository": {"full_name": "o/r"}, "head_repository": {"full_name": "o/r"}, **(run or {})}
        art = {"id": 9, "name": "bcensus", "expired": False, "workflow_run": {"id": int(RUN)}, **(artifact or {})}
        api = {f"repos/o/r/actions/runs/{RUN}": meta, f"repos/o/r/actions/runs/{RUN}/artifacts?name=bcensus&per_page=100": {"artifacts": [art]},
               "repos/o/r/actions/artifacts/9/zip": f"file:{self.fx / 'a.zip'}", "trees": {"MAIN": self.main, "c" * 40: self.merge, **self.trees}, "runs": self.runs, "touched": self.touched, **self.extra}
        (self.fx / "api.json").write_text(json.dumps(api))
        (self.fx / "refs").write_text("".join(f"{h}\trefs/pull/{n}/head\n" + ("" if n in conflict else f"{'d' * 40}\trefs/pull/{n}/merge\n")
                                              for n, h in self.refs.items()) or f"{'e' * 40}\trefs/pull/1/head\n")
        env = {**os.environ, "FX": str(self.fx), "ROOT": str(self.root), "REPO": "o/r", "FLOOR": str(int(time.time()) - 10800),
               "START": str(int(time.time())), "PATH": f"{self.root / 'bin'}:{os.environ['PATH']}"}
        (self.root / "batchv").mkdir(exist_ok=True)
        (self.root / "batchv/last_full").write_text(str(int(time.time())))
        # (a newest artifact is there in real life; its absence only ends the pass early)
        (self.root / "restored-queue.tsv").write_text("x\n")
        (self.root / "queue.tsv").touch()
        done = subprocess.run(["bash", str(self.base / "tools/batch_verdicts.sh")], env=env, text=True, capture_output=True, timeout=90)
        self.err = done.stderr
        return [line.split("\t") for line in done.stdout.splitlines()]

    def mark(self, name):
        return bool(list((self.root / "done").glob(name)))

    def refused(self, pr, why):
        """Never given; the head goes back to the batch checker for a new check."""
        self.assertEqual(self.go(), [], self.err)
        self.assertTrue(self.mark(f"againcheck.{pr}.*"), self.err)
        self.assertFalse(self.mark(f"pr.{pr}.*") or self.mark(f"again.{pr}.*"))
        self.assertIn(why, (self.root / "vlog.txt").read_text())

    def untouched(self, pr, **how):
        """Not given, and its answered mark stays."""
        self.assertEqual(self.go(**how), [], self.err)
        self.assertTrue(self.mark(f"pr.{pr}.*"))
        self.assertFalse(self.mark("again*"))

    def test_given_once(self):
        head = self.add(7)
        (row,) = self.go()
        vid = f"b7-{head[:12]}-r{self.t + 1}"
        self.assertEqual((row[0], row[1], row[2], row[5:]), (vid, head, "3", ["success", "batch #7", "batch"]))
        verdict = json.loads((self.root / "batch" / vid / "verdict.json").read_text())
        self.assertEqual((verdict["verdict"], verdict["problem"]), ("accepted", "mo-9"))
        self.assertEqual((self.root / "batch" / vid / "pr.txt").read_text(), "7\n")
        self.assertFalse(self.mark("pr.7.*"))
        calls = (self.fx / "gh.log").read_text().count("contents/")
        # still in the queue: the same row, its files kept, nothing read again
        self.assertEqual(self.go(), [row])
        (self.root / "queue.tsv").write_text("\t".join(row) + "\n")
        self.assertEqual(self.go(), [])
        self.assertEqual((self.fx / "gh.log").read_text().count("contents/"), calls)
        # reviewed: never again
        (self.root / "queue.tsv").write_text("")
        (self.root / "done" / f"{vid}.3").touch()
        self.assertEqual(self.go(), [])
        (self.root / "done" / f"pr.7.{head}").touch()
        self.assertEqual(self.go(), [])

    def test_new_runner_keeps_a_given_row(self):
        self.add(7)
        (row,) = self.go()
        shutil.rmtree(self.root / "batchv")
        shutil.rmtree(self.root / "batch")
        (self.root / "batch").mkdir()
        for mark in (self.root / "done").iterdir():   # (names only)
            mark.write_text("")
        self.assertEqual(self.go(), [row])
        self.assertTrue((self.root / "batch" / row[0] / "verdict.json").exists())

    def test_new_runner_with_changed_ground_gives_nothing(self):
        self.add(7)
        self.assertEqual(len(self.go()), 1)
        shutil.rmtree(self.root / "batchv")
        self.commit({"statements/mo-9.lean": "changed\n"})
        self.assertEqual(self.go(), [])
        self.assertFalse(self.mark("againcheck*"))   # (it was given: not judged anew here)

    def test_head_moved_closed_or_conflict(self):
        self.add(7)
        self.untouched(7, conflict=(7,))
        self.refs[7] = "f" * 40
        self.untouched(7)
        self.refs = {8: "f" * 40}
        self.untouched(7)

    def test_only_our_own_run_on_main(self):
        for run in ({"path": ".github/workflows/check-proof.yml"}, {"head_branch": "x"}, {"event": "pull_request"}, {"status": "in_progress"},
                    {"head_repository": {"full_name": "eve/r"}}, {"id": 502}):
            self.setUp()
            self.add(7)
            self.assertEqual(self.go(run=run), [], run)
            self.assertTrue(self.mark("againcheck.7.*"))
        for artifact in ({"name": "bv-7"}, {"expired": True}, {"workflow_run": {"id": 502}}):
            self.setUp()
            self.add(7)
            self.assertEqual(self.go(artifact=artifact), [], artifact)

    def test_not_that_accept(self):
        for v in ({"verdict": "rejected"}, {"problem": "mo-8"}, {"checker": "remote", "env_commit": "b" * 40}, {"reason": ""}, {"merge": None},
                  {"head": "9" * 40}, {"t": int(time.time()) - 8 * 86400}, {"t": int(time.time()) + 900}):
            self.setUp()
            self.add(7, **v)
            self.refs[7] = f"{7:040x}"
            self.refused(7, "no such accept")

    def test_later_rejection_wins(self):
        head = self.add(7)
        self.verdicts.append({**self.verdicts[0], "verdict": "rejected", "t": self.t + 60})
        self.assertEqual(self.verdicts[1]["head"], head)
        self.refused(7, "no such accept")

    def test_checker_changed(self):
        for f in ("tools/check.sh", "tools/oma_guard.lean", "tools/oma_audit.lean", "tools/oma_stage.lean", "tools/batch_check.sh"):
            self.setUp()
            self.add(7)
            self.main[f] = "1" * 40
            self.refused(7, f)

    def test_checker_changed_at_any_time_it_could_be_judged(self):
        old = "tools/check.sh"
        for when, given in ((-9 * 3600, 0), (-3600, 0), (1800, 0), (-20 * 3600, 1), (9 * 3600, 1)):   # (before the last run a job's life earlier; after the next)
            self.setUp()
            self.add(7)
            self.trees["OLD"] = {**self.main, old: "1" * 40}
            self.runs = sorted([r for r in self.runs if r["created_at"] != self.iso(when)] + [self.a_run(when, "OLD")], key=lambda r: r["created_at"])
            self.assertEqual(len(self.go()), given, when)
            self.assertEqual(self.mark("againcheck.7.*"), not given)

    def test_checker_that_came_and_went_between_two_runs(self):
        for when, given in ((-5 * 3600, 0), (-15 * 3600, 1)):
            self.setUp()
            self.add(7)
            self.trees["MID"] = {**self.main, "tools/check.sh": "1" * 40}
            self.touched = {"tools/check.sh": [{"sha": "MID", "commit": {"committer": {"date": self.iso(when)}}}]}
            self.assertEqual(len(self.go()), given, when)

    def test_main_of_that_time_not_known(self):
        self.add(7)
        for how in ({"event": "pull_request"}, {"head_branch": "x"}, {"head_repository": {"full_name": "eve/r"}}, {"path": ".github/workflows/x.yml"}):
            self.setUp()
            self.add(7)
            self.runs = [{**r, **how} for r in self.runs]
            self.refused(7, "its checker is not known")
        self.setUp()
        self.add(7)
        self.runs = self.runs[1:]   # (none old enough)
        self.refused(7, "its checker is not known")

    def test_list_of_commits_by_date_is_never_asked(self):
        self.add(7)
        self.assertEqual(len(self.go()), 1)   # (it names a contributor's commit with another tools/check.sh)
        self.assertNotIn("until=", (self.fx / "gh.log").read_text())

    def test_one_held_for_long_stops_no_other(self):
        for n in range(20, 29):
            self.add(n, f"proofs/Erdos{n}.x.lean")
        self.assertEqual(len(self.go()), 8)
        old = time.time() - 7 * 3600
        for mark in (self.root / "done").glob("again.20.*"):
            os.utime(mark, (old, old))
        self.assertEqual(len(self.go()), 9)

    def test_checker_version_read_and_found_alike(self):
        self.add(7)
        self.main["tools/batch_check.sh"] = "1" * 40
        self.same = ["same tools/batch_check.sh " + "1" * 40]
        self.assertEqual(len(self.go()), 1)

    def test_pin(self):
        for pin, given in (("a" * 40, 1), ("b" * 40, 0)):   # (the catalogue changes daily; its pin decides)
            self.setUp()
            self.add(7)
            self.main["data/catalog.json"] = "2" * 40
            (self.fx / "old").write_text(json.dumps({"meta": {"upstreamCommit": pin}}))
            now = self.tree()["data/catalog.json"]
            self.extra = {f"repos/o/r/git/blobs/{'2' * 40}": f"file:{self.fx / 'old'}", f"repos/o/r/git/blobs/{now}": f"file:{self.base / 'data/catalog.json'}"}
            self.assertEqual(len(self.go()), given)
            self.assertEqual(self.mark("againcheck.7.*"), not given)

    def test_statement_or_parent_changed(self):
        for path, changed in ((PROOF, "statements/mo-9.lean"), (STEP, "reductions/oeis-a1.R1.lean"), (STEP, "statements/oeis-a1.lean")):
            for then in ("3" * 40, None):
                self.setUp()
                self.add(7, path)
                self.merge.pop(changed)
                if then:
                    self.merge[changed] = then
                self.refused(7, changed)

    def test_parent_gone_from_main(self):
        self.add(7, STEP)
        self.git("rm", "-q", "reductions/oeis-a1.R1.lean")
        self.refused(7, "reductions/oeis-a1.R1.lean")

    def test_upstream_problem_has_no_statement_file(self):
        self.add(7, "proofs/Erdos1.erdos_1.lean")
        self.assertEqual(len(self.go()), 1)

    def test_path_taken(self):
        self.add(7)
        self.commit({PROOF: "someone's\n"})
        self.untouched(7)

    def test_flagged_or_settled(self):
        for file, data in (("content/open_review.json", {"flagged": {"oeis-a1": "vacuous"}}), ("content/community_review.json", {"flagged": {"oeis-a1": "x"}}),
                           ("data/settled_elsewhere/oeis.json", {"entries": {"oeis-a1": {}}}), ("data/settled_elsewhere.json", {"entries": {"oeis-a1.R1.H2": {}}}),
                           ("data/status_overrides.json", {"entries": [{"id": "oeis-a1", "status": "solved"}]})):
            self.setUp()
            self.add(7, STEP)
            self.commit({file: json.dumps(data)})
            self.untouched(7)

    def test_switch(self):
        for text in ("off", "", "proofs statements", "reductions"):
            self.setUp()
            self.add(7)
            self.commit({".github/merger-one-file-batch": text + "\n"})
            self.untouched(7)
        self.setUp()
        self.add(7, RED)
        self.merge["reductions/oeis-a1.R1.lean"] = self.main["reductions/oeis-a1.R1.lean"]
        self.untouched(7)
        self.commit({".github/merger-one-file-batch": "proofs reductions\n"})
        self.assertEqual(len(self.go()), 1)

    def test_expired_or_malformed_line(self):
        head = self.add(7)
        for line in (f"7 {head} {RUN} {PROOF} {int(time.time()) - 1}", f"7 {head} {RUN} {PROOF} {int(time.time()) + 30 * 86400}",
                     f"7 {head[:12]} {RUN} {PROOF} {int(time.time()) + 60}", f"7 {head} {RUN} proofs/../x.lean {int(time.time()) + 60}"):
            self.rows = [line]
            self.untouched(7)

    def test_unreadable_is_tried_again(self):
        self.add(7)
        good, self.merge = self.merge, None   # (HTTP 502)
        self.untouched(7)
        self.merge = good
        self.assertEqual(len(self.go()), 1)

    def test_one_unreadable_does_not_hold_the_others(self):
        self.add(7, merge="b" * 40)   # (its commit cannot be read)
        self.add(8, "proofs/Erdos8.x.lean")
        self.assertEqual([r[6] for r in self.go()], ["batch #8"])
        self.assertTrue(self.mark("pr.7.*"))

    def test_what_was_read_is_kept(self):
        self.add(7, STEP)
        self.merge["reductions/oeis-a1.R1.lean"] = self.main["reductions/oeis-a1.R1.lean"]
        self.assertEqual(len(self.go()), 1)
        kept = json.loads((self.root / "batchv/again" / f"ground-{'c' * 40}.json").read_text())
        self.assertEqual(set(kept), {"reductions/oeis-a1.R1.lean", "statements/oeis-a1.lean"})

    def left(self, row, ago):
        """The review of that row set it aside for something that can pass (tools/verdict_one.sh), this long ago."""
        pr = row[6].split("#")[1]
        (self.root / "done" / f"{row[0]}.3").touch()
        (self.root / "done" / f"pr.{pr}.{row[1]}").touch()
        (self.root / "done" / f"later.{pr}.{row[1]}.{int(time.time()) - ago}").touch()

    def test_set_aside_is_given_again_after_a_wait(self):
        head = self.add(7)
        (row,) = self.go()
        self.left(row, 3 * 3600 - 60)
        self.assertEqual(self.go(), [])
        self.assertTrue(self.mark("pr.7.*"))
        for mark in (self.root / "done").glob("later.*"):
            mark.unlink()
        self.left(row, 3 * 3600 + 60)
        (again,) = self.go()
        self.assertEqual(again[0], f"b7-{head[:12]}-r{self.t + 2}")   # (an id of its own)
        self.assertEqual(again[1:4], row[1:4])
        self.assertFalse(self.mark("pr.7.*") or self.mark("later.*"))
        self.assertEqual(self.go(), [again])   # (in flight: the same row, not one more)
        # a new runner has the names of the marks only
        shutil.rmtree(self.root / "batchv")
        shutil.rmtree(self.root / "batch")
        (self.root / "batch").mkdir()
        self.assertEqual(self.go(), [again])
        self.assertTrue((self.root / "batch" / again[0] / "verdict.json").exists())
        # set aside again, then answered for good: no fourth time
        self.left(again, 4 * 3600)
        (third,) = self.go()
        self.assertEqual(third[0], f"b7-{head[:12]}-r{self.t + 3}")
        (self.root / "done" / f"{third[0]}.3").touch()
        (self.root / "done" / f"pr.7.{head}").touch()
        self.assertEqual(self.go(), [])

    def test_set_aside_waits_while_the_switch_is_off(self):
        self.add(7)
        (row,) = self.go()
        self.left(row, 4 * 3600)
        self.write({".github/merger-one-file-batch": "off\n"})
        self.assertEqual(self.go(), [])
        self.assertTrue(self.mark("pr.7.*") and self.mark("later.7.*"))
        self.write({".github/merger-one-file-batch": "proofs reductions\n"})
        self.assertEqual(len(self.go()), 1)

    def test_set_aside_is_checked_as_a_new_one(self):
        self.add(7)
        (row,) = self.go()
        self.left(row, 4 * 3600)
        self.commit({"proofs/mo-9.lean": "landed\n"})
        self.assertEqual(self.go(), [])
        self.assertTrue(self.mark("pr.7.*"))

    def test_set_aside_comes_after_the_others_and_counts(self):
        self.rows = []
        for n in range(19, 31):
            self.add(n, f"proofs/Erdos{n}.x.lean")
        rows = self.go()
        for r in rows[:3]:
            self.left(r, 4 * 3600)
        rows = self.go()   # 19, 20 and 21 wait behind 27, 28 and 29
        self.assertEqual(sorted(r[6] for r in rows), [f"batch #{n}" for n in range(22, 30)])

    def test_eight_at_a_time_oldest_first(self):
        self.rows = []
        for n in range(30, 18, -1):
            self.add(n, f"proofs/Erdos{n}.x.lean")
        rows = self.go()
        self.assertEqual(sorted(r[6] for r in rows), [f"batch #{n}" for n in range(19, 27)])
        for r in rows[:3]:
            (self.root / "done" / (r[0] + ".3")).touch()
        rows = self.go()
        self.assertEqual(len(rows), 8)
        self.assertEqual(max(r[6] for r in rows), "batch #29")


if __name__ == "__main__":
    unittest.main()
