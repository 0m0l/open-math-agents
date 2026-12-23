"""verdict_one.sh: a proof filed before main's copy of its file (23 Dec 2026). GitHub's list of such a pull request says
"added" for good; when the proof is shorter by the shortest-proof rule it lands and is credited as a replacement, and any
other one is refused as before. The real verdict_one.sh, git_merge.sh (a group, and one alone), lint.py, prooflen.py and
credit.sh, against a local repository; only GitHub's API and the site are stand-ins. Run: python3 -I tests/test_added_replace.py"""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time
import unittest

REPO = Path(__file__).resolve().parents[1]
FILE = "proofs/mo-9.lean"
GH = r'''#!/usr/bin/env python3
import base64, json, os, re, subprocess, sys
a, top = sys.argv[1:], os.environ["TOP"]
open(top + "/gh.log", "a").write(" ".join(a) + "\n")
def out(value):
    if "--jq" in a:
        sys.exit(subprocess.run(["jq", "-r", a[a.index("--jq") + 1]], input=json.dumps(value), text=True).returncode)
    print(json.dumps(value)); sys.exit(0)
def git(*args):
    return subprocess.run(["git", "-C", top + "/origin.git", *args], capture_output=True)
p = a[1] if a[:1] == ["api"] and len(a) > 1 else ""
if any(x.startswith(("body=", "labels[]=", "state=")) for x in a): sys.exit(0)
if p == "repos/o/r/pulls/7": out(json.load(open(top + "/pr.json")))
if p.startswith("repos/o/r/pulls/7/files"): out(json.load(open(top + "/files.json")))
if m := re.fullmatch(r"repos/o/r/contents/([^?]+)\?ref=(.+)", p):
    if os.environ.get("UNREADABLE") and m[2] != json.load(open(top + "/pr.json"))["head"]["sha"]: sys.exit("gh: HTTP 502")
    spec = f"{m[2]}:{m[1]}"
    oid = git("rev-parse", "-q", "--verify", spec)
    if oid.returncode: sys.exit("gh: Not Found (HTTP 404)")
    out({"type": "file", "path": m[1], "sha": oid.stdout.decode().strip(), "encoding": "base64",
         "content": base64.b64encode(git("cat-file", "blob", spec).stdout).decode()})
if p.startswith("repos/o/r/commits?sha=main&path=statements/mo-9.lean&") and os.environ.get("OMA_PREREQ_CACHE"): out([{"sha": "1" * 40}])
if m := re.fullmatch(r"repos/o/r/commits/([0-9a-f]{40})", p):
    head = json.load(open(top + "/pr.json"))["head"]["sha"]
    out({"sha": m[1], "parents": [{"sha": "0" * 40}, {"sha": head}], "commit": {"message": "mo-9 (#7)"}, "files": []})
sys.exit("gh: HTTP 502")
'''
CURL = r'''#!/usr/bin/env python3
import os, sys
if not any(x.endswith("/api/verdict") for x in sys.argv): sys.exit(7)
open(os.environ["TOP"] + "/credits", "a").write(open(sys.argv[-1].lstrip("@")).read().replace("\n", " ") + "\n")
print('{"ok": true}')
'''


def length(text):
    with tempfile.NamedTemporaryFile("w", suffix=".lean") as f:
        f.write(text)
        f.flush()
        return int(subprocess.check_output(["python3", "-I", str(REPO / "tools/prooflen.py"), f.name]))


def proof(size, fill="a", says="type_of% @Q.main", head=""):
    """A proof of exactly `size` characters by the rule."""
    text = lambda n: f'{head}import Mathlib\n\n-- a comment\ntheorem OMA.solution : {says} := by\n  exact f{"".join(chr(10) + "    " + fill * min(60, n - i) for i in range(0, n, 60))}\n'
    made = text(size - length(text(0)))
    assert length(made) == size, (length(made), size)
    return made


class AddedReplaceTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.top, self.n = Path(temp.name), 0

    def git(self, *args, cwd=None):
        return subprocess.check_output(["git", "-c", "user.name=t", "-c", "user.email=t@t", "-C", str(cwd or self.seed), *args], text=True).strip()

    def commit(self, files, message):
        for path, text in files.items():
            (self.seed / path).parent.mkdir(parents=True, exist_ok=True)
            (self.seed / path).write_text(text)
        self.git("add", "-A")
        self.git("commit", "-qm", message)
        return self.git("rev-parse", "HEAD")

    def publish(self, *files):
        """main as it is now, or with one more file set each."""
        for one in files:
            self.commit(one, "someone else's (#5)")
        self.git("push", "-q", "origin", "HEAD:main")
        return self.git("rev-parse", "HEAD")

    def filed(self, mine, git_list=False):
        """Pull request 7: `mine` added on an old main, before main has any copy."""
        self.n += 1
        self.root = self.top / str(self.n)
        self.seed, self.origin = self.root / "seed", self.root / "origin.git"
        self.seed.mkdir(parents=True)
        subprocess.run(["git", "init", "-q", "--bare", "-b", "main", str(self.origin)], check=True)
        for key in ("allowFilter", "allowAnySHA1InWant"):
            self.git("config", f"uploadpack.{key}", "true", cwd=self.origin)
        self.git("init", "-q", "-b", "main")
        self.git("remote", "add", "origin", self.origin.as_uri())
        shutil.copytree(REPO / "tools", self.seed / "tools", ignore=shutil.ignore_patterns("__pycache__"))
        (self.seed / "tools/merge_by_git").touch()
        self.commit({"data/twins.json": "{\"pairs\": []}", "data/catalog.json": json.dumps({"problems": [{"id": "mo-9", "kind": "open", "module": "Mathlib", "decl": "Q.main"}]}),
                     "content/open_review.json": "{}", "content/community_review.json": "{}", "content/proposals/x.json": "{}",
                     "content/physics/problems/x.json": "{}", "statements/x.lean": "s\n", "reductions/x.R1.lean": "r\n", "proofs/x.lean": "p\n",
                     ".github/merger-push-gap": "0\n"}, "main")
        self.publish()
        self.git("checkout", "-qb", "pr")
        self.head = self.commit({FILE: mine}, "proof")
        self.git("push", "-q", "origin", "HEAD:refs/pull/7/head")
        if git_list:   # GitHub's test merge, made before main had the file
            merge = self.git("commit-tree", "pr^{tree}", "-p", "main", "-p", self.head, "-m", "merge")
            self.git("push", "-q", "origin", f"{merge}:refs/pull/7/merge")
        self.git("checkout", "-q", "main")

    def runner(self, old=None):
        """The dispatcher's checkout, and a slot without proofs/, at main (or at `old`, read a moment ago)."""
        for name in ("base", "work_1"):
            shutil.rmtree(self.root / name, ignore_errors=True)
        at = old or self.git("rev-parse", "main", cwd=self.origin)
        self.slot = self.root / "work_1"
        (self.slot / "artifact").mkdir(parents=True)
        for where, more in (self.root / "base", ()), (self.slot / "base", ("--filter=blob:none",)):
            subprocess.run(["git", "clone", "-q", "--no-checkout", "--depth", "1", *more, self.origin.as_uri(), str(where)], check=True)
            if old:
                self.git("fetch", "-q", "--depth", "1", *more, "origin", at, cwd=where)
            if more:
                self.git("sparse-checkout", "set", "--no-cone", "/*", "!/proofs/", cwd=where)
            self.git("checkout", "-q", "-B", "main", at, cwd=where)
        if old:
            (self.root / "base_refreshed_at").write_text(f"{int(time.time())} {at}\n")

    def review(self, env=None, switch=None, alone=False):
        (self.root / "done").mkdir(exist_ok=True)
        if switch is not None:
            (self.root / "base/.github/merger-added-replace").write_text(switch + "\n")
        (self.slot / "artifact/pr.txt").write_text("7\n")
        (self.slot / "artifact/verdict.json").write_text(json.dumps({"verdict": "accepted", "reason": "ok", "problem": "mo-9"}))
        (self.root / "pr.json").write_text(json.dumps({
            "number": 7, "state": "open", "title": "mo-9", "base": {"ref": "main", "repo": {"full_name": "o/r"}}, "merged": False,
            "head": {"sha": self.head, "repo": {"full_name": "alice/r"}}, "changed_files": 1, "draft": False, "body": "",
            "created_at": "2026-12-08T07:00:00Z", "labels": [], "user": {"login": "alice", "id": 5}, "html_url": "https://github.com/o/r/pull/7"}))
        blob = self.git("rev-parse", f"{self.head}:{FILE}")
        (self.root / "files.json").write_text(json.dumps([{"filename": FILE, "status": "added", "sha": blob,
                                                           "contents_url": f"https://api.github.com/repos/o/r/contents/{FILE}?ref={self.head}"}]))
        tools = self.root / "bin"
        tools.mkdir(exist_ok=True)
        for name, text in ("gh", GH), ("curl", CURL):
            (tools / name).write_text(text)
            (tools / name).chmod(0o755)
        for name in ("gh.log", "credits"):
            (self.root / name).write_text("")
        full = {k: v for k, v in os.environ.items() if not k.startswith(("OMA_", "MERGER_", "CREDIT_", "GITHUB_", "ACTIONS_"))}
        full |= {"REPO": "o/r", "HEAD_SHA": self.head, "RUN_URL": "https://example.invalid/run", "RUN_ID": "7", "RUN_ATTEMPT": "3",
                 "TOP": str(self.root), "GITHUB_WORKSPACE": str(self.root), "GH_GET_PAUSE": "0", "LINT_LIVE_PAUSE": "0", "MERGER_V2": "1", "MERGER_V3": "1",
                 "RELINT": str(self.slot / "relint.json"), "OMA_FILED_EARLY_RULE_AT": "2027-01-01T00:00:00Z", "OMA_COMMENT_EVERY": "0",
                 "OMA_LANDED_NOTE": str(self.root / "landed"),
                 "OMA_WRITER_TURN": str(self.root / "writer-turns/7"), "PATH": f"{tools}:{os.environ['PATH']}", **({"OMA_MERGE_ALONE": "1"} if alone else {}), **(env or {})}
        done = subprocess.run(["bash", "base/tools/verdict_one.sh"], cwd=self.slot, env=full, text=True, capture_output=True, timeout=300)
        self.env, self.rc, self.out = full, done.returncode, done.stdout + done.stderr
        self.said = [l for l in (self.root / "gh.log").read_text().splitlines() if "/comments" in l]
        self.credits = [json.loads(l) for l in (self.root / "credits").read_text().splitlines()]

    def on_main(self):
        return self.git("rev-parse", f"main:{FILE}", cwd=self.origin)

    def assert_landed(self, how="modified"):
        self.assertEqual((self.rc, self.said), (0, []), self.out)
        self.assertEqual(self.on_main(), self.git("rev-parse", f"{self.head}:{FILE}"), self.out)
        self.assertEqual(self.git("rev-parse", "main^2", cwd=self.origin), self.head)
        self.assertEqual(self.git("diff", "--name-status", "main^1", "main", cwd=self.origin), ("M" if how == "modified" else "A") + f"\t{FILE}")
        self.assertEqual([(c["pr"], c["handle"], c["files"]) for c in self.credits], [(7, "alice", [{"filename": FILE, "status": how}])], self.out)

    def assert_refused(self, words, before):
        self.assertEqual((self.rc, len(self.said), self.credits, self.on_main()), (0, 1, [], before), self.out)
        self.assertIn(words, (self.root / "gh.log").read_text())

    def assert_waits(self, before):
        self.assertEqual((self.rc, self.said, self.credits, self.on_main()), (1, [], [], before), self.out)
        self.assertIn("retried in ten minutes (file list read through the REST API)", self.out)
        self.assertEqual((self.root / "writer-turns/7").read_text(), f"7\t{FILE}\n")

    def forget(self):
        """GitHub refuses main's copy from now on (a slot has no old proof on its disk): the file is there, its text is not."""
        (self.origin / "objects" / self.on_main()[:2] / self.on_main()[2:]).unlink()

    ON_MAIN = f"Not merged: `{FILE}` is already on main (someone else's proof was merged first)."

    def test_the_four(self):
        for mine, main, ways in (250, 2746, (False, True)), (3842, 6108, (True,)), (125, 1941, (False,)), (42957, 47156, (False, True)):
            for alone in ways:
                with self.subTest(mine=mine, main=main, alone=alone):
                    self.filed(proof(mine))
                    self.publish({FILE: proof(main, "b")})
                    self.runner()
                    self.review(alone=alone)
                    self.assert_landed()

    def test_the_list_of_git(self):
        for mine, lands in (250, True), (2700, False):
            self.filed(proof(mine), git_list=True)
            self.publish({FILE: proof(2746, "b")})
            self.runner()
            before = self.on_main()
            self.review()
            self.assertNotIn("/pulls/7/files", (self.root / "gh.log").read_text())
            self.assert_landed() if lands else self.assert_refused(self.ON_MAIN, before)

    def test_not_shorter_is_refused_as_before(self):
        old = proof(1000, "b")
        for mine, ways in ((old, (False, True)), (proof(1000), (False, True)), (proof(951), (False,)), (proof(1400), (True,)),
                           ("-- another comment\n" + old, (False,))):   # (950: 5% shorter)
            for alone in ways:
                self.filed(mine)
                self.publish({FILE: old})
                self.runner()
                before = self.on_main()
                self.review(alone=alone)
                self.assert_refused(self.ON_MAIN, before)
                self.assertFalse((self.root / f"done/asreplace.7.{self.head}").exists())
        self.filed(proof(950))
        self.publish({FILE: old})
        self.runner()
        self.review()
        self.assert_landed()

    def test_another_statement_is_rejected(self):
        for says in "True", "type_of% @Q.other":
            self.filed(proof(250, says=says))
            self.publish({FILE: proof(2746, "b")})
            self.runner()
            before = self.on_main()
            self.review()
            self.assert_refused("**REJECTED**: lint (trusted re-check): must contain exactly one", before)

    def test_headers_are_kept(self):
        kept = "-- Credit: @zoe `and` others\n"
        for head, lands in ("", False), (kept, False), (kept + "-- Source: a paper\n", True):
            self.filed(proof(250, head=head))
            self.publish({FILE: proof(2746, "b", head=kept + "-- Source: a paper\n")})
            self.runner()
            before = self.on_main()
            self.review()
            if lands:
                self.assert_landed()
                continue
            named = "`-- Source: a paper`" if head else "`-- Credit: @zoe and others`, `-- Source: a paper`"   # (as code: nobody is notified)
            self.assert_refused("must preserve existing `-- Credit:` and `-- Source:` header lines; missing: " + named + ".", before)

    def test_main_got_it_during_the_review(self):
        for alone in False, True:
            for mine, main in (250, 2746), (2746, 2746):
                self.filed(proof(mine))
                old = self.git("rev-parse", "main")
                self.publish({FILE: proof(main, "b")})
                self.runner(old)   # (the main it reads does not have the file; the landing finds it)
                before = self.on_main()
                self.review(alone=alone)
                if mine == main:
                    self.assert_refused(self.ON_MAIN, before)
                    continue
                self.assert_waits(before)
                self.runner()   # the next review, on a newer main
                self.review(alone=alone)
                self.assert_landed()

    def test_a_shorter_one_landed_meanwhile(self):
        for alone in False, True:
            self.filed(proof(1000))
            old = self.publish({FILE: proof(2746, "b")})
            self.publish({FILE: proof(900, "c")})
            self.runner(old)
            before = self.on_main()
            self.review(alone=alone)
            self.assert_refused("Not merged: a proof of `mo-9` at least as short was merged on main meanwhile", before)

    def test_main_got_a_header_meanwhile(self):
        """The review's main had no "-- Credit:" line, the landing's has one: the landing asks for it too."""
        for alone in False, True:
            for head in "", "-- Credit: someone\n":   # (with that line, it lands: only the header decides)
                self.filed(proof(1000, head=head))
                old = self.publish({FILE: proof(2746, "b")})
                self.publish({FILE: proof(2600, "c", head="-- Credit: someone\n")})
                self.runner(old)
                before = self.on_main()
                self.review(alone=alone)
                if head:
                    self.assert_landed()
                    continue
                self.assertEqual((self.credits, self.on_main()), ([], before), self.out)
                self.assertIn("replacement proof removed -- Credit: or -- Source: header lines", self.out)

    def test_mains_copy_not_read(self):
        self.filed(proof(250))
        old = self.git("rev-parse", "main")
        self.publish({FILE: proof(2746, "b")})
        self.runner()
        shutil.rmtree(self.root / "base/.git/objects/pack")   # (the dispatcher's checkout does not have it either)
        before = self.on_main()
        self.git("update-ref", "refs/pull/7/head", self.head, cwd=self.origin)
        self.git("fetch", "-q", "--depth", "1", "origin", "refs/pull/7/head", cwd=self.slot / "base")
        self.review(env={"UNREADABLE": "1"})
        self.assert_waits(before)
        self.assertIn("could not be compared", self.out)
        # the same when only the landing finds the file
        self.runner(old)
        self.git("fetch", "-q", "--depth", "1", "origin", "refs/pull/7/head", cwd=self.slot / "base")
        self.review(env={"UNREADABLE": "1"})
        self.assert_waits(before)

    def test_mains_copy_not_read_at_the_landing(self):
        """The file is on main but its text cannot be read there: that is not an absent file, and nothing lands."""
        for alone in False, True:
            for seen, now in (2746, 900), (2746, 2700), (None, 900):   # (what the review's main had, what the landing's main has)
                with self.subTest(alone=alone, seen=seen, now=now):
                    self.filed(proof(1000))
                    old = self.publish({FILE: proof(seen, "b")}) if seen else self.git("rev-parse", "main")
                    self.publish({FILE: proof(now, "c")})
                    self.runner(old)
                    before = self.on_main()
                    self.forget()
                    self.review(alone=alone, env={"UNREADABLE": "1"})
                    self.assertEqual((self.rc, self.said, self.credits, self.on_main()), (1, [], [], before), self.out)

    def test_compared_once(self):
        """Compared on this disk and not shorter: refused at once, whether or not GitHub gives main's copy."""
        self.filed(proof(1000))
        self.publish({FILE: proof(900, "b")})
        self.runner()
        before = self.on_main()
        self.git("fetch", "-q", "--depth", "1", "origin", self.head, cwd=self.slot / "base")
        self.git("fetch", "-q", "--depth", "1", "origin", "main", cwd=self.root / "base")
        self.review(env={"UNREADABLE": "1"})
        self.assert_refused(self.ON_MAIN, before)

    def test_main_lost_its_copy(self):
        """Judged as a replacement, then main's copy was removed: what lands is an addition, and is credited as one."""
        for again in False, True:   # (in the same review; in a later one)
            for alone in False, True:
                with self.subTest(again=again, alone=alone):
                    self.filed(proof(250))
                    old = self.publish({FILE: proof(2746, "b")})
                    self.git("rm", "-q", FILE)
                    self.git("commit", "-qm", "removed")
                    self.publish()
                    self.runner(None if again else old)
                    if again:
                        (self.root / "done").mkdir()
                        (self.root / f"done/asreplace.7.{self.head}").touch()
                    self.review(alone=alone)
                    self.assert_landed("added")
                    self.assertFalse((self.root / f"done/asreplace.7.{self.head}").exists())

    def test_where_it_applies(self):
        """Proofs filed as new files only, and never while another writer than the merger's own landing is in charge."""
        text = (REPO / "tools/verdict_one.sh").read_text()
        rule = text[text.index("added_replace_on() {"):text.index("\nmain_copy() {")]
        (self.top / "base/.github").mkdir(parents=True)
        usual = {"MODE": "new", "FPATH": FILE, "GITHUB_WORKSPACE": str(self.top), "PATH": os.environ["PATH"]}
        for more, on in (({}, True), ({"WRITER_ADMISSION": "use"}, False), ({"WRITER_ADMISSION": "shadow"}, False), ({"PUBLISHER_MODE": "use"}, False),
                         ({"FPATH": "statements/mo-9.lean"}, False), ({"FPATH": "reductions/mo-9.R1.lean"}, False), ({"MODE": "replace"}, False),
                         ({"GITHUB_WORKSPACE": ""}, False)):
            done = subprocess.run(["bash", "-uc", rule + "\nadded_replace_on"], env={**usual, **more}, capture_output=True, text=True)
            self.assertEqual(done.returncode == 0, on, (more, done.stderr))

    def test_switched_off(self):
        for how in {"switch": "off"}, {"env": {"MERGER_ADDED_REPLACE": "0"}}:
            self.filed(proof(250))
            old = self.git("rev-parse", "main")
            self.publish({FILE: proof(2746, "b")})
            before = self.on_main()
            for main in None, old:
                self.runner(main)
                self.review(**how)
                self.assert_refused(self.ON_MAIN, before)
        self.review(switch="on")
        self.assert_waits(before)

    def test_its_own_landing_not_confirmed(self):
        """It landed, but its review did not hear of it: the next one credits a replacement, and nothing lands twice."""
        self.filed(proof(250))
        self.publish({FILE: proof(2746, "b")})
        self.runner()
        self.review()
        self.assert_landed()
        tip = self.git("rev-parse", "main", cwd=self.origin)
        self.runner()
        self.review()
        self.assertIn("merged by git (earlier grouped push)", self.out)
        self.assert_landed()
        self.assertEqual(self.git("rev-parse", "main", cwd=self.origin), tip)

    def test_a_later_try_of_the_credit(self):
        self.filed(proof(250))
        self.publish({FILE: proof(2746, "b")})
        self.runner()
        self.review()
        self.assert_landed()
        tip = self.git("rev-parse", "main", cwd=self.origin)
        record = json.loads((self.root / "pr.json").read_text())
        (self.root / "pr.json").write_text(json.dumps({**record, "state": "closed", "merged": True, "merge_commit_sha": tip}))
        for mark, status in (True, "modified"), (False, "added"):
            if not mark:
                (self.root / f"done/asreplace.7.{self.head}").unlink()
            (self.root / "credits").write_text("")
            done = subprocess.run(["bash", "base/tools/credit.sh", "7"], cwd=self.slot, env=self.env, text=True, capture_output=True)
            self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
            self.assertEqual(json.loads((self.root / "credits").read_text())["files"], [{"filename": FILE, "status": status}])

    def test_filed_before_its_statement(self):
        """Being a replacement now does not lift the rule for proofs filed before their statement was merged."""
        self.filed(proof(250))
        self.publish({FILE: proof(2746, "b")})
        self.runner()
        before, cache = self.on_main(), self.root / "prerequisites"
        cache.mkdir()
        (cache / hashlib.sha256(b"o/r\0statements/mo-9.lean").hexdigest()).write_text(
            "o/r\tstatements/mo-9.lean\t" + "1" * 40 + "\tat2 2026-12-08T09:00:00Z\n")
        self.review(env={"OMA_PREREQ_CACHE": str(cache), "OMA_FILED_EARLY_RULE_AT": "2026-11-30T09:35:32Z"})
        self.assert_refused("filed before its prerequisite", before)

    def test_a_new_file_is_new(self):
        for alone in False, True:
            self.filed(proof(250))
            self.runner()
            self.review(alone=alone)
            self.assertEqual((self.rc, self.said), (0, []), self.out)
            self.assertEqual([c["files"] for c in self.credits], [[{"filename": FILE, "status": "added"}]])
            self.assertFalse((self.root / f"done/asreplace.7.{self.head}").exists())


if __name__ == "__main__":
    unittest.main()
