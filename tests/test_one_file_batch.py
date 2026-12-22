"""verdict_one.sh: a "[batch]" pull request that holds one file (22 Dec 2026). With .github/merger-one-file-batch on main an
accept of the batch checker for it is merged and credited exactly as under an ordinary title; everything else a "[batch]",
"[infra]" or "[site]" title covers is left as before. Never merged twice, never credited twice with the batch job
(tools/batch_pr.sh), whose landings are the commits "[batch] ..." on main."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

REPO = Path(__file__).resolve().parents[1]
SKIP = "skip: infrastructure proposal or batch"
GH = """#!/bin/sh
printf '%s\\n' "$*" >> "$GH_LOG"
case "$*" in
  "api repos/example/test/pulls/7")
    n=$(( $(cat "$GH_LOG.n" 2>/dev/null || echo 0) + 1 )); echo "$n" > "$GH_LOG.n"
    if [ "$n" -gt 1 ] && [ -e "$PR_JSON.later" ]; then cat "$PR_JSON.later"; else cat "$PR_JSON"; fi ;;
  "api repos/example/test/pulls/7/files") cat "$FILES_JSON" ;;
  "api repos/example/test/commits/"*) [ -e "$PR_JSON.commit" ] && cat "$PR_JSON.commit" ;;
  "api repos/example/test/commits?"*) echo "0 -" ;;
  *"/comments -f body="*|*"/labels -f labels[]="*) ;;
  "api -X PUT repos/example/test/pulls/7/merge"*) echo '{"merged": true, "sha": "0000000000000000000000000000000000000001"}' ;;
  *) exit 1 ;;
esac
"""
# the merge and the credit, as verdict_one.sh calls them: what they are given is what is merged and credited
GITMERGE = """printf 'title=%s|file=%s|mode=%s|pr=%s|head=%s\\n' "$TITLE" "$FPATH" "$MODE" "$PR" "$HEAD_SHA" >> "$CALLS"
if [ -n "$GM_RC" ]; then echo "$GM_SAY" >&2; exit "$GM_RC"; fi
echo 00000000000000000000000000000000000000aa
"""
CREDIT = """jq -c --arg n "$1" --arg m "$MERGE_SHA" --slurpfile f "$CREDIT_FILES" \\
  '{n: $n, merge: $m, who: .user.login, id: .user.id, url: .html_url, opened: .created_at, files: [$f[0][].filename]}' "$CREDIT_PR" >> "$CALLS.credit"
echo '{"ok": true}'
"""


class OneFileBatchTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.n = 0

    def git(self, *args, cwd=None):
        return subprocess.check_output(["git", "-C", str(cwd or self.source), *args], text=True).strip()

    def commit(self, files, message):
        for path, text in files.items():
            (self.source / path).parent.mkdir(parents=True, exist_ok=True)
            (self.source / path).write_text(text)
        self.git("add", ".")
        self.git("commit", "-qm", message)
        return self.git("rev-parse", "HEAD")

    def run_verdict(self, title, files=None, switch="proofs", verdict="accepted", mode="batch", pr=None, later=None,
                    main=None, after=None, env=None, rest=None, gm=("", ""), flagged=(), verdict_extra=None,
                    head_repo={"full_name": "alice/test"}):
        """files: the head's; main: files on main before it; after: (files, message) landed on main since, by the batch job."""
        files = files or {"proofs/mo-9.lean": "proof\n"}
        self.n += 1
        root = self.root / str(self.n)
        self.source, slot, bin_ = root / "origin", root / "work_1", root / "bin"
        for d in (self.source, slot / "artifact", bin_):
            d.mkdir(parents=True)
        self.slot, self.calls = slot, root / "calls"
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.email", "t@example.com")
        self.git("config", "user.name", "t")
        self.git("config", "uploadpack.allowFilter", "true")
        self.git("config", "uploadpack.allowAnySHA1InWant", "true")
        base = self.commit({"README": "main\n", "statements/mo-9.lean": "s\n", "reductions/.keep": "", "data/.keep": "",
                            "content/open_review.json": json.dumps({"flagged": {i: "vacuous" for i in flagged}}),
                            "content/community_review.json": "{}", **(main or {})}, "main")
        self.git("checkout", "-qb", "pr")
        head = self.head = self.commit(files, "proof")
        self.git("checkout", "-q", "main")
        merge = self.git("commit-tree", "pr^{tree}", "-p", base, "-p", head, "-m", "merge")
        self.git("update-ref", "refs/pull/7/merge", merge)
        self.git("update-ref", "refs/pull/7/head", head)
        if after:
            tree = self.git("rev-parse", "pr^{tree}")
            landed = self.landed = self.git("commit-tree", tree, "-p", base, "-p", head, "-m", after)
            self.git("reset", "-q", "--hard", landed)
        subprocess.run(["git", "clone", "-q", self.source.as_uri(), "base"], cwd=slot, check=True)
        b = slot / "base"
        for path, text in {"data/catalog.json": '{"problems": []}', "tools/merge_by_git": "", "tools/git_merge.sh": GITMERGE,
                           "tools/credit.sh": CREDIT, "tools/lint.py":
                           'import json\nprint(json.dumps({"ok": True, "errors": [], "polarity": "proof", "type": "proof", "kind": "open"}))\n'}.items():
            (b / path).parent.mkdir(exist_ok=True)
            (b / path).write_text(text)
        top = root / "base/.github"   # the dispatcher's checkout of main: where the switch is read
        top.mkdir(parents=True)
        if switch is not None:
            (top / "merger-one-file-batch").write_text(switch + "\n")
        (slot / "artifact/pr.txt").write_text("7\n")
        (slot / "artifact/verdict.json").write_text(json.dumps({"verdict": verdict, "reason": "kernel accepted",
                                                                "problem": None, **(verdict_extra or {})}))
        record = {"number": 7, "state": "open", "title": title, "base": {"ref": "main", "repo": {"full_name": "example/test"}},
                  "head": {"sha": head, "repo": head_repo}, "changed_files": len(files), "draft": False,
                  "created_at": "2026-12-20T07:00:00Z", "labels": [], "user": {"login": "alice", "id": 5, "type": "User"},
                  "html_url": "https://github.com/example/test/pull/7"}
        for key, value in (pr or {}).items():
            record[key] = value
        (root / "pr.json").write_text(json.dumps(record))
        if later is not None:
            (root / "pr.json.later").write_text(json.dumps({**record, **later}))
        if rest is not None:
            self.git("update-ref", "-d", "refs/pull/7/merge")
            (root / "files.json").write_text(json.dumps(rest(head)))
        # (flock: the comment gate, descriptor 6, stays closed)
        for name, text in {"gh": GH, "flock": '#!/bin/sh\ncase "$*" in *" 6") exit 1 ;; esac\n'}.items():
            (bin_ / name).write_text(text)
            (bin_ / name).chmod(0o755)
        log = root / "gh.log"
        log.write_text("")
        full = {**os.environ, "REPO": "example/test", "HEAD_SHA": head, "RUN_URL": "https://example.invalid/run", "RUN_ID": "b7",
                "RUN_ATTEMPT": "3", "GH_LOG": str(log), "PR_JSON": str(root / "pr.json"), "FILES_JSON": str(root / "files.json"),
                "GITHUB_WORKSPACE": str(root), "CALLS": str(self.calls), "GM_RC": str(gm[0]), "GM_SAY": gm[1], "GH_GET_PAUSE": "0",
                "VERDICT_MODE": mode, "RELINT": str(slot / "relint.json"), "OMA_FILED_EARLY_RULE_AT": "2000-01-01T00:00:00Z",
                "OMA_ORDER_TICKET": str(root / "ticket"), "PATH": str(bin_) + os.pathsep + os.environ["PATH"], **(env or {})}
        for name in ("OMA_PREREQ_CACHE", "OMA_ORDER_ROW", "CREDIT_RETRY_FILE", "OMA_LATE_CREDIT_ONLY"):
            if name not in (env or {}):
                full.pop(name, None)
        done = subprocess.run(["bash", str(REPO / "tools/verdict_one.sh")], cwd=slot, env=full, text=True, capture_output=True)
        self.rc, self.out, self.gh = done.returncode, done.stdout + done.stderr, log.read_text()
        self.merges = self.calls.read_text().splitlines() if self.calls.exists() else []
        credit = Path(str(self.calls) + ".credit")
        self.credits = [json.loads(x) for x in credit.read_text().splitlines()] if credit.exists() else []
        self.ticket = (root / "ticket.path").read_text().strip() if (root / "ticket.path").exists() else None

    def assert_left(self, why=""):
        self.assertIn(SKIP, self.out)
        self.assertIn(why, self.out)
        self.assertEqual((self.rc, self.merges, self.credits, self.ticket), (0, [], [], "none"), self.out)
        for call in ("/comments", "/labels", "/merge", "state=closed"):
            self.assertNotIn(call, self.gh)

    def test_merged_and_credited_as_under_an_ordinary_title(self):
        self.run_verdict("mo-9")
        plain = (self.merges, self.credits, self.rc)
        self.assertEqual(len(plain[0]), 1, self.out)
        self.assertEqual(len(plain[1]), 1, self.out)
        for title in ("[batch] 1 files: mo-9", "  [BATCH] a proof", "\n[batch]"):
            with self.subTest(title=title):
                self.run_verdict(title)
                same = [x.replace(self.head, "H") for x in self.merges]
                self.assertIn("title=|file=proofs/mo-9.lean|mode=new|pr=7|head=H", same, self.out)
                self.assertEqual((len(same), self.credits, self.rc), (1, plain[1], plain[2]), self.out)
        self.assertEqual(plain[1][0], {"n": "7", "merge": "00000000000000000000000000000000000000aa", "who": "alice", "id": 5,
                                       "url": "https://github.com/example/test/pull/7", "opened": "2026-12-20T07:00:00Z",
                                       "files": ["proofs/mo-9.lean"]})

    def test_shorter_proof_replaces(self):
        files = {"proofs/mo-9.lean": "p\n"}
        self.run_verdict("mo-9", files=files, main={"proofs/mo-9.lean": "a much longer proof\n"})
        plain = [x.split("|head=")[0].split("|", 1)[1] for x in self.merges], self.rc
        self.run_verdict("[batch] mo-9", files=files, main={"proofs/mo-9.lean": "a much longer proof\n"})
        self.assertEqual(([x.split("|head=")[0].split("|", 1)[1] for x in self.merges], self.rc), plain, self.out)

    def test_switch(self):
        for switch in (None, "", "off", "on", "all", "proofs statements", "statements", "proofs/ reductions"):
            with self.subTest(switch=switch):
                self.run_verdict("[batch] mo-9", switch=switch)
                self.assert_left()

    def test_reductions_only_when_named(self):
        files = {"reductions/mo-9.R1.lean": "r\n"}
        self.run_verdict("[batch] mo-9.R1", files=files)
        self.assert_left("not one new file in proofs")
        self.run_verdict("mo-9.R1", files=files)
        plain = [x.split("|head=")[0].split("|", 1)[1] for x in self.merges], self.credits
        self.run_verdict("[batch] mo-9.R1", files=files, switch="proofs reductions")
        self.assertEqual(([x.split("|head=")[0].split("|", 1)[1] for x in self.merges], self.credits), plain, self.out)
        self.assertEqual(len(self.credits), 1, self.out)

    def test_other_files_keep_todays_road(self):
        for files in ({"statements/mo-10.lean": "s\n"}, {"tools/x.sh": "x\n"}, {".github/workflows/x.yml": "x\n"},
                      {"proofs/sub/mo-9.lean": "p\n"}, {"proofs/mo-9.txt": "p\n"}, {"README": "changed\n"}):
            with self.subTest(files=files):
                self.run_verdict("[batch] x", files=files, switch="proofs reductions")
                self.assert_left("not one new file")

    def test_two_files(self):
        self.run_verdict("[batch] 2 files", files={"proofs/mo-9.lean": "p\n", "proofs/mo-8.lean": "p\n"})
        self.assert_left()
        # a record without the count (the merger's GraphQL read): the file list says two
        self.run_verdict("[batch] 2 files", files={"proofs/mo-9.lean": "p\n", "proofs/mo-8.lean": "p\n"}, pr={"changed_files": None})
        self.assert_left("not one new file")

    def test_one_file_left_of_a_larger_batch(self):
        # the other file is on main by now, so the diff shows one; the pull request holds two: the batch job's
        self.run_verdict("[batch] 2 files", files={"proofs/mo-9.lean": "p\n", "proofs/mo-8.lean": "q\n"},
                         main={"proofs/mo-8.lean": "q\n"}, pr={"changed_files": None}, later={"changed_files": 2})
        self.assert_left("it holds 2 files")

    def test_never_by_the_title_alone(self):
        for kw in ({"mode": "new"}, {"mode": ""}, {"verdict": "rejected"}, {"verdict": "fault"}):
            with self.subTest(**kw):
                self.run_verdict("[batch] mo-9", **kw)
                self.assert_left()

    def test_ours_are_never_submissions(self):
        for title in ("[infra] faster merger", "[Infra] [batch] x", "[site] 1 files (claim c1)"):
            with self.subTest(title=title):
                self.run_verdict(title)
                self.assertRegex(self.out, r"skip: infra|title starts with \[site\]")
                self.assertEqual((self.merges, self.credits), ([], []), self.out)

    def test_branch_of_this_repository(self):
        self.run_verdict("[batch] mo-9", head_repo={"full_name": "Example/Test"})
        self.assert_left("a branch of this repository")
        self.run_verdict("[batch] mo-9", head_repo=None)   # a fork deleted since: still a submission, as under any title
        self.assertEqual((len(self.merges), len(self.credits)), (1, 1), self.out)

    def test_moved_or_closed_meanwhile(self):
        self.run_verdict("[batch] mo-9", later={"head": {"sha": "1" * 40, "repo": {"full_name": "alice/test"}}})
        self.assertIn("skip: stale (head moved)", self.out)
        self.assertEqual((self.merges, self.credits, self.rc), ([], [], 0), self.out)
        self.run_verdict("[batch] mo-9", later={"state": "closed"})
        self.assertEqual((self.merges, self.credits), ([], []), self.out)
        self.run_verdict("[batch] mo-9", later={"title": "[infra] x"})
        self.assert_left("renamed")

    def test_live_read_that_fails_is_retried(self):
        self.run_verdict("[batch] mo-9", later={"changed_files": None})
        self.assertEqual((self.merges, self.credits, self.rc), ([], [], 1), self.out)
        self.assertNotIn(SKIP, self.out)

    def test_rest_list(self):
        def rest(head):
            return [{"filename": "proofs/mo-9.lean", "status": "added", "contents_url": f"https://api/x?ref={head}"}]
        self.run_verdict("[batch] mo-9", rest=rest)
        self.assertEqual((len(self.merges), len(self.credits)), (1, 1), self.out)
        self.run_verdict("[batch] mo-9", rest=lambda h: [{**rest(h)[0], "contents_url": "https://api/x?ref=" + "2" * 40}])
        self.assertIn("file list read through the REST API for another head", self.out)
        self.assertEqual((self.merges, self.credits, self.rc), ([], [], 1), self.out)

    def test_flagged_statement_held(self):
        self.run_verdict("mo-9", flagged=("mo-9",))
        plain = self.merges, self.credits, self.rc, (self.slot / "order_hold.flag").exists()
        self.run_verdict("[batch] mo-9", flagged=("mo-9",))
        self.assertEqual((self.merges, self.credits, self.rc, (self.slot / "order_hold.flag").exists()), plain, self.out)
        self.assertEqual(plain, ([], [], 0, True), self.out)

    def test_already_on_main(self):
        gm = (2, "already on main (proofs/mo-9.lean)")
        for title in ("mo-9", "[batch] mo-9"):
            with self.subTest(title=title):
                self.run_verdict(title, gm=gm)
                self.assertEqual((len(self.merges), self.credits), (1, []), self.out)

    def test_landed_by_the_batch_job_meanwhile(self):
        gm = (2, "already on main (proofs/mo-9.lean)")
        self.run_verdict("[batch] mo-9", gm=gm, after="[batch] 1 files from @alice (#7)\n\nproofs/mo-9.lean",
                         rest=lambda h: [{"filename": "proofs/mo-9.lean", "status": "added", "contents_url": f"https://api/x?ref={h}"}],
                         env={"HEAD_GRAPH_DEPTH": "50"})
        self.assertEqual(self.credits, [], self.out)      # its credit is the batch job's, under "<pull request>#<file>"
        self.assertNotIn("/comments", self.gh)
        self.assertEqual(self.rc, 0, self.out)

    def test_own_landing_of_a_lost_push_is_credited(self):
        gm = (2, "already on main (proofs/mo-9.lean)")
        rest = lambda h: [{"filename": "proofs/mo-9.lean", "status": "added", "contents_url": f"https://api/x?ref={h}"}]
        self.run_verdict("[batch] mo-9", gm=gm, after="proofs/mo-9.lean (#7)", rest=rest, env={"HEAD_GRAPH_DEPTH": "50"})
        self.assertEqual(len(self.credits), 1, self.out)
        self.assertEqual(self.credits[0]["merge"], self.landed)

    def test_never_through_the_merge_api(self):
        self.run_verdict("mo-9", gm=(1, "push failed"))
        self.assertIn("-X PUT repos/example/test/pulls/7/merge", self.gh)
        self.run_verdict("[batch] mo-9", gm=(1, "push failed"))
        self.assertNotIn("/merge", self.gh)
        self.assertEqual((self.credits, self.rc), ([], 1), self.out)


if __name__ == "__main__":
    unittest.main()
