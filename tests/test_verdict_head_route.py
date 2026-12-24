"""verdict_one.sh reads the one-file rule from refs/pull/<n>/head before refs/pull/<n>/merge (.github/batch-head-routes).

Reading a merge ref, or GET pulls/<n> mergeable, makes GitHub build and write a test merge. While the switch is on
main, the merger proves the changed file from the head (tools/batch_heads.py files) and reads the merge ref only when
the head cannot prove it. Each case runs the real verdict_one.sh twice, with the head route and with the merge ref, and
the decision, the reason and every GitHub call must be the same. The merge API (only a fallback after a failed merge by
git) is tried at most twice.

Intake batch (.github/merger-intake, tools/merger_intake.sh): a record written by tools/merger_intake.py from GraphQL
answers stands for pulls/<n>, the changed files and the head fetch; the lint reads the dispatcher's main through
alternates. The decision must be the one of today's path, with no git transport and no pulls/<n> read; a blob whose
bytes do not hash to its id, a truncated blob, a stale record or a head that moved take today's path."""
import fcntl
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
GH = """#!/bin/sh
printf '%s\\n' "$*" >> "$GH_LOG"
case "$*" in
  "api repos/example/test/pulls/7") cat "$PR_JSON" ;;
  "api repos/example/test/pulls/7/files") echo '[{"filename":"proofs/New.lean","status":"added","contents_url":"https://api.github.com/repos/example/test/contents/proofs/New.lean?ref='"$HEAD_SHA"'"}]' ;;
  "api repos/example/test/contents/proofs/New.lean?ref=$HEAD_SHA --jq "*)
    echo 5389ecd09caee5c664540519f308971acf38f614
    echo base64
    echo dGhlb3JlbSB0IDogVHJ1ZSA6PSB0cml2aWFsCg==
    exit "$CONTENTS_RC" ;;
  "api repos/example/test/contents/"*"?ref=main --jq .sha")
    [ -z "$ON_MAIN" ] || { echo "$ON_MAIN"; exit 0; }
    echo 'gh: Not Found (HTTP 404)' >&2; exit 1 ;;
  "api repos/example/test/contents/proofs/New.lean?ref=main --jq "*)   # (main's copy, as long as the head's: compared before the refusal)
    [ -n "$ON_MAIN" ] || exit 1
    echo "$ON_MAIN"; echo base64; echo dGhlb3JlbSB0IDogVHJ1ZSA6PSB0cml2aWFsCg== ;;
  "api -X PUT repos/example/test/pulls/7/merge"*)
    [ -z "$MERGE_FORBIDDEN" ] || { echo 'gh: Resource not accessible by integration (HTTP 403)'; exit 1; }
    [ -e "$MERGE_REFUSED" ] || { echo '{"sha": "0000000000000000000000000000000000000001"}'; exit 0; }
    echo 'gh: Base branch was modified. Review and try the merge again. (HTTP 405)'; exit 1 ;;
  "api -X POST repos/example/test/actions/runs/1/rerun") [ "$ALLOW_RERUN" = 1 ] ;;
  *"/comments -f body="*) ;;
  "pr merge 7"*) echo 'GraphQL: Resource not accessible by integration (mergePullRequest)'; exit 1 ;;
  *) exit 1 ;;
esac
"""
LONG = "theorem t : True := by\n" + "".join(f"  have h{i} : True := trivial\n" for i in range(12)) + "  trivial\n"
SHORT = "theorem t : True := trivial\n"
MERGED_BY_GIT = "#!/bin/sh\necho 0000000000000000000000000000000000000002\n"   # git_merge.sh: merged


class HeadRouteTest(unittest.TestCase):
    attempt = 1
    allow_rerun = False
    current_head = None
    why = "the reason"
    NEW_CHECK = "checker produced no verdict: GitHub refused this check's reads (HTTP 429)"   # only a REST check writes it

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.source, self.bin = self.root / "origin", self.root / "bin"
        for d in (self.source, self.bin):
            d.mkdir(parents=True)
        self.git("init", "-q", "-b", "main")
        for key, value in (("user.email", "t@example.com"), ("user.name", "t"), ("uploadpack.allowFilter", "true"),
                           ("uploadpack.allowAnySHA1InWant", "true")):
            self.git("config", key, value)
        self.write("README", "main\n")
        self.write("proofs/Old.lean", LONG)
        self.write("statements/S.lean", "theorem s : True := trivial\n")
        for d in ("reductions", "data"):   # main always has these: lint checks them out from main
            self.write(d + "/.keep", "")
        self.commit("main")
        self.write("statements/T.lean", "theorem t : True := trivial\n")
        self.commit("main moves")
        (self.bin / "gh").write_text(GH)
        (self.bin / "gh").chmod(0o755)
        # git as the reviews run it, with every transport operation logged (and --no-lazy-fetch dropped where this git
        # predates it: 2.44)
        real = shutil.which("git")
        lazy = subprocess.run([real, "--no-lazy-fetch", "version"], capture_output=True).returncode == 0
        (self.bin / "git").write_text(
            "#!/usr/bin/env bash\n"
            "for a in \"$@\"; do case $a in fetch|ls-remote|push) printf '%s\\n' \"$*\" >> \"${GIT_LOG:-/dev/null}\"; break ;; esac; done\n"
            # GitHub unreachable for a read of main (FAIL_MAIN_FETCH)
            "[[ -z ${FAIL_MAIN_FETCH:-} || \"$*\" != *'fetch -q '*'--depth 1 origin main'* ]] || exit 128\n"
            # GitHub's git backend refusing a fetch of the pull request's head (FAILFAST_PULL_HEAD)
            "[[ -z ${FAILFAST_PULL_HEAD:-} || \"$*\" != *'fetch -q '*'--depth 1 origin refs/pull/'*'/head' ]] ||"
            " { echo 'remote: gitmon refuses to schedule us: fail-fast:network' >&2; exit 128; }\n"
            + ("" if lazy else 'a=(); for x in "$@"; do [[ $x == --no-lazy-fetch ]] || a+=("$x"); done; set -- "${a[@]}"\n')
            + f'exec {real} "$@"\n')
        (self.bin / "git").chmod(0o755)
        (self.bin / "sleep").write_text("#!/bin/sh\nexit 0\n")   # the merge API's pause between attempts
        (self.bin / "sleep").chmod(0o755)

    def git(self, *args):
        return subprocess.check_output(["git", "-C", str(self.source), *args], text=True).strip()

    def write(self, path, text):
        (self.source / path).parent.mkdir(parents=True, exist_ok=True)
        (self.source / path).write_text(text)

    def commit(self, message):
        self.git("add", "-A")
        self.git("commit", "-qm", message)
        return self.git("rev-parse", "HEAD")

    def pull(self, files, parent="main~1", merge_ref=True):
        """refs/pull/7/head: one commit on parent writing files ({path: text}); and GitHub's test merge into main"""
        self.git("checkout", "-q", "--detach", parent)
        for path, text in files.items():
            self.write(path, text)
        head = self.commit("submission")
        self.git("checkout", "-q", "main")
        self.git("update-ref", "refs/pull/7/head", head)
        if merge_ref:
            tree = self.git("merge-tree", "--write-tree", "main", head)
            self.git("update-ref", "refs/pull/7/merge", self.git("commit-tree", tree, "-p", "main", "-p", head, "-m", "m"))
        else:
            subprocess.run(["git", "-C", str(self.source), "update-ref", "-d", "refs/pull/7/merge"], check=True)
        return head

    def verdict(self, head, verdict, routes, refused=False, keep_graph=False, advertise_at_lint=None, shared=None,
                busy=False, fail_diff=False, fail_contents=False, shared_depth=1, intake=None, record=None, warm_main="main",
                lint=None, current_head=None, extra_env=None, rc=None, git_merge=None, keep_intake=False, merge_by_git=True,
                ws_files=None, tools=(), slot_files=None):
        ws = self.root / ("ws-on" if routes else "ws-off")
        kept = (("head-graph.git", "head-graph.git.lock") if keep_graph else ()) + (("intake",) if keep_intake else ())
        for name in kept:   # the shared graph and its lock (same inode, so a lock held on it stays held)
            os.replace(ws / name, self.root / name)
        shutil.rmtree(ws, ignore_errors=True)
        ws.mkdir()
        for name in kept:
            os.replace(self.root / name, ws / name)
        slot = ws / "work_1"
        (slot / "artifact").mkdir(parents=True)
        subprocess.run(["git", "clone", "-q", "--depth", "1", self.source.as_uri(), "base"], cwd=slot, check=True)
        base = slot / "base"
        (base / "data").mkdir(exist_ok=True)
        (base / "data/catalog.json").write_text('{"problems": []}')
        (base / "tools").mkdir(exist_ok=True)
        shutil.copy(REPO / "tools/batch_heads.py", base / "tools")
        if fail_diff:
            (base / "tools/batch_heads.py").write_text("raise SystemExit(1)\n")
        shutil.copy(REPO / "tools/prooflen.py", base / "tools")
        if advertise_at_lint is not None:
            # Move the test remote only when the worker asks for the lint base.
            (base / "tools/verify_writer_head.py").write_text(
                "import subprocess\n"
                f"repo = {str(self.source)!r}\n"
                f"subprocess.run(['git', '-C', repo, 'update-ref', 'refs/heads/main', {advertise_at_lint!r}], check=True)\n"
                "main = subprocess.check_output(['git', '-C', repo, 'rev-parse', 'main'], text=True).strip()\n"
                "print(main + '\\trefs/heads/main')\n")
        (base / "tools/lint.py").write_text(lint or
            'import json\nprint(json.dumps({"ok": True, "errors": [], "polarity": "proof", "type": "proof", "kind": "closed"}))\n')
        shutil.copy(REPO / "tools/merger_intake.sh", base / "tools")
        for name in tools:   # (more of the slot's tools, e.g. merger_spacing.sh for the publisher's switch)
            shutil.copy(REPO / "tools" / name, base / "tools")
        if git_merge is not None:   # merge by git (tools/merge_by_git), with this git_merge.sh
            if merge_by_git:   # (else git_merge.sh is only the fallback after a merge API "not accessible")
                (base / "tools/merge_by_git").write_text("")
            (base / "tools/git_merge.sh").write_text(git_merge)
        if intake:
            # the dispatcher's checkout of main (refresh()), its main noted for the reviews, and the switch
            subprocess.run(["git", "clone", "-q", self.source.as_uri(), "base"], cwd=ws, check=True)
            warm = self.git("rev-parse", warm_main)
            (ws / "intake-main").write_text(f"{warm} {int(time.time())}\n")
            (ws / "base/.github").mkdir(parents=True)
            (ws / "base/.github/merger-intake").write_text(f"{intake} 4102444800\n")
            if record is not None:
                (ws / "intake").mkdir(exist_ok=True)
                (ws / "intake" / f"7.{head}.json").write_text(json.dumps(record))
        else:
            (ws / "base/.github").mkdir(parents=True)
            if shared:
                subprocess.run(["git", "init", "-q", ws / "base"], check=True)
                subprocess.run(["git", "-C", ws / "base", "fetch", "-q", f"--depth={shared_depth}",
                                self.source.as_uri(), shared], check=True)
                subprocess.run(["git", "-C", ws / "base", "update-ref", "HEAD", shared], check=True)
                lock = (ws / "base.lock").open("a")
                self.addCleanup(lock.close)
                if busy:
                    fcntl.flock(lock, fcntl.LOCK_EX)
        if routes:
            shutil.copy(REPO / ".github/batch-head-routes", ws / "base/.github")
        for name, text in (ws_files or {}).items():   # (workspace files: a switch of the dispatcher's main)
            (ws / name).parent.mkdir(parents=True, exist_ok=True)
            (ws / name).write_text(text)
        for name, text in (slot_files or {}).items():   # (the review checkout's own files: its switches and tools)
            (base / name).parent.mkdir(parents=True, exist_ok=True)
            (base / name).write_text(text)
        (slot / "artifact/pr.txt").write_text("7\n")
        (slot / "artifact/verdict.json").write_text(json.dumps({"verdict": verdict, "reason": self.why}))
        pr = {"number": 7, "state": "open", "base": {"ref": "main"}, "head": {"sha": current_head or self.current_head or head},
              "changed_files": 1, "created_at": "2026-11-29T07:00:00Z", "draft": False, "labels": [], "title": "p",
              "user": {"login": "someone"}}
        (ws / "pr.json").write_text(json.dumps(pr))
        log = ws / "gh.log"
        log.write_text("")
        git_log = ws / "git.log"
        git_log.write_text("")
        refused_flag = ws / "refused"
        if refused:
            refused_flag.touch()
        env = {**os.environ, "REPO": "example/test", "HEAD_SHA": head, "RUN_URL": "https://example.invalid/run",
               "RUN_ID": "1", "RUN_ATTEMPT": str(self.attempt), "ALLOW_RERUN": str(int(self.allow_rerun)),
               "GH_LOG": str(log), "PR_JSON": str(ws / "pr.json"),
               "MERGE_REFUSED": str(refused_flag), "GITHUB_WORKSPACE": str(ws), "OMA_COMMENT_EVERY": "0",
               "OMA_RERUN_GATE": str(self.root / "rerun-gate"), "OMA_RERUN_EVERY": "0",
               "GIT_LOG": str(git_log),
               "OMA_FILED_EARLY_RULE_AT": "2100-01-01T00:00:00Z", "GH_GET_PAUSE": "0",
               "CONTENTS_RC": "1" if fail_contents else "0",
               "PATH": str(self.bin) + os.pathsep + os.environ["PATH"], **(extra_env or {})}
        env.setdefault("MERGE_FORBIDDEN", "")
        for name in ("OMA_PREREQ_CACHE", "OMA_ORDER_TICKET", "OMA_ORDER_MODE", "RUNNER_TEMP", "REMERGE", "GH_TOKEN_BASE", "GH_BIN",
                     "MERGER_INTAKE_MAX_AGE", "MERGER_INTAKE_MAIN_AGE"):
            if name not in (extra_env or {}):
                env.pop(name, None)
        result = subprocess.run(["bash", REPO / "tools/verdict_one.sh"], cwd=slot, env=env, text=True,
                                capture_output=True)
        self.assertEqual(result.returncode, int(fail_contents) if rc is None else rc, result.stdout + result.stderr)
        read = lambda name: (slot / name).read_text() if (slot / name).exists() else ""
        return {"proof_fault": (slot / "proof-fault.flag").exists(),
                "rerun": (slot / "rerun.flag").exists(), "decision": read("decision.txt"),
                "reason": read("reason.txt"), "calls": log.read_text(),
                "headref": "headref=" in result.stdout, "remerge": (slot / "remerge.flag").exists(),
                "lint_local": "lintlocal=" in result.stdout, "lint_remote": "lintremote=" in result.stdout,
                "lint_reused": "lintreuse=" in result.stdout, "statement": read("base/statements/S.lean"),
                "transport": git_log.read_text(), "out": result.stdout, "stale": (slot / "stale.flag").exists(),
                "dropped": (ws / "intake" / f"7.{head}.off").exists(),
                "checked": {p: read("base/" + p) for p in ("proofs/New.lean", "proofs/Old.lean")}}

    def same_both_ways(self, head, verdict, head_route=True, refused=False):
        on, off = self.verdict(head, verdict, True, refused), self.verdict(head, verdict, False, refused)
        self.assertEqual(on["headref"], head_route)
        self.assertFalse(off["headref"])
        for key in ("decision", "reason", "calls", "remerge"):
            self.assertEqual(on[key], off[key], key)
        return on

    def test_accepted_new_proof(self):
        out = self.same_both_ways(self.pull({"proofs/New.lean": SHORT}), "accepted")
        self.assertTrue(out["decision"].startswith("accepted\nproofs/New.lean\n"))
        self.assertEqual(out["calls"].count("-X PUT repos/example/test/pulls/7/merge"), 1)

    def test_merge_api_switch(self):
        # .github/merger-api-merge: the merge API instead of git_merge.sh, never for a file main already has
        head = self.pull({"proofs/New.lean": SHORT})
        def run(switch, on_main="", **kw):
            env = {"OMA_WRITER_SPACING": "1", "ON_MAIN": on_main, "OMA_WRITER_CLOCK": str(self.root / "clock"),
                   "OMA_MAIN_LOCK": str(self.root / "lock")}
            (self.root / "clock").write_text("0\n")
            return self.verdict(head, "accepted", True, git_merge=MERGED_BY_GIT, tools=("merger_spacing.sh",), extra_env=env,
                                ws_files={"base/.github/merger-api-merge": switch}, **kw)
        put = "-X PUT repos/example/test/pulls/7/merge"
        on = run("use 5 4102444800\n")
        self.assertEqual(on["calls"].count(put), 1)
        self.assertNotIn("merged by git", on["out"])
        self.assertTrue(on["decision"].startswith("accepted\nproofs/New.lean\n"))
        dup = run("use 5 4102444800\n", on_main="5389ecd09caee5c664540519f308971acf38f614")
        self.assertNotIn(put, dup["calls"])
        self.assertIn("already on main", dup["reason"])
        off = run("use 5 1600000000\n")
        self.assertNotIn(put, off["calls"])
        self.assertIn("merged by git", off["out"])

    def test_graph_holding_main_needs_no_lock(self):
        # Every review reads the shared graph while the switch is on: one that already holds this main must not queue
        # behind a slot that is fetching (head-graph.lock held here for the whole second run).
        head = self.pull({"proofs/New.lean": SHORT})
        self.assertTrue(self.verdict(head, "accepted", True)["headref"])
        ws = self.root / "ws-on"
        with open(ws / "head-graph.git.lock", "a") as held:
            fcntl.flock(held, fcntl.LOCK_EX)
            out = self.verdict(head, "accepted", True, keep_graph=True)
        self.assertTrue(out["headref"])
        self.assertTrue(out["decision"].startswith("accepted\nproofs/New.lean\n"))

    def test_lint_reuses_only_the_still_advertised_main(self):
        self.write("data/catalog.json", '{"problems": []}')
        self.write("reductions/R.lean", "import Mathlib\n")
        main = self.commit("lint inputs")
        head = self.pull({"proofs/New.lean": SHORT}, parent=main)
        same = self.verdict(head, "accepted", True, advertise_at_lint=main)
        self.assertTrue(same["headref"] and same["lint_reused"])
        self.write("statements/S.lean", "-- newer prerequisite\n")
        newer = self.commit("update prerequisite")
        self.git("reset", "--hard", main)
        moved = self.verdict(head, "accepted", True, advertise_at_lint=newer)
        self.assertTrue(moved["headref"])
        self.assertFalse(moved["lint_reused"])
        self.assertEqual(moved["statement"], "-- newer prerequisite\n")

    def test_files_api_can_reuse_exact_live_checkout(self):
        main = self.git("rev-parse", "main")
        head = self.pull({"proofs/New.lean": SHORT}, merge_ref=False)
        out = self.verdict(head, "accepted", False, advertise_at_lint=main)
        self.assertIn("pulls/7/files", out["calls"])
        self.assertIn("contents/proofs/New.lean?ref=" + head, out["calls"])
        self.assertTrue(out["lint_reused"])
        self.assertTrue(out["decision"].startswith("accepted\nproofs/New.lean\n"))

    def test_files_api_reuses_checked_blob_when_diff_falls_back(self):
        body = "-- exact pull head\n" + SHORT
        head = self.pull({"proofs/New.lean": body}, merge_ref=False)
        out = self.verdict(head, "accepted", True, fail_diff=True)
        self.assertIn("pulls/7/files", out["calls"])
        self.assertNotIn("/contents/", out["calls"])
        self.assertEqual((self.root / "ws-on/work_1/base/proofs/New.lean").read_text(), body)
        self.assertTrue(out["decision"].startswith("accepted\nproofs/New.lean\n"))

    def test_failed_contents_stops_before_lint_refresh_and_writes(self):
        main = self.git("rev-parse", "main")
        head = self.pull({"proofs/New.lean": SHORT}, merge_ref=False)
        out = self.verdict(head, "accepted", False, advertise_at_lint="main~1", fail_contents=True)
        self.assertIn("contents/proofs/New.lean?ref=" + head, out["calls"])
        self.assertNotRegex(out["calls"], r"-X |/comments|/merge")
        self.assertEqual(self.git("rev-parse", "main"), main)
        self.assertFalse(out["lint_remote"] or out["lint_reused"])
        self.assertFalse((self.root / "ws-off/work_1/base/proofs/New.lean").exists())

    def test_live_main_can_come_from_dispatcher_only_on_exact_match(self):
        self.write("data/catalog.json", '{"problems": []}')
        self.write("reductions/R.lean", "import Mathlib\n")
        main = self.commit("lint inputs")
        head = self.pull({"proofs/New.lean": SHORT}, parent=main)
        self.write("statements/S.lean", "-- fresh statement\n")
        new = self.commit("new prerequisite")
        # A local fetch needs a common negotiation tip. Keep the shallow
        # dispatcher as a fallback case, then include the slot's main in the positive fixture.
        for shared, depth, busy, expected in ((main, 1, False, False), (new, 2, True, False),
                                              (new, 1, False, False), (new, 2, False, True)):
            self.git("reset", "--hard", main)
            result = self.verdict(head, "accepted", True, advertise_at_lint=new, shared=shared, busy=busy,
                                  shared_depth=depth)
            self.assertEqual(result["lint_local"], expected)
            self.assertEqual(result["lint_remote"], not expected)
            self.assertEqual(result["statement"], "-- fresh statement\n")
            self.assertTrue(result["decision"].startswith("accepted\nproofs/New.lean\n"))
            slot = self.root / "ws-on/work_1/base"
            shutil.rmtree(self.root / "ws-on/base")
            self.assertFalse((slot / ".git/objects/info/alternates").exists())
            subprocess.run(["git", "--no-lazy-fetch", "-C", slot, "cat-file", "-e",
                            new + ":statements/S.lean"], check=True)

    def test_no_merge_ref_needed(self):
        out = self.verdict(self.pull({"proofs/New.lean": SHORT}, merge_ref=False), "accepted", True)
        self.assertTrue(out["headref"])
        self.assertTrue(out["decision"].startswith("accepted\nproofs/New.lean\n"))
        self.assertNotIn("pulls/7/files", out["calls"])

    def test_shorter_replacement(self):
        out = self.same_both_ways(self.pull({"proofs/Old.lean": SHORT}), "accepted")
        self.assertTrue(out["decision"].startswith("accepted\nproofs/Old.lean\n"))
        self.assertTrue(out["decision"].rstrip().endswith("replace"))
        self.assertIn("ACCEPTED: shorter proof", out["calls"])

    def test_replacement_not_shorter(self):
        out = self.same_both_ways(self.pull({"proofs/Old.lean": LONG.replace("trivial\n", "trivial \n", 1)}), "accepted")
        self.assertIn("already proved: `proofs/Old.lean` is on main", out["reason"])
        self.assertNotIn("/merge", out["calls"])

    def test_fault_reports_only_confirmed_retry_requests(self):
        head = self.pull({"proofs/New.lean": SHORT})
        self.why = self.NEW_CHECK
        for attempt, allowed in [(1, True), (1, False), (2, True), (3, True)]:
            with self.subTest(attempt=attempt, allowed=allowed):
                self.attempt, self.allow_rerun = attempt, allowed
                out = self.verdict(head, "fault", False)
                calls = out["calls"]
                self.assertEqual(calls.count("/rerun"), int(attempt < 3))
                self.assertNotIn("/merge", calls)
                self.assertEqual(out["reason"], "")
                self.assertEqual(calls.count("/comments"), 1)
                self.assertIn("**FAULT** on our side", calls)
                self.assertIn("same commit and file", calls)
                self.assertIn("gave no verdict", calls)
                self.assertIn(head, calls)
                self.assertIn("https://example.invalid/run", calls)
                self.assertNotIn("refused this check", calls)
                self.assertNotRegex(calls, r"Three attempts failed|has been notified|Pushing any new commit")
                requested = allowed and attempt < 3
                self.assertEqual(out["rerun"], requested)
                self.assertEqual(out["proof_fault"], not requested)
                self.assertEqual("requested a rerun" in calls, requested)
                self.assertEqual("does not confirm completion" in calls, requested)
                self.assertEqual("No automatic retry confirmed" in calls, not requested)

    def test_fault_rerun_asks_with_the_jobs_token(self):
        # gh as the merger exports it: the App's token, which may not re-run a workflow; the job's own token may
        head = self.pull({"proofs/New.lean": SHORT})
        real = self.root / "gh-by-token"
        real.write_text('#!/bin/sh\necho "$GH_TOKEN $*" >> "$TOKEN_LOG"\n[ "$GH_TOKEN" = job ]\n')
        real.chmod(0o755)
        self.allow_rerun, self.why = False, self.NEW_CHECK
        for token, requested in (("job", True), ("other", False)):
            with self.subTest(token=token):
                used = self.root / f"tokens-{token}"
                out = self.verdict(head, "fault", False,
                                   extra_env={"GH_TOKEN_BASE": token, "GH_BIN": str(real), "TOKEN_LOG": str(used)})
                self.assertEqual(used.read_text(), f"{token} api -X POST repos/example/test/actions/runs/1/rerun\n")
                self.assertEqual(out["calls"].count("/rerun"), int(not requested))   # gh's own token, only after a refusal
                self.assertEqual(out["rerun"], requested)
                self.assertEqual("requested a rerun" in out["calls"], requested)

    def test_fault_reruns_are_spaced(self):
        # faults come in waves: one request per OMA_RERUN_EVERY seconds for all the slots, the others say none was made
        head = self.pull({"proofs/New.lean": SHORT})
        self.allow_rerun, self.why = True, self.NEW_CHECK
        first, second = (self.verdict(head, "fault", False, extra_env={"OMA_RERUN_EVERY": "600"}) for _ in range(2))
        self.assertTrue(first["rerun"])
        self.assertFalse(second["rerun"])
        self.assertNotIn("/rerun", second["calls"])
        self.assertIn("No automatic retry confirmed", second["calls"])

    def test_fault_of_an_older_check_is_not_asked_again(self):
        # a rerun replays the first run's workflow file: a check that still reads through Git would be refused again
        head = self.pull({"proofs/New.lean": SHORT})
        self.allow_rerun = True
        for self.why in ("checker produced no verdict", "could not build S", ""):
            with self.subTest(why=self.why):
                out = self.verdict(head, "fault", False)
                self.assertFalse(out["rerun"])
                self.assertNotIn("/rerun", out["calls"])
                self.assertIn("No automatic retry confirmed", out["calls"])
                self.assertTrue(out["proof_fault"])
        self.assertFalse((self.root / "rerun-gate").exists())   # and it takes nobody's turn

    def test_fault_leaves_any_new_file_open_for_another_check(self):
        # proof-fault.flag becomes done/fault.<pr>.<head>: the batch checker may take the head again
        self.attempt = 3
        for path, text, verdict, left in [("reductions/X.R1.lean", "import Mathlib\n", "fault", True),
                                          ("statements/X.lean", "theorem x : True := trivial\n", "fault", True),
                                          ("reductions/X.R1.lean", "import Mathlib\n", "rejected", False),
                                          ("proofs/Old.lean", SHORT, "fault", False)]:   # a shorter proof
            with self.subTest(path=path, verdict=verdict):
                out = self.verdict(self.pull({path: text}), verdict, True)
                self.assertEqual("**FAULT** on our side" in out["calls"], verdict == "fault")
                self.assertEqual(out["proof_fault"], left)

    def test_fault_for_superseded_head_is_silent(self):
        head = self.pull({"proofs/New.lean": SHORT})
        self.current_head, self.allow_rerun = "a" * 40, True
        out = self.verdict(head, "fault", False)
        self.assertEqual(out["calls"].splitlines(), ["api repos/example/test/pulls/7"])
        self.assertFalse(out["rerun"])

    def test_rejected_new_proof(self):
        out = self.same_both_ways(self.pull({"proofs/New.lean": SHORT}), "rejected")
        self.assertEqual(out["reason"], "the reason\n")

    def test_two_files_wait_for_the_merge_ref(self):
        out = self.same_both_ways(self.pull({"proofs/A.lean": SHORT, "proofs/B.lean": SHORT}), "accepted",
                                  head_route=False)
        self.assertIn("must add exactly one file", out["reason"])

    def test_changed_statement_waits_for_the_merge_ref(self):
        out = self.same_both_ways(self.pull({"statements/S.lean": "theorem s : 1 = 1 := rfl\n"}), "accepted",
                                  head_route=False)
        self.assertIn("must add exactly one file", out["reason"])

    def test_replacement_changed_on_main_waits_for_the_merge_ref(self):
        head = self.pull({"proofs/Old.lean": SHORT}, merge_ref=False)
        self.write("proofs/Old.lean", LONG + "-- touched on main\n")
        main = self.commit("main touches the proof")
        # the merge ref as GitHub would write it had it resolved the conflict for the head
        index = {**os.environ, "GIT_INDEX_FILE": str(self.root / "index")}
        run = lambda *a: subprocess.check_output(["git", "-C", str(self.source), *a], text=True, env=index).strip()
        run("read-tree", main)
        run("update-index", "--cacheinfo", "100644," + run("rev-parse", head + ":proofs/Old.lean") + ",proofs/Old.lean")
        merge = run("commit-tree", run("write-tree"), "-p", main, "-p", head, "-m", "m")
        self.git("update-ref", "refs/pull/7/merge", merge)
        out = self.same_both_ways(head, "accepted", head_route=False)
        self.assertTrue(out["decision"].rstrip().endswith("replace"))

    def test_merge_api_tried_twice(self):
        out = self.same_both_ways(self.pull({"proofs/New.lean": SHORT}), "accepted", refused=True)
        self.assertEqual(out["calls"].count("-X PUT repos/example/test/pulls/7/merge"), 2)
        self.assertTrue(out["remerge"])
        self.assertIn("the merge is retried automatically in a few minutes", out["calls"])

    # --- intake batch ---

    def record(self, head, files, text=None, rows_head=None, head_oid=None, truncated=False, labels=None):
        """the record tools/merger_intake.py writes from GraphQL answers for #7 (files: [(path, changeType)])"""
        row = {"number": 7, "state": "OPEN", "isDraft": False, "baseRefName": "main", "headRefOid": head_oid or head,
               "createdAt": "2026-11-29T07:00:00Z", "title": "p", "body": "",
               "url": "https://github.com/example/test/pull/7", "changedFiles": len(files),
               "author": {"__typename": "User", "login": "someone"},
               "labels": labels or {"totalCount": 0, "nodes": [], "pageInfo": {"hasNextPage": False}},
               "files": {"totalCount": len(files), "nodes": [{"path": p, "changeType": c} for p, c in files[:2]]}}
        answer1 = {"data": {"repository": {"nameWithOwner": "example/test",
                                           "ref": {"name": "main", "target": {"oid": self.git("rev-parse", "main")}},
                                           "p7": row}}}
        out = self.root / "records"
        shutil.rmtree(out, ignore_errors=True)
        out.mkdir()
        (out / "a1").write_text(json.dumps(answer1))
        args = ["python3", "-I", str(REPO / "tools/merger_intake.py"), "write", str(out / "w"), "example/test",
                str(out / "a1")]
        if text is not None:
            data = text.encode()
            blob = {"__typename": "Blob", "oid": hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest(),
                    "byteSize": len(data), "isBinary": False, "isTruncated": truncated, "text": text}
            (out / "a2").write_text(json.dumps({"data": {"repository": {"nameWithOwner": "example/test", "b7": blob}}}))
            args.append(str(out / "a2"))
        rows = f"7 {rows_head or head}\n"
        done = subprocess.run(args, input=rows, text=True, capture_output=True, check=True)
        written = out / "w" / f"7.{rows_head or head}.json"
        return json.loads(written.read_text()) if written.exists() else done.stdout

    def test_intake_query_shapes(self):
        sys_path = str(REPO / "tools")
        code = ("import sys; sys.path.insert(0, %r); import current_revisions as c; "
                "q = c.intake_query_for([7, 9]); b = c.blob_query_for([(7, 'a' * 40, 'proofs/X.lean')]); "
                "print(q); print(b)\n"
                "try:\n    c.blob_query_for([(7, 'a' * 40, 'proofs/X\\\" x.lean')])\nexcept ValueError:\n    print('refused')") % sys_path
        out = subprocess.run(["python3", "-I", "-c", code], capture_output=True, text=True, check=True).stdout
        self.assertIn("p7:pullRequest(number:7){number state isDraft baseRefName headRefOid createdAt", out)
        self.assertIn("files(first:2){totalCount nodes{path changeType}}", out)
        # round 4: GraphQL's cost counts each connection's `first` (32 pull requests x 50 labels was most of the
        # query's points); 10 labels, and a pull request with more (hasNextPage) gets no record: today's path
        self.assertIn("labels(first:10){totalCount nodes{name} pageInfo{hasNextPage}}", out)
        self.assertNotIn("labels(first:50)", out)
        self.assertIn('b7:object(expression:"' + "a" * 40 + ':proofs/X.lean")', out)
        self.assertTrue(out.rstrip().endswith("refused"))

    def test_intake_many_labels_write_no_record(self):
        head = self.pull({"proofs/New.lean": SHORT})
        ten = {"totalCount": 12, "nodes": [{"name": f"l{i}"} for i in range(10)], "pageInfo": {"hasNextPage": True}}
        self.assertNotIsInstance(self.record(head, [("proofs/New.lean", "ADDED")], SHORT, labels=ten), dict)
        ten = {"totalCount": 10, "nodes": ten["nodes"], "pageInfo": {"hasNextPage": False}}
        rec = self.record(head, [("proofs/New.lean", "ADDED")], SHORT, labels=ten)
        self.assertEqual(len(rec["pr_json"]["labels"]), 10)

    def test_intake_accepted_new_proof_reads_nothing(self):
        head = self.pull({"proofs/New.lean": SHORT})
        today = self.verdict(head, "accepted", True)
        rec = self.record(head, [("proofs/New.lean", "ADDED")], SHORT)
        out = self.verdict(head, "accepted", True, intake="use", record=rec, git_merge=MERGED_BY_GIT)
        self.assertIn("intake=", out["out"])
        self.assertIn("intakemain=", out["out"])
        self.assertEqual(out["decision"], today["decision"])
        self.assertEqual(out["checked"]["proofs/New.lean"], SHORT)
        self.assertEqual(out["transport"], "")                       # no fetch, no ls-remote
        self.assertEqual(out["calls"], "")                           # no pulls/<n> read, no comment
        self.assertIn("merged by git", out["out"])
        self.assertTrue(today["transport"])                          # today's path does read GitHub

    def test_intake_rejected_reads_nothing(self):
        head = self.pull({"proofs/New.lean": SHORT})
        rec = self.record(head, [("proofs/New.lean", "ADDED")], SHORT)
        today, out = self.verdict(head, "rejected", True), self.verdict(head, "rejected", True, intake="use", record=rec)
        self.assertEqual((out["decision"], out["reason"]), (today["decision"], today["reason"]))
        self.assertEqual(out["transport"], "")

    def one_file_record(self, head, files):
        # the record ea5907e's merger_intake.py wrote for a pull request GitHub lists with these files (no blob)
        rec = self.record(head, [("proofs/New.lean", "ADDED")], SHORT)
        rec["files"] = [{"filename": p, "status": st} for p, st in files]
        rec["pr_json"]["changed_files"] = len(files)
        del rec["blob"]
        return rec

    def test_intake_two_files_take_todays_path(self):
        # GitHub's list (merge base to head) can name two files where the merge into main (CI's first-parent diff)
        # changes one: statements/T.lean is already on main as the head has it. Today's path accepts it; the record
        # must never reject it.
        head = self.pull({"proofs/New.lean": SHORT, "statements/T.lean": "theorem t : True := trivial\n"})
        today = self.verdict(head, "accepted", True)
        self.assertTrue(today["decision"].startswith("accepted\nproofs/New.lean\n"))
        rec = self.one_file_record(head, [("proofs/New.lean", "added"), ("statements/T.lean", "added")])
        out = self.verdict(head, "accepted", True, intake="use", record=rec)
        self.assertNotIn("intake=", out["out"])
        self.assertEqual(out["decision"], today["decision"])
        self.assertNotIn("must add exactly one file", out["reason"])
        # and the dispatcher writes no record for it, only a marker not to read it again
        written = self.record(head, [("proofs/New.lean", "ADDED"), ("statements/T.lean", "ADDED")])
        self.assertEqual(written.strip(), "written 0 of 1")
        self.assertTrue((self.root / "records/w" / f"7.{head}.none").exists())

    def test_intake_added_file_already_on_main_takes_todays_path(self):
        # GitHub lists statements/T.lean as added (the head's parent predates it), but main holds it as the head has
        # it: the merge into main changes nothing, and today's path rejects. The record must not accept it.
        head = self.pull({"statements/T.lean": "theorem t : True := trivial\n"})
        today = self.verdict(head, "accepted", True)
        self.assertNotEqual(today["reason"], "")
        rec = self.record(head, [("statements/T.lean", "ADDED")], "theorem t : True := trivial\n")
        out = self.verdict(head, "accepted", True, intake="use", record=rec)
        self.assertNotIn("intake=", out["out"])
        self.assertEqual((out["decision"], out["reason"]), (today["decision"], today["reason"]))
        self.assertNotIn("PUT", out["calls"])

    def test_intake_rejection_reads_the_live_head_first(self):
        # the record is of this head, but the pull request moved on since: nothing irreversible for the old head
        head = self.pull({"proofs/New.lean": SHORT})
        moved = self.pull({"proofs/New.lean": SHORT + "-- again\n"})
        rec = self.record(head, [("proofs/New.lean", "ADDED")], SHORT)
        out = self.verdict(head, "rejected", True, intake="use", record=rec, current_head=moved)
        self.assertIn("intake=", out["out"])
        self.assertTrue(out["stale"])
        self.assertIn("api repos/example/test/pulls/7\n", out["calls"])
        self.assertNotIn("comments", out["calls"])
        self.assertNotIn("state=closed", out["calls"])
        self.assertEqual(out["transport"], "")
        # the head unchanged: the rejection is given as today
        out = self.verdict(head, "rejected", True, intake="use", record=rec)
        self.assertIn("intakelive=", out["out"])
        self.assertIn("**REJECTED**", out["calls"])

    def test_intake_flagged_statement_comment_reads_the_live_pull_request_first(self):
        # (before switch-on, review of e41c1b5: main's "statement is flagged" waiting comment (said once, then held)
        # skipped the live read the intake path owes before anything that cannot be taken back, so with intake on it
        # could comment on a pull request closed or moved on since its record. Now it reads it live first)
        self.write("content/open_review.json", json.dumps({"flagged": {"New": {"reason": "vacuous"}}}))
        self.commit("flag New")
        head = self.pull({"proofs/New.lean": SHORT})
        moved = self.pull({"proofs/New.lean": SHORT + "-- again\n"})
        rec = self.record(head, [("proofs/New.lean", "ADDED")], SHORT)
        out = self.verdict(head, "accepted", True, intake="use", record=rec, current_head=moved)
        self.assertIn("intake=", out["out"])
        self.assertTrue(out["stale"])
        self.assertIn("api repos/example/test/pulls/7\n", out["calls"])
        self.assertNotIn("comments", out["calls"])
        # the head unchanged: read live, then the comment, once
        out = self.verdict(head, "accepted", True, intake="use", record=rec)
        self.assertIn("intakelive=", out["out"])
        self.assertIn("is flagged in", out["calls"])
        self.assertIn("held: statement New is flagged", out["out"])
        self.assertFalse(out["stale"])

    def test_intake_relint_without_live_main_is_retried(self):
        # the lint refuses on the dispatcher's main and the live main cannot be read: no rejection from the older
        # main; the review is retried and its retry takes today's path
        lint = ("import json\nok = 'newer' in open('statements/S.lean').read()\n"
                "print(json.dumps({'ok': ok, 'errors': [] if ok else ['no statement'], 'polarity': 'proof', "
                "'type': 'proof', 'kind': 'closed'}))\nraise SystemExit(0 if ok else 1)\n")
        self.write("data/catalog.json", '{"problems": []}')
        self.write("reductions/R.lean", "import Mathlib\n")
        head = self.pull({"proofs/New.lean": SHORT}, parent=self.commit("lint inputs"))
        self.write("statements/S.lean", "-- newer prerequisite\n")
        self.commit("the statement changes on main")
        rec = self.record(head, [("proofs/New.lean", "ADDED")], SHORT)
        turn = self.root / "turns" / "1.1"   # (outside the workspace, which each run rebuilds)
        out = self.verdict(head, "accepted", True, intake="use", record=rec, warm_main="main~1", lint=lint,
                           extra_env={"FAIL_MAIN_FETCH": "1", "OMA_WRITER_TURN": str(turn)}, rc=1)
        self.assertEqual(out["reason"], "")
        self.assertNotIn("comments", out["calls"])
        self.assertTrue(out["dropped"])
        # round 2: the retry keeps this proof's filing-order claim, or a younger one of the same file lands first
        self.assertEqual(turn.read_text() if turn.exists() else "", "7\tproofs/New.lean\n")
        again = self.verdict(head, "accepted", True, intake="use", record=rec, warm_main="main~1", lint=lint,
                             keep_intake=True)
        self.assertNotIn("intake=", again["out"])
        self.assertTrue(again["headref"])
        self.assertTrue(again["decision"].startswith("accepted\nproofs/New.lean\n"))

    def test_intake_failed_live_read_keeps_the_file_turn(self):
        # round 2: an accepted proof whose merge by git failed (not a rule) goes to the merge API, whose comment needs
        # the live pull request first; that read fails: retried on today's path, and the file turn is kept meanwhile
        head = self.pull({"proofs/New.lean": SHORT})
        rec = self.record(head, [("proofs/New.lean", "ADDED")], SHORT)
        turn = self.root / "turns" / "1.1"
        gm = "#!/bin/sh\necho 'push refused' >&2\nexit 1\n"
        out = self.verdict(head, "accepted", True, intake="use", record=rec, git_merge=gm, rc=1,
                           extra_env={"OMA_WRITER_TURN": str(turn), "PR_JSON": str(self.root / "missing.json")})
        self.assertIn("api repos/example/test/pulls/7\n", out["calls"])
        self.assertNotIn("comments", out["calls"])
        self.assertNotIn("/merge", out["calls"])
        self.assertTrue(out["dropped"])
        self.assertEqual(turn.read_text() if turn.exists() else "", "7\tproofs/New.lean\n")
        # a rejection never published a path: its failed live read keeps no turn
        turn.unlink()
        out = self.verdict(head, "rejected", True, intake="use", record=rec, rc=1,
                           extra_env={"OMA_WRITER_TURN": str(turn), "PR_JSON": str(self.root / "missing.json")})
        self.assertTrue(out["dropped"])
        self.assertFalse(turn.exists())

    def test_intake_relint_lints_the_checked_statement(self):
        # a statement: the dispatcher's main lacks the lint input (S) and the file; the live main has S and someone
        # else's statements/U.lean. The second lint must check the pull request's file, never main's copy.
        mine, theirs = "theorem u : True := trivial\n", "theorem u : 1 = 1 := rfl\n"
        lint = ("import json, sys\nok = 'newer' in open('statements/S.lean').read() and "
                f"open(sys.argv[1]).read() == {mine!r}\n"
                "print(json.dumps({'ok': ok, 'errors': [] if ok else ['lint input'], 'polarity': 'proof', "
                "'type': 'statement', 'kind': 'statement'}))\nraise SystemExit(0 if ok else 1)\n")
        self.write("data/catalog.json", '{"problems": []}')
        self.write("reductions/R.lean", "import Mathlib\n")
        head = self.pull({"statements/U.lean": mine}, parent=self.commit("lint inputs"))
        self.write("statements/S.lean", "-- newer prerequisite\n")
        self.write("statements/U.lean", theirs)
        self.commit("main: newer S, another U")
        rec = self.record(head, [("statements/U.lean", "ADDED")], mine)
        out = self.verdict(head, "accepted", True, intake="use", record=rec, warm_main="main~1", lint=lint)
        self.assertIn("lintlive=", out["out"])
        self.assertNotIn("lint", out["reason"])

    def test_intake_unconfirmed_head_is_dropped_for_todays_path(self):
        # git_merge.sh deferred the head check and its leader could not confirm the head (here: exit 3 with the
        # intake flag, as for a missing pull ref): the retry must take today's path, whose head check can recover it
        gm = '#!/bin/sh\n[ -n "$OMA_INTAKE_FLAG" ] && : > "$OMA_INTAKE_FLAG"\necho deferred >&2\nexit 3\n'
        head = self.pull({"proofs/New.lean": SHORT})
        rec = self.record(head, [("proofs/New.lean", "ADDED")], SHORT)
        out = self.verdict(head, "accepted", True, intake="use", record=rec, git_merge=gm, rc=1)
        self.assertIn("intake=", out["out"])
        self.assertTrue(out["dropped"])
        again = self.verdict(head, "accepted", True, intake="use", record=rec, keep_intake=True)
        self.assertNotIn("intake=", again["out"])
        self.assertTrue(again["headref"])

    def test_intake_unconfirmed_head_keeps_the_file_turn(self):
        # round 3 (P1): git_merge.sh's deferral of a head it could not confirm (exit 3, intake flag) is a retry on today's
        # path; finish_ordered_review drops the lease at once, so the file turn must be kept, or a younger proof of the
        # same file lands first. Both places: merge by git first (tools/merge_by_git), and the merge API's fallback to
        # git after "not accessible by integration".
        gm = '#!/bin/sh\n[ -n "$OMA_INTAKE_FLAG" ] && : > "$OMA_INTAKE_FLAG"\necho deferred >&2\nexit 3\n'
        head = self.pull({"proofs/New.lean": SHORT})
        rec = self.record(head, [("proofs/New.lean", "ADDED")], SHORT)
        turn = self.root / "turns" / "1.1"
        for by_git in (True, False):
            with self.subTest(merge_by_git=by_git):
                shutil.rmtree(turn.parent, ignore_errors=True)   # (a turns directory: merger_turn.py asked)
                out = self.verdict(head, "accepted", True, intake="use", record=rec, git_merge=gm, rc=1,
                                   merge_by_git=by_git,
                                   extra_env={"OMA_WRITER_TURN": str(turn), "MERGE_FORBIDDEN": "1"})
                self.assertIn("intake=", out["out"])
                self.assertIn("git merge (3)", out["out"])
                self.assertTrue(out["dropped"])
                self.assertEqual(turn.read_text() if turn.exists() else "", "7\tproofs/New.lean\n")
        # any other way out without a decision after the record was taken keeps it too (here a deferral that says
        # nothing about the head: the record stays usable)
        shutil.rmtree(turn.parent)
        gm = "#!/bin/sh\necho 'durable group publication not confirmed' >&2\nexit 3\n"
        out = self.verdict(head, "accepted", True, intake="use", record=rec, git_merge=gm, rc=1,
                           extra_env={"OMA_WRITER_TURN": str(turn)})
        self.assertFalse(out["dropped"])
        self.assertEqual(turn.read_text() if turn.exists() else "", "7\tproofs/New.lean\n")
        # today's path (no record): such an exit keeps it too, unless .github/merger-keep-turn is off
        for switch, kept in (("on\n", "7\tproofs/New.lean\n"), ("off\n", "")):
            shutil.rmtree(turn.parent, ignore_errors=True)
            self.verdict(head, "accepted", True, git_merge=gm, rc=1, extra_env={"OMA_WRITER_TURN": str(turn)},
                         ws_files={"base/.github/merger-keep-turn": switch})
            self.assertEqual(turn.read_text() if turn.exists() else "", kept, switch)

    def test_intake_dedicated_writer_head_unreadable_is_dropped(self):
        # round 4: a slot of the dedicated writer fetches the head (writer_admission.py names the head's blob); when
        # that fetch fails (here the pull ref is gone) the record is dropped, so the retry takes today's path and its
        # recovery instead of the same failing read from a refreshed record
        head = self.pull({"proofs/New.lean": SHORT})
        rec = self.record(head, [("proofs/New.lean", "ADDED")], SHORT)
        subprocess.run(["git", "-C", str(self.source), "update-ref", "-d", "refs/pull/7/head"], check=True)
        ticket = self.root / "order" / "ticket"
        ticket.parent.mkdir()
        env = {"OMA_ORDER_MODE": "use", "OMA_ORDER_TICKET": str(ticket), "OMA_ORDER_ROW": str(self.root / "order/1.1"),
               "MERGER_PREPATH_DEADLINE": "0"}
        control = {"base/.github/merger-dedicated-writer": f"shadow 1 {int(time.time()) + 3600}\n"}
        out = self.verdict(head, "accepted", True, intake="use", record=rec, rc=1, extra_env=env, ws_files=control)
        self.assertIn("the head for the dedicated writer could not be read", out["out"])
        self.assertTrue(out["dropped"])

    def test_intake_head_fetch_failfast_refusal_is_noted(self):
        # wave 2b: a gitmon fail-fast refusal of either intake head fetch (a slot of the dedicated writer, or of the sole
        # publisher under use) is noted for the dispatcher at once (OMA_FAILFAST_FILE, as head_files does); the record
        # is still dropped and the retry takes today's path
        expiry = int(time.time()) + 3600
        for name, control, tools in (
                ("dedicated writer", {"base/.github/merger-dedicated-writer": f"shadow 1 {expiry}\n"}, ()),
                ("publisher", {"base/.github/merger-publisher": f"use {expiry}\n", "base/tools/merge_by_git": ""},
                 ("merger_spacing.sh",))):
            with self.subTest(name):
                head = self.pull({"proofs/New.lean": SHORT})
                rec = self.record(head, [("proofs/New.lean", "ADDED")], SHORT)
                ticket = self.root / "order" / "ticket"
                shutil.rmtree(ticket.parent, ignore_errors=True)
                ticket.parent.mkdir()
                failfast = self.root / "gh-failfast.tsv"
                failfast.unlink(missing_ok=True)
                env = {"OMA_ORDER_MODE": "use", "OMA_ORDER_TICKET": str(ticket),
                       "OMA_ORDER_ROW": str(self.root / "order/1.1"), "MERGER_PREPATH_DEADLINE": "0",
                       "OMA_FAILFAST_FILE": str(failfast), "FAILFAST_PULL_HEAD": "1"}
                out = self.verdict(head, "accepted", True, intake="use", record=rec, rc=1, extra_env=env,
                                   ws_files=control, tools=tools)
                self.assertIn(f"the head for the {name} could not be read", out["out"])
                self.assertTrue(out["dropped"])
                self.assertRegex(failfast.read_text() if failfast.exists() else "", r"^[1-9][0-9]{9}\n$")

    def test_intake_shorter_replacement_and_not_shorter(self):
        head = self.pull({"proofs/Old.lean": SHORT})
        today = self.verdict(head, "accepted", True)
        out = self.verdict(head, "accepted", True, intake="use",
                           record=self.record(head, [("proofs/Old.lean", "MODIFIED")], SHORT))
        self.assertEqual(out["decision"], today["decision"])
        self.assertTrue(out["decision"].rstrip().endswith("replace"))
        self.assertIn("ACCEPTED: shorter proof", out["calls"])
        self.assertEqual(out["transport"], "")
        longer = LONG.replace("trivial\n", "trivial \n", 1)
        head = self.pull({"proofs/Old.lean": longer})
        today = self.verdict(head, "accepted", True)
        out = self.verdict(head, "accepted", True, intake="use",
                           record=self.record(head, [("proofs/Old.lean", "MODIFIED")], longer))
        self.assertIn("already proved: `proofs/Old.lean` is on main", out["reason"])
        self.assertEqual(out["reason"], today["reason"])

    def test_intake_blob_mismatch_falls_back(self):
        # bytes that do not hash to the blob id GitHub named: never checked, never accepted from the record
        head = self.pull({"proofs/New.lean": SHORT})
        rec = self.record(head, [("proofs/New.lean", "ADDED")], SHORT)
        rec["blob"]["text"] = "theorem t : False := sorry\n"
        out = self.verdict(head, "accepted", True, intake="use", record=rec)
        self.assertNotIn("intake=", out["out"])
        self.assertIn("do not hash to its id", out["out"])
        self.assertTrue(out["headref"])                              # today's path
        self.assertEqual(out["checked"]["proofs/New.lean"], SHORT)
        self.assertTrue(out["decision"].startswith("accepted\nproofs/New.lean\n"))

    def test_intake_truncated_or_inconsistent_blob_not_written(self):
        head = self.pull({"proofs/New.lean": SHORT})
        self.assertEqual(self.record(head, [("proofs/New.lean", "ADDED")], SHORT, truncated=True).strip(), "written 0 of 1")
        self.assertEqual(self.record(head, [("proofs/New.lean", "ADDED")]).strip(), "written 0 of 1")   # no blob answer
        out = self.verdict(head, "accepted", True, intake="use", record=None)
        self.assertNotIn("intake=", out["out"])
        self.assertTrue(out["headref"])

    def test_intake_head_moved_before_intake(self):
        # the GraphQL read already saw another head: no record for this run's head, today's read finds it stale
        head = self.pull({"proofs/New.lean": SHORT})
        moved = self.pull({"proofs/New.lean": SHORT + "-- again\n"})
        self.assertEqual(self.record(head, [("proofs/New.lean", "ADDED")], SHORT, head_oid=moved).strip(), "written 0 of 1")
        out = self.verdict(head, "accepted", True, intake="use", record=None, current_head=moved)
        self.assertTrue(out["stale"])
        self.assertNotIn("PUT", out["calls"])

    def test_intake_head_moved_after_intake(self):
        # a record of this head, but the head moved since: the review is checked against this head (the record), and
        # nothing merges another head's file: the merge is pinned to the checked head (git_merge.sh confirms it live)
        head = self.pull({"proofs/New.lean": SHORT})
        rec = self.record(head, [("proofs/New.lean", "ADDED")], SHORT)
        out = self.verdict(head, "accepted", True, intake="use", record=rec)
        self.assertIn(f"-f sha={head}", out["calls"])

    def test_intake_stale_record_falls_back(self):
        head = self.pull({"proofs/New.lean": SHORT})
        rec = self.record(head, [("proofs/New.lean", "ADDED")], SHORT)
        rec["at"] -= 600
        out = self.verdict(head, "accepted", True, intake="use", record=rec)
        self.assertNotIn("intake=", out["out"])
        self.assertTrue(out["headref"])

    def test_intake_lint_asked_again_on_live_main(self):
        # the dispatcher's main predates the statement the proof needs: the refusal is asked again on the live main
        lint = ("import json, os\nok = 'newer' in open('statements/S.lean').read()\n"
                "print(json.dumps({'ok': ok, 'errors': [] if ok else ['no statement'], 'polarity': 'proof', "
                "'type': 'proof', 'kind': 'closed'}))\nraise SystemExit(0 if ok else 1)\n")
        self.write("data/catalog.json", '{"problems": []}')
        self.write("reductions/R.lean", "import Mathlib\n")
        head = self.pull({"proofs/New.lean": SHORT}, parent=self.commit("lint inputs"))
        self.write("statements/S.lean", "-- newer prerequisite\n")
        self.commit("the statement changes on main")
        rec = self.record(head, [("proofs/New.lean", "ADDED")], SHORT)
        out = self.verdict(head, "accepted", True, intake="use", record=rec, warm_main="main~1", lint=lint)
        self.assertIn("lintlive=", out["out"])
        self.assertTrue(out["decision"].startswith("accepted\nproofs/New.lean\n"))
        self.assertEqual(out["reason"], "")
        self.assertEqual(out["transport"].count("fetch"), 1)        # only the live main, once

    def test_intake_partial_tree_never_decides(self):
        # wave 2a's rule on an intake slot: the dispatcher's main lacks reductions/ (a partial lint tree). A pass on it
        # counts only after the live re-check; a failure on it never rejects: live main unreadable is a retry (record
        # dropped, file turn kept), and a rejection comes only from the complete live tree.
        self.git("rm", "-rq", "reductions")
        partial = self.commit("main without reductions/")
        self.write("reductions/Base.lean", "-- fixture\n")
        self.commit("reductions/ back")
        head = self.pull({"proofs/New.lean": SHORT})
        rec = self.record(head, [("proofs/New.lean", "ADDED")], SHORT)
        out = self.verdict(head, "accepted", True, intake="use", record=rec, warm_main=partial, git_merge=MERGED_BY_GIT)
        self.assertIn("intakemain=", out["out"])
        self.assertIn("lintlive=", out["out"])                        # the pass went through the live re-check
        self.assertTrue(out["decision"].startswith("accepted\nproofs/New.lean\n"))
        self.assertEqual(out["transport"].count("fetch"), 1)        # only the live main, once
        self.assertIn("merged by git", out["out"])
        refuse = ("import json\nprint(json.dumps({'ok': False, 'errors': ['refused'], 'polarity': 'proof', "
                  "'type': 'proof', 'kind': 'closed'}))\nraise SystemExit(1)\n")
        turn = self.root / "turns" / "1.1"
        out = self.verdict(head, "accepted", True, intake="use", record=rec, warm_main=partial, lint=refuse,
                           extra_env={"FAIL_MAIN_FETCH": "1", "OMA_WRITER_TURN": str(turn)}, rc=1)
        self.assertIn("lintlive=", out["out"])
        self.assertEqual(out["reason"], "")                          # no rejection from the partial tree
        self.assertNotIn("comments", out["calls"])
        self.assertTrue(out["dropped"])
        self.assertEqual(turn.read_text() if turn.exists() else "", "7\tproofs/New.lean\n")
        out = self.verdict(head, "accepted", True, intake="use", record=rec, warm_main=partial, lint=refuse)
        self.assertIn("lintlive=", out["out"])                        # rejected on the complete live tree only
        self.assertIn("lint (trusted re-check): refused", out["reason"])

    def test_intake_shadow_uses_today_and_compares(self):
        head = self.pull({"proofs/New.lean": SHORT})
        rec = self.record(head, [("proofs/New.lean", "ADDED")], SHORT)
        today = self.verdict(head, "accepted", True)
        out = self.verdict(head, "accepted", True, intake="shadow", record=rec)
        self.assertIn("intakematch=", out["out"])
        self.assertTrue(out["headref"])
        self.assertEqual(out["calls"], today["calls"])
        rec["files"][0]["status"] = "modified"
        self.assertIn("intakediffer=", self.verdict(head, "accepted", True, intake="shadow", record=rec)["out"])

    # --- Phase C1f: no per-review head fetch for an intake review under the sole publisher ------------------------
    # (.github/merger-intake-head "skip"; tools/merger_intake.sh intake_head_evidence, writer_admission.py inspect)
    ADMISSION = """import json, os, sys
real = %r
if sys.argv[1] == 'inspect':
    if os.environ.get('REFUSE_EVIDENCE') and os.path.exists('intake-evidence'):
        raise SystemExit(1)
    os.execv(sys.executable, [sys.executable, '-I', real, *sys.argv[1:]])
with open(os.environ['OFFER_LOG'], 'a') as log:
    log.write(json.dumps({'args': sys.argv[1:], 'request': json.load(open(sys.argv[6]))}) + '\\n')
print('acknowledged')
"""
    RELINT = ('import json\nprint(json.dumps({"ok": True, "errors": [], "file": "proofs/New.lean", "polarity": "proof", '
              '"type": "proof", "kind": "closed"}))\n')

    def publisher_fixture(self):
        """main with what the publisher's inspect reads in the review checkout: tools/, content/proposals and the catalogue"""
        for path, text in (("tools/.keep", ""), ("content/proposals/.keep", ""), ("data/catalog.json", '{"problems": []}')):
            self.write(path, text)
        return self.commit("publisher inputs")

    def offer_use(self, head, rec, skip=True, rc=0, extra_env=None, current_head=None):
        tool = self.root / "admission.py"
        tool.write_text(self.ADMISSION % str(REPO / "tools/writer_admission.py"))
        row = self.root / "rows" / "50.1"
        row.parent.mkdir(exist_ok=True)
        row.write_text(f"50\t{head}\t1\turl\ttime\tsuccess\tcheck-proof #7\n")
        log = self.root / "offers.jsonl"
        log.write_text("")
        env = {"OMA_ORDER_ROW": str(row), "PUBLISHER_ADMISSION_TOOL": str(tool),
               "RELINT": str(self.root / "relint.json"), "OFFER_LOG": str(log), **(extra_env or {})}
        ws_files = {"base/.github/merger-intake-head": "skip 4102444800\n"} if skip else {}
        slot_files = {"tools/merge_by_git": "", ".github/merger-publisher": "use 4102444800\n",
                      "tools/merger_spacing.sh": (REPO / "tools/merger_spacing.sh").read_text()}
        out = self.verdict(head, "accepted", True, intake="use", record=rec, lint=self.RELINT, extra_env=env,
                           ws_files=ws_files, slot_files=slot_files, rc=rc, current_head=current_head)
        offers = [json.loads(line) for line in log.read_text().splitlines()]
        evidence = self.root / "ws-on/work_1/intake-evidence"
        return out, offers, evidence.read_text() if evidence.exists() else None

    def test_c1f_intake_use_offers_without_the_per_review_head_fetch(self):
        main = self.publisher_fixture()
        head = self.pull({"proofs/New.lean": SHORT}, parent=main)
        rec = self.record(head, [("proofs/New.lean", "ADDED")], SHORT)
        out, offers, evidence = self.offer_use(head, rec)
        self.assertIn("intakeevidence=", out["out"])
        self.assertNotIn("intakehead=", out["out"])
        self.assertNotIn("refs/pull/7/head", out["transport"])      # no per-review head fetch
        self.assertIn("publisher offer: acknowledged", out["out"])
        self.assertEqual(evidence, f"{head}\tproofs/New.lean\t{rec['blob']['oid']}\n")
        self.assertEqual(len(offers), 1)
        self.assertEqual(offers[0]["args"][:3], ["offer-lane", "pr", "7"])
        self.assertEqual(offers[0]["args"][3], head)
        request = offers[0]["request"]
        self.assertEqual(request["files"], [{"path": "proofs/New.lean", "blob": rec["blob"]["oid"], "mode": "new"}])
        self.assertEqual(request["parents"], [head])
        # switch off: the same offer, after today's head fetch
        out, today, evidence = self.offer_use(head, rec, skip=False)
        self.assertIn("intakehead=", out["out"])
        self.assertNotIn("intakeevidence=", out["out"])
        self.assertEqual(out["transport"].count("refs/pull/7/head"), 1)
        self.assertIsNone(evidence)
        self.assertEqual(today, offers)

    def test_c1f_missing_objects_or_unverifiable_evidence_fetch_the_head(self):
        main = self.publisher_fixture()
        head = self.pull({"proofs/New.lean": SHORT}, parent=main)
        rec = self.record(head, [("proofs/New.lean", "ADDED")], SHORT)
        # the intake's blob object is not in this checkout: the head is fetched as today
        real = (self.bin / "git").read_text()
        (self.bin / "git").write_text(real.replace("#!/usr/bin/env bash\n", "#!/usr/bin/env bash\n"
            '[[ -z ${HIDE_OBJECT:-} || "$*" != *"--no-lazy-fetch -C base cat-file -t $HIDE_OBJECT"* ]] || exit 128\n', 1))
        out, offers, evidence = self.offer_use(head, rec, extra_env={"HIDE_OBJECT": rec["blob"]["oid"]})
        self.assertIn("intakehead=", out["out"])
        self.assertEqual(out["transport"].count("refs/pull/7/head"), 1)
        self.assertIsNone(evidence)
        self.assertEqual(offers[0]["request"]["files"][0]["blob"], rec["blob"]["oid"])
        (self.bin / "git").write_text(real)
        # inspect cannot verify the evidence: publisher_offer.sh fetches the head and inspects its own tree
        out, offers, evidence = self.offer_use(head, rec, extra_env={"REFUSE_EVIDENCE": "1"})
        self.assertIn("intakeevidence=", out["out"])
        self.assertEqual(out["transport"].count("refs/pull/7/head"), 1)
        self.assertIn("publisher offer: acknowledged", out["out"])
        self.assertIsNone(evidence)
        self.assertEqual(offers[0]["request"]["parents"], [head])

    def test_c1f_force_push_after_intake_is_never_offered_from_the_new_head(self):
        # The pull request is force-pushed after the intake read, to a commit with the very same file. The review offers
        # only the intake's own head (whose bytes it checked), never the new one; the publisher's batched fetch and live
        # guard then refuse that head (tests/test_writer_publish.py test_c1f_...). When the evidence must be confirmed
        # by a fetch, the moved head makes the offer a retry, never a decision about the new head.
        main = self.publisher_fixture()
        head = self.pull({"proofs/New.lean": SHORT}, parent=main)
        rec = self.record(head, [("proofs/New.lean", "ADDED")], SHORT)
        moved = self.pull({"proofs/New.lean": SHORT, "README": "force-pushed\n"}, parent=main)
        self.assertNotEqual(moved, head)
        out, offers, _ = self.offer_use(head, rec, current_head=moved)
        self.assertEqual([offer["args"][3] for offer in offers], [head])
        self.assertNotIn(moved, json.dumps(offers))
        out, offers, _ = self.offer_use(head, rec, current_head=moved, extra_env={"REFUSE_EVIDENCE": "1"}, rc=75)
        self.assertEqual(offers, [])
        self.assertIn("publisher offer deferred", out["out"])

    # --- before switch-on (review of ef24b96), item 2: an accepted review while git reads are paused ---------------
    # (.github/merger-git-reads auto: three failed git reads in 5 minutes and this review not the probe) reads its pull
    # request through the API and never fetches the head. Under the sole publisher its offer named the blob from the
    # head's tree (tools/writer_admission.py inspect), so it failed and the review came back every 120 s until the reads
    # recovered. The (head, path, blob) the API read verified (api-evidence) now stands for the head commit.
    # (ADMISSION and RELINT: the C1f block's, above)

    def paused_offer(self, head, paused=True, rc=0):
        tool = self.root / "admission.py"
        tool.write_text(self.ADMISSION % str(REPO / "tools/writer_admission.py"))
        row = self.root / "rows" / "50.1"
        row.parent.mkdir(exist_ok=True)
        row.write_text(f"50\t{head}\t1\turl\ttime\tsuccess\tcheck-proof #7\n")
        log = self.root / "offers.jsonl"
        log.write_text("")
        reads = self.root / "git-reads.tsv"
        now = int(time.time())
        reads.write_text("".join(f"{now} F\n" for _ in range(3)) if paused else "")
        Path(str(reads) + ".probe").touch()   # (another review probed less than 90 s ago: this one is not the probe)
        env = {"OMA_ORDER_ROW": str(row), "PUBLISHER_ADMISSION_TOOL": str(tool), "RELINT": str(self.root / "relint.json"),
               "OFFER_LOG": str(log), "OMA_GITREAD_FILE": str(reads)}
        control = {"base/.github/merger-publisher": f"use {now + 3600}\n", "base/tools/merge_by_git": "",
                   "base/.github/merger-git-reads": "auto\n"}
        out = self.verdict(head, "accepted", True, lint=self.RELINT, extra_env=env, ws_files=control,
                           tools=("merger_spacing.sh",), rc=rc)
        offers = [json.loads(line) for line in log.read_text().splitlines()]
        evidence = self.root / "ws-on/work_1/api-evidence"
        return out, offers, evidence.read_text() if evidence.exists() else None

    def test_paused_git_reads_offer_on_the_api_evidence_without_the_head_commit(self):
        for path, text in (("tools/.keep", ""), ("content/proposals/.keep", ""), ("data/catalog.json", '{"problems": []}')):
            self.write(path, text)
        main = self.commit("publisher inputs")
        head = self.pull({"proofs/New.lean": SHORT}, parent=main)
        blob = self.git("rev-parse", f"{head}:proofs/New.lean")
        out, offers, evidence = self.paused_offer(head)
        self.assertIn("gitreadskip=", out["out"])                    # paused: no head fetch, no merge ref
        self.assertNotIn("refs/pull/7", out["transport"])
        self.assertIn("blobready=", out["out"])                      # the file read through the API, pinned to the head
        self.assertIn("apievidence=", out["out"])
        self.assertEqual(evidence, f"{head}\tproofs/New.lean\t{blob}\n")
        self.assertIn("publisher offer: acknowledged", out["out"])
        self.assertEqual(len(offers), 1)
        self.assertEqual(offers[0]["args"][:4], ["offer-lane", "pr", "7", head])
        request = offers[0]["request"]
        self.assertEqual(request["files"], [{"path": "proofs/New.lean", "blob": blob, "mode": "new"}])
        self.assertEqual(request["parents"], [head])
        # reads not paused: the head fetched as today, its own tree names the blob, no evidence written
        out, today, evidence = self.paused_offer(head, paused=False)
        self.assertNotIn("apievidence=", out["out"])
        self.assertEqual(out["transport"].count("refs/pull/7/head"), 1)
        self.assertIsNone(evidence)
        self.assertEqual(today, offers)

    def test_intake_switch_off_is_today(self):
        head = self.pull({"proofs/New.lean": SHORT})
        rec = self.record(head, [("proofs/New.lean", "ADDED")], SHORT)
        out = self.verdict(head, "accepted", True, intake="off", record=rec)
        self.assertNotIn("intake", out["out"])
        self.assertTrue(out["headref"])


class IntakeHeadSwitchTest(unittest.TestCase):
    """Round 1: .github/merger-intake-head is "skip <expiry epoch>" and nothing else; any other content, an expired or
    malformed expiry, or a file that cannot be read keeps today's per-review head fetch (tools/merger_intake.sh
    intake_head_skip). As with the other switch files (.github/merger-publisher), a line must end with a newline."""

    def skip(self, content, now=1_800_000_000):
        with tempfile.TemporaryDirectory() as root:
            control = Path(root) / "base/.github/merger-intake-head"
            control.parent.mkdir(parents=True)
            if isinstance(content, bytes):
                control.write_bytes(content)
            elif content == "directory":
                control.mkdir()
            elif content == "unreadable":
                control.write_text("skip 4102444800\n")
                control.chmod(0)
            elif content is not None:
                control.write_text(content)
            script = f'source "{REPO}/tools/merger_intake.sh"; unset EPOCHSECONDS; EPOCHSECONDS={now}; intake_head_skip "$1"'
            ran = subprocess.run(["bash", "-c", script, "bash", root], capture_output=True, text=True, timeout=20,
                                 env={"PATH": os.environ["PATH"], "HOME": root})
            if content == "unreadable" and os.geteuid() == 0:
                return None   # (root reads any file: nothing to check)
            return ran.returncode == 0

    def test_only_a_well_formed_unexpired_skip_line_turns_it_on(self):
        self.assertTrue(self.skip("skip 4102444800\n"))
        self.assertTrue(self.skip("skip 4102444800\n# a comment line after the switch\n"))   # (the first line decides)
        for content in (None, "", "\n", "skip\n", "skip \n", "SKIP 4102444800\n", "skip 4102444800 extra\n",
                        "skip 4102444800\r\n", "skip 410244480\n", "skip 41024448000\n", "skip 0410244480\n",
                        "skip -4102444800\n", "skip 4102444800.5\n", "skip 1e10\n", "skip $(touch x)\n",
                        "use 4102444800\n", "skip 4102444800",  # no newline: off, like the other switch files
                        "# skip 4102444800\n", b"\xff\xfe skip 4102444800\n",
                        "skip 1700000000\n", "skip 1800000000\n", "directory"):
            with self.subTest(content=content):
                self.assertFalse(self.skip(content), content)
        self.assertIn(self.skip("unreadable"), (False, None))
        # bash's read drops a NUL byte (with a warning): the line it leaves is the well-formed switch. Only main (trusted,
        # reviewed) carries this file, so that is accepted, as for the other switch files.
        self.assertTrue(self.skip(b"skip 4102444800\x00\n"))
        self.assertFalse(self.skip("skip 1800000001\n", now=1_800_000_001))    # expired at its own second
        self.assertTrue(self.skip("skip 1800000001\n", now=1_800_000_000))
        self.assertFalse(subprocess.run(["bash", "-c", f'source "{REPO}/tools/merger_intake.sh"; intake_head_skip ""'],
                                        capture_output=True, timeout=20).returncode == 0)

if __name__ == "__main__":
    unittest.main()
