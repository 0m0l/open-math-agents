"""verdict_one.sh: a pull request body line close_if_rejected=true closes it after a posted rejection.

A compile or lint rejection, and a proof that can never merge, are closed. A FAULT is not (our side, re-run).
A rejection that is waiting for a statement or reduction stays open: that pull request is updated, not replaced.
Without the line, nothing is closed. The match is case-insensitive and does not accept a longer token.
"""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

REPO = Path(__file__).resolve().parents[1]
GH = """#!/bin/sh
printf '%s\\n' "$*" >> "$GH_LOG"
case "$*" in
  "api repos/example/test/pulls/7") cat "$PR_JSON" ;;
  "api repos/example/test/commits?"*) cat "$ADDED_AT" ;;
  "api repos/example/test/commits/"*"/pulls?per_page=100") cat "$MERGED_AT" ;;
  *"/comments -f body="*) [ "${FAIL:-}" != comment ] ;;
  "api -X PATCH repos/example/test/pulls/7 -f state=closed") [ "${FAIL:-}" != close ] ;;
  *) exit 1 ;;
esac
"""


class CloseIfRejectedTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.source, self.slot, self.bin = self.root / "origin", self.root / "work_1", self.root / "bin"
        for d in (self.source, self.slot / "artifact", self.bin):
            d.mkdir(parents=True)
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.email", "t@example.com")
        self.git("config", "user.name", "t")
        (self.source / "README").write_text("main\n")
        self.git("add", ".")
        self.git("commit", "-qm", "main")
        (self.bin / "gh").write_text(GH)
        (self.bin / "gh").chmod(0o755)

    def git(self, *args, cwd=None):
        return subprocess.check_output(["git", "-C", str(cwd or self.source), *args], text=True).strip()

    def prepare(self, verdict, reason, body, created="2026-12-02T00:00:00Z"):
        path = "proofs/mo-1.lean"
        main = self.git("rev-parse", "main")
        self.git("checkout", "-q", "-B", "pr-mo-1")
        (self.source / path).parent.mkdir(exist_ok=True)
        (self.source / path).write_text("proof\n")
        self.git("add", ".")
        self.git("commit", "-qm", "proof")
        head = self.git("rev-parse", "HEAD")
        merge = self.git("commit-tree", "HEAD^{tree}", "-p", main, "-p", head, "-m", "merge")
        self.git("update-ref", "refs/pull/7/merge", merge)
        self.git("checkout", "-q", "main")
        shutil.rmtree(self.slot / "base", ignore_errors=True)
        subprocess.run(["git", "clone", "-q", self.source.as_uri(), "base"], cwd=self.slot, check=True)
        (self.slot / "base/data").mkdir()
        (self.slot / "base/data/catalog.json").write_text('{"problems": []}')
        (self.slot / "base/tools").mkdir()
        (self.slot / "artifact/pr.txt").write_text("7\n")
        (self.slot / "artifact/verdict.json").write_text(json.dumps({"verdict": verdict, "reason": reason}))
        pr = {"number": 7, "state": "open", "base": {"ref": "main"}, "head": {"sha": head}, "changed_files": 1,
              "created_at": created, "draft": False, "labels": [], "body": body}
        (self.root / "pr.json").write_text(json.dumps(pr))
        (self.root / "added").write_text("0 -\n")
        (self.root / "merged").write_text("[]")
        (self.slot / "base/tools/lint.py").write_text(
            'import json\nprint(json.dumps({"ok": True, "errors": [], "polarity": "proof", "type": "proof", "kind": "open"}))\n')
        log = self.root / "gh.log"
        log.write_text("")
        (self.slot / "reason.txt").unlink(missing_ok=True)
        env = {**os.environ, "REPO": "example/test", "HEAD_SHA": head, "RUN_URL": "https://example.invalid/run",
               "RUN_ID": "1", "RUN_ATTEMPT": "1", "GH_LOG": str(log), "PR_JSON": str(self.root / "pr.json"),
               "ADDED_AT": str(self.root / "added"), "MERGED_AT": str(self.root / "merged"),
               "OMA_COMMENT_EVERY": "0", "OMA_FILED_EARLY_RULE_AT": "2026-11-30T09:35:32Z",
               "PATH": str(self.bin) + os.pathsep + os.environ["PATH"]}
        env.pop("GITHUB_WORKSPACE", None)
        return env

    def run_verdict(self, verdict, reason, body="", created="2026-12-02T00:00:00Z"):
        env = self.prepare(verdict, reason, body, created)
        log = self.root / "gh.log"
        result = subprocess.run(["bash", REPO / "tools/verdict_one.sh"], cwd=self.slot, env=env, text=True,
                                capture_output=True)
        self.assertEqual(result.returncode, 0, result.stderr + result.stdout)
        return result.stdout, log.read_text()

    def merger(self):
        env = self.prepare("rejected", "does not compile", "close_if_rejected=true")
        # Use the merger's real retry counter and fresh work directory on each pass.
        (self.slot / "base").rename(self.root / "base_1")
        (self.root / "batch").mkdir()
        row_id = "b7-" + env["HEAD_SHA"][:12]
        (self.slot / "artifact").rename(self.root / "batch" / row_id)
        self.row = self.root / "review-rows" / (row_id + ".3")
        for name in ("gh_get.sh", "verdict_one.sh", "merger_turn.py"):
            shutil.copy(REPO / "tools" / name, self.root / "base_1/tools")
        (self.root / "done").mkdir()
        script = r"""
ROOT=$PWD ORDER_ROWS=$PWD/review-rows ORDER_DIR="" ORDER_SEQ=0 OMA_ORDER_MODE=off
source "${1%/*}/merger_order.sh"
eval "$(sed -n '/^tracked_credit_intent() {/,/^refresh   #/{ /^refresh   #/d; p; }' "$1")"
id=b7-${HEAD_SHA:0:12}
row=$(printf '%s\t%s\t3\t%s\t2026-12-01T10:00:00Z\tfailure\tbatch #7\tbatch' "$id" "$HEAD_SHA" "$RUN_URL")
reserve_merger_turn "$row" "$id.3" || exit 1
touch "done/$id.3"
ordered_verdict "$id" "$HEAD_SHA" 3 "$RUN_URL" 0 1 failure "batch #7" batch
"""

        def run(fail=""):
            log = self.root / "gh.log"
            log.write_text("")
            subprocess.run(["bash", "-c", script, "_", REPO / "tools/merger_loop.sh"],
                           cwd=self.root, env={**env, "FAIL": fail}, capture_output=True, check=True)
            return log.read_text()
        return run

    def test_failed_comment_retries_before_close_only_retry(self):
        run = self.merger()
        self.assertNotIn("state=closed", run("comment"))
        calls = run("close")
        self.assertIn("**REJECTED**", calls)
        self.assertIn("state=closed", calls)
        self.assertTrue((self.slot / "rerun.flag").exists())
        self.assertTrue(self.row.exists(), "dispatcher lost the close retry")
        (self.root / "spool").mkdir()
        subprocess.run(["python3", "-I", REPO / "tools/merger_turn.py", "recover", self.root,
                        str(int(self.row.stat().st_mtime) + 121)], check=True)
        self.assertEqual(next((self.root / "spool").glob("c.*")).read_bytes(), self.row.read_bytes())
        self.assertFalse((self.root / "done" / self.row.name).exists())
        calls = run()
        self.assertFalse(self.row.exists())
        self.assertNotIn("/comments", calls)
        self.assertEqual(calls.count("state=closed"), 1)
        self.assertFalse((self.slot / "rerun.flag").exists())
        self.assertEqual((self.slot / "reason.txt").read_text().strip(), "does not compile")

    def test_close_retry_keeps_limit_without_original_artifact(self):
        run = self.merger()
        self.assertNotIn("state=closed", run("comment"))
        self.assertIn("state=closed", run("close"))
        # A cold runner has the saved review and close record, but no local counter or artifact.
        shutil.rmtree(self.root / "noart")
        shutil.rmtree(self.root / "batch")
        calls = run("close")
        self.assertNotIn("/comments", calls)
        self.assertEqual(calls.count("state=closed"), 1)
        self.assertFalse(self.row.exists())
        self.assertFalse((self.row.parent / ".close" / self.row.name).exists())
        self.assertFalse((self.slot / "rerun.flag").exists())

    def test_three_failed_closes_share_one_comment(self):
        run = self.merger()
        first = run("close")
        self.assertIn("state=closed", first)
        self.assertEqual(first.count("/comments"), 1)
        retry = self.row.parent / ".close" / self.row.name
        second = run("close")
        self.assertNotIn("/comments", second)
        self.assertEqual(second.count("state=closed"), 1)
        self.assertEqual(retry.read_text().split("\t")[2], "2")
        third = run("close")
        self.assertNotIn("/comments", third)
        self.assertEqual(third.count("state=closed"), 1)
        self.assertIn("close failed, retry limit reached", (self.root / "vlog.txt").read_text())
        self.assertFalse(self.row.exists() or retry.exists())

    def test_bad_close_retry_retires_without_replaying_verdict(self):
        run = self.merger()
        self.assertIn("state=closed", run("close"))
        retry = self.row.parent / ".close" / self.row.name
        good = retry.read_bytes()
        for bad in (b"bad\n", b"", good[:-1], good + good, good.replace(b"\t1\t", b"\t3\t"),
                    good.replace(good.split(b"\t")[1], b"0" * 40), good[:-1] + b"\textra\n"):
            with self.subTest(bad=bad):
                retry.write_bytes(bad)
                self.assertEqual(run(), "")
                self.assertFalse(self.row.exists() or retry.exists())
                self.assertIn("invalid close retry", (self.root / "vlog.txt").read_text())

    def test_close_retry_requires_current_opt_in(self):
        run = self.merger()
        self.assertIn("state=closed", run("close"))
        pr = self.root / "pr.json"
        pr.write_text(json.dumps({**json.loads(pr.read_text()), "body": ""}))
        self.assertTrue(self.row.exists(), "dispatcher lost the close retry")
        calls = run()
        self.assertFalse(self.row.exists())
        self.assertNotIn("/comments", calls)
        self.assertNotIn("state=closed", calls)

    def test_flag_closes_a_fix_you_will_not_make(self):
        out, calls = self.run_verdict("rejected", "does not compile", "Lease: 1\nclose_if_rejected=true\n")
        self.assertIn("closed (close_if_rejected=true)", out)
        self.assertIn("**REJECTED**: does not compile", calls)
        self.assertIn("state=closed", calls)
        self.assertEqual(calls.count("/comments -f body="), 1)
        self.assertIn("automatic closure", calls)
        self.assertNotIn("Push a fixed file", calls)
        self.assertNotIn("please close it", calls)
        self.assertLess(calls.index("**REJECTED**"), calls.index("state=closed"))

    def test_flag_is_case_insensitive(self):
        out, calls = self.run_verdict("rejected", "lint: sorry", "note Close_If_Rejected = TRUE please")
        self.assertIn("closed (close_if_rejected=true)", out)
        self.assertIn("state=closed", calls)

    def test_without_the_flag_stays_open(self):
        out, calls = self.run_verdict("rejected", "does not compile", "Lease: 1\n")
        self.assertNotIn("close_if_rejected", out)
        self.assertNotIn("state=closed", calls)
        self.assertIn("**REJECTED**:", calls)
        self.assertIn("Push a fixed file", calls)
        self.assertNotIn("automatic closure", calls)

    def test_false_and_a_longer_token_stay_open(self):
        for body in ("close_if_rejected=false", "close_if_rejected=trueish", "notclose_if_rejected=true"):
            out, calls = self.run_verdict("rejected", "does not compile", body)
            self.assertNotIn("state=closed", calls, body)
            self.assertNotIn("closed (close_if_rejected", out)

    def test_fault_is_not_closed(self):
        out, calls = self.run_verdict("fault", "runner died", "close_if_rejected=true")
        self.assertNotIn("state=closed", calls)
        self.assertIn("**FAULT**", calls)
        self.assertNotIn("closed (close_if_rejected", out)

    def test_missing_statement_stays_open(self):
        # Opened before the filed-early rule: not closed for good, and the flag does not close a wait either.
        reason = "lint: mo-1 has no Lean statement yet: send statements/mo-1.lean first (it must be reviewed and merged)"
        out, calls = self.run_verdict("rejected", reason, "close_if_rejected=true", created="2026-11-30T07:00:00Z")
        self.assertNotIn("state=closed", calls)
        self.assertIn("**REJECTED**:", calls)
        self.assertIn("Push a fixed file", calls)
        self.assertNotIn("automatic closure", calls)
        self.assertNotIn("REJECTED for good", out)


if __name__ == "__main__":
    unittest.main()
