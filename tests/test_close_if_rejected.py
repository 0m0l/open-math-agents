"""verdict_one.sh: a pull request body line close_if_rejected=true closes it after a posted rejection.

A compile or lint rejection, and a proof that can never merge, are closed. A FAULT is not (our side, re-run).
A rejection that is waiting for a statement or reduction stays open: that pull request is updated, not replaced.
Without the line, nothing is closed. The match is case-insensitive and does not accept a longer token.
"""
import fcntl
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
  "api --paginate --slurp repos/example/test/issues/7/comments?per_page=100")
    [ "${FAIL:-}" != history ] || exit 1
    if [ -f "$GH_HISTORY" ]; then cat "$GH_HISTORY"; else echo '[[]]'; fi ;;
  "api repos/example/test/issues/7/comments?per_page=100"*)
    if [ -f "$GH_HISTORY" ]; then jq -r ".[0:1] | flatten | $4" "$GH_HISTORY"; fi ;;
  "run download 123 "*) for dest do :; done; cp -R "$DOWNLOAD" "$dest" ;;
  *"/comments -f body="*)
    [ "${FAIL:-}" != comment ] || exit 1
    jq -n --arg body "${*#*body=}" '[[],[{body:$body,user:{id:41898282}}]]' > "$GH_HISTORY"
    if [ "${FAIL:-}" = withdraw ]; then
      jq '.body=""' "$PR_JSON" > "$PR_JSON.new" && mv "$PR_JSON.new" "$PR_JSON"
    elif [ "${FAIL:-}" = protect ]; then
      jq '.title=" [Infra] held"' "$PR_JSON" > "$PR_JSON.new" && mv "$PR_JSON.new" "$PR_JSON"
    fi
    [ "${FAIL:-}" != lost ] || exit 1 ;;
  "api -X PATCH repos/example/test/pulls/7 -f state=closed")
    if [ "${FAIL:-}" = kill ]; then
      grep -qx 7 ../rejected.txt && test -e "../done/pr.7.$HEAD_SHA" && touch recorded-before-close
      kill -KILL "$PPID"
    fi
    [ "${FAIL:-}" != close ] ;;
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
        pr = {"number": 7, "title": "Proof", "state": "open", "base": {"ref": "main"}, "head": {"sha": head}, "changed_files": 1,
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
               "RUN_ID": "1", "RUN_ATTEMPT": "1", "GH_LOG": str(log), "GH_HISTORY": str(self.root / "comments"), "PR_JSON": str(self.root / "pr.json"),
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
        shutil.copytree(self.root / "batch" / row_id, self.root / "batch" / (row_id + "-r2"))
        env["RUN_URL"] = "https://github.com/example/test/actions/runs/99#pr-7-" + env["HEAD_SHA"][:12]
        env["DOWNLOAD"] = str(self.root / "batch" / row_id)
        self.row = self.root / "review-rows" / (row_id + ".3")
        for name in ("gh_get.sh", "verdict_one.sh", "merger_turn.py"):
            shutil.copy(REPO / "tools" / name, self.root / "base_1/tools")
        (self.root / "done").mkdir()
        script = r"""
ROOT=$PWD ORDER_ROWS=$PWD/review-rows ORDER_DIR="" ORDER_SEQ=0 OMA_ORDER_MODE=off
source "${1%/*}/merger_order.sh"
source "${1%/*}/merger_pick.sh"
eval "$(sed -n '/^tracked_credit_intent() {/,/^refresh   #/{ /^refresh   #/d; p; }' "$1")"
id=b7-${HEAD_SHA:0:12}$SUFFIX
merger_hz1_note_checkproof() { [[ ${MERGER_HZ1_ON:-1} == 0 ]] || echo compare >> "$GH_LOG"; }
if [[ $OLD == 1 ]]; then
  RUN_URL=https://github.com/example/test/actions/runs/123
  row=$(printf '123\t%s\t1\t%s\t0\tfailure\tcheck-proof #7' "$HEAD_SHA" "$RUN_URL")
  reserve_merger_turn "$row" "123.1" || exit 1
  touch done/123.1
  ordered_verdict 123 "$HEAD_SHA" 1 "$RUN_URL" 1 1 failure "check-proof #7" ""
  exit $?
fi
row=$(printf '%s\t%s\t3\t%s\t2026-12-01T10:00:00Z\tfailure\tbatch #7\tbatch' "$id" "$HEAD_SHA" "$RUN_URL")
reserve_merger_turn "$row" "$id.3" || exit 1
touch "done/$id.3"
ordered_verdict "$id" "$HEAD_SHA" 3 "$RUN_URL" 0 1 failure "batch #7" batch
"""

        def run(fail="", suffix="", old="0", gate="0", app=""):
            log = self.root / "gh.log"
            log.write_text("")
            subprocess.run(["bash", "-c", script, "_", REPO / "tools/merger_loop.sh"],
                           cwd=self.root, env={**env, "FAIL": fail, "SUFFIX": suffix, "OLD": old,
                                               "OMA_COMMENT_EVERY": gate, "OMA_APP_ID": app}, capture_output=True, check=True)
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
        self.assertEqual(first.count("/comments -f body="), 1)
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

    def test_ambiguous_post_and_lost_checkpoint(self):
        run = self.merger()
        first = run("lost")
        self.assertIn("/comments -f body=", first)
        self.assertNotIn("state=closed", first)
        # A previous checkpoint can predate the post. Only GitHub remembers it.
        shutil.rmtree(self.root / "noart", ignore_errors=True)
        calls = run()
        self.assertNotIn("/comments -f body=", calls)
        self.assertEqual(calls.count("state=closed"), 1)

    def test_killed_at_patch_and_sibling(self):
        run = self.merger()
        self.assertIn("state=closed", run("kill"))
        self.assertTrue((self.slot / "recorded-before-close").exists())
        self.assertTrue((self.row.parent / ".close" / self.row.name).exists())
        self.assertEqual(run(suffix="-r2"), "")
        shutil.rmtree(self.root / "batch")
        calls = run()
        self.assertNotIn("/comments", calls)
        self.assertNotIn("compare", calls)
        self.assertEqual(calls.count("state=closed"), 1)

    def test_live_withdrawal_between_post_and_close(self):
        run = self.merger()
        calls = run("withdraw")
        self.assertIn("/comments -f body=", calls)
        self.assertNotIn("state=closed", calls)

    def test_protected_title_between_post_and_close_retires_retry(self):
        run = self.merger()
        pr = self.root / "pr.json"
        original = pr.read_bytes()
        calls = run("protect")
        self.assertIn("/comments -f body=", calls)
        self.assertNotIn("state=closed", calls)
        self.assertFalse(self.row.exists())
        self.assertFalse((self.slot / "rerun.flag").exists())
        pr.write_bytes(original)
        self.assertEqual(run(), "")

    def test_withdrawal_after_lost_post_neither_reposts_nor_closes(self):
        run = self.merger()
        run("lost")
        pr = self.root / "pr.json"
        pr.write_text(json.dumps({**json.loads(pr.read_text()), "body": ""}))
        calls = run()
        self.assertNotIn("/comments -f body=", calls)
        self.assertNotIn("state=closed", calls)

    def test_old_run_recovers_post_even_with_gate_closed(self):
        run = self.merger()
        self.assertIn("/comments -f body=", run("lost", old="1"))
        history = self.root / "comments"
        history.write_text(json.dumps(json.loads(history.read_text())[1:]))
        calls = run(old="1", gate="99999999999")
        self.assertNotIn("/comments -f body=", calls)
        self.assertIn("state=closed", calls)

    def test_ordinary_row_rejects_another_pr_at_same_head(self):
        run = self.merger()
        self.assertIn("state=closed", run("close", old="1"))
        retry = self.row.parent / ".close/123.1"
        retry.write_bytes(b"8" + retry.read_bytes()[1:])
        self.assertEqual(run(old="1"), "")
        self.assertFalse(retry.exists())

    def test_busy_sibling_leaves_verdict_to_owner(self):
        run = self.merger()
        head = json.loads((self.root / "pr.json").read_text())["head"]["sha"]
        locks = self.root / "review-locks"
        locks.mkdir()
        with (locks / ("7." + head)).open("a") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            calls = run(suffix="-r2")
            self.assertNotIn("/comments", calls)
            self.assertNotIn("state=closed", calls)
            self.assertFalse((self.root / "done" / ("pr.7." + head)).exists())
        self.assertIn("state=closed", run())

    def test_sibling_cannot_repost_while_close_pending(self):
        run = self.merger()
        self.assertIn("state=closed", run("close"))
        self.assertEqual(run(suffix="-r2"), "")
        self.assertIn("state=closed", run())

    def test_history_failure_cannot_authorize_post_or_close(self):
        run = self.merger()
        for history, fail in ((None, "history"), ("[null]", ""), ("[]", "")):
            if history:
                (self.root / "comments").write_text(history)
            calls = run(fail)
            self.assertNotIn("/comments -f body=", calls)
            self.assertNotIn("state=closed", calls)

    def test_user_copy_does_not_confirm_a_bot_comment(self):
        run = self.merger()
        run("lost")
        saved = self.root / "comments"
        saved.write_text(saved.read_text().replace("41898282", "1234"))
        calls = run()
        self.assertIn("/comments -f body=", calls)
        self.assertIn("state=closed", calls)

    def test_configured_app_notice_confirms_post(self):
        run = self.merger()
        run("lost")
        saved = self.root / "comments"
        item = json.loads(saved.read_text())[1][0]
        item.update(user={"id": 1234}, performed_via_github_app={"id": 123})
        saved.write_text(json.dumps([[item]]))
        calls = run(app="123")
        self.assertNotIn("/comments -f body=", calls)
        self.assertIn("state=closed", calls)

    def test_live_changes_stop_recovered_close(self):
        run = self.merger()
        self.assertIn("state=closed", run("close"))
        retry = self.row.parent / ".close" / self.row.name
        good = retry.read_bytes()
        pr = self.root / "pr.json"
        original = json.loads(pr.read_text())
        for change in ({"state": "closed"}, {"base": {"ref": "dev"}}, {"head": {"sha": "0"*40}},
                       {"title": "[batch] x"}, {"title": " [Infra] x"}, {"title": "[site] x"}, {"body": ""}):
            with self.subTest(change=change):
                retry.write_bytes(good)
                pr.write_text(json.dumps({**original, **change}))
                calls = run()
                self.assertIn("/pulls/7", calls)
                self.assertNotIn("compare", calls)
                self.assertNotIn("/comments", calls)
                self.assertNotIn("state=closed", calls)

    def test_failed_post_cannot_close_even_without_errexit(self):
        run = self.merger()
        worker = self.root / "base_1/tools/verdict_one.sh"
        worker.write_text(worker.read_text().replace("set -euo pipefail", "set -uo pipefail", 1))
        self.assertNotIn("state=closed", run("comment"))
        self.assertIn("state=closed", run("close"))
        self.assertTrue(self.row.exists())
        self.assertNotIn("/comments", run())

    def test_bad_close_retry_retires_without_replaying_verdict(self):
        run = self.merger()
        self.assertIn("state=closed", run("close"))
        retry = self.row.parent / ".close" / self.row.name
        good = retry.read_bytes()
        for bad in (b"8" + good[1:], b"bad\n", b"", good[:-1], good + good, good.replace(b"\t1\t", b"\t3\t"),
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
