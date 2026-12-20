"""Exercise retry interruption, concurrent intake and restore through the actual CLI."""
import calendar
import importlib.util
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock

HELPER = Path(__file__).resolve().parents[1] / "tools/credit_retries.py"

spec = importlib.util.spec_from_file_location("credit_retries", HELPER)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)


def live(pids):
    """The pids (one per line in the file) still running (a zombie is not)."""
    alive = []
    for pid in (int(p) for p in pids.read_text().split()):
        try:
            os.kill(pid, 0)
            if Path(f"/proc/{pid}/stat").read_text().rsplit(")", 1)[1].split()[0] != "Z":
                alive.append(pid)
        except (OSError, IndexError):
            pass
    return alive


def capped(run):
    """r10: child_run goes through run_capped(command, seconds, **options) (a session of its own, killed whole): the
    mocks written for subprocess.run(command, timeout=seconds, **options) see the same call."""
    return lambda command, seconds, **options: run(command, timeout=seconds, **options)


class RetryRecovery(unittest.TestCase):
    def test_interrupted_batch_and_handoff(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            tool = root / "base/tools/credit.sh"
            tool.parent.mkdir(parents=True)
            tool.write_text('case "$1" in 10) exit 0;; 11) exit 1;; 12) touch "$ROOT/started"; sleep 60;; esac\n')
            inbox = root / "credit_retry.txt"
            inbox.write_text("10\n11\n12\n13\n13\n")
            (root / "credit_todo.txt").write_text("14\n10\n")
            env = {**os.environ, "ROOT": tmp, "CREDIT_RETRY_FILE": str(inbox)}
            cmd = [sys.executable, "-I", str(HELPER)]
            def snapshot():
                return subprocess.check_output([*cmd, "snapshot"], env=env, text=True)
            process = subprocess.Popen([*cmd, "retry"], env=env, start_new_session=True)
            try:
                for _ in range(200):
                    if (root / "started").exists():
                        break
                    time.sleep(0.025)
                self.assertTrue((root / "started").exists())
                with inbox.open("a") as stream:
                    stream.write("15\n")
                saved = snapshot()
                self.assertEqual(saved, "13\n14\n15\n11\n12\n")  # untried first, then by PR number
            finally:
                if process.poll() is None:
                    os.killpg(process.pid, signal.SIGTERM)
                process.wait()
            self.assertEqual(snapshot(), saved)
            # New runners restore precisely the existing, one-number-per-line file.
            (root / "credit_attempts.log").unlink()
            (root / "credit_todo.txt").unlink()
            inbox.write_text(saved)
            # A new runner has no attempt journal: the same PRs, parents (lower numbers) first.
            self.assertEqual(snapshot(), "11\n12\n13\n14\n15\n")
            tool.write_text("exit 0\n")
            subprocess.run([*cmd, "retry"], env=env, check=True)
            self.assertEqual(snapshot(), "")

    def test_verdict_acknowledgment(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            curl = root / "curl"
            curl.write_text('#!/bin/sh\nprintf "%s" "$BODY"\nexit "$RC"\n')
            curl.chmod(0o755)
            pr, files, retry = root / "pr", root / "files", root / "retry"
            pr.write_text('{"number":17}')
            files.write_text('[]')
            env = {"PATH": f"{root}:{os.environ['PATH']}", "CREDIT_PR": str(pr),
                   "CREDIT_FILES": str(files), "MERGE_SHA": "invalid", "CREDIT_RETRY_FILE": str(retry)}
            for body, rc, terminal in [
                ('{"ok":true}', 18, False),  # curl received fewer bytes than promised
                ('{"ok": true}', 0, True),
                ('{"nested":{"ok":true}}', 0, False),
                ('{"ok":true', 0, False),
                ('{"ok":"true"}', 0, False),
                ('{} {"ok":true}', 0, False),
                ('{"error":"not_merged"}', 0, False),
                ('{"error":"bad_request"}', 0, True),
                ('{"ok":false,"error":"bad_request"}', 0, True),
                ('{"error":"bad_request","metadata":{"ok":true}}', 0, True),
                ('{"ok":true,"error":"bad_request"}', 0, False),
                ('{"ok":"true","error":"bad_request"}', 0, False),
                ('{"error":"bad_request"}', 18, False),
            ]:
                with self.subTest(body=body, rc=rc):
                    retry.unlink(missing_ok=True)
                    result = subprocess.run(["bash", HELPER.with_name("credit.sh"), "17"], cwd=root,
                                            env={**env, "BODY": body, "RC": str(rc)}, capture_output=True)
                    self.assertEqual(result.returncode == 0, terminal, result.stderr)
                    self.assertEqual(retry.read_text() if retry.exists() else "", "" if terminal else "17\n")
                    if terminal:
                        answer = json.loads(body)
                        if "error" in answer:
                            answer = {"error": answer["error"]}
                            self.assertNotIn(b'"ok":true', result.stdout + result.stderr)
                        self.assertEqual(result.stdout.strip(), json.dumps(answer, separators=(",", ":")).encode())
                    else:
                        explanation = b'{"error":"not_merged"}\n' if body == '{"error":"not_merged"}' else b""
                        self.assertEqual(result.stdout, explanation)
                        if explanation:
                            self.assertEqual(module.outcome(result, False, False), "not_merged")
                        combined = result.stdout + result.stderr
                        self.assertNotIn(b'"ok":true', combined)
                        self.assertNotIn(b'"error":"', result.stderr if explanation else combined)

    def test_writer_keeps_incomplete_acknowledgment_retryable(self):
        # Exercise the actual receipt guard without a merge or service request.
        script = HELPER.with_name("verdict_one.sh").read_text()
        start = script.index('        if [[ -e writer-receipt.flag &&')
        stop = script.index("\n        else", start)
        guard = script[start:stop] + "\nelse exit 2; fi\n"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            credit = root / "base/tools/credit.sh"
            credit.parent.mkdir(parents=True)
            credit.write_text('[[ "$CREDIT_SOURCE_BLOB" == "$EXPECTED_BLOB" ]] || exit 3\n'
                              'printf "%s\n" "$RESPONSE"\nexit "$RC"\n')
            (root / "writer-receipt.flag").touch()
            journal = root / "credit_attempts.log"
            env = {**os.environ, "PR": "17", "HEAD_SHA": "a" * 40, "MERGE_SHA": "b" * 40,
                   "INTAKE_BLOB": "c" * 40, "EXPECTED_BLOB": "c" * 40, "RESPONSE": '{"ok":true}',
                   "CREDIT_RETRY_FILE": str(root / "credit_retry.txt")}
            subprocess.run(["bash", "-c", guard], cwd=root, env={**env, "RC": "18"}, check=True)
            self.assertFalse(journal.exists())
            subprocess.run(["bash", "-c", guard], cwd=root, env={**env, "RC": "0"}, check=True)
            self.assertEqual(journal.read_text(), f"done 17 {'a' * 40} {'b' * 40}\n")

    def test_initial_credit_records_a_failed_file_read(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            gh = root / "gh"
            gh.write_text("#!/bin/sh\nexit 1\n")
            gh.chmod(0o755)
            pr = root / "pr.json"
            pr.write_text('{"number":17}')
            inbox = root / "credit_retry.txt"
            env = {**os.environ, "PATH": f"{root}:{os.environ['PATH']}",
                   "REPO": "owner/repo", "CREDIT_PR": str(pr), "CREDIT_FILES": "",
                   "CREDIT_RETRY_FILE": str(inbox), "MERGE_SHA": "a" * 40}
            result = subprocess.run(["bash", HELPER.with_name("credit.sh"), "17"],
                                    cwd=root, env=env)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(inbox.read_text(), "17\n")

    def test_exact_receipt_survives_legacy_acknowledgement_and_refused_credit(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            script = root / "base/tools/credit.sh"
            script.parent.mkdir(parents=True)
            script.write_text(
                '[[ "$1" == 17 && "$CREDIT_EXPECT_HEAD" == "$EXPECTED_HEAD" && '
                '"$CREDIT_EXPECT_MERGE" == "$EXPECTED_MERGE" ]] || exit 1\n'
                'printf "%s\\n" "$RESPONSE"\n'
            )
            record = f"17 {'a' * 40} {'b' * 40}\n"
            inbox = root / "credit_retry.txt"
            inbox.write_text("17\n" + record)
            journal = root / "credit_attempts.log"
            journal.write_text("done 17\n")
            env = {**os.environ, "CREDIT_RETRY_FILE": str(inbox), "EXPECTED_HEAD": "a" * 40,
                   "EXPECTED_MERGE": "b" * 40}
            cli = [sys.executable, "-I", str(HELPER)]
            self.assertEqual(subprocess.check_output([*cli, "snapshot"], env=env, text=True), record)
            subprocess.run([*cli, "retry"], env={**env, "RESPONSE": '{"error":"bad_request"}'}, check=True)
            self.assertEqual(subprocess.check_output([*cli, "snapshot"], env=env, text=True), record)
            subprocess.run([*cli, "retry"], env={**env, "RESPONSE": '{"ok":true}'}, check=True)
            self.assertEqual(subprocess.check_output([*cli, "snapshot"], env=env, text=True), "")

    def test_exact_credit_checks_live_merge_before_post(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "gh").write_text(
                '#!/bin/sh\ncase "$2" in */files) cat "$FILES";; *) cat "$PULL";; esac\n'
            )
            (root / "curl").write_text("#!/bin/sh\ncp credit.json \"$POSTED\"\necho '{\"ok\":true}'\n")
            for name in ("gh", "curl"):
                (root / name).chmod(0o755)
            pull, files, posted = (root / name for name in ("pull", "files", "posted"))
            files.write_text('[{"filename":"proofs/test.lean","status":"added"}]')
            head, sha = "a" * 40, "b" * 40
            pr = dict(number=17, merged=True, base={"ref": "main"}, head={"sha": head},
                      merge_commit_sha=sha, changed_files=1, user={"login": "author"})
            env = {**os.environ, "PATH": f"{root}:{os.environ['PATH']}", "REPO": "owner/repo",
                   "CREDIT_RETRY_FILE": os.devnull, "CREDIT_EXPECT_HEAD": head, "CREDIT_EXPECT_MERGE": sha,
                   "PULL": str(pull), "FILES": str(files), "POSTED": str(posted)}
            cmd = ["bash", HELPER.with_name("credit.sh"), "17"]
            for change in ({"merged": False}, {"head": {"sha": "c" * 40}}, {"merge_commit_sha": "d" * 40}):
                pull.write_text(json.dumps({**pr, **change}))
                self.assertNotEqual(subprocess.run(cmd, cwd=root, env=env).returncode, 0)
                self.assertFalse(posted.exists())
            pull.write_text(json.dumps(pr))
            subprocess.run(cmd, cwd=root, env=env, check=True, capture_output=True)
            self.assertEqual(json.loads(posted.read_text())["mergeSha"], sha)

    def test_default_credit_waits_for_github_merge_confirmation(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "gh").write_text(
                '#!/bin/sh\ncase "$2" in\n'
                '*/pulls/17) n=$(grep -c "^pull$" "$CALLS" || :); echo pull >> "$CALLS";'
                ' sed -n "$((n + 1))p" "$PULLS";;\n'
                '*/commits/*) echo commit >> "$CALLS"; printf "%s\\n" "$COMMIT";;\n'
                '*/pulls/17/files) echo files >> "$CALLS";'
                ' echo \'[{"filename":"proofs/Demo.lean","status":"modified"}]\';;\n'
                '*) exit 97;;\nesac\n'
            )
            (root / "sleep").write_text('#!/bin/sh\necho "wait:$1" >> "$CALLS"\n')
            (root / "curl").write_text(
                '#!/bin/sh\necho post >> "$CALLS"; cp credit.json "$POSTED"\n'
                'if jq -e \'.merged == true\' credit.json >/dev/null; then\n'
                '  echo \'{"ok":true}\'; else echo \'{"error":"not_merged"}\'; fi\n'
            )
            for name in ("gh", "sleep", "curl"):
                (root / name).chmod(0o755)
            pulls, posted, calls, retry = (root / name for name in ("pulls", "posted", "calls", "retry"))
            sha = "b" * 40
            pr = dict(number=17, base={"ref": "main"}, head={"sha": "a" * 40}, merge_commit_sha=sha,
                      user={"login": "author"}, html_url="https://github.com/owner/repo/pull/17")
            commit = {"sha": sha, "parents": [{"sha": "c" * 40}], "commit": {"message": "Demo proof (#17)"}}
            env = {"PATH": f"{root}:{os.environ['PATH']}", "REPO": "owner/repo",
                   "OMA_SITE": "https://desk.invalid", "CREDIT_RETRY_FILE": str(retry), "PULLS": str(pulls),
                   "POSTED": str(posted), "CALLS": str(calls), "COMMIT": json.dumps(commit)}
            for values, confirmed in (([False, False, False], False), (["true"] * 3, False),
                                      ([True], True), ([False, False, True], True)):
                with self.subTest(values=values):
                    pulls.write_text("".join(json.dumps({**pr, "merged": value}) + "\n" for value in values))
                    calls.write_text("")
                    retry.unlink(missing_ok=True)
                    posted.unlink(missing_ok=True)
                    result = subprocess.run(["bash", HELPER.with_name("credit.sh"), "17"], cwd=root,
                                            env=env, capture_output=True, text=True)
                    expected = ["pull", "wait:4"] * (len(values) - 1) + ["pull"]
                    if confirmed:
                        expected += ["commit", "files", "post"]
                    self.assertEqual(calls.read_text().splitlines(), expected, result.stdout + result.stderr)
                    if confirmed:
                        self.assertEqual(result.returncode, 0)
                        self.assertFalse(retry.exists())
                        self.assertEqual(json.loads(posted.read_text())["mergeSha"], sha)
                    else:
                        self.assertEqual(result.returncode, 1)
                        self.assertEqual(retry.read_text(), "17\n")
                        self.assertFalse(posted.exists())


    def test_default_credit_needs_the_pull_requests_own_merge_commit(self):
        # Default mode (verdict.yml, backlog_pass.sh): GitHub's merged flag follows the head commit, so a pull request
        # that only reuses the head of another merged one is "merged" too. Only its own merge commit earns a credit.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "gh").write_text('#!/bin/sh\necho "$2" >> "$CALLS"\n'
                                     'case "$2" in */files) cat "$FILES";; */commits/*) cat "$COMMIT" || exit 1;;\n'
                                     '*/compare/*) cat "$COMPARE" || exit 1;; *) cat "$PULL";; esac\n')
            (root / "curl").write_text("#!/bin/sh\ncp credit.json \"$POSTED\"\necho '{\"ok\":true}'\n")
            for name in ("gh", "curl"):
                (root / name).chmod(0o755)
            pull, files, commit, compare, posted, calls, retry = (
                root / name for name in ("pull", "files", "commit", "compare", "posted", "calls", "retry"))
            files.write_text('[{"filename":"proofs/Demo.lean","status":"modified"}]')
            head, sha, main = "a" * 40, "b" * 40, "c" * 40
            pr = dict(number=17, merged=True, base={"ref": "main"}, head={"sha": head}, merge_commit_sha=sha,
                      changed_files=1, user={"login": "author"}, html_url="https://github.com/owner/repo/pull/17")
            pull.write_text(json.dumps(pr))
            env = {**os.environ, "PATH": f"{root}:{os.environ['PATH']}", "REPO": "owner/repo",
                   "CREDIT_RETRY_FILE": str(retry), "PULL": str(pull), "FILES": str(files), "COMMIT": str(commit),
                   "COMPARE": str(compare), "POSTED": str(posted), "CALLS": str(calls)}
            for name in ("CREDIT_PR", "CREDIT_FILES", "MERGE_SHA", "CREDIT_EXPECT_HEAD", "CREDIT_EXPECT_MERGE",
                         "LEDGER_FILE", "ACTIONS_ID_TOKEN_REQUEST_URL"):
                env.pop(name, None)

            def run(parents, subject, status="behind", merge=sha):
                for path in (posted, retry, commit, compare):
                    path.unlink(missing_ok=True)
                calls.write_text("")
                if parents is not None:
                    commit.write_text(json.dumps({"sha": merge, "parents": [{"sha": p} for p in parents],
                                                  "commit": {"message": subject + "\n\nbody"}}))
                if status is not None:
                    compare.write_text(status + "\n")
                return subprocess.run(["bash", HELPER.with_name("credit.sh"), "17"], cwd=root, env=env,
                                      capture_output=True, text=True)

            # its own merge: a squash, a merge commit by tools/git_merge.sh, a merge by GitHub's button
            for parents, subject in (([main], "Demo proof (#17)"), ([main, head], "proofs/Demo.lean (#17)"),
                                     ([main, head], "Merge pull request #17 from someone/branch")):
                with self.subTest(subject=subject):
                    self.assertEqual(run(parents, subject).returncode, 0)
                    self.assertEqual(json.loads(posted.read_text())["mergeSha"], sha)
                    self.assertFalse(retry.exists())
                    self.assertNotIn("/compare/", calls.read_text())   # no extra read when the check passes
            # the head reused from #16, whose merge commit (on main) GitHub names: final, nothing sent, not retried
            for parents, subject in (([main, head], "Other proof (#16)"), ([main, head], "Merge pull request #16 from x/y"),
                                     ([main, head], "Other proof (#170)"), ([main, "d" * 40], "Demo proof (#17)"),
                                     ([main], "Demo proof"), ([main, head, "e" * 40], "Demo proof (#17)")):
                with self.subTest(subject=subject, parents=len(parents)):
                    result = run(parents, subject)
                    self.assertEqual(result.returncode, 0)
                    self.assertIn("not credited", result.stdout)
                    self.assertFalse(posted.exists())
                    self.assertFalse(retry.exists())
            # GitHub names the head itself as the merge (a fast-forward): not this pull request's own merge either
            pull.write_text(json.dumps({**pr, "merge_commit_sha": head}))
            self.assertEqual(run([main], "Demo proof (#17)", merge=head).returncode, 0)
            self.assertFalse(posted.exists())
            pull.write_text(json.dumps(pr))
            # not on main yet (a provisional merge commit), or GitHub unreadable: retried, nothing sent
            for parents, status in (([main, head], "diverged"), ([main, head], None), (None, "behind")):
                with self.subTest(parents=parents, status=status):
                    result = run(parents, "Merge %s into %s" % (head, main), status=status)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertFalse(posted.exists())
                    self.assertEqual(retry.read_text(), "17\n")

    def test_credit_survives_failing_file_list_and_sends_checked_source(self):
        # GitHub answers /pulls/N/files with 500/502 (30 Nov): the file list and the merged file come from the merge
        # commit, and the source is sent only when it hashes to the blob id GitHub gives for it.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "gh").write_text('#!/bin/sh\necho "$2" >> "$CALLS"\n'
                                     'case "$2" in */files) echo \'{"message":"Server Error"}\'; exit 1;;\n'
                                     '*/commits/*) cat "$COMMIT";; *) cat "$PULL";; esac\n')
            (root / "curl").write_text("#!/bin/sh\ncp credit.json \"$POSTED\"\necho '{\"ok\":true}'\n")
            for name in ("gh", "curl"):
                (root / name).chmod(0o755)
            pull, commit, posted, calls = (root / name for name in ("pull", "commit", "posted", "calls"))
            head, sha, main = "a" * 40, "b" * 40, "c" * 40
            path = "reductions/Demo.R1.lean"
            source = "theorem OMA.h1 : True := trivial\n\ntheorem OMA.h2 : True := trivial"
            blob = subprocess.run(["git", "hash-object", "--stdin"], input=source, capture_output=True,
                                  text=True, check=True).stdout.strip()
            patch = "@@ -0,0 +1,3 @@\n" + "\n".join("+" + line for line in source.split("\n")) + "\n\\ No newline at end of file"
            pr = dict(number=17, merged=True, base={"ref": "main"}, head={"sha": head}, merge_commit_sha=sha,
                      changed_files=1, user={"login": "author"}, html_url="https://github.com/owner/repo/pull/17")
            pull.write_text(json.dumps(pr))
            env = {**os.environ, "PATH": f"{root}:{os.environ['PATH']}", "REPO": "owner/repo",
                   "CREDIT_RETRY_FILE": str(root / "retry"), "CREDIT_EXPECT_HEAD": head, "CREDIT_EXPECT_MERGE": sha,
                   "PULL": str(pull), "COMMIT": str(commit), "POSTED": str(posted), "CALLS": str(calls)}
            # credit.sh outside any checkout: nothing to read locally, as in the merger's depth-1 base for old merges
            script = root / "base/tools/credit.sh"
            script.parent.mkdir(parents=True)
            script.write_text(HELPER.with_name("credit.sh").read_text())
            def run(parents, file_blob=blob, file_patch=patch):
                posted.unlink(missing_ok=True)
                calls.write_text("")
                commit.write_text(json.dumps({"sha": sha, "parents": [{"sha": p} for p in parents], "files": [
                    {"filename": path, "status": "added", "sha": file_blob, "patch": file_patch}]}))
                return subprocess.run(["bash", script, "17"], cwd=root, env=env, capture_output=True)
            self.assertEqual(run([main, head]).returncode, 0)
            sent = json.loads(posted.read_text())
            self.assertEqual(sent["files"], [{"filename": path, "status": "added"}])
            self.assertEqual((sent["source"], sent["sourceBlob"]), (source, blob))
            # one read of the merge commit serves both the file list and the source
            self.assertEqual(calls.read_text().count("/commits/"), 1)
            # a squash commit (one parent) is the pull request's change too; with a trailing newline this time
            self.assertEqual(run([main], *(lambda s: (subprocess.run(["git", "hash-object", "--stdin"], input=s,
                capture_output=True, text=True, check=True).stdout.strip(),
                "@@ -0,0 +1,3 @@\n" + "\n".join("+" + l for l in source.split("\n"))))(source + "\n")).returncode, 0)
            self.assertEqual(json.loads(posted.read_text())["source"], source + "\n")
            # a merge whose second parent is not the head says nothing about this pull request: retried, not posted
            self.assertNotEqual(run([main, "d" * 40]).returncode, 0)
            self.assertFalse(posted.exists())
            self.assertEqual((root / "retry").read_text(), "17\n")
            # a copy that does not hash to GitHub's blob id is never sent: the site reads GitHub as before
            self.assertEqual(run([main, head], file_blob="e" * 40).returncode, 0)
            sent = json.loads(posted.read_text())
            self.assertNotIn("source", sent)
            self.assertEqual(sent["files"], [{"filename": path, "status": "added"}])
            self.assertEqual(run([main, head], file_patch=patch.replace("+theorem OMA.h2", " theorem OMA.h2")).returncode, 0)
            self.assertNotIn("source", json.loads(posted.read_text()))

    def test_merge_time_credit_reads_the_merged_file_locally(self):
        # At merge time the slot's checkout holds the head (tools/git_merge.sh): no GitHub call is needed at all.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            base = root / "base"
            (base / "tools").mkdir(parents=True)
            (base / "tools/credit.sh").write_text(HELPER.with_name("credit.sh").read_text())
            (base / "proofs").mkdir()
            (base / "proofs/Demo.lean").write_text("theorem OMA.disproof : False := sorry\n")
            git = ["git", "-C", str(base), "-c", "user.name=t", "-c", "user.email=t@t"]
            subprocess.run([*git, "init", "-q"], check=True)
            subprocess.run([*git, "add", "proofs/Demo.lean"], check=True)
            subprocess.run([*git, "commit", "-qm", "head"], check=True)
            head = subprocess.run([*git, "rev-parse", "HEAD"], capture_output=True, text=True, check=True).stdout.strip()
            blob = subprocess.run([*git, "rev-parse", "HEAD:proofs/Demo.lean"], capture_output=True, text=True,
                                  check=True).stdout.strip()
            (root / "gh").write_text("#!/bin/sh\necho called >> \"$CALLS\"\nexit 1\n")
            (root / "curl").write_text("#!/bin/sh\ncp credit.json \"$POSTED\"\necho '{\"ok\":true}'\n")
            for name in ("gh", "curl"):
                (root / name).chmod(0o755)
            (root / "pr.json").write_text(json.dumps(dict(number=17, merged=True, base={"ref": "main"},
                head={"sha": head}, user={"login": "author"}, html_url="https://github.com/owner/repo/pull/17")))
            (root / "files.json").write_text('[{"filename":"proofs/Demo.lean","status":"added"}]')
            env = {**os.environ, "PATH": f"{root}:{os.environ['PATH']}", "REPO": "owner/repo",
                   "CREDIT_RETRY_FILE": os.devnull, "CREDIT_PR": str(root / "pr.json"),
                   "CREDIT_FILES": str(root / "files.json"), "MERGE_SHA": "f" * 40,
                   "POSTED": str(root / "posted"), "CALLS": str(root / "calls")}
            subprocess.run(["bash", base / "tools/credit.sh", "17"], cwd=root, env=env, check=True, capture_output=True)
            sent = json.loads((root / "posted").read_text())
            self.assertEqual((sent["source"], sent["sourceBlob"], sent["mergeSha"]),
                             ("theorem OMA.disproof : False := sorry\n", blob, "f" * 40))
            self.assertFalse((root / "calls").exists())

    def test_intake_credit_reads_the_checked_blob_locally(self):
        # Merger intake (tools/merger_intake.sh): a slot that did not lead the group commit has neither the merge
        # commit nor the head, only the checked blob its review wrote (CREDIT_SOURCE_BLOB). No GitHub call.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            base = root / "base"
            (base / "tools").mkdir(parents=True)
            (base / "tools/credit.sh").write_text(HELPER.with_name("credit.sh").read_text())
            subprocess.run(["git", "-C", str(base), "init", "-q"], check=True)
            text = "theorem OMA.h : True := trivial\n"
            blob = subprocess.run(["git", "-C", str(base), "hash-object", "-w", "--stdin"], input=text,
                                  capture_output=True, text=True, check=True).stdout.strip()
            (root / "gh").write_text("#!/bin/sh\necho called >> \"$CALLS\"\nexit 1\n")
            (root / "curl").write_text("#!/bin/sh\ncp credit.json \"$POSTED\"\necho '{\"ok\":true}'\n")
            for name in ("gh", "curl"):
                (root / name).chmod(0o755)
            (root / "pr.json").write_text(json.dumps(dict(number=17, merged=True, base={"ref": "main"},
                head={"sha": "c" * 40}, user={"login": "author"}, html_url="https://github.com/owner/repo/pull/17")))
            (root / "files.json").write_text('[{"filename":"proofs/Demo.lean","status":"added"}]')
            env = {**os.environ, "PATH": f"{root}:{os.environ['PATH']}", "REPO": "owner/repo",
                   "CREDIT_RETRY_FILE": os.devnull, "CREDIT_PR": str(root / "pr.json"),
                   "CREDIT_FILES": str(root / "files.json"), "MERGE_SHA": "f" * 40, "CREDIT_SOURCE_BLOB": blob,
                   "POSTED": str(root / "posted"), "CALLS": str(root / "calls")}
            subprocess.run(["bash", base / "tools/credit.sh", "17"], cwd=root, env=env, check=True, capture_output=True)
            sent = json.loads((root / "posted").read_text())
            self.assertEqual((sent["source"], sent["sourceBlob"]), (text, blob))
            self.assertFalse((root / "calls").exists())

    def test_credit_carries_the_merge_time(self):
        # The site scores a credit at its merge time (lib/points.ts pointsAtMerge), as the ledger does: a proof merged
        # just before a reclassification keeps its points even when its credit arrives after it. The merger passes the
        # pull request it read before merging (no merged_at): credit.sh sends the merge commit's time from its checkout,
        # else now; a merged_at the caller has (tools/credit_backfill.py, tools/credit_retries.py) is kept as it is.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            base = root / "base"
            (base / "tools").mkdir(parents=True)
            (base / "tools/credit.sh").write_text(HELPER.with_name("credit.sh").read_text())
            (base / "proofs").mkdir()
            (base / "proofs/Demo.lean").write_text("theorem demo : True := trivial\n")
            git = ["git", "-C", str(base), "-c", "user.name=t", "-c", "user.email=t@t"]
            subprocess.run([*git, "init", "-q"], check=True)
            subprocess.run([*git, "add", "proofs/Demo.lean"], check=True)
            subprocess.run([*git, "commit", "-qm", "merge"], check=True,
                           env={**os.environ, "GIT_COMMITTER_DATE": "2026-12-12T23:58:00Z", "GIT_AUTHOR_DATE": "2026-12-12T20:00:00Z"})
            merge = subprocess.run([*git, "rev-parse", "HEAD"], capture_output=True, text=True, check=True).stdout.strip()
            (root / "gh").write_text("#!/bin/sh\nexit 1\n")
            (root / "curl").write_text("#!/bin/sh\ncp credit.json \"$POSTED\"\necho '{\"ok\":true}'\n")
            for name in ("gh", "curl"):
                (root / name).chmod(0o755)
            pr = dict(number=17, merged=False, base={"ref": "main"}, head={"sha": merge}, user={"login": "author"},
                      html_url="https://github.com/owner/repo/pull/17", created_at="2026-12-12T10:00:00Z")
            (root / "files.json").write_text('[{"filename":"proofs/Demo.lean","status":"added"}]')
            env = {**os.environ, "PATH": f"{root}:{os.environ['PATH']}", "REPO": "owner/repo",
                   "CREDIT_RETRY_FILE": os.devnull, "CREDIT_PR": str(root / "pr.json"),
                   "CREDIT_FILES": str(root / "files.json"), "POSTED": str(root / "posted")}

            def sent(pull, sha):
                (root / "pr.json").write_text(json.dumps(pull))
                subprocess.run(["bash", base / "tools/credit.sh", "17"], cwd=root, env={**env, "MERGE_SHA": sha},
                               check=True, capture_output=True)
                return json.loads((root / "posted").read_text())

            # the merge commit's committer time (when it was made), not the author's
            self.assertEqual(sent(pr, merge)["mergedAt"], "2026-12-12T23:58:00Z")
            # GitHub's merged_at when the caller has it
            self.assertEqual(sent({**pr, "merged_at": "2026-12-12T23:57:30Z"}, merge)["mergedAt"], "2026-12-12T23:57:30Z")
            # a merge commit this checkout does not hold: now (what tools/ledger_entry.py writes then)
            before = time.time()
            at = sent(pr, "f" * 40)["mergedAt"]
            self.assertRegex(at, r"^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ$")
            t = calendar.timegm(time.strptime(at, "%Y-%m-%dT%H:%M:%SZ"))
            self.assertTrue(before - 2 <= t <= time.time() + 1, at)

    def test_limit_and_retry_rotation(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            tool = root / "base/tools/credit.sh"
            tool.parent.mkdir(parents=True)
            tool.write_text('echo "$1" >> "$ROOT/started"; exit 1\n')
            inbox = root / "credit_retry.txt"
            inbox.write_text("".join(f"{n}\n" for n in range(1, 42)))
            env = {**os.environ, "ROOT": tmp, "CREDIT_RETRY_FILE": str(inbox)}
            for _ in range(2):
                subprocess.run([sys.executable, "-I", HELPER, "retry"], env=env, check=True)
            seen = (root / "started").read_text().splitlines()
            self.assertEqual(len(seen), 60)
            self.assertEqual(seen[:41], [str(n) for n in range(1, 42)])

    def test_credit_batch_requires_complete_matching_github_data(self):
        number = b"17"
        repo = "owner/repo"
        row = dict(number=17, merged=True, url="https://github.com/owner/repo/pull/17",
                   mergedAt="2026-11-29T08:00:00Z", createdAt="2026-11-28T08:00:00Z",
                   mergeCommit={"oid": "a" * 40}, author={"__typename": "User", "login": "author"},
                   baseRefName="main", body="credit", changedFiles=1,
                   files={"totalCount": 1, "nodes": [{"path": "proofs/test.lean", "changeType": "MODIFIED"}]})
        pr, files = module.merged_input(repo, number, row)
        self.assertEqual((pr["user"]["login"], pr["merge_commit_sha"]), ("author", "a" * 40))
        self.assertEqual(files, [{"filename": "proofs/test.lean", "status": "modified"}])
        for change in ({"merged": False}, {"number": 18}, {"url": "elsewhere"}, {"baseRefName": "next"},
                       {"author": None}, {"author": {"__typename": "Bot", "login": "author"}},
                       {"changedFiles": 2}, {"mergeCommit": None}, {"body": None},
                       {"files": {"totalCount": 2, "nodes": row["files"]["nodes"]}}):
            with self.subTest(change=change):
                self.assertIsNone(module.merged_input(repo, number, {**row, **change}))
        reply = {"data": {"rateLimit": {"remaining": 4000},
                          "repository": {"nameWithOwner": repo, "p17": row}}}
        # (r11: the read goes through run_capped, a session of its own killed whole at its time)
        with mock.patch.dict(os.environ, REPO=repo), mock.patch.object(module, "run_capped") as gh:
            gh.return_value.stdout = json.dumps(reply)
            self.assertEqual(module.batch_inputs([number]), {number: (pr, files)})
            exact = {number: ("b" * 40, "a" * 40)}
            row["headRefOid"] = "b" * 40
            gh.return_value.stdout = json.dumps(reply)
            self.assertEqual(module.batch_inputs([number], exact=exact), {number: (pr, files)})
            self.assertIn("headRefOid", json.loads(gh.call_args.kwargs["input"])["query"])
            for key, value in (("headRefOid", "c" * 40), ("mergeCommit", {"oid": "d" * 40})):
                response = {**row, key: value}
                reply["data"]["repository"]["p17"] = response
                gh.return_value.stdout = json.dumps(reply)
                self.assertEqual(module.batch_inputs([number], exact=exact), {})
            reply["data"]["repository"]["p17"] = row
            reply["data"]["rateLimit"]["remaining"] = 50
            gh.return_value.stdout = json.dumps(reply)
            self.assertEqual(module.batch_inputs([number]), {})
            reply["errors"] = [{"message": "unavailable"}]
            reply["data"]["rateLimit"]["remaining"] = 4000
            gh.return_value.stdout = json.dumps(reply)
            self.assertEqual(module.batch_inputs([number]), {})
            gh.side_effect = subprocess.TimeoutExpired("read", 15)
            self.assertEqual(module.batch_inputs([number]), {})

    def test_extra_retries_need_confirmations_and_batched_github_inputs(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            control = root / "base/.github/merger-credit-retries"
            control.parent.mkdir(parents=True)
            tool = root / "base/tools/credit.sh"
            tool.parent.mkdir()
            tool.write_text('if [[ -n ${CREDIT_PR:-} ]]; then echo "$1 batched"; else echo "$1 rest"; fi >> "$ROOT/calls"\n'
                            'if [[ $1 == 32 ]]; then echo limit; exit 1; fi\n'
                            'if [[ ${REPLY:-ok} == ok ]]; then echo \'{"ok":true}\'; else echo \'{"error":"bad_request"}\'; fi\n')
            inbox = root / "credit_retry.txt"
            numbers = [str(i).encode() for i in range(1, 51)]
            inbox.write_bytes(b"\n".join(numbers) + b"\n")
            def inputs(chunk, **_):
                return {n: ({"merge_commit_sha": "a" * 40}, []) for n in chunk if n != b"8"}
            env = {"ROOT": tmp, "CREDIT_RETRY_FILE": str(inbox)}
            with mock.patch.dict(os.environ, env), mock.patch.object(module.time, "sleep"), \
                    mock.patch.object(module, "batch_inputs", side_effect=inputs) as lookup:
                control.write_text("batch 60 4102444800\n")
                for reply, expected in (("final-refusal", 30), ("ok", 32)):
                    with self.subTest(reply=reply), mock.patch.dict(os.environ, REPLY=reply):
                        (root / "calls").write_text("")
                        (root / "credit_attempts.log").write_text("")
                        module.retry(root, numbers)
                        calls = (root / "calls").read_text().splitlines()
                        self.assertEqual(len(calls), expected)
                        self.assertEqual(calls[7], "8 rest")
                        self.assertEqual(calls[-1], f"{expected} batched")
                        if expected == 32:
                            self.assertIn(b"32", module.pending(root))
                            self.assertNotIn(b"31", module.pending(root))
                (root / "budget_low").touch()
                self.assertEqual(module.batch_limit(root), 0)
                (root / "budget_low").unlink()
                control.write_text("batch 60 1000000000\n")
                lookup.reset_mock()
                module.retry(root, numbers)
                lookup.assert_not_called()


class BulkPolicy(unittest.TestCase):
    def run_pass(self, control=None, *, low=False, failures=(), missing=(), stop_at=None, expire=False, exact=False):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            flag = root / "base/.github/merger-credit-retries"
            flag.parent.mkdir(parents=True)
            if control:
                flag.write_text(control)
            if low:
                (root / "budget_low").touch()
            numbers = [str(n).encode() for n in range(1, 501)]
            receipts = [f"{n} {'a' * 40} {'b' * 40}".encode() for n in range(501, 508)] if exact else []
            waiting = dict.fromkeys(numbers + receipts, 0)
            inbox = root / "credit_retry.txt"
            inbox.write_bytes(b"\n".join(waiting) + b"\n")
            prepared, sizes, lookups = [], [], []

            def inputs(chunk, **_):
                lookups.append(chunk)
                return {n: ({"number": int(n), "merge_commit_sha": "b" * 40},
                            [{"filename": f"proofs/{int(n)}.lean", "status": "added"}])
                        for n in chunk if int(n) not in missing}

            def run(args, **kw):
                if args[2] == "--batch":
                    entries = [json.loads(line) for line in Path(args[3]).read_text().splitlines()]
                    sizes.append(len(entries))
                    Path(args[4]).write_text("".join(json.dumps({"id": row["id"],
                        "state": "refused" if row["item"]["pr"] in failures else "ok"}) + "\n" for row in entries))
                    if stop_at is not None and len(prepared) >= stop_at:
                        if expire:
                            flag.write_text("batch 60 1000000000\n")
                        else:
                            (root / "budget_low").touch()
                else:
                    n = int(args[2]); env = kw["env"]
                    prepared.append(n)
                    if "CREDIT_EXPECT_HEAD" in env:
                        self.assertEqual(env["CREDIT_EXPECT_HEAD"], "a" * 40)
                        self.assertEqual(env["CREDIT_EXPECT_MERGE"], "b" * 40)
                    elif lookups and args[2] in lookups[-1] and n not in missing:
                        # The real credit.sh takes these files instead of re-reading the PR/file list via REST.
                        self.assertEqual(json.loads(Path(env["CREDIT_PR"]).read_text())["number"], n)
                        self.assertEqual(json.loads(Path(env["CREDIT_FILES"]).read_text())[0]["filename"], f"proofs/{n}.lean")
                        self.assertEqual(env["MERGE_SHA"], "b" * 40)
                    else:
                        self.assertNotIn("CREDIT_PR", env)
                    Path(env["CREDIT_PREPARE"]).write_text(json.dumps({"pr": n}))
                return subprocess.CompletedProcess(args, 0, stdout=b'{"prepared":true}')

            with mock.patch.dict(os.environ, {"OMA_CREDIT_BATCH": "1", "CREDIT_RETRY_FILE": str(inbox)}), \
                    mock.patch.object(module, "batch_inputs", side_effect=inputs), \
                    mock.patch.object(module, "run_capped", side_effect=capped(run)), mock.patch.object(module.time, "sleep"):
                module.retry(root, waiting)
                pending = set(module.pending(root))
            return prepared, sizes, lookups, pending

    def test_bulk_cap_budget_low_expiry_and_graphql_reuse_match_single_policy(self):
        for control, low, count, lookups in [(None, False, 30, 0), ("batch 30 4102444800", False, 30, 3),
                ("batch 60 4102444800", False, 60, 6), ("batch 60 4102444800", True, 30, 0),
                ("batch 60 1000000000", False, 30, 0)]:
            with self.subTest(control=control, low=low):
                prepared, sizes, reads, _ = self.run_pass(control, low=low)
                self.assertEqual(prepared, list(range(1, count + 1)))
                self.assertEqual(len(reads), lookups)
                self.assertEqual(sizes[:3], [10] * 3)
                self.assertTrue(all(size == 1 for size in sizes[3:]))

    def test_bulk_extra_attempts_need_24_successes_and_stop_on_first_failure_or_missing_input(self):
        for failures, missing, count in [(range(1, 8), (), 30), (range(1, 7), (), 60),
                                        ((32,), (), 32), ((), (31,), 30), ((), (8,), 60)]:
            with self.subTest(failures=failures, missing=missing):
                prepared, _, _, _ = self.run_pass("batch 60 4102444800", failures=failures, missing=missing)
                self.assertEqual(len(prepared), count)

    def test_bulk_rechecks_budget_and_expiry_during_pass(self):
        for expire in [False, True]:
            for stop_at in [30, 31]:
                with self.subTest(expire=expire, stop_at=stop_at):
                    prepared, _, _, _ = self.run_pass("batch 60 4102444800", stop_at=stop_at, expire=expire)
                    self.assertEqual(len(prepared), stop_at)

    def test_bulk_reserves_only_five_exact_receipts_within_the_same_total_cap(self):
        prepared, _, reads, pending = self.run_pass("batch 30 4102444800", exact=True, failures=(501,))
        self.assertEqual(prepared, list(range(501, 506)) + list(range(1, 26)))
        self.assertEqual([int(n) for chunk in reads for n in chunk], list(range(1, 26)))
        self.assertIn(f"501 {'a' * 40} {'b' * 40}".encode(), pending)
        self.assertNotIn(f"502 {'a' * 40} {'b' * 40}".encode(), pending)


class CarriedTries(unittest.TestCase):
    """1 Dec: 12,600 records waited, every runner started with an empty attempt journal and retried only the
    lowest-numbered (always failing) ones, so nothing above ~#55,000 was ever retried."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        self.tool = self.root / "base/tools/credit.sh"
        self.tool.parent.mkdir(parents=True)
        self.inbox = self.root / "credit_retry.txt"
        self.env = {**os.environ, "ROOT": self.tmp.name, "CREDIT_RETRY_FILE": str(self.inbox)}
        self.cli = [sys.executable, "-I", str(HELPER)]

    def tearDown(self):
        self.tmp.cleanup()

    def snapshot(self, *args):
        return subprocess.check_output([*self.cli, "snapshot", *args], env=self.env, text=True).split()

    def handover(self):
        # What state_save / state_load do: the list and the tries cross, the attempt journal does not.
        saved = "".join(f"{r}\n" for r in self.snapshot(str(self.root / "tries.out")))
        self.inbox.write_text(saved)
        (self.root / "tries.out").replace(self.root / "credit_tries.txt")
        (self.root / "credit_attempts.log").unlink(missing_ok=True)

    def test_failed_head_no_longer_starves_the_rest_of_the_list(self):
        # 1-30 always fail (step_not_registered_yet); 31-40 would be acknowledged if ever retried.
        self.tool.write_text('echo "$1" >> "$ROOT/calls"\n'
                             'if (( $1 <= 30 )); then echo \'{"error":"step_not_registered_yet"}\'; exit 1; fi\n'
                             'echo \'{"ok":true}\'\n')
        self.inbox.write_text("".join(f"{n}\n" for n in range(1, 41)))
        subprocess.run([*self.cli, "retry"], env=self.env, check=True)
        self.assertEqual((self.root / "calls").read_text().split(), [str(n) for n in range(1, 31)])
        self.handover()
        self.assertEqual((self.root / "credit_tries.txt").read_text(), "".join(f"1 {n}\n" for n in range(1, 31)))
        (self.root / "calls").write_text("")
        subprocess.run([*self.cli, "retry"], env=self.env, check=True)
        calls = (self.root / "calls").read_text().split()
        self.assertEqual(calls[:10], [str(n) for n in range(31, 41)])
        # Only acknowledged credits left; every failing one is still waiting.
        self.assertEqual(self.snapshot(), [str(n) for n in range(21, 31)] + [str(n) for n in range(1, 21)])
        # Tries keep adding up across further hand-overs.
        self.handover()
        counts = dict(line.split()[::-1] for line in (self.root / "credit_tries.txt").read_text().splitlines())
        self.assertEqual((counts["1"], counts["25"]), ("2", "1"))

    def test_carried_tries_only_order_never_add_remove_or_confirm(self):
        receipt = f"7 {'a' * 40} {'b' * 40}"
        self.inbox.write_text(f"5\n6\n{receipt}\n")
        (self.root / "credit_tries.txt").write_bytes(
            b"3 5\n"            # orders 5 last
            b"9 99\n"           # not waiting: never added
            b"0 6\nx 6\n-1 6\n1234567 6\n6\n\n"   # malformed: ignored
            + f"2 {receipt}\n".encode()
            + b"1 6")           # torn last line: ignored
        self.assertEqual(self.snapshot(), ["6", *receipt.split(), "5"])
        out = self.root / "tries.out"
        self.snapshot(str(out))
        self.assertEqual(out.read_text(), f"2 {receipt}\n3 5\n")
        # A confirmed credit leaves the list and its count is dropped with it.
        (self.root / "credit_attempts.log").write_text("try 5\ndone 5\n")
        self.assertEqual(self.snapshot(str(out)), ["6", *receipt.split()])
        self.assertEqual(out.read_text(), f"2 {receipt}\n")
        # An unwritable tries file never costs the list itself.
        self.assertEqual(self.snapshot(str(self.root / "missing-dir/tries")), ["6", *receipt.split()])

    def test_pass_summary_counts_outcomes(self):
        self.tool.write_text('case "$1" in 1) echo \'{"ok":true}\';; 2) echo \'{"error":"unknown_problem"}\';;\n'
                             '3|4) echo \'{"error":"step_not_registered_yet","id":"x"}\'; exit 1;; *) exit 1;; esac\n')
        self.inbox.write_text("1\n2\n3\n4\n5\n")
        subprocess.run([*self.cli, "retry"], env=self.env, check=True)
        line = (self.root / "merger_out.txt").read_text().splitlines()[-1]
        self.assertIn("credit retry pass: 5 waiting, 5 attempted: step_not_registered_yet=2 final=1 no_answer=1 ok=1", line)
        self.assertEqual(self.snapshot(), ["3", "4", "5"])


class ChildDeadline(unittest.TestCase):
    """r9 (Codex/Neon 5): a retry pass and every credit.sh it starts end by the pass's deadline (CREDIT_RETRY_SECONDS):
    each child is cut at the time left (60 s at most) and told it (CREDIT_DEADLINE), none starts with under 5 s left, a
    child that outlives its time is "no answer" and stays owed; and credit.sh's own GitHub reads end by CREDIT_DEADLINE
    (they had no limit: the merge commit and the file list)."""

    def run_pass(self, seconds, hang=()):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "base/tools").mkdir(parents=True)
            inbox = root / "credit_retry.txt"
            inbox.write_text("1\n2\n3\n")
            calls = []

            def run(args, **kw):
                calls.append((int(args[2]), kw.get("timeout"), int(kw["env"]["CREDIT_DEADLINE"])))
                if int(args[2]) in hang:
                    raise subprocess.TimeoutExpired(args, kw["timeout"])
                return subprocess.CompletedProcess(args, 0, stdout=b'{"ok":true}')

            with mock.patch.dict(os.environ, {"CREDIT_RETRY_FILE": str(inbox), "CREDIT_RETRY_SECONDS": str(seconds)}), \
                    mock.patch.object(module, "run_capped", side_effect=capped(run)), mock.patch.object(module.time, "sleep"):
                started = time.time()
                module.retry(root, module.pending(root))
                return calls, started, set(module.pending(root))

    def test_children_end_by_the_pass_deadline(self):
        calls, started, pending = self.run_pass(270, hang={2})
        self.assertEqual([n for n, _, _ in calls], [1, 2, 3])
        for _, timeout, deadline in calls:
            self.assertTrue(0 < timeout <= 60)
            self.assertTrue(started < deadline <= time.time() + 61)
        self.assertEqual(pending, {b"2"})   # (cut at its time: no answer, still owed)
        calls, _, pending = self.run_pass(4)
        self.assertEqual(calls, [])         # (under 5 s left: nothing started)
        self.assertEqual(pending, {b"1", b"2", b"3"})
        calls, _, _ = self.run_pass(30)
        self.assertTrue(all(timeout <= 30 for _, timeout, _ in calls))

    def test_a_child_cut_at_its_time_takes_its_descendants_with_it(self):
        """r10 (Codex/Neon 4): a child that outlives its time is stopped WHOLE: the git or gh it started under GNU
        timeout (a process group of its own) and a descendant in a session of its own included. r9's
        subprocess.run(timeout=) killed the bash only, and they read on past the pass's deadline."""
        with tempfile.TemporaryDirectory() as tmp:
            pids = Path(tmp) / "pids"
            script = ('timeout 60 bash -c \'echo $$ >> "$1"; exec sleep 60\' _ "$0" & '
                      'setsid bash -c \'echo $$ >> "$1"; exec sleep 60\' _ "$0" & sleep 60')
            began = time.monotonic()
            try:
                result = module.child_run(["bash", "-c", script, str(pids)], time.monotonic() + 7, cap=2,
                                          stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
                self.assertEqual(result.returncode, 124)
                self.assertLess(time.monotonic() - began, 2 + 8)
                time.sleep(0.3)
                self.assertEqual(len(pids.read_text().split()), 2)
                self.assertEqual(live(pids), [])   # (both ran on under r9's child_run)
            finally:
                for pid in (pids.read_text().split() if pids.exists() else ()):
                    try:
                        os.kill(int(pid), signal.SIGKILL)
                    except OSError:
                        pass

    def test_the_sweep_session_runner(self):
        """r10: `credit_retries.py session <seconds> <command...>` (tools/batch_lib.sh sweep_child): the command's own
        status when it ends in time; 124 when cut, its whole session gone (a nested GNU timeout's group included)."""
        with tempfile.TemporaryDirectory() as tmp:
            pids = Path(tmp) / "pids"
            ok = subprocess.run([sys.executable, "-I", HELPER, "session", "5", "bash", "-c", "exit 3"], timeout=20)
            self.assertEqual(ok.returncode, 3)
            began = time.monotonic()
            cut = subprocess.run([sys.executable, "-I", HELPER, "session", "1", "bash", "-c",
                                  'timeout 60 bash -c \'echo $$ >> "$1"; trap "" TERM; exec sleep 60\' _ "$0"; sleep 60',
                                  str(pids)], timeout=40)
            self.assertEqual(cut.returncode, 124)
            self.assertLess(time.monotonic() - began, 1 + 10 + 8)
            time.sleep(0.3)
            self.assertEqual(len(pids.read_text().split()), 1)
            self.assertEqual(live(pids), [])

    def test_credit_sh_reads_end_by_the_deadline(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            pr = dict(number=17, merged=True, base={"ref": "main"}, head={"sha": "a" * 40}, merge_commit_sha="b" * 40,
                      user={"login": "author"}, html_url="https://github.com/owner/repo/pull/17")
            (root / "pull").write_text(json.dumps(pr))
            # (the merge commit's read and the file list's never answer)
            (root / "gh").write_text('#!/bin/sh\ncase "$2" in */pulls/17) cat "$PULL";; *) exec /bin/sleep 60;; esac\n')
            (root / "gh").chmod(0o755)
            env = {"PATH": f"{root}:{os.environ['PATH']}", "REPO": "owner/repo", "OMA_SITE": "https://desk.invalid",
                   "CREDIT_RETRY_FILE": os.devnull, "PULL": str(root / "pull")}
            for extra in ({"CREDIT_DEADLINE": str(int(time.time()) + 4)}, {"GH_LONG_READ_SECONDS": "2"}):
                with self.subTest(extra=extra):
                    began = time.monotonic()
                    result = subprocess.run(["bash", HELPER.with_name("credit.sh"), "17"], cwd=root,
                                            env={**env, **extra}, capture_output=True, text=True, timeout=50)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertLess(time.monotonic() - began, 12, result.stderr)



class Round11(unittest.TestCase):
    """r11 (landing-batch r10 review): the bulk flush with nothing mocked (P1), the GraphQL read killed whole at its
    time, and credit.sh's ledger read ending by CREDIT_DEADLINE."""

    def test_a_bulk_pass_flushes_through_the_real_run_capped(self):
        """P1 (Codex/Neon, reproduced): retry_bulk's flush called child_run(..., check=False), and run_capped handed
        check to Popen: a TypeError on every flush, so no bulk credit was ever sent. Nothing mocked here: the real
        child_run and run_capped run a real (stub) credit.sh, once per number and once with --batch."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "base/tools").mkdir(parents=True)
            (root / "base/tools/credit.sh").write_text(
                '#!/usr/bin/env bash\n'
                'echo "$*" >> "$CALLS"\n'
                'if [[ $1 == --batch ]]; then jq -c \'{id, state: "ok"}\' "$2" > "$3"; exit 0; fi\n'
                'printf \'{"pr": %s}\\n\' "$1" > "$CREDIT_PREPARE"; echo \'{"prepared":true}\'\n')
            inbox = root / "credit_retry.txt"
            inbox.write_text("1\n2\n3\n")
            calls = root / "calls"
            with mock.patch.dict(os.environ, {"OMA_CREDIT_BATCH": "1", "CREDIT_RETRY_FILE": str(inbox),
                                              "CALLS": str(calls), "CREDIT_RETRY_SECONDS": "60"}):
                module.retry(root, module.pending(root))
                left = set(module.pending(root))
            lines = calls.read_text().splitlines()
            self.assertEqual(lines[:3], ["1", "2", "3"])
            self.assertEqual(len(lines), 4)
            self.assertTrue(lines[3].startswith("--batch "), lines)
            self.assertEqual(left, set())   # (all three confirmed by the flush; r10: TypeError, none sent)

    def test_the_graphql_read_is_killed_whole_at_its_time(self):
        """Partly closed in r10 (Codex): graphql() still used subprocess.run(timeout=), which killed the gh only;
        what it had started read on (and held the pipe, so the read itself ran past its time)."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            pids = root / "pids"
            (root / "gh").write_text('#!/usr/bin/env bash\nsleep 60 & echo $! >> "$PIDS"\nwait\n')
            (root / "gh").chmod(0o755)
            module._throttled_until[0] = 0   # (an earlier case's backoff: this read must be sent)
            began = time.monotonic()
            try:
                with mock.patch.dict(os.environ, {"PATH": f"{root}:{os.environ['PATH']}", "PIDS": str(pids)}):
                    with self.assertRaises(module.Throttled):
                        module.graphql({"query": "{}"}, deadline=time.monotonic() + 2)
                self.assertLess(time.monotonic() - began, 12)
                time.sleep(0.3)
                self.assertEqual(len(pids.read_text().split()), 1)
                self.assertEqual(live(pids), [])
            finally:
                module._throttled_until[0] = 0
                for pid in (pids.read_text().split() if pids.exists() else ()):
                    try:
                        os.kill(int(pid), signal.SIGKILL)
                    except OSError:
                        pass

    def test_the_ledger_read_ends_by_credit_deadline(self):
        """Partly closed in r10 (Codex): credit.sh's preparation gave ledger_entry.py's raw read the time left before
        CREDIT_PREPARE_UNTIL_US only; a child of the retry pass or of the sweep (CREDIT_DEADLINE) gave it 40 s."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "tools").mkdir()
            (root / "tools/credit.sh").write_bytes(HELPER.with_name("credit.sh").read_bytes())
            (root / "tools/ledger_entry.py").write_text("import time\ntime.sleep(30)\n")
            (root / "gh").write_text("#!/bin/sh\nexit 1\n")
            (root / "gh").chmod(0o755)
            pr = dict(number=17, merged=True, base={"ref": "main"}, head={"sha": "a" * 40}, merge_commit_sha="b" * 40,
                      user={"login": "author"}, html_url="https://github.com/owner/repo/pull/17", body="")
            (root / "pr.json").write_text(json.dumps(pr))
            (root / "files.json").write_text(json.dumps([{"filename": "proofs/x.lean", "status": "added"}]))
            env = {**os.environ, "PATH": f"{root}:{os.environ['PATH']}", "REPO": "owner/repo",
                   "OMA_CREDIT_BATCH": "1", "CREDIT_PREPARE": str(root / "item.json"), "CREDIT_PR": str(root / "pr.json"),
                   "CREDIT_FILES": str(root / "files.json"), "MERGE_SHA": "b" * 40, "LEDGER_FILE": str(root / "ledger"),
                   "CREDIT_RETRY_FILE": os.devnull, "GIT_CEILING_DIRECTORIES": str(root),
                   "CREDIT_DEADLINE": str(int(time.time()) + 5)}
            env.pop("CREDIT_PREPARE_UNTIL_US", None)
            began = time.monotonic()
            result = subprocess.run(["bash", root / "tools/credit.sh", "17"], cwd=root, env=env, capture_output=True,
                                    text=True, timeout=60)
            self.assertLess(time.monotonic() - began, 12, result.stderr)   # (r10: the whole 30 s read)
            self.assertEqual(result.returncode, 75, result.stdout + result.stderr)
            self.assertFalse((root / "item.json").exists())

if __name__ == "__main__":
    unittest.main()
