"""Black-box recovery checks. Run with python3 -I tests/test_oma_recover.py."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
UPSTREAM = "lefttosolve2/open-math-agents"
FORK = "octocat/open-math-agents"
BRANCH = "oma/batch-20261215-110000-a123"
HEAD = "a" * 40
FILE = "proofs/local.lean"
PR = f"https://github.com/{UPSTREAM}/pull/42"

# The fake service logs every call outside the checkout, including unexpected writes.
GH = r"""#!/usr/bin/env bash
echo "$*" >> "$CALLS"
[[ "$*" == "api --hostname github.com --method GET "* ]] || exit 2
case "${!#}" in
    user) echo '{"login":"octocat"}' ;;
    */pulls\?*state=all*) [[ "$*" == *"--paginate --slurp"* ]] && echo "$SEARCH" ;;
    */pulls/42)
        [[ $CASE == inaccessible ]] && exit 1
        if [[ $(grep -c '/pulls/42$' "$CALLS") == 2 ]]; then
            echo "$AFTER"
        else
            echo "$DETAILS"
        fi ;;
    */pulls/42/files\?*)
        [[ "$*" == *"--paginate --slurp"* ]] || exit 2
        echo "$FILES"
        [[ $CASE != partial ]] ;;
    *) exit 2 ;;
esac
"""


class Recovery(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        home = Path(tmp.name)
        self.repo = home / "working copy"
        self.batch = self.repo / ".oma/batch"
        self.calls = home / "calls"
        self.env = dict(PATH=f"{home}:{os.environ['PATH']}", HOME=str(home), CALLS=str(self.calls),
                        GIT_CONFIG_NOSYSTEM="1", GIT_ALLOW_PROTOCOL="file")
        for name, script in [("gh", GH), ("curl", '#!/bin/sh\necho curl >> "$CALLS"\nexit 1')]:
            (home / name).write_text(script)
            (home / name).chmod(0o755)
        self.repo.mkdir()
        self.git("init", "-q")
        self.git("remote", "add", "origin", f"https://github.com/{FORK}.git")
        (self.repo / "tools").mkdir()
        for tool in ("oma.sh", "recover.py"):
            shutil.copy(ROOT / "tools" / tool, self.repo / "tools")
        self.details = dict(number=42, html_url=PR, state="open", merged=False, changed_files=1,
                            user=dict(login="octocat"), base=dict(ref="main", repo=dict(full_name=UPSTREAM)),
                            head=dict(ref=BRANCH, sha=HEAD, repo=dict(full_name=FORK, private=False)))
        self.files = []

    def git(self, *args, data=b""):
        return subprocess.check_output(["git", *args], input=data, cwd=self.repo, env=self.env).decode().strip()

    def save(self, record="sending", path=FILE, data=b"-- SECRET proof\n", revision=False):
        sha = self.git("hash-object", "--stdin", data=data)
        (self.batch / "files").mkdir(parents=True, exist_ok=True)
        (self.batch / "files" / sha).write_bytes(data)
        (self.repo / path).parent.mkdir(exist_ok=True)
        (self.repo / path).write_bytes(data)
        row = f"{PR}\t{path}\t{sha}\tlocal" if record == "sent" else f"{path}\t{sha}\tlocal\tSECRET"
        if revision:
            row += f"\t{HEAD}\t{BRANCH}"
        with (self.batch / f"{record}.tsv").open("a") as f:
            f.write(f"1700000000\t{row}\n")
        if record != "queue":
            self.files.append(dict(filename=path, sha=sha, status="added"))
            self.details["changed_files"] = len(self.files)
        if record == "sending":
            (self.batch / "branch").write_text(BRANCH + "\n")
            msg = "local" if len(self.files) == 1 else f"[batch] {len(self.files)} files"
            want = sorted(f"{f['sha']} {f['filename']}" for f in self.files)
            payload = self.git("hash-object", "--stdin", data=("\n".join([msg] + want) + "\n").encode())
            (self.batch / "commit").write_text(f"{HEAD} {payload}\n")
        return sha

    def snapshot(self):
        return {p: (p.lstat().st_mtime_ns, os.readlink(p) if p.is_symlink() else p.read_bytes() if p.is_file() else None)
                for p in self.repo.rglob("*")}

    def recover(self, public=False, case="", offline=False, **env):
        self.calls.write_text("")
        before = self.snapshot()
        cmd = ["tools/oma.sh", "recover"] + (["--public-github"] if public else [])
        after = self.details.copy()
        if case == "moved":
            after["head"] = dict(self.details["head"], sha="b" * 40)
        if case == "retarget":
            after["base"] = dict(self.details["base"], ref="elsewhere")
        if case == "wrong number":
            after["number"] = 43
        responses = dict(DETAILS=json.dumps(self.details), AFTER=json.dumps(after),
                         SEARCH=json.dumps([[]] if case == "empty" else [[self.details]]),
                         FILES=json.dumps([[f] for f in self.files]))
        proc = subprocess.run(cmd, cwd=self.repo, env=dict(self.env, CASE=case, **responses, **env),
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=15)
        self.assertEqual(self.snapshot(), before)
        calls = self.calls.read_text().splitlines()
        if not public or offline:
            self.assertEqual(calls, [])
        else:
            self.assertTrue(calls and all(c.startswith("api --hostname github.com --method GET ") for c in calls))
        self.assertNotIn("SECRET", proc.stdout + self.calls.read_text())
        self.assertNotIn("Traceback", proc.stdout)
        return proc.stdout

    def test_fresh_and_standalone(self):
        self.recover()
        self.batch.parent.mkdir()
        (self.batch.parent / "verdict.json").write_text(json.dumps(dict(file=FILE, verdict="accepted", log="SECRET")))
        self.assertIn("checked version unknown", self.recover(True, offline=True))

    def accepted(self, data):
        folder = self.repo / ".oma/accepted/local.lean"
        folder.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
        folder.mkdir(mode=0o700, exist_ok=True)
        copy = folder / self.git("hash-object", "--stdin", data=data)
        copy.write_bytes(data)
        copy.chmod(0o400)
        return copy

    def test_offline_copies(self):
        raw = b"-- SECRET proof\r\n"
        copy = self.accepted(raw)
        self.assertIn(f"draft absent — .oma/accepted/local.lean/{copy.name}", self.recover(True, offline=True))
        self.save("queue", data=raw.replace(b"\r", b""))
        out = self.recover()
        self.assertIn("prior local pass, draft differs", out)
        self.assertIn("checked version unknown", out)
        self.accepted((self.repo / FILE).read_bytes())
        out = self.recover()
        self.assertIn("prior local pass, draft matches", out)
        self.assertIn("prior local pass, draft differs", out)
        self.assertNotIn("checked version unknown", out)
        self.save("queue", path="proofs/other.lean")
        self.assertEqual(self.recover().count("checked version unknown"), 1)

    def test_corrupt_or_linked_archive(self):
        copy = self.accepted(b"-- SECRET proof")
        copy.chmod(0o600)
        copy.write_bytes(b"corrupt")
        self.assertIn("checked version unknown", self.recover())
        copy.unlink()
        source = self.repo / "source"
        source.write_bytes(b"-- SECRET proof")
        source.chmod(0o400)
        copy.symlink_to(source)
        self.assertIn("checked version unknown", self.recover())
        copy.unlink()
        copy.parent.rmdir()
        copy.parent.symlink_to(self.repo)
        self.assertIn("checked version unknown", self.recover())

    def test_waiting_without_check_evidence(self):
        sha = self.save("queue")  # Same queue format for resubmit --no-check.
        (self.repo / FILE).write_bytes(b"-- SECRET proof\r\n")
        out = self.recover()
        for term in (FILE, sha, "waiting locally", "checked version unknown", "saved bytes verified", "draft differs", "unresolved"):
            self.assertIn(term, out)

    def test_partial_clone_no_lazy_fetch(self):
        self.git("config", "remote.origin.promisor", "true")
        self.git("config", "remote.origin.partialclonefilter", "blob:none")
        self.save()  # Neither the blob nor the recorded head is in the Git object store.
        trace = self.repo.parent / "git.trace"
        trace.touch()
        self.assertIn("saved bytes verified", self.recover(GIT_TRACE=str(trace)))
        self.assertNotIn(" fetch ", trace.read_text())

    def test_lost_reply_and_newer_draft(self):
        old = self.save()
        new = self.save("queue", data=b"-- SECRET later edit\n")
        self.assertNotIn("confirmed in PR", self.recover())
        out = self.recover(True)
        for term in (old, new, HEAD, PR, "do not resend"):
            self.assertIn(term, out)
        versions = {block[:40]: block for block in out.split(FILE + "  ")[1:]}
        self.assertIn("confirmed in PR", versions[old])
        self.assertIn("waiting locally", versions[new])
        self.assertIn("unresolved", versions[new])

    def test_mixed_batch_and_pagination(self):
        self.save()
        self.save(path="proofs/other.lean", data=b"-- other\n")
        self.details.update(state="closed", merged=True)
        self.assertEqual(self.recover(True).count("confirmed in PR"), 2)
        self.files[-1]["sha"] = "b" * 40
        out = self.recover(True)
        self.assertEqual(out.count("confirmed in PR"), 1)
        self.assertIn("unresolved", out)
        self.files.pop()
        self.assertNotIn("confirmed in PR", self.recover(True))

    def test_incomplete_remote_evidence(self):
        self.save()
        for case in ("empty", "inaccessible", "partial", "moved", "retarget", "wrong number"):
            with self.subTest(case=case):
                out = self.recover(True, case)
                self.assertIn("unresolved", out)
                self.assertNotIn("confirmed in PR", out)

    def test_inaccessible_previous_pr(self):
        old = self.save("queue", path="proofs/old.lean", data=b"-- previous\n")
        previous = f"https://github.com/{UPSTREAM}/pull"
        (self.batch / "sent.tsv").write_text("".join(
            f"1699999999\t{previous}/{n}\tproofs/old{n}.lean\t{old}\told{n}\n" for n in range(1, 42)))
        self.save()
        out = self.recover(True)
        self.assertIn("/pulls/41", self.calls.read_text())
        self.assertNotIn("/pulls/36", self.calls.read_text())  # Five recent historical PRs only.
        self.assertIn("older receipt outside lookup limit", out)
        self.assertIn("unresolved", out)
        self.assertIn(f"confirmed in PR {PR}", out)

    def test_wrong_identity_or_path(self):
        self.save()
        for record, key in [(self.details["head"], "ref"), (self.details["head"]["repo"], "full_name"),
                            (self.details["base"], "ref"), (self.details["user"], "login"),
                            (self.files[0], "filename"), (self.files[0], "sha")]:
            with self.subTest(key=key):
                old, record[key] = record[key], "c" * 40
                self.assertNotIn("confirmed in PR", self.recover(True))
                record[key] = old

    def test_sent_without_original_head(self):
        sha = self.save("sent")
        (self.batch / "files" / sha).unlink()
        out = self.recover(True)
        self.assertIn(PR, out)
        self.assertIn("original revision unverified", out)
        self.assertIn("unresolved", out)
        self.assertNotIn("confirmed in PR", out)

    def test_receipts_after_cleanup(self):
        blob = self.save("sent", revision=True)
        sent = self.batch / "sent.tsv"
        with sent.open("a") as out:
            out.write(sent.read_text())  # Repeat after an interrupted cleanup.
        self.save("sent", path="proofs/legacy.lean")
        self.save("sent", path="proofs/other.lean", revision=True)
        (self.batch / "files" / blob).unlink()
        local = self.recover()
        self.assertEqual(local.count(f"locally recorded PR #42 {BRANCH} {HEAD}"), 2)
        self.assertNotIn("confirmed in PR", local)
        report = self.recover(True)
        self.assertEqual(report.count("confirmed in PR"), 2)
        self.assertEqual(report.count("original revision unverified"), 1)
        self.assertEqual(self.calls.read_text().count("/pulls/42/files?"), 1)

    def test_receipt_requires_same_revision_and_branch(self):
        self.save("sent", revision=True)
        for case in ("partial", "inaccessible", "moved"):
            self.assertNotIn("confirmed in PR", self.recover(True, case))
        self.details["head"]["sha"] = "b" * 40  # Stable new head, identical file.
        report = self.recover(True)
        self.assertIn("exact file observed", report)
        self.assertNotIn("confirmed in PR", report)
        self.details["head"].update(sha=HEAD, ref=BRANCH[:-1] + "f")
        self.assertNotIn("confirmed in PR", self.recover(True))

    def test_conflicting_receipts(self):
        self.save("sent", revision=True)
        sent = self.batch / "sent.tsv"
        other = "b" * 40
        sent.write_text(sent.read_text() + sent.read_text().replace(HEAD, other))
        report = self.recover(True)
        for term in (HEAD, other, "unresolved", "conflicting"):
            self.assertIn(term, report)
        self.assertNotIn("confirmed in PR", report)

    def test_conflict_across_prepared_and_receipted_files(self):
        self.save()
        self.save("sent", path="proofs/other.lean", revision=True)
        sent = self.batch / "sent.tsv"
        sent.write_text(sent.read_text().replace(HEAD, "b" * 40))
        report = self.recover(True)
        self.assertEqual(report.count("unresolved (conflicting PR revisions)"), 2)
        self.assertNotIn("confirmed in PR", report)

    def test_invalid_receipts_block_lookup(self):
        self.save("sent", revision=True)
        sent = self.batch / "sent.tsv"
        row = sent.read_text()
        for bad in (row[:-1], row.replace(HEAD, "bad"), row.replace(BRANCH, "../SECRET"),
                    row.replace("\t" + BRANCH, ""), row.replace(PR, "https://example.invalid/SECRET"),
                    "1\thttps://example.invalid/site\tproofs/site.lean\t" + HEAD + "\tsite\n"):
            sent.write_text(row + bad)
            self.assertIn("unresolved", self.recover(True, offline=True))

    def test_private_or_uncertain(self):
        self.save()
        for env in [dict(OMA_SUBMIT="shadow"), dict(OMA_SUBMIT="site"), dict(OMA_PREVIEW_KEY="SECRET"),
                    dict(OMA_SITE="https://private.invalid")]:
            self.recover(True, offline=True, **env)
        commit = (self.batch / "commit").read_text()
        (self.batch / "commit").write_text(f"{HEAD} {'c' * 40}\n")
        self.recover(True, offline=True)
        (self.batch / "commit").write_text(commit)
        (self.batch / "site.tsv").write_text("SECRET\n")
        self.recover(True, offline=True)

    def test_no_lookup_without_public_evidence(self):
        self.save()
        for filename in ("lock", "sending.tsv.later", "../preview-key.header"):
            marker = self.batch / filename
            marker.touch()
            self.recover(True, offline=True)
            marker.unlink()
        (self.batch / "commit").unlink()
        self.recover(True, offline=True)

    def test_conflicting_versions_and_unsafe_parent(self):
        one = self.save("queue")
        two = self.save("queue", data=b"-- other version")
        out = self.recover(True, offline=True)
        for term in (one, two, "unresolved", "conflicting"):
            self.assertIn(term, out)
        moved = self.batch.rename(self.repo.parent / "outside")
        self.batch.symlink_to(moved, target_is_directory=True)
        self.assertNotIn(one, self.recover(True, offline=True))

    def test_damaged_local_records(self):
        saved = self.batch / "files" / self.save()
        for damage in ("missing", "corrupt", "symlink", "truncated"):
            with self.subTest(damage=damage):
                if damage == "missing":
                    saved.unlink()
                elif damage == "corrupt":
                    saved.write_bytes(b"SECRET")
                elif damage == "symlink":
                    saved.unlink()
                    saved.symlink_to(self.repo / FILE)
                else:
                    (self.batch / "sending.tsv").write_text("SECRET")
                out = self.recover(True, offline=True)
                self.assertNotIn("saved bytes verified", out)
                self.assertIn("unresolved", out)


if __name__ == "__main__":
    unittest.main()
