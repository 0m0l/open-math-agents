"""Offline regression tests for the shipped site client, without access to GitHub."""
import hashlib
import io
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch


class SiteClient(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        tools = self.root / "tools"
        tools.mkdir()
        (self.root / ".oma").mkdir()
        for name in ("oma.sh", "problem_tokens.py", "oma_identity.py"):
            shutil.copyfile(Path(__file__).resolve().parents[1] / "tools" / name, tools / name)
        self.env = dict(HOME=str(self.root), PATH=str(tools) + os.pathsep + os.environ["PATH"],
                        OMA_SITE="https://desk.invalid", GIT_ALLOW_PROTOCOL="")
        for name, body in {
            "gh": """cd "$HOME" || exit 99
echo "$*" >> gh.calls
[ "$GH_PROMPT_DISABLED" = 1 ] && [ -z "$OMA_SITE_KEY" ] || exit 99
case "$*" in
  "config get user --host github.com") cat gh.active ;;
  "api --hostname github.com user --jq .login") echo overrides ;;
  *) touch unexpected-gh; exit 99 ;;
esac""",
            "curl": """echo "$*" >> requests
case "$*" in
  *api/desk/taken*) echo '{"taken":{}}' ;;
  *api/desk/next*) echo '{"error":"nothing_matches"}' ;;
  *api/country*) echo 200 ;;
  *agent.txt*) exit 0 ;;
  *) exit 99 ;;
esac""",
            "ssh-keygen": 'for last do :; done; cp "$last" declaration; echo signed > "$last.sig"',
        }.items():
            exe = tools / name
            exe.write_text("#!/bin/sh\n" + body + "\n")
            exe.chmod(0o700)

    def cli(self, *args, **env):
        result = subprocess.run(["bash", "tools/oma.sh", *args], cwd=self.root, env={**self.env, **env},
                                capture_output=True, text=True, timeout=15)
        self.assertFalse((self.root / "unexpected-gh").exists())
        return result

    def final_journal(self):
        # Crash after saving the final empty sending.tsv, before deleting site.pending.
        # Replace the transport in this private script copy. No network or signing.
        client = self.root / "tools/oma.sh"
        stub = '''
import io
def fake_open(self, request, timeout):
    with open("lookups", "a") as log:
        print(request.get_method(), request.full_url, file=log)
    response = io.BytesIO(Path("reply").read_bytes())
    response.status = 404 if Path("missing").exists() else 200
    return response
class Offline:
    open = fake_open
opener = Offline()
'''
        original = client.read_text()
        self.assertIn("opener = build_opener(NoRedirect())", original)
        client.write_text(original.replace("opener = build_opener(NoRedirect())", stub))
        client.chmod(0o700)
        self.env.update(OMA_HANDLE="ada", OMA_BATCH="1", OMA_TAKEN_CHECK="0")
        batch = self.root / ".oma/batch"
        (batch / "files").mkdir(parents=True)
        owner = dict(handle="Ada", base=self.env["OMA_SITE"])
        (batch / "site.identity").write_text(json.dumps(owner))
        (batch / "sending.tsv").touch()
        nonce = "1"*32
        self.sid = hashlib.sha256(("Ada "+nonce).encode()).hexdigest()[:24]
        paths, lines, receipts = [], [], []
        for n in (1, 2):
            data = ("test%d" % n).encode()
            path = "statements/t%d.lean" % n
            blob = hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()
            digest = hashlib.sha256(data).hexdigest()
            (batch / "files" / blob).write_bytes(data)
            paths.append(path)
            lines.append("file %s %s %s" % (path, blob, digest))
            receipts.append(dict(path=path, seq=n, sha256=digest, entryHash="a"*64))
        manifest = "\n".join(["lefttosolve submission v1", "handle Ada", "agent test", "model test",
                               "time 2026-01-01T00:00:00Z", "nonce "+nonce, "consent fixture", *lines, ""])
        record = dict(owner, paths=paths, manifest=manifest, nonce=nonce, signature="fixture", at=0)
        (batch / "site.pending").write_text(json.dumps(record))
        self.reply = dict(state="live", id=self.sid, manifest=manifest, receipts=receipts, rejected=[])
        (self.root / "reply").write_text(json.dumps(self.reply))
        return batch

    def test_active_journal_still_resumes(self):
        batch = self.final_journal()
        rows = []
        for line in self.reply["manifest"].splitlines()[7:]:
            _, path, blob, _ = line.split()
            rows.append("1\t%s\t%s\tfixture\tnone\n" % (path, blob))
        (batch / "sending.tsv").write_text("".join(rows))
        result = self.cli("send")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(len((batch / "site.tsv").read_text().splitlines()), 2)
        self.assertFalse((batch / "site.pending").exists())
        self.assertEqual((self.root / "lookups").read_text(), "GET https://desk.invalid/api/submissions/"+self.sid+"\n")

    def test_final_journal_send(self):
        batch = self.final_journal()
        # A previous identical filing with its own receipt is terminal too.
        other = self.reply["receipts"].pop()
        self.reply["rejected"] = [dict(path=other["path"], reason="already_received", receipt=other["seq"])]
        (self.root / "reply").write_text(json.dumps(self.reply))
        for _ in range(2):
            result = self.cli("send")
            self.assertEqual(result.returncode, 0, result.stderr)
        self.assertFalse((batch / "site.pending").exists())
        self.assertFalse((batch / "site.identity").exists())
        self.assertEqual((self.root / "lookups").read_text(), "GET https://desk.invalid/api/submissions/"+self.sid+"\n")

    def test_final_journal_submit(self):
        batch = self.final_journal()
        subprocess.run(["git", "init", "-q"], cwd=self.root, env=self.env, check=True)
        (self.root / "statements").mkdir()
        (self.root / "statements/new.lean").write_text("fixture")
        checker = self.root / "tools/check"
        checker.write_text("""#!/bin/sh
echo '{"verdict":"accepted","reason":"test","file":"statements/new.lean"}' > "$2"
""")
        checker.chmod(0o700)
        result = self.cli("submit", "new", OMA_CHECK="tools/check")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("statements/new.lean", (batch / "queue.tsv").read_text())
        self.assertFalse((batch / "site.pending").exists())
        self.assertEqual((self.root / "lookups").read_text(), "GET https://desk.invalid/api/submissions/"+self.sid+"\n")

    def test_final_journal_hold(self):
        batch = self.final_journal()
        before = (batch / "site.pending").read_bytes()
        for setting in (dict(OMA_HANDLE="other"), dict(OMA_SITE="https://other.invalid")):
            self.assertNotEqual(self.cli("send", **setting).returncode, 0)
            self.assertFalse((self.root / "lookups").exists())
        for change in (dict(state="shadow"), dict(manifest="wrong"), dict(id="wrong"),
                       dict(receipts=self.reply["receipts"][:1]),
                       dict(receipts=[dict(r, sha256="0"*64) for r in self.reply["receipts"]])):
            (self.root / "reply").write_text(json.dumps(dict(self.reply, **change)))
            self.assertNotEqual(self.cli("send").returncode, 0)
            self.assertEqual((batch / "site.pending").read_bytes(), before)
            self.assertTrue((batch / "site.identity").exists())
        (self.root / "missing").touch()
        self.assertNotEqual(self.cli("send").returncode, 0)
        self.assertEqual((batch / "site.pending").read_bytes(), before)
        (self.root / "missing").unlink()
        self.assertNotIn("POST", (self.root / "lookups").read_text())
        (batch / "site.identity").unlink()
        (self.root / "reply").write_text(json.dumps(self.reply))
        self.assertNotEqual(self.cli("send").returncode, 0)
        self.assertEqual((batch / "site.pending").read_bytes(), before)

    def test_anonymous_reads_and_missing_identity(self):
        self.assertIn("OMA_HANDLE", self.cli("next", "--kind", "known").stderr)
        self.assertFalse((self.root / "requests").exists())
        (self.root / "gh.calls").unlink()
        for action in ("brief", "taken"):
            result = self.cli(action, "A")
            self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("ids=A&by=", (self.root / "requests").read_text())
        self.assertFalse((self.root / "gh.calls").exists())

    def test_existing_gh_account(self):
        (self.root / "gh.active").write_text("ada\n")
        self.cli("next", "--problem", "Example")
        self.assertIn("/api/desk/next?handle=ada&", (self.root / "requests").read_text())
        self.assertEqual((self.root / ".oma/me").read_text(), "ada\n")
        (self.root / ".oma/me").unlink()
        self.cli("next", "--problem", "Example", GH_TOKEN="test-only")
        self.assertIn("/api/desk/next?handle=overrides&", (self.root / "requests").read_text())
        self.assertNotIn("test-only", (self.root / "requests").read_text())

    def test_no_gh_with_explicit_or_site_key(self):
        self.cli("next", "--problem", "Example", OMA_SITE_KEY="lts_mock")
        self.cli("tokens", "A", "--withdraw", OMA_SITE_KEY="lts_mock")
        self.assertFalse((self.root / "requests").exists())
        self.cli("next", "--problem", "Example", OMA_HANDLE="ada")
        self.assertFalse((self.root / "gh.calls").exists())

    def test_unbound_batches_cannot_inherit_the_last_desk_login(self):
        batch = self.root / ".oma/batch"
        batch.mkdir()
        row = "1\tproofs/A.lean\t" + "0"*40 + "\tA\tnone\n"
        for name in ("queue.tsv", "sending.tsv"):
            queue = batch / name
            queue.write_text(row)
            for saved in (None, "other", "ada"):
                if saved:
                    (self.root / ".oma/me").write_text(saved + "\n")
                for command in ("next", "send"):
                    with self.subTest(queue=name, saved=saved, command=command):
                        result = self.cli(command, OMA_SITE="https://lefttosolve.com", GH_TOKEN="test-only",
                                          OMA_HANDLE="ada" if saved else "")
                        self.assertNotEqual(result.returncode, 0)
                        self.assertIn("unbound queue", result.stderr)
                        self.assertFalse((self.root / "gh.calls").exists())
                        self.assertFalse((batch / "site.identity").exists())
                        self.assertFalse((self.root / "requests").exists())
                        self.assertEqual(queue.read_text(), row)
            queue.unlink()
            (self.root / ".oma/me").unlink()

    def test_saved_handle_and_explicit_override(self):
        (self.root / ".oma/me").write_text("ada\n")
        result = self.cli("next", "--problem", "Example")
        self.assertIn("nothing_matches", result.stderr)
        self.assertIn("/api/desk/next?handle=ada&", (self.root / "requests").read_text())
        self.cli("taken", "A", OMA_HANDLE="grace")
        self.assertIn("ids=A&by=grace", (self.root / "requests").read_text())
        key = self.root / "key"
        key.touch()
        result = self.cli("country", "FR", OMA_SSH_KEY=str(key))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("\nhandle ada\n", (self.root / "declaration").read_text())
        self.assertFalse((self.root / "gh.calls").exists())

    def test_token_reports_still_require_a_signature_and_handle(self):
        publish = runpy.run_path(str(self.root / "tools/problem_tokens.py"))["publish"]
        with patch.dict(os.environ, self.env, clear=True), patch("subprocess.check_output", return_value="sig") as sign, \
                patch("urllib.request.urlopen", return_value=io.BytesIO(b'{"ok":true}')) as send:
            with self.assertRaisesRegex(ValueError, "OMA_HANDLE"):
                publish(self.env["OMA_SITE"], "A", "withdraw", 0, 0)
            sign.assert_not_called()
            send.assert_not_called()
            (self.root / "gh.active").write_text("ada\n")
            publish(self.env["OMA_SITE"], "A", "withdraw", 0, 0)
            self.assertEqual(sign.call_count, 1)
            self.assertEqual(sign.call_args.args[0][:3], ["ssh-keygen", "-Y", "sign"])
            body = json.loads(send.call_args.args[0].data)
            self.assertEqual(body["signature"], "sig")
            self.assertEqual(json.loads(body["manifest"])["handle"], "ada")


if __name__ == "__main__":
    unittest.main()
