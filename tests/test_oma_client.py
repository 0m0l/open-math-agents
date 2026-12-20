"""Offline regression tests for the shipped site client, without access to GitHub."""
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
