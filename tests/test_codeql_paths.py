# /// script
# requires-python = ">=3.13"
# dependencies = ["PyYAML>=6,<7"]
# ///
"""Run with: uv run tests/test_codeql_paths.py"""

import os
import subprocess
import tempfile
import unittest
from pathlib import Path, PurePosixPath

import yaml


class CodeQLPathsTest(unittest.TestCase):
    def test_sparse_retry(self):
        workflows = Path(__file__).resolve().parents[1] / ".github" / "workflows"

        # Checkout runs before any local helper can be loaded. Keep all copies identical.
        def checkout_steps(language):
            config = yaml.safe_load((workflows / f"codeql-{language}.yml").read_text())
            steps = config["jobs"]["analyze"]["steps"]
            prepare = next(s for s in steps if s.get("id") == "sparse_retry")
            checkout = next(s for s in steps if s.get("uses", "").startswith("actions/checkout@"))
            self.assertLess(steps.index(prepare), steps.index(checkout))
            return prepare, checkout["env"]

        prepare, env = checkout_steps("actions")
        for language in ("python", "javascript-typescript"):
            self.assertEqual(checkout_steps(language), (prepare, env))
        self.assertEqual(env["GIT_HTTP_MAX_RETRIES"], "2")
        self.assertEqual(env["GIT_HTTP_MAX_RETRY_TIME"], "60")
        self.assertEqual(env["GIT_HTTP_RETRY_AFTER"], "15")
        self.assertEqual(env["PATH"], "${{ steps.sparse_retry.outputs.path }}")
        self.assertEqual(env["REAL_GIT"], "${{ steps.sparse_retry.outputs.git }}")

        # Feed the actual wrapper Git's HTTP trace format without network or sleeps.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            output = root / "outputs"
            setup_env = dict(os.environ, RUNNER_TEMP=tmp, GITHUB_OUTPUT=str(output))
            subprocess.run(["bash", "-eo", "pipefail"], input=prepare["run"], text=True,
                           cwd=tmp, env=setup_env, check=True)
            path = dict(line.split("=", 1) for line in output.read_text().splitlines())["path"]
            fake = root / "fake-git"
            fake.write_text("""#!/bin/bash
echo call >> calls
if [[ $GIT_TRACE_CURL == 3 ]]; then
  printf '%s\\n' "$TRACE" >&3
  exit 128
fi
exit 42
""")
            sleep = root / "sleep"
            sleep.write_text('#!/bin/bash\necho "$1" > delay\n')
            for script in (fake, sleep):
                script.chmod(0o700)
            for verb, status, header, retry in [
                ("POST", 429, "Retry-After:60", True),
                ("POST", 429, "Retry-After:61", False),
                ("POST", 429, "Retry-After: 1\n<= Recv header: Retry-After:99", False),
                ("GET", 429, "", False),
                ("POST", 403, "", False),
                ("GET", 502, "", True),
                ("POST", 503, "", True),
                ("GET", 504, "", True),
            ]:
                with self.subTest(verb=verb, status=status, header=header):
                    trace = (f"=> Send header: {verb} /repo/git-upload-pack HTTP/2\n"
                             f"<= Recv header: HTTP/2 {status}\n<= Recv header: {header}")
                    (root / "calls").write_text("")
                    (root / "delay").unlink(missing_ok=True)
                    run_env = dict(os.environ, PATH=f"{tmp}:{path}", REAL_GIT=str(fake), TRACE=trace)
                    run_env.pop("GIT_TRACE_CURL", None)
                    result = subprocess.run(
                        ["git", "checkout", "--progress", "--force", "ref"],
                        cwd=tmp, env=run_env, capture_output=True,
                    )
                    self.assertNotIn(b"Recv header", result.stdout + result.stderr)
                    self.assertEqual(result.returncode, 42 if retry else 128)
                    self.assertEqual((root / "calls").read_text().splitlines(), ["call"] * (2 if retry else 1))
                    if retry:
                        delay = int((root / "delay").read_text())
                        self.assertIn(delay, [60] if header else range(16, 26))
                    else:
                        self.assertFalse((root / "delay").exists())

    def test_selected_analyzers(self):
        workflows = Path(__file__).resolve().parents[1] / ".github" / "workflows"
        cases = [
            (["proofs/p.lean", "reductions/p.R1.lean", "statements/p.lean"], set()),
            (["lib/site.ts", "tests/example.test.mjs"], {"javascript-typescript"}),
            (["package-lock.json"], {"javascript-typescript"}),
            (["tools/physics_requirements.txt"], {"python"}),
            ([".github/workflows/test.yml"], {"actions"}),
            ([".github/actions/example/action.yaml"], {"actions"}),
            (["vendor/example/action.yml"], {"actions"}),
            (["proofs/example.py"], {"python"}),
            (["reductions/requirements.txt"], {"python"}),
            (["reductions/example.ts"], {"javascript-typescript"}),
            (["statements/package.json"], {"javascript-typescript"}),
            (["app/page.tsx", "tools/lint.py"], {"javascript-typescript", "python"}),
        ]
        by_language = {}
        for path in workflows.glob("codeql-*.yml"):
            config = yaml.safe_load(path.read_text())
            steps = config["jobs"]["analyze"]["steps"]
            init = next(s for s in steps if s.get("uses", "").startswith("github/codeql-action/init@"))
            language = init["with"]["languages"]
            by_language[language] = config["on"]
            self.assertTrue(config["on"]["schedule"], path.name)
            checkout = next(s for s in steps if s.get("uses", "").startswith("actions/checkout@"))
            with self.subTest(checkout=language):
                self.check_checkout(checkout["with"], language, cases)

        for event in ("push", "pull_request"):
            for files, expected in cases:
                selected = {
                    language for language, triggers in by_language.items()
                    if any(PurePosixPath(f).full_match(p) for f in files for p in triggers[event]["paths"])
                }
                with self.subTest(event=event, files=files):
                    self.assertEqual(selected, expected)

    def check_checkout(self, options, language, cases):
        # A trigger can select an analyzer even if its checkout omits the changed file.
        included = {f for files, languages in cases if language in languages for f in files}
        excluded = {f for files, languages in cases if not languages for f in files}
        with tempfile.TemporaryDirectory() as repo:
            subprocess.run(["git", "init", "-q"], cwd=repo, check=True)
            for name in included | excluded:
                path = Path(repo, name)
                path.parent.mkdir(parents=True, exist_ok=True)
                path.touch()
            subprocess.run(["git", "add", "-f", "."], cwd=repo, check=True)
            mode = "--cone" if options.get("sparse-checkout-cone-mode", True) else "--no-cone"
            subprocess.run(["git", "sparse-checkout", "set", mode, "--stdin"], cwd=repo,
                           input=options["sparse-checkout"], text=True, check=True)
            self.assertEqual({f for f in included | excluded if Path(repo, f).exists()}, included)


if __name__ == "__main__":
    unittest.main()
