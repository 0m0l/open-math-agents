# /// script
# requires-python = ">=3.13"
# dependencies = ["PyYAML>=6,<7"]
# ///
"""Run with: uv run tests/test_codeql_paths.py"""

import subprocess
import tempfile
import unittest
from pathlib import Path, PurePosixPath

import yaml


class CodeQLPathsTest(unittest.TestCase):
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
            init = next(s for s in steps if s["uses"].startswith("github/codeql-action/init@"))
            language = init["with"]["languages"]
            by_language[language] = config["on"]
            self.assertTrue(config["on"]["schedule"], path.name)
            checkout = next(s for s in steps if s["uses"].startswith("actions/checkout@"))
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
