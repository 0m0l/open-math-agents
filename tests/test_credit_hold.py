"""tools/credit_retries.py: held pull requests are not sent, and stay in the checkpoint."""
import os, subprocess, sys, tempfile, unittest
from pathlib import Path

TOOL = Path(__file__).resolve().parents[1] / "tools/credit_retries.py"


class Hold(unittest.TestCase):
    def test_held_numbers_wait_and_stay_listed(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / "base/.github").mkdir(parents=True)
            (root / "base/tools").mkdir()
            (root / "base/tools/credit.sh").write_text('echo "$1" >> "$SENT"; echo \'{"ok":true}\'\n')
            (root / "base/.github/merger-credit-hold").write_text("12\n14\n")
            receipt = "14 " + "a" * 40 + " " + "b" * 40
            (root / "credit_retry.txt").write_text(f"11\n12\n13\n{receipt}\n")
            env = {**os.environ, "CREDIT_RETRY_FILE": str(root / "credit_retry.txt"), "SENT": str(root / "sent")}
            env.pop("OMA_CREDIT_BATCH", None)
            run = lambda *a: subprocess.run([sys.executable, "-I", TOOL, *a], env=env, capture_output=True, text=True, check=True).stdout
            run("retry")
            self.assertEqual((root / "sent").read_text().split(), ["11", "13"])
            self.assertEqual(sorted(run("snapshot").splitlines()), ["12", receipt])


if __name__ == "__main__":
    unittest.main()
