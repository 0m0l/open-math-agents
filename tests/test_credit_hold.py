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
            hold = root / "base/.github/merger-credit-hold"
            hold.write_bytes(b" 12 \r\n14")
            receipt = "14 " + "a" * 40 + " " + "b" * 40
            (root / "credit_retry.txt").write_text(f"11\n12\n13\n{receipt}\n120\n121")
            (root / "credit_tries.txt").write_text(f"2 {receipt}\n")
            env = {**os.environ, "CREDIT_RETRY_FILE": str(root / "credit_retry.txt"), "SENT": str(root / "sent")}
            env.pop("OMA_CREDIT_BATCH", None)
            run = lambda *a: subprocess.run([sys.executable, "-I", TOOL, *a], env=env, capture_output=True, text=True, check=True).stdout
            run("retry")
            sent = root / "sent"
            # 120 is not 12. The unfinished inbox record 121 still needs a newline.
            self.assertEqual(sent.read_text().split(), ["11", "13", "120"])
            tries = root / "tries"
            self.assertEqual(run("snapshot", tries).splitlines(), ["12", receipt])
            self.assertEqual(tries.read_text().splitlines(), [f"2 {receipt}"])

            sent.write_text("")
            hold.write_text("12")
            run("retry")
            run("retry")  # only the held PR remains
            self.assertEqual(sent.read_text().split(), ["14"])
            self.assertEqual(run("snapshot").splitlines(), ["12"])
            hold.unlink()
            run("retry")
            self.assertEqual(sent.read_text().split(), ["14", "12"])
            self.assertEqual(run("snapshot"), "")


if __name__ == "__main__":
    unittest.main()
