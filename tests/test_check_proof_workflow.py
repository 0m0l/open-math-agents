import json
from pathlib import Path
import subprocess
import tempfile
from textwrap import dedent
import unittest


WORKFLOW = Path(__file__).resolve().parents[1] / ".github/workflows/check-proof.yml"


class CheckProofWorkflowTest(unittest.TestCase):
    def run_record_step(self, verdict):
        step = WORKFLOW.read_text().split("      - name: Record PR number\n", 1)[1]
        run = step.split("        run: |\n", 1)[1].split("\n      - ", 1)[0]
        script = dedent(run).replace("${{ github.event.pull_request.number }}", "123")
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory)
            path = work / "verdict.json"
            if verdict is not None:
                path.write_bytes(verdict if isinstance(verdict, bytes) else verdict.encode("utf-8"))
            result = subprocess.run(
                ["bash", "-e", "-o", "pipefail", "-c", script],
                cwd=work, capture_output=True, text=True, timeout=10,
            )
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual((work / "pr.txt").read_text(), "123\n")
            gate = WORKFLOW.read_text().split("      - name: Fail unless accepted\n", 1)[1]
            gate_script = gate.split("        run: ", 1)[1].split("\n", 1)[0]
            gate_result = subprocess.run(["bash", "-e", "-c", gate_script], cwd=work, capture_output=True, timeout=10)
            artifact = path.read_bytes()
            self.assertEqual(gate_result.returncode, 0 if json.loads(artifact)["verdict"] == "accepted" else 1, gate_result.stderr)
            return artifact.decode("utf-8"), result.stdout

    def test_unusable_verdict_becomes_a_fault(self):
        reason = 'checker produced no verdict: this check could not finish its setup. The submission is checked again automatically'
        invalid_reason = "checker produced no verdict: this check did not produce a usable result. The submission is checked again automatically"
        for verdict in (
            None, b"\xff", "", "null", '{"verdict":42,"reason":"fixture"}', '{"verdict":', "[]", '{"verdict":"accepted"}',
            '{"verdict":"accepted","reason":null}', '{"verdict":"unknown","reason":"fixture"}',
            json.dumps({"verdict": "accepted", "reason": chr(0xD800)}),
            "[" * 2000 + "]" * 2000,
        ):
            with self.subTest(verdict=verdict):
                artifact, log = self.run_record_step(verdict)
                expected = reason if verdict is None else invalid_reason
                self.assertEqual(json.loads(artifact), {"verdict": "fault", "reason": expected})
                self.assertEqual(log, f"fault - {expected}\n")

    def test_valid_verdict_is_preserved(self):
        for outcome in ("accepted", "rejected", "fault"):
            with self.subTest(outcome=outcome):
                original = json.dumps({"verdict": outcome, "reason": "checked λ", "log": "extra"}, ensure_ascii=False) + "\r\n"
                artifact, log = self.run_record_step(original)
                self.assertEqual(artifact, original)
                self.assertEqual(log, f"{outcome} - checked λ\n")


if __name__ == "__main__":
    unittest.main()
