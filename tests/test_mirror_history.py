"""Bounded first-parent metadata parsing, without network or Git history fetches."""

import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
LIVE, PARENT, BRANCH, ROOT_SHA = (c * 40 for c in "abcd")


def commit(key, parents=(), message="fixture", date="2026-12-23T00:00:00Z"):
    return {"sha": key, "parents": [{"sha": p} for p in parents],
            "commit": {"message": message, "committer": {"date": date}}}


class MirrorHistory(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.input = Path(self.tmp.name, "page.json")

    def run_helper(self, page, live=LIVE, raw=False):
        self.input.write_text(page if raw else json.dumps(page), encoding="utf-8")
        return subprocess.run([sys.executable, "-I", str(ROOT / "tools/mirror_history.py"), live,
                               str(self.input)], capture_output=True, text=True)

    def parsed(self, page, live=LIVE):
        result = self.run_helper(page, live)
        self.assertEqual(result.returncode, 0, result.stderr)
        return json.loads(result.stdout)

    def test_first_parent_order_ignores_merge_branch_order(self):
        page = [commit(BRANCH, [ROOT_SHA], "Prove something (#91)"),
                commit(LIVE, [PARENT], "[site] 1 files (claim m1)\n\nMirrored: 1 proofs/demo.lean abc"),
                commit(ROOT_SHA), commit(PARENT, [ROOT_SHA, BRANCH], "Merge something (#77)")]
        result = self.parsed(page)
        self.assertTrue(result["complete"])
        self.assertEqual([c["sha"] for c in result["commits"]], [LIVE, PARENT, ROOT_SHA])
        self.assertEqual(result["commits"][1]["parents"], [ROOT_SHA, BRANCH])
        self.assertEqual(result["commits"][0]["message"], page[1]["commit"]["message"])
        self.assertEqual(result["commits"][0]["time"], 1797984000)

    def test_page_boundary_is_not_proof_of_absence(self):
        result = self.parsed([commit(LIVE, [PARENT]), commit(BRANCH)])
        self.assertFalse(result["complete"])
        self.assertEqual([c["sha"] for c in result["commits"]], [LIVE])

    def cadence(self, parsed, *, now=1797984000, yielding=600, waits=0):
        history = Path(self.tmp.name, "mirror.history", LIVE + ".json")
        history.parent.mkdir(exist_ok=True)
        history.write_text(json.dumps(parsed))
        script = (ROOT / "tools/accept_mirror.sh").read_text()
        functions = script[script.index("merger_group() {"):script.index("# A lost push")]
        cap = next(line for line in script.splitlines() if line.startswith("yield_capped()"))
        return subprocess.run(["bash", "-c", '''
source "$1/tools/batch_lib.sh"
BC=$2; LIVE=$3; HISTORY_FILE=$BC/mirror.history/$LIVE.json
BATCH_PUSH_GAP=10; BATCH_MERGER_YIELD=$5; BATCH_MERGER_IDLE=1800
waits=$6; yield_t0=0; YCAP=600; now=$4
date() { echo "$now"; }
''' + cap + "\n" + functions + "\nmerger_history_ok", "cadence", str(ROOT),
                               self.tmp.name, LIVE, str(now), str(yielding), str(waits)],
                              capture_output=True, text=True)

    def test_branch_crowded_full_page_ages_out_for_cadence_only(self):
        # Ninety-eight side-branch commits displace main's older first parents.
        branches = [f"{i:040x}" for i in range(1, 99)]
        page = [commit(LIVE, [PARENT, branches[0]], "[batch] 98 files"),
                commit(PARENT, [ROOT_SHA])]
        page += [commit(key) for key in branches]
        parsed = self.parsed(page)
        self.assertEqual(len(parsed["commits"]), 2)
        self.assertFalse(parsed["complete"])
        self.assertEqual(self.cadence(parsed).returncode, 1)
        self.assertEqual(self.cadence(parsed, now=1797985799).returncode, 1)
        self.assertEqual(self.cadence(parsed, now=1797985800).returncode, 0)
        # Cadence expiry never turns the partial walk into recovery/absence evidence.
        self.assertFalse(parsed["complete"])
        self.assertNotIn(ROOT_SHA, [c["sha"] for c in parsed["commits"]])
        self.assertEqual(self.cadence(parsed, yielding=0).returncode, 0)
        self.assertEqual(self.cadence(parsed, waits=90).returncode, 0)

    def test_cadence_accepts_complete_walk_or_found_merger(self):
        complete = self.parsed([commit(LIVE)])
        self.assertEqual(self.cadence(complete).returncode, 0)
        partial = self.parsed([commit(LIVE, [PARENT, BRANCH], "Prove something (#91)")])
        self.assertFalse(partial["complete"])
        self.assertEqual(self.cadence(partial).returncode, 0)

    def test_maximum_page_can_end_at_a_boundary(self):
        keys = [f"{i:040x}" for i in range(1, 102)]
        page = [commit(keys[i], [keys[i + 1]]) for i in range(100)]
        result = self.parsed(page, keys[0])
        self.assertEqual(len(result["commits"]), 100)
        self.assertFalse(result["complete"])
        page.append(commit(keys[-1]))
        self.assertNotEqual(self.run_helper(page, keys[0]).returncode, 0)

    def test_timezone_offsets_are_normalized(self):
        result = self.parsed([commit(LIVE, date="2026-12-22T16:00:00-08:00")])
        self.assertEqual(result["commits"][0]["time"], 1797984000)

    def test_empty_commit_message_is_valid(self):
        self.assertEqual(self.parsed([commit(LIVE, message="")])["commits"][0]["message"], "")

    def test_bad_pages_fail_without_partial_output(self):
        valid = commit(LIVE, [PARENT])
        cases = [None, {}, [], [commit(PARENT)], [None], [valid, valid],
                 [commit(LIVE, [LIVE])], [commit(LIVE, [PARENT]), commit(PARENT, [LIVE])],
                 [commit("A" * 40)], [commit(LIVE, ["bad"])],
                 [commit(LIVE, message=None)], [commit(LIVE, message="bad\0message")],
                 [commit(LIVE, date="2026-12-23")], [commit(LIVE, date="2026-99-99T00:00:00Z")],
                 [commit(LIVE, date="2026-12-23T00:00:00")]]
        for field, value in (("commit", None), ("parents", None), ("parents", [None]),
                             ("parents", [{"sha": None}])):
            item = copy.deepcopy(valid)
            item[field] = value
            cases.append([item])
        for page in cases:
            with self.subTest(page=page):
                result = self.run_helper(page)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(result.stdout, "")
                self.assertIn("mirror history:", result.stderr)

    def test_invalid_json_and_live_fail_without_partial_output(self):
        for raw in ("<html>unavailable</html>", "[]\n{}", "{bad}"):
            result = self.run_helper(raw, raw=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(result.stdout, "")
        result = self.run_helper([commit(LIVE)], live="not-a-sha")
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stdout, "")


if __name__ == "__main__":
    unittest.main()
