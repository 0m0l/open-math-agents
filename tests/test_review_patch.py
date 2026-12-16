"""Offline tests of the PR lookup and checked-blob reader. No network or credentials."""
import base64
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

TOOLS = Path(__file__).resolve().parents[1] / "tools"
HEAD = "a" * 40
PATH = "proofs/New.lean"
BODY = "-- λ\n\n+\ntheorem t : True := trivial\n".encode()


def fixture(body=BODY):
    oid = subprocess.check_output(["git", "hash-object", "--stdin"], input=body).decode().strip()
    lines = body.decode().removesuffix("\n").split("\n")
    n = len(lines)
    patch = "@@ -0,0 +1" + (f",{n}" if n > 1 else "") + " @@\n" + "\n".join("+" + line for line in lines)
    row = dict(filename=PATH, status="added", additions=n, deletions=0, changes=n, sha=oid, patch=patch,
               blob_url=f"https://github.com/o/r/blob/{HEAD}/proofs%2FNew.lean",
               raw_url=f"https://github.com/o/r/raw/{HEAD}/{PATH}",
               contents_url=f"https://api.github.com/repos/o/r/contents/{PATH}?ref={HEAD}")
    entry = dict(oid=oid, type="blob", mode=0o100644, path=PATH, size=len(body))
    pr = dict(number=7, state="OPEN", headRefOid=HEAD, baseRefName="main", isDraft=False, title="t", body="b",
              createdAt="2026-11-29T07:00:00Z", url="https://github.com/o/r/pull/7",
              author=dict(__typename="User", login="fixture"),
              labels=dict(totalCount=0, nodes=[], pageInfo=dict(hasNextPage=False)))
    project = dict(nameWithOwner="o/r", pullRequest=pr, object=dict(oid=HEAD, file=entry))
    return dict(data=dict(repository=project)), row


# Run the production selector and blob read with a missing local object.
# GitHub's mock reports the arguments and fails any unexpected read.
SETUP = r"""
set -euo pipefail
export REPO=o/r PR=7 GITHUB_WORKSPACE="$PWD"
source base/tools/merger_pr_read.sh
source base/tools/gh_get.sh
step_read_mode() { [[ $GRANT != off ]] && echo "$GRANT"; }
tick() { echo "$1" >> phases; }
git() { [[ $1 == hash-object ]] && command git "$@"; }
gh() {
  printf '%s\n' "$*" >> calls
  case "$*" in
    "api graphql "*) cat metadata ;;
    "api repos/o/r/pulls/7") echo '{}' ;;
    "api repos/o/r/pulls/7/files") cat diff.json ;;
    "api repos/o/r/contents/$FPATH?ref=$HEAD_SHA --jq "*)
      base64 -d < pinned | git hash-object --stdin
      echo base64
      cat pinned
      return "$CONTENTS_RC" ;;
    *) exit 92 ;;
  esac
}
export -f gh
REVIEW_TREE=""
read_current_review_pr
"""


class ReviewPatchTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "work_1"
        (self.root / "artifact").mkdir(parents=True)
        (self.root / "base").mkdir()
        (self.root / "base/tools").symlink_to(TOOLS)
        script = (TOOLS / "verdict_one.sh").read_text()
        self.script = SETUP + script[script.index("  if git --no-lazy-fetch -C base cat-file blob"):
                                     script.index("  WRITER_ADMISSION=$(writer_admission_mode)")]
        self.metadata, self.row = fixture()

    def check(self, hit=False, hint="New", grant="use", enabled="1", fail=False, body=BODY):
        root = self.root
        (root / "artifact/verdict.json").write_text(json.dumps(dict(verdict="accepted", problem=hint)))
        (root / "metadata").write_text(json.dumps(self.metadata))
        (root / "files.json").write_text(json.dumps([self.row]))
        (root / "pinned").write_bytes(base64.b64encode(body))
        (root / "calls").write_text("")
        (root / "phases").write_text("")
        env = dict(PATH=os.environ["PATH"], HEAD_SHA=HEAD, FPATH=PATH, REST_FILES="1", MODE="new",
                   GRANT=grant, MERGER_REVIEW_PATCH=enabled, CONTENTS_RC=str(int(fail)))
        run = subprocess.run(["bash", "-c", self.script], env=env, cwd=root, capture_output=True)
        self.assertEqual(run.returncode, int(fail), run.stderr)
        calls = (root / "calls").read_text()
        self.assertEqual(calls.count("api graphql "), int(grant != "off"))
        self.assertEqual(calls.count("/contents/"), int(not hit))
        self.assertEqual("blobpatch" in (root / "phases").read_text(), hit)
        if not fail:
            self.assertEqual((root / "checked.lean").read_bytes(), body)
        return calls

    def test_projected_addition_only_after_failed_fetch(self):
        script = (TOOLS / "verdict_one.sh").read_text()
        selector = script[script.index("projected_addition() {"):script.index("GITREF=0 REST_FILES")]
        root = self.root
        (root / "artifact/verdict.json").write_text(json.dumps(dict(verdict="accepted", problem="New")))
        (root / "pinned").write_bytes(base64.b64encode(BODY))
        check = SETUP + selector + """
if projected_addition; then
  PROJECTED_FILES=1
else
  echo miss > route
  exit 0
fi
echo hit > route
""" + self.script[len(SETUP):]

        def run(hit, key="", value=None, failed="1", grant="use"):
            metadata, row = fixture()
            project = metadata["data"]["repository"]
            pr, entry = project["pullRequest"], project["object"]["file"]
            node = dict(path=PATH, changeType="ADDED", additions=BODY.count(b"\n"), deletions=0)
            pr.update(changedFiles=1, files=dict(totalCount=1, pageInfo=dict(hasNextPage=False), nodes=[node]))
            entry.update(object=dict(oid=row["sha"], byteSize=len(BODY), isBinary=False, isTruncated=False, text=BODY.decode()))
            if key:
                obj = metadata
                *keys, field = key.split(".")
                for name in keys:
                    obj = obj[name]
                obj[field] = value
            (root / "metadata").write_text(json.dumps(metadata))
            (root / "calls").write_text("")
            (root / "phases").write_text("")
            env = dict(PATH=os.environ["PATH"], HEAD_SHA=HEAD, FPATH=PATH, REST_FILES="0", MODE="new",
                       GRANT=grant, HEAD_FETCH_FAILED=failed, CONTENTS_RC="1")
            result = subprocess.run(["bash", "-c", check], env=env, cwd=root, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual((root / "route").read_text().strip(), "hit" if hit else "miss", key)
            if hit:
                self.assertEqual(json.loads((root / "files.json").read_text()), [dict(filename=PATH, status="added")])
                self.assertEqual((root / "checked.lean").read_bytes(), BODY)
                self.assertIn("blobprojected", (root / "phases").read_text())
                self.assertIn("files(first:2)", (root / "calls").read_text())
                self.assertNotIn("/contents/", (root / "calls").read_text())

        run(True)
        run(False, failed="0")
        run(False, grant="shadow")
        for key, value in (("pullRequest.changedFiles", 2), ("pullRequest.files.totalCount", True),
                           ("pullRequest.files.pageInfo.hasNextPage", True), ("pullRequest.files.nodes", []),
                           ("pullRequest.files.nodes", [dict(path=PATH, changeType="MODIFIED", deletions=0, additions=4)]),
                           ("object.file.mode", 0o120000), ("object.file.object.isBinary", True),
                           ("object.file.object.isTruncated", True), ("object.file.object.byteSize", True),
                           ("object.file.object.text", BODY.decode().replace("λ", "π")),
                           ("object.file.object.oid", "e"*40), ("object.file.path", "proofs/Wrong.lean"),
                           ("object.oid", "e"*40), ("pullRequest.headRefOid", "e"*40)):
            run(False, "data.repository." + key, value)

    def test_replacement_reuses_only_confirmed_rest_blob(self):
        root = self.root
        (root / "artifact/verdict.json").write_text(json.dumps(dict(verdict="accepted", problem="New")))
        (root / "pinned").write_bytes(base64.b64encode(BODY))
        # Keep the independent files request in every trial, including hits.
        script = self.script.replace("read_current_review_pr\n", """read_current_review_pr
gh_get "repos/$REPO/pulls/$PR/files" files.json
""")

        def run(hit, *, change=None, entry=None, blob=None, row=None, extra=False, grant="use",
                disabled=False, fail=False, head=HEAD, incomplete=False):
            metadata, rest = fixture()
            project = metadata["data"]["repository"]
            pr, file = project["pullRequest"], project["object"]["file"]
            node = dict(path=PATH, changeType="MODIFIED", additions=1, deletions=3)
            node.update(change or {})
            pr.update(changedFiles=1, files=dict(totalCount=1, pageInfo=dict(hasNextPage=incomplete), nodes=[node]))
            file["object"] = dict(oid=rest["sha"], byteSize=len(BODY), isBinary=False, isTruncated=False,
                                  text=BODY.decode())
            file["object"].update(blob or {})
            file.update(entry or {})
            project["object"]["oid"] = head
            rest.update(status="modified", additions=1, deletions=3, changes=4)
            rest.pop("patch")  # no hunk needed for an independently pinned complete object
            rest.update(row or {})
            (root / "metadata").write_text(json.dumps(metadata))
            (root / "diff.json").write_text(json.dumps([rest, rest] if extra else [rest]))
            (root / "calls").write_text("")
            (root / "phases").write_text("")
            (root / "checked.lean").write_bytes(b"previous")
            env = dict(PATH=os.environ["PATH"], HEAD_SHA=HEAD, FPATH=PATH, REST_FILES="1", MODE="replace",
                       GRANT=grant, MERGER_REVIEW_PATCH=str(int(not disabled)), CONTENTS_RC=str(int(fail)))
            result = subprocess.run(["bash", "-c", script], env=env, cwd=root, capture_output=True)
            self.assertEqual(result.returncode, int(fail), result.stderr)
            calls = (root / "calls").read_text()
            self.assertEqual(calls.count("api graphql "), int(grant != "off"))
            self.assertEqual(calls.count("/pulls/7/files"), 1)
            self.assertEqual(calls.count("/contents/"), int(not hit))
            self.assertEqual("blobreplacement" in (root / "phases").read_text(), hit)
            self.assertEqual((root / "checked.lean").read_bytes(), b"previous" if fail else BODY)
            self.assertFalse((root / "checked.lean.part").exists())

        run(True)
        for kwargs in (dict(change=dict(changeType="ADDED")), dict(change=dict(path="proofs/Other.lean")),
                       dict(change=dict(deletions=2)), dict(change=dict(additions=True)), dict(incomplete=True),
                       dict(entry=dict(mode=0o120000)), dict(head="e" * 40), dict(row=dict(sha="e" * 40)),
                       dict(row=dict(status="added")), dict(row=dict(previous_filename=PATH)), dict(extra=True),
                       dict(row=dict(contents_url="moved")), dict(row=dict(changes=2)), dict(disabled=True),
                       dict(blob=dict(isTruncated=True)), dict(blob=dict(isBinary=True)), dict(grant="off"),
                       dict(blob=dict(text=BODY.decode().replace("λ", "π"))), dict(grant="shadow"),
                       dict(blob=dict(text=None), fail=True)):
            with self.subTest(kwargs=kwargs):
                run(False, **kwargs)

    def test_pinned_addition(self):
        calls = self.check(hit=True)
        self.assertIn("file(path:$path)", calls)
        self.assertIn(f"-f head={HEAD} -f path={PATH}", calls)
        self.assertNotIn("New.lean", calls.split("-f owner=")[0])
        self.assertNotIn("object", json.loads((self.root / "pr.json").read_text()))
        self.metadata, self.row = fixture(b"one\n")
        self.check(hit=True, body=b"one\n")

    def test_misses_read_contents(self):
        for key, value in (("mode", 0o120000), ("mode", 0o100755), ("type", "tree"), ("size", True),
                           ("size", 0), ("size", len(BODY) + 1), ("path", "proofs/Else.lean"), ("oid", "e" * 40)):
            with self.subTest(key=key, value=value):
                self.metadata, self.row = fixture()
                self.metadata["data"]["repository"]["object"]["file"][key] = value
                self.check()
        for key, value in (("patch", self.row["patch"][:-1]), ("patch", self.row["patch"].replace("λ", "μ")),
                           ("patch", None), ("status", "modified"), ("additions", True), ("deletions", 1),
                           ("changes", 2), ("raw_url", None), ("contents_url", "moved"), ("sha", "e" * 40)):
            with self.subTest(key=key, value=value):
                self.metadata, self.row = fixture()
                self.row[key] = value
                self.check()
        self.metadata, self.row = fixture()
        self.metadata["data"]["repository"]["object"]["oid"] = "b" * 40
        self.check()
        (self.root / "checked.lean").write_bytes(b"previous")
        self.check(fail=True)
        self.assertEqual((self.root / "checked.lean").read_bytes(), b"previous")
        self.assertFalse((self.root / "checked.lean.part").exists())

    def test_no_extra_query_or_stale_reuse(self):
        self.check(hit=True)
        for kwargs in (dict(enabled="0"), dict(hint=None), dict(hint="../New"), dict(grant="off"), dict(grant="shadow")):
            self.assertNotIn("file(path:", self.check(**kwargs))
        self.metadata["errors"] = [{"message": "partial"}]
        self.assertIn("api repos/o/r/pulls/7", self.check())
        self.metadata, self.row = fixture()
        self.metadata["data"]["repository"]["pullRequest"]["headRefOid"] = "c" * 40
        self.assertIn("api repos/o/r/pulls/7", self.check())


if __name__ == "__main__":
    unittest.main()
