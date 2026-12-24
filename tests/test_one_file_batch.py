"""verdict_one.sh: a "[batch]" pull request that holds one file (22 Dec 2026). With .github/merger-one-file-batch on main an
accept of the batch checker for it is merged and credited exactly as under an ordinary title; everything else a "[batch]",
"[infra]" or "[site]" title covers is left as before. Never merged twice, never credited twice with the batch job
(tools/batch_pr.sh), whose landings are the commits "[batch] ..." on main."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time
import unittest

REPO = Path(__file__).resolve().parents[1]
SKIP = "skip: infrastructure proposal or batch"
GH = """#!/bin/sh
printf '%s\\n' "$*" >> "$GH_LOG"
case "$*" in
  "api repos/example/test/pulls/7")
    n=$(( $(cat "$GH_LOG.n" 2>/dev/null || echo 0) + 1 )); echo "$n" > "$GH_LOG.n"
    if [ "$n" -gt 1 ] && [ -e "$PR_JSON.later" ]; then cat "$PR_JSON.later"; else cat "$PR_JSON"; fi ;;
  "api repos/example/test/pulls/7/files") cat "$FILES_JSON" ;;
  "api repos/example/test/commits/"*) [ -e "$PR_JSON.commit" ] && cat "$PR_JSON.commit" ;;
  "api repos/example/test/commits?"*) echo "0 -" ;;
  *"/comments -f body="*|*"/labels -f labels[]="*) ;;
  "api repos/example/test/git/matching-refs/tags/oma-open-batches") cat "$LISTS/refs" ;;
  "api repos/example/test/git/commits/c0") echo '{"tree": {"sha": "t0"}}' ;;
  "api repos/example/test/git/trees/t0") cat "$LISTS/tree" ;;
  "api repos/example/test/git/commits/m0") echo '{"tree": {"sha": "t1"}}' ;;
  "api repos/example/test/git/trees/t1") cat "$LISTS/maptree" ;;
  "api repos/example/test/pulls/"[1-6]) [ -s "$LISTS/pull.${2##*/}" ] || { echo "HTTP 502" >&2; exit 1; }; cat "$LISTS/pull.${2##*/}" ;;
  "api repos/example/test/pulls/"[1-6]"/files?per_page=100&page="[1-3])
    f=${2%/files*}; cat "$LISTS/files.${f##*/}.${2##*=}" ;;
  "api repos/example/test/git/blobs/"*) set -- $2; cat "$LISTS/${1##*/}" ;;
  "api -X PUT repos/example/test/pulls/7/merge"*) echo '{"merged": true, "sha": "0000000000000000000000000000000000000001"}' ;;
  *) exit 1 ;;
esac
"""
# the merge and the credit, as verdict_one.sh calls them: what they are given is what is merged and credited
# the site's list of open pull requests (/api/pending?view=earliest); everything else fails as with no site
CURL = """#!/bin/sh
printf '%s\\n' "$*" >> "$GH_LOG.curl"
case "$*" in *"/api/pending?view=earliest&"*) [ -s "$LISTS/site" ] && cat "$LISTS/site" ;;
  *"/api/queue?view=earliest&"*) [ -s "$LISTS/receipts" ] && cat "$LISTS/receipts" ;; *) exit 7 ;; esac
"""
GITMERGE = """printf 'title=%s|file=%s|mode=%s|pr=%s|head=%s\\n' "$TITLE" "$FPATH" "$MODE" "$PR" "$HEAD_SHA" >> "$CALLS"
if [ -n "$GM_RC" ]; then echo "$GM_SAY" >&2; exit "$GM_RC"; fi
echo 00000000000000000000000000000000000000aa
"""
CREDIT = """jq -c --arg n "$1" --arg m "$MERGE_SHA" --slurpfile f "$CREDIT_FILES" \\
  '{n: $n, merge: $m, who: .user.login, id: .user.id, url: .html_url, opened: .created_at, files: [$f[0][].filename]}' "$CREDIT_PR" >> "$CALLS.credit"
echo '{"ok": true}'
"""


class OneFileBatchTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.n = 0

    def git(self, *args, cwd=None):
        return subprocess.check_output(["git", "-C", str(cwd or self.source), *args], text=True).strip()

    def commit(self, files, message):
        for path, text in files.items():
            (self.source / path).parent.mkdir(parents=True, exist_ok=True)
            (self.source / path).write_text(text)
        self.git("add", ".")
        self.git("commit", "-qm", message)
        return self.git("rev-parse", "HEAD")

    def run_verdict(self, title, files=None, switch="proofs", verdict="accepted", mode="batch", pr=None, later=None,
                    main=None, after=None, env=None, rest=None, gm=("", ""), flagged=(), verdict_extra=None,
                    head_repo={"full_name": "alice/test"}, batches=(), age=600, site=None, lists=None, receipts=None, code=200, whole=None, given=False):
        """batches: (number, author, file) of the shared list, age seconds old; site: /api/pending's answer; files: the head's; main: files on main before it; after: (files, message) landed on main since, by the batch job."""
        files = files or {"proofs/mo-9.lean": "proof\n"}
        self.n += 1
        root = self.root / str(self.n)
        self.source, slot, bin_ = root / "origin", root / "work_1", root / "bin"
        for d in (self.source, slot / "artifact", bin_):
            d.mkdir(parents=True)
        self.slot, self.calls = slot, root / "calls"
        self.git("init", "-q", "-b", "main")
        # Set the four local options together for each fresh origin.
        with (self.source / ".git/config").open("a") as config:
            config.write("[user]\nemail = t@example.com\nname = t\n")
            config.write("[uploadpack]\nallowFilter = true\nallowAnySHA1InWant = true\n")
        base = self.commit({"README": "main\n", "statements/mo-9.lean": "s\n", "reductions/.keep": "", "data/.keep": "",
                            "content/open_review.json": json.dumps({"flagged": {i: "vacuous" for i in flagged}}),
                            "content/community_review.json": "{}", **(main or {})}, "main")
        self.git("checkout", "-qb", "pr")
        head = self.head = self.commit(files, "proof")
        self.git("checkout", "-q", "main")
        merge = self.git("commit-tree", "pr^{tree}", "-p", base, "-p", head, "-m", "merge")
        self.git("update-ref", "refs/pull/7/merge", merge)
        self.git("update-ref", "refs/pull/7/head", head)
        if after:
            tree = self.git("rev-parse", "pr^{tree}")
            landed = self.landed = self.git("commit-tree", tree, "-p", base, "-p", head, "-m", after)
            self.git("reset", "-q", "--hard", landed)
        subprocess.run(["git", "clone", "-q", self.source.as_uri(), "base"], cwd=slot, check=True)
        b = slot / "base"
        for path, text in {"data/catalog.json": '{"problems": []}', "tools/merge_by_git": "", "tools/git_merge.sh": GITMERGE,
                           "tools/credit.sh": CREDIT, "tools/lint.py":
                           'import json\nprint(json.dumps({"ok": True, "errors": [], "polarity": "proof", "type": "proof", "kind": "open"}))\n'}.items():
            (b / path).parent.mkdir(exist_ok=True)
            (b / path).write_text(text)
        self.done = root / "done"
        self.done.mkdir()
        if given:   # (an accept given again from .github/merger-batch-again.tsv)
            (self.done / f"again.7.{head}.1798000001").touch()
        top = root / "base/.github"   # the dispatcher's checkout of main: where the switch is read
        top.mkdir(parents=True)
        if switch is not None:
            (top / "merger-one-file-batch").write_text(switch + "\n")
        (slot / "artifact/pr.txt").write_text("7\n")
        (slot / "artifact/verdict.json").write_text(json.dumps({"verdict": verdict, "reason": "kernel accepted",
                                                                "problem": None, **(verdict_extra or {})}))
        record = {"number": 7, "state": "open", "title": title, "base": {"ref": "main", "repo": {"full_name": "example/test"}},
                  "head": {"sha": head, "repo": head_repo}, "changed_files": len(files), "draft": False,
                  "created_at": "2026-12-20T07:00:00Z", "labels": [], "user": {"login": "alice", "id": 5, "type": "User"},
                  "html_url": "https://github.com/example/test/pull/7"}
        for key, value in (pr or {}).items():
            record[key] = value
        (root / "pr.json").write_text(json.dumps(record))
        if later is not None:
            (root / "pr.json.later").write_text(json.dumps({**record, **later}))
        if rest is not None:
            self.git("update-ref", "-d", "refs/pull/7/merge")
            (root / "files.json").write_text(json.dumps(rest(head)))
        shared, at = root / "lists", int(time.time()) - age
        shared.mkdir()
        rows = {n: a for n, a, _ in batches} or {3: "zoe"}
        stamp = time.strftime("%Y-%m-%dT%H:%M:%S.123Z", time.gmtime())
        blobs = {"meta": f"at {at} count {len(rows)}\n", "queue": "".join(f"{n} {a} 2026-12-01T00:00:00Z\n" for n, a in rows.items()),
                 "paths": "".join(f"{n}\t{f}\n" for n, _, f in batches), **{k: v for k, v in (lists or {}).items() if k in ("meta", "queue", "paths")}}
        # the batch jobs' map: every batch of the list read, with the files given; whole: {"files", "missing", "nohead", "age", "cut"}
        w = whole or {}
        at2, gone = int(time.time()) - w.get("age", age), set(w.get("missing", ())) | set(w.get("nohead", ()))
        got = [(n, f) for n, f in [(n, f) for n, _, f in batches] + list(w.get("files", ())) if n not in gone]
        mapped = {"read": "".join(f"{n} {'a' * 40}\n" for n in rows if n not in gone), "nohead": "".join(f"{n}\n" for n in w.get("nohead", ())),
                  "files": "".join(f"{n}\t{f}\n" for n, f in got)}
        mapped["meta"] = f"map at {at2} read {mapped['read'].count(chr(10))} nohead {mapped['nohead'].count(chr(10))} files {len(got)}\n"
        mid = {k: hashlib.sha1(b"blob %d\0" % len(v.encode()) + v.encode()).hexdigest() for k, v in mapped.items()}
        for k in mapped:
            (shared / mid[k]).write_text(mapped[k][:9] if w.get("cut") == k else mapped[k])
        (shared / "maptree").write_text(json.dumps({"tree": [{"path": k, "type": "blob", "sha": s} for k, s in mid.items()]}))
        for name, text in w.get("rest", {}).items():
            (shared / name).write_text(text)
        ids = {k: hashlib.sha1(b"blob %d\0" % len(v.encode()) + v.encode()).hexdigest() for k, v in blobs.items()}
        for name, text in {"refs": json.dumps([{"ref": f"refs/tags/oma-open-batches/{k}", "object": {"type": "commit", "sha": s}} for k, s in
                                               ((f"list/{at - 900}", "old"), (f"list/{at}", "c0"), (f"heads/{at + 5}", "x"), ("lock/2996594", "x"),
                                                *(() if w.get("none") else ((f"map/{at2}", "m0"),)))]),
                           "tree": json.dumps({"tree": [{"path": k, "type": "blob", "sha": s} for k, s in ids.items()]}),
                           **{ids[k]: blobs[k][:12] if (lists or {}).get("cut") == k else blobs[k] for k in blobs},
                           "receipts": json.dumps({"live": True, "earliest": {}, **(receipts or {})}) + f"\n{code}",
                           "site": json.dumps(site or {"asOf": stamp, "earliest": {}}),
                           **{k: v for k, v in (lists or {}).items() if k in ("refs", "site", "receipts")}}.items():
            (shared / name).write_text(text)
        # (flock: the comment gate, descriptor 6, stays closed)
        for name, text in {"gh": GH, "curl": CURL, "flock": '#!/bin/sh\ncase "$*" in *" 6") exit 1 ;; esac\n'}.items():
            (bin_ / name).write_text(text)
            (bin_ / name).chmod(0o755)
        log = root / "gh.log"
        log.write_text("")
        full = {**os.environ, "REPO": "example/test", "HEAD_SHA": head, "RUN_URL": "https://example.invalid/run", "RUN_ID": "b7",
                "RUN_ATTEMPT": "3", "GH_LOG": str(log), "LISTS": str(shared), "PR_JSON": str(root / "pr.json"), "FILES_JSON": str(root / "files.json"),
                "GITHUB_WORKSPACE": str(root), "CALLS": str(self.calls), "GM_RC": str(gm[0]), "GM_SAY": gm[1], "GH_GET_PAUSE": "0",
                "VERDICT_MODE": mode, "RELINT": str(slot / "relint.json"), "OMA_FILED_EARLY_RULE_AT": "2000-01-01T00:00:00Z",
                "OMA_ORDER_TICKET": str(root / "ticket"), "PATH": str(bin_) + os.pathsep + os.environ["PATH"], **(env or {})}
        for name in ("OMA_PREREQ_CACHE", "OMA_ORDER_ROW", "CREDIT_RETRY_FILE", "OMA_LATE_CREDIT_ONLY"):
            if name not in (env or {}):
                full.pop(name, None)
        done = subprocess.run(["bash", str(REPO / "tools/verdict_one.sh")], cwd=slot, env=full, text=True, capture_output=True)
        self.rc, self.out, self.gh = done.returncode, done.stdout + done.stderr, log.read_text()
        self.merges = self.calls.read_text().splitlines() if self.calls.exists() else []
        credit = Path(str(self.calls) + ".credit")
        self.credits = [json.loads(x) for x in credit.read_text().splitlines()] if credit.exists() else []
        self.ticket = (root / "ticket.path").read_text().strip() if (root / "ticket.path").exists() else None

    def assert_left(self, why=""):
        self.assertIn(SKIP, self.out)
        self.assertIn(why, self.out)
        self.assertEqual((self.rc, self.merges, self.credits, self.ticket), (0, [], [], "none"), self.out)
        for call in ("/comments", "/labels", "/merge", "state=closed"):
            self.assertNotIn(call, self.gh)

    def test_older_batch_of_another_author_goes_first(self):
        mine = "proofs/mo-9.lean"
        self.run_verdict("[batch] 1 file", batches=[(5, "Bob", mine), (6, "zoe", mine)])
        self.assert_left("filing order: the older batch #5 of another author has this file")
        # a younger one, the author's own older one (any case), or another file: not in the way
        for batches in ([(9, "bob", mine)], [(5, "ALICE", mine)], [(5, "bob", "proofs/mo-8.lean")], [(5, "bob", "statements/mo-9.lean")]):
            self.run_verdict("[batch] 1 file", batches=batches)
            self.assertEqual((self.rc, len(self.merges), len(self.credits)), (0, 1, 1), self.out)

    def later(self):
        """The marks that say when an accept of the list was set aside for something that can pass."""
        return [int(p.name.rsplit(".", 1)[1]) for p in self.done.glob(f"later.7.{self.head}.*")]

    def test_what_can_pass_is_kept_for_later(self):
        mine, now = "proofs/mo-9.lean", time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
        for how in (dict(batches=[(5, "bob", mine)]), dict(site={"asOf": now, "earliest": {mine: {"pr": 6, "by": "bob", "since": now}}}),
                    dict(switch=None), dict(switch="off"), dict(switch="reductions")):
            with self.subTest(how=how):
                self.run_verdict("[batch] 1 file", given=True, **how)
                self.assert_left()
                (at,) = self.later()
                self.assertLess(abs(at - time.time()), 60)
                # any other pull request: left for the batch job as before, no mark
                self.run_verdict("[batch] 1 file", **how)
                self.assert_left()
                self.assertEqual(self.later(), [])

    def test_what_cannot_pass_is_not_kept(self):
        for how in (dict(files={"proofs/mo-9.lean": "p\n", "proofs/mo-8.lean": "p\n"}), dict(files={"tools/x.sh": "x\n"}),
                    dict(head_repo={"full_name": "example/test"})):
            with self.subTest(how=how):
                self.run_verdict("[batch] 1 file", given=True, **how)
                self.assert_left()
                self.assertEqual(self.later(), [])
        self.run_verdict("[batch] 1 file", given=True)
        self.assertEqual((self.rc, len(self.merges), len(self.credits), self.later()), (0, 1, 1, []), self.out)

    def test_not_kept_is_not_answered(self):
        """The mark cannot be written: the review fails and comes back, it is never answered without one."""
        real, fake = os.environ["PATH"], self.root / "touch"
        fake.mkdir()
        (fake / "touch").write_text('#!/bin/sh\ncase "$*" in */done/later.*) exit 1 ;; esac\nexec /usr/bin/touch "$@"\n')
        (fake / "touch").chmod(0o755)
        os.environ["PATH"] = f"{fake}:{real}"
        try:
            self.run_verdict("[batch] 1 file", given=True, batches=[(5, "bob", "proofs/mo-9.lean")])
        finally:
            os.environ["PATH"] = real
        self.assertEqual((self.rc, self.merges), (1, []), self.out)
        self.assertIn("file list read through the REST API", self.out)

    def test_proved_meanwhile_waits(self):
        said = "proved meanwhile: proofs/mo-9.lean is on main"
        self.run_verdict("mo-9", mode="", gm=(3, said))
        self.assertEqual((self.rc, self.credits), (1, []), self.out)
        self.assertIn("file list read through the REST API", self.out)
        # another request's line in the leader's log, or any other deferral: as before
        for other in ("group: 1.7.9 sent back, " + said, "durable group publication not confirmed"):
            self.run_verdict("mo-9", mode="", gm=(3, other))
            self.assertEqual(self.rc, 1, self.out)
            self.assertNotIn("already-proved check before the push", self.out)

    def test_older_single_pull_request_goes_first(self):
        mine, now = "proofs/mo-9.lean", time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
        self.run_verdict("[batch] 1 file", site={"asOf": now, "earliest": {mine: {"pr": 6, "by": "bob", "since": now}}})
        self.assert_left("filing order: the older pull request #6 of another author has this file")
        self.assertIn("paths=proofs%2Fmo-9.lean&by=alice", Path(str(self.root / str(self.n) / "gh.log.curl")).read_text())
        self.run_verdict("[batch] 1 file", site={"asOf": now, "earliest": {mine: {"pr": 8, "by": "bob", "since": now}}})
        self.assertEqual((self.rc, len(self.merges), len(self.credits)), (0, 1, 1), self.out)

    def assert_retried(self, why):
        """Nothing merged, credited or settled: the review comes back."""
        self.assertEqual((self.rc, self.merges, self.credits), (1, [], []), self.out)
        self.assertIn(f"one-file batch: {why}", self.out)
        # (the words merger_loop.sh note_review_failure looks for: a wait of ten minutes, not two)
        self.assertIn("retried in ten minutes (file list read through the REST API)", self.out)

    def test_a_batch_that_names_no_file(self):
        mine = "proofs/mo-9.lean"
        rows = [(6, "zoe", "proofs/mo-8.lean"), (5, "bob", "proofs/mo-7.lean")]
        self.run_verdict("[batch] 1 file", batches=rows, whole={"files": [(5, mine)]})   # (its description does not name it)
        self.assert_left("filing order: the older batch #5 of another author has this file")
        # its head cannot land; or it is the author's own; or younger
        for how in ({"batches": rows, "whole": {"files": [(5, mine)], "nohead": [5]}}, {"batches": [(5, "Alice", mine)]}, {"batches": [(8, "bob", mine)]}):
            self.run_verdict("[batch] 1 file", **how)
            self.assertEqual((self.rc, len(self.merges), len(self.credits)), (0, 1, 1), self.out)

    def test_a_batch_the_map_did_not_read(self):
        mine, rows = "proofs/mo-9.lean", [(6, "zoe", "proofs/mo-8.lean"), (5, "bob", "proofs/mo-7.lean")]
        other = [f"proofs/other-{i}.lean" for i in range(300)]

        def run(count, names=None, pages=None):
            rest = {} if count is None else {"pull.5": json.dumps({"changed_files": count})}
            if names is not None:
                for i in range(0, max(1, len(names)), 100):
                    rest[f"files.5.{1 + i // 100}"] = json.dumps([{"filename": name} for name in names[i:i + 100]])
            self.run_verdict("[batch] 1 file", batches=rows, whole={"missing": [5], "rest": rest})
            if pages is not None:
                url = "api repos/example/test/pulls/5/files"
                self.assertEqual([line for line in self.gh.splitlines() if line.startswith(url)],
                                 [f"{url}?per_page=100&page={p}" for p in range(1, pages + 1)])

        for n in (2, 101, 201):
            run(n, other[:n - 1] + [mine], 1 + (n - 1) // 100)
            self.assert_left("filing order: the older batch #5 of another author has this file")
        for n in (1, 300):
            run(n, other[:n], 1 if n == 1 else 3)
            self.assertEqual((self.rc, len(self.merges), len(self.credits)), (0, 1, 1), self.out)
        run(301, pages=0)
        self.assert_left("filing order: the files of the older batch #5 are not known")
        # A failed, short or overlapping read must come back for another try.
        for count, names in ((None, None), (1, None), (1, []), (2, other[:1]), (101, other[:100] + [other[0]])):
            run(count, names)
            self.assert_retried("the older batch #5 could not be read")

    def test_many_batches_not_read(self):
        rows = [(6, "zoe", "proofs/mo-8.lean")] + [(n, "bob", f"proofs/mo-{n + 100}.lean") for n in range(100, 111)]
        self.run_verdict("[batch] 1 file", batches=rows, whole={"missing": range(100, 111)})
        self.assertEqual((self.rc, len(self.merges)), (0, 1), self.out)   # (all younger)
        self.run_verdict("[batch] 1 file", batches=[(5, "bob", "proofs/mo-7.lean")], whole={"none": True})
        self.assert_retried("the batch jobs' file map is too old for it")
        # over ten older ones not known: it comes back, none asked for (the check alone, on lists already read)
        text = (REPO / "tools/verdict_one.sh").read_text().split("one_file_batch_order() {")[1].split("<<'PY'\n")[1].split("\nPY\n")[0]
        now, top = int(time.time()), self.root / "alone"
        (top / "d").mkdir(parents=True)
        (top / "pr.json").write_text(json.dumps({"user": {"login": "alice"}, "created_at": "2026-12-20T07:00:00Z"}))
        (top / "files.json").write_text(json.dumps([{"filename": "proofs/mo-9.lean"}]))
        (top / "d/read").write_text("")
        (top / f"d/{now - 60}.json").write_text(json.dumps({"by": {str(n): "bob" for n in range(100, 111)}, "held": {}}))
        for known, said in ([], "the files of 11 older batches are not known"), ([100], "could not be read"):
            (top / f"d/map-{now - 60}.json").write_text(json.dumps({"known": known, "dead": [], "held": {}}))
            done = subprocess.run(["python3", "-c", text, "200"], cwd=top, capture_output=True, text=True,
                                  env={**os.environ, "REPO": "o/r", "OPEN_LISTS": str(top / "d"), "PATH": "/usr/bin:/bin", "GH_TOKEN": "x", "GH_HOST": "localhost:1"})
            self.assertIn(said, done.stdout, done.stderr)
            self.assertEqual(done.returncode, 2)

    def test_map_cut_or_too_old(self):
        for k in ("meta", "read", "files"):
            self.run_verdict("[batch] 1 file", batches=[(6, "zoe", "proofs/mo-8.lean")], whole={"cut": k, "files": [(6, "proofs/mo-7.lean")]})
            self.assert_retried("the list of open batches could not be read")
        self.run_verdict("[batch] 1 file", whole={"age": 11000})
        self.assert_retried("the batch jobs' file map is too old for it")

    def test_order_not_known_is_todays_road(self):
        old = "2026-12-20T06:59:59Z"   # (before the pull request was opened)
        for why, how in {"could not be read: CalledProcessError": {"lists": {"refs": "no"}}, "the list of open batches is too old": {"age": 11000},
                         "fails": {"lists": {"meta": "at 1 count 1\n"}}, "cut": {"lists": {"queue": ""}}, "paths": {"lists": {"paths": "junk\n"}},
                         "the site's list of open pull requests could not be read": {"lists": {"site": ""}},
                         "the site's list of open pull requests is too old": {"site": {"asOf": old, "earliest": {}}}}.items():
            self.run_verdict("[batch] 1 file", **how)
            # (not known now: the review comes back)
            self.assert_retried(why if " " in why and "Called" not in why else "the list of open batches could not be read")
        self.run_verdict("[batch] 1 file", site={"asOf": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), "listedFrom": old, "earliest": {}})
        self.assert_retried("the site's list of open pull requests is too old")
        self.run_verdict("[batch] 1 file", pr={"created_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(time.time() - 60))})
        self.assert_retried("no list of open batches begun after it yet")
        self.run_verdict("[batch] 1 file", whole={"age": 1500}, pr={"created_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(time.time() - 2000))})
        self.assert_retried("no file map begun after it yet")   # (begun after it, but not by the 10 minutes its heads may be older)

    def test_listing_that_may_have_begun_before_it(self):
        ago = lambda s: time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(time.time() - s))
        for opened, listed, goes in ((1200, None, 0), (1900, None, 1), (1200, 1100, 1), (1200, 1200, 0), (1200, -600, 0)):
            site = {"asOf": ago(0), "earliest": {}, **({"listedFrom": ago(listed)} if listed is not None else {})}
            self.run_verdict("[batch] 1 file", pr={"created_at": ago(opened)}, site=site, whole={"age": 300})   # (a map well after it: only the site list decides)
            self.assertEqual(len(self.merges), goes, (opened, listed, self.out))
            if not goes:
                self.assert_retried("the site's list of open pull requests is too old")

    def test_the_sites_own_submissions(self):
        mine = "proofs/mo-9.lean"
        old, new = "2026-12-01T00:00:00.123Z", time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
        row = lambda **k: {"earliest": {mine: {"seq": 41, "handle": "bob", "receivedAt": old, **k}}}
        for receipts in (row(accepted=True, receivedAt=new), row(accepted=True, handle="alice")):   # (whoever sent it)
            self.run_verdict("[batch] 1 file", receipts=receipts)
            self.assert_left("already accepted by the site (receipt 41)")
        self.run_verdict("[batch] 1 file", receipts=row())
        self.assert_left("filing order: the older site submission 41 of another author")
        for how in ({"receipts": row(receivedAt=new)}, {"receipts": row(handle="ALICE")}, {"receipts": {"live": False, **row(accepted=True)}}, {"code": 404}):
            self.run_verdict("[batch] 1 file", **how)
            self.assertEqual((self.rc, len(self.merges), len(self.credits)), (0, 1, 1), self.out)
        for how in ({"code": 503}, {"lists": {"receipts": ""}}, {"receipts": {"earliest": {mine: {"seq": 41}}}}):
            self.run_verdict("[batch] 1 file", **how)
            self.assert_retried("the site's queue could not be read")

    def test_a_cut_file_is_not_used(self):
        for k in ("meta", "queue", "paths"):
            self.run_verdict("[batch] 1 file", batches=[(6, "zoe", "proofs/mo-8.lean"), (5, "bob", "proofs/mo-9.lean")], lists={"cut": k})
            self.assert_retried("the list of open batches could not be read")

    def test_no_git_read_and_one_shared_copy(self):
        self.run_verdict("[batch] 1 file")
        root = self.root / str(self.n)
        self.assertEqual(self.gh.count("oma-open-batches"), 1)
        at = [f.name for f in (root / "open-batches").glob("*.json")]
        self.assertEqual(sorted(f[:4] == "map-" for f in at), [False, True])   # (the list and the map, one of each)
        # ordinary titles and the switch off: no list is read
        for how in ({"title": "Prove mo-9"}, {"title": "[batch] 1 file", "switch": None}):
            self.run_verdict(**how)
            self.assertNotIn("oma-open-batches", self.gh)

    def test_merged_and_credited_as_under_an_ordinary_title(self):
        self.run_verdict("mo-9")
        plain = (self.merges, self.credits, self.rc)
        self.assertEqual(len(plain[0]), 1, self.out)
        self.assertEqual(len(plain[1]), 1, self.out)
        for title in ("[batch] 1 files: mo-9", "  [BATCH] a proof", "\n[batch]"):
            with self.subTest(title=title):
                self.run_verdict(title)
                same = [x.replace(self.head, "H") for x in self.merges]
                self.assertIn("title=|file=proofs/mo-9.lean|mode=new|pr=7|head=H", same, self.out)
                self.assertEqual((len(same), self.credits, self.rc), (1, plain[1], plain[2]), self.out)
        self.assertEqual(plain[1][0], {"n": "7", "merge": "00000000000000000000000000000000000000aa", "who": "alice", "id": 5,
                                       "url": "https://github.com/example/test/pull/7", "opened": "2026-12-20T07:00:00Z",
                                       "files": ["proofs/mo-9.lean"]})

    def test_shorter_proof_replaces(self):
        files = {"proofs/mo-9.lean": "p\n"}
        self.run_verdict("mo-9", files=files, main={"proofs/mo-9.lean": "a much longer proof\n"})
        plain = [x.split("|head=")[0].split("|", 1)[1] for x in self.merges], self.rc
        self.run_verdict("[batch] mo-9", files=files, main={"proofs/mo-9.lean": "a much longer proof\n"})
        self.assertEqual(([x.split("|head=")[0].split("|", 1)[1] for x in self.merges], self.rc), plain, self.out)

    def test_switch(self):
        for switch in (None, "", "off", "on", "all", "proofs statements", "statements", "proofs/ reductions"):
            with self.subTest(switch=switch):
                self.run_verdict("[batch] mo-9", switch=switch)
                self.assert_left()

    def test_reductions_only_when_named(self):
        files = {"reductions/mo-9.R1.lean": "r\n"}
        self.run_verdict("[batch] mo-9.R1", files=files)
        self.assert_left("not one new file in proofs")
        self.run_verdict("mo-9.R1", files=files)
        plain = [x.split("|head=")[0].split("|", 1)[1] for x in self.merges], self.credits
        self.run_verdict("[batch] mo-9.R1", files=files, switch="proofs reductions")
        self.assertEqual(([x.split("|head=")[0].split("|", 1)[1] for x in self.merges], self.credits), plain, self.out)
        self.assertEqual(len(self.credits), 1, self.out)

    def test_other_files_keep_todays_road(self):
        for files in ({"statements/mo-10.lean": "s\n"}, {"tools/x.sh": "x\n"}, {".github/workflows/x.yml": "x\n"},
                      {"proofs/sub/mo-9.lean": "p\n"}, {"proofs/mo-9.txt": "p\n"}, {"README": "changed\n"}):
            with self.subTest(files=files):
                self.run_verdict("[batch] x", files=files, switch="proofs reductions")
                self.assert_left("not one new file")

    def test_two_files(self):
        self.run_verdict("[batch] 2 files", files={"proofs/mo-9.lean": "p\n", "proofs/mo-8.lean": "p\n"})
        self.assert_left()
        # a record without the count (the merger's GraphQL read): the file list says two
        self.run_verdict("[batch] 2 files", files={"proofs/mo-9.lean": "p\n", "proofs/mo-8.lean": "p\n"}, pr={"changed_files": None})
        self.assert_left("not one new file")

    def test_one_file_left_of_a_larger_batch(self):
        # the other file is on main by now, so the diff shows one; the pull request holds two: the batch job's
        self.run_verdict("[batch] 2 files", files={"proofs/mo-9.lean": "p\n", "proofs/mo-8.lean": "q\n"},
                         main={"proofs/mo-8.lean": "q\n"}, pr={"changed_files": None}, later={"changed_files": 2})
        self.assert_left("it holds 2 files")

    def test_never_by_the_title_alone(self):
        for kw in ({"mode": "new"}, {"mode": ""}, {"verdict": "rejected"}, {"verdict": "fault"}):
            with self.subTest(**kw):
                self.run_verdict("[batch] mo-9", **kw)
                self.assert_left()

    def test_ours_are_never_submissions(self):
        for title in ("[infra] faster merger", "[Infra] [batch] x", "[site] 1 files (claim c1)"):
            with self.subTest(title=title):
                self.run_verdict(title)
                self.assertRegex(self.out, r"skip: infra|title starts with \[site\]")
                self.assertEqual((self.merges, self.credits), ([], []), self.out)

    def test_branch_of_this_repository(self):
        self.run_verdict("[batch] mo-9", head_repo={"full_name": "Example/Test"})
        self.assert_left("a branch of this repository")
        self.run_verdict("[batch] mo-9", head_repo=None)   # a fork deleted since: still a submission, as under any title
        self.assertEqual((len(self.merges), len(self.credits)), (1, 1), self.out)

    def test_moved_or_closed_meanwhile(self):
        self.run_verdict("[batch] mo-9", later={"head": {"sha": "1" * 40, "repo": {"full_name": "alice/test"}}})
        self.assertIn("skip: stale (head moved)", self.out)
        self.assertEqual((self.merges, self.credits, self.rc), ([], [], 0), self.out)
        self.run_verdict("[batch] mo-9", later={"state": "closed"})
        self.assertEqual((self.merges, self.credits), ([], []), self.out)
        self.run_verdict("[batch] mo-9", later={"title": "[infra] x"})
        self.assert_left("renamed")

    def test_live_read_that_fails_is_retried(self):
        self.run_verdict("[batch] mo-9", later={"changed_files": None})
        self.assertEqual((self.merges, self.credits, self.rc), ([], [], 1), self.out)
        self.assertNotIn(SKIP, self.out)

    def test_rest_list(self):
        def rest(head):
            return [{"filename": "proofs/mo-9.lean", "status": "added", "contents_url": f"https://api/x?ref={head}"}]
        self.run_verdict("[batch] mo-9", rest=rest)
        self.assertEqual((len(self.merges), len(self.credits)), (1, 1), self.out)
        self.run_verdict("[batch] mo-9", rest=lambda h: [{**rest(h)[0], "contents_url": "https://api/x?ref=" + "2" * 40}])
        self.assertIn("file list read through the REST API for another head", self.out)
        self.assertEqual((self.merges, self.credits, self.rc), ([], [], 1), self.out)

    def test_flagged_statement_held(self):
        self.run_verdict("mo-9", flagged=("mo-9",))
        plain = self.merges, self.credits, self.rc, (self.slot / "order_hold.flag").exists()
        self.run_verdict("[batch] mo-9", flagged=("mo-9",))
        self.assertEqual((self.merges, self.credits, self.rc, (self.slot / "order_hold.flag").exists()), plain, self.out)
        self.assertEqual(plain, ([], [], 0, True), self.out)

    def test_shorter_than_mains_copy(self):
        # (filed before main's copy, GitHub's list says "added": tests/test_added_replace.py)
        for old, mode in ("theorem t : True := by\n  exact " + "a" * 5000 + "\n", ["mode=replace"]), ("q\n", []):   # (not shorter: refused as before)
            self.run_verdict("[batch] mo-9", main={"proofs/mo-9.lean": old,
                                                  "tools/prooflen.py": (REPO / "tools/prooflen.py").read_text()},
                             rest=lambda h: [{"filename": "proofs/mo-9.lean", "status": "added", "contents_url": f"https://api/x?ref={h}"}])
            self.assertEqual([m.split("|")[2] for m in self.merges], mode, self.out)

    def test_already_on_main(self):
        gm = (2, "already on main (proofs/mo-9.lean)")
        for title in ("mo-9", "[batch] mo-9"):
            with self.subTest(title=title):
                self.run_verdict(title, gm=gm)
                self.assertEqual((len(self.merges), self.credits), (1, []), self.out)

    def test_landed_by_the_batch_job_meanwhile(self):
        gm = (2, "already on main (proofs/mo-9.lean)")
        self.run_verdict("[batch] mo-9", gm=gm, after="[batch] 1 files from @alice (#7)\n\nproofs/mo-9.lean",
                         rest=lambda h: [{"filename": "proofs/mo-9.lean", "status": "added", "contents_url": f"https://api/x?ref={h}"}],
                         env={"HEAD_GRAPH_DEPTH": "50"})
        self.assertEqual(self.credits, [], self.out)      # its credit is the batch job's, under "<pull request>#<file>"
        self.assertNotIn("/comments", self.gh)
        self.assertEqual(self.rc, 0, self.out)

    def test_own_landing_of_a_lost_push_is_credited(self):
        gm = (2, "already on main (proofs/mo-9.lean)")
        rest = lambda h: [{"filename": "proofs/mo-9.lean", "status": "added", "contents_url": f"https://api/x?ref={h}"}]
        self.run_verdict("[batch] mo-9", gm=gm, after="proofs/mo-9.lean (#7)", rest=rest, env={"HEAD_GRAPH_DEPTH": "50"})
        self.assertEqual(len(self.credits), 1, self.out)
        self.assertEqual(self.credits[0]["merge"], self.landed)

    def test_never_through_the_merge_api(self):
        self.run_verdict("mo-9", gm=(1, "push failed"))
        self.assertIn("-X PUT repos/example/test/pulls/7/merge", self.gh)
        self.run_verdict("[batch] mo-9", gm=(1, "push failed"))
        self.assertNotIn("/merge", self.gh)
        self.assertEqual((self.credits, self.rc), ([], 1), self.out)


if __name__ == "__main__":
    unittest.main()
