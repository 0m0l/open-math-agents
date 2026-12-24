"""tools/credit_retries.py `drain`: the real command line, credit.sh, credit_batch.py and ledger_entry.py, with a fake
gh (GraphQL and REST over a table of pull requests) and a fake curl (the site and the token endpoint)."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

TOOLS = Path(__file__).resolve().parents[1] / "tools"
FAKE_GH = r'''#!/usr/bin/env python3
import json, os, re, sys
W = os.environ["WORLD"]; w = json.load(open(W + "/world.json")); a = sys.argv[1:]
def log(x): open(W + "/gh.log", "a").write(x + "\n")
if a[1] == "rate_limit":
    print(json.dumps({"resources": {"core": {"remaining": w.get("core", 9000)}, "graphql": {"remaining": w.get("graphql", 9000)}}})); sys.exit()
if a[1] == "graphql":
    q = json.load(sys.stdin); query, v = q["query"], q["variables"]; log("graphql")
    if w.get("graphql_down"): print('{"message":"slow down"}'); sys.exit(1)
    if w.get("lose_hold"): os.unlink(w["lose_hold"])
    out, errors = {"nameWithOwner": "o/r"}, []
    for n in re.findall(r"p(\d+):pullRequest", query):
        p = w["prs"].get(n)
        if p is None: out["p" + n] = None; errors.append({"type": "NOT_FOUND"}); continue
        out["p" + n] = {"number": int(n), "merged": p["merged"], "mergedAt": "2026-12-20T00:00:00Z", "createdAt": "2026-12-19T00:00:00Z",
            "baseRefName": p["base"], "headRefOid": p["head"], "url": "https://github.com/o/r/pull/" + n, "body": p["body"],
            "mergeCommit": {"oid": p["merge"], "message": p["message"], "parents": {"totalCount": 2, "nodes": [{"oid": "0" * 40}, {"oid": p["head"]}]}},
            "author": {"__typename": p["type"], "login": p["login"]}, "changedFiles": len(p["files"]),
            "files": {"totalCount": len(p["files"]), "nodes": [{"path": f[0], "changeType": f[1].upper()} for f in p["files"]]}}
    for k, e in v.items():
        if re.fullmatch(r"e\d+", k):
            p = next(p for p in w["prs"].values() if p["merge"] == e.split(":")[0])
            out["s" + k[1:]] = {"oid": p["blob"], "text": p["text"], "isBinary": False, "isTruncated": p.get("truncated", False)}
    print(json.dumps({"data": {"rateLimit": {"cost": 1, "remaining": w.get("graphql", 9000)}, "repository": out}, **({"errors": errors} if errors else {})}))
    sys.exit(1 if errors else 0)
path = a[1]; log("rest " + path)
if m := re.fullmatch(r"repos/o/r/pulls/(\d+)", path):
    p = w["prs"][m[1]]
    print(json.dumps({"number": int(m[1]), "merged": p["merged"], "merged_at": "2026-12-20T00:00:00Z", "created_at": "2026-12-19T00:00:00Z",
        "base": {"ref": p["base"]}, "head": {"sha": p["head"]}, "merge_commit_sha": p["merge"], "user": {"login": p["login"]}, "body": p["body"],
        "html_url": "https://github.com/o/r/pull/" + m[1], "changed_files": len(p["files"])}))
elif m := re.fullmatch(r"repos/o/r/pulls/(\d+)/files", path):
    print(json.dumps([{"filename": f[0], "status": f[1]} for f in w["prs"][m[1]]["files"]]))
elif m := re.fullmatch(r"repos/o/r/commits/(\w+)", path):
    p = next(p for p in w["prs"].values() if p["merge"] == m[1])
    lines = p["text"].split("\n")[:-1]
    print(json.dumps({"commit": {"message": p["message"]}, "parents": [{"sha": "0" * 40}, {"sha": p["head"]}],
        "files": [{"filename": f[0], "status": f[1], "sha": p["blob"], "patch": f"@@ -0,0 +1,{len(lines)} @@\n" + "\n".join("+" + l for l in lines)} for f in p["files"]]}))
elif "/compare/" in path: print("behind")
else: sys.exit(1)
'''
FAKE_CURL = r'''#!/usr/bin/env python3
import fcntl, json, os, sys, time
W = os.environ["WORLD"]; w = json.load(open(W + "/world.json")); url = next(a for a in sys.argv if a.startswith("http"))
if "token.test" in url: print(json.dumps({"value": "tok-%d" % time.time_ns()})); sys.exit()
b = json.load(sys.stdin); t0 = time.time(); time.sleep(w.get("site_seconds", 0))
if "new_hold" in w: open(W + "/base/.github/merger-credit-hold", "w").write(w["new_hold"])
with open(W + "/site.lock", "w") as lock:
    fcntl.flock(lock, fcntl.LOCK_EX)
    state = W + "/registered"; reg = set(open(state).read().split()) if os.path.exists(state) else set()
    rows = []
    for i, it in enumerate(b["items"]):
        n = str(it["pr"]); path = it["files"][0]["filename"]; name = path[:-5].split("/")[1]; code = w.get("answers", {}).get(n)
        target = name.rsplit(".R", 1)[0] if path.startswith("reductions/") else name
        need = target.rsplit(".H", 1)[0] if ".H" in target[-3:] else None
        if code: rows.append({"index": i, "status": code[0], "body": {"error": code[1]}})
        elif need and need not in reg: rows.append({"index": i, "status": 503, "body": {"error": "step_not_registered_yet"}})
        else: rows.append({"index": i, "status": 200, "body": {"ok": True}})
    # (what this request registers is seen by the next one only, like the site's preparation)
    reg |= {it["files"][0]["filename"][:-5].split("/")[1] for i, it in enumerate(b["items"])
            if it["files"][0]["filename"].startswith("reductions/") and rows[i]["body"].get("ok")}
    open(state, "w").write("\n".join(reg))
    open(W + "/site.log", "a").write(json.dumps({"url": url, "oidc": b["oidc"], "items": b["items"], "t": [t0, time.time()]}) + "\n")
print(json.dumps({"results": rows}) if w.get("http", 200) == 200 else '{"error":"busy"}'); print(w.get("http", 200), end="")
'''


def pull(n, path=None, **over):
    text = over.pop("text", f"theorem t{n} : True := by\n  trivial -- é\n")
    data = text.encode()
    return {"merged": True, "base": "main", "head": f"{n:040x}", "merge": f"{n:039x}f", "type": "User", "login": f"user{n % 7}",
            "body": f"Agent: a{n}\r\nModel: m\r\n", "message": f"Title (#{n})\n\nbody", "text": text,
            "blob": hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest(),
            "files": [[path or f"proofs/P{n}.lean", "added"]], **over}


# Runs credit_retries.py and writes down every change of the environment, with the number of threads alive then.
WATCH = r'''
import os, runpy, sys, threading
log = open(os.environ["WORLD"] + "/env_changes.log", "a", buffering=1)
def hook(event, args):
    if event in ("os.putenv", "os.unsetenv"):
        log.write(f"{event} {os.fsdecode(args[0])} {threading.active_count()}\n")
sys.addaudithook(hook)
sys.argv = sys.argv[1:]
runpy.run_path(sys.argv[0], run_name="__main__")
'''


class Drain(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.tools = self.root / "base/tools"
        self.tools.mkdir(parents=True)
        for name in ("credit_retries.py", "credit.sh", "credit_batch.py", "ledger_entry.py", "prooflen.py"):
            shutil.copy(TOOLS / name, self.tools)
        flags = self.root / "base/.github"
        flags.mkdir()
        self.control, self.hold = flags / "merger-credit-retries", flags / "merger-credit-hold"
        self.control.write_text("drain 600 4102444800\n")
        self.hold.write_text("999999\n")
        fakes = self.root / "bin"
        fakes.mkdir()
        for name, text in (("gh", FAKE_GH), ("curl", FAKE_CURL)):
            (fakes / name).write_text(text)
            (fakes / name).chmod(0o755)
        self.inbox, self.ledger = self.root / "credit_retry.txt", self.root / "ledger.jsonl"
        self.env = {**os.environ, "PATH": f"{fakes}:{os.environ['PATH']}", "WORLD": str(self.root), "REPO": "o/r",
                    "CREDIT_RETRY_FILE": str(self.inbox), "LEDGER_FILE": str(self.ledger), "OMA_CREDIT_BATCH": "1", "OMA_SITE": "",
                    "ACTIONS_ID_TOKEN_REQUEST_URL": "https://token.test/?a=1", "ACTIONS_ID_TOKEN_REQUEST_TOKEN": "x"}
        for name in ("CREDIT_BATCH_OIDC", "SITE_OIDC", "GITHUB_WORKSPACE"):
            self.env.pop(name, None)

    def go(self, prs, records=None, **world):
        (self.root / "world.json").write_text(json.dumps({"prs": {str(n): p for n, p in prs.items()}, **world}))
        self.inbox.write_text("".join(f"{r}\n" for r in (records or prs)))
        subprocess.run([sys.executable, "-I", str(self.tools / "credit_retries.py"), "retry"], env=self.env, cwd=self.root,
                       check=True, timeout=120)

    def left(self):
        out = subprocess.check_output([sys.executable, "-I", str(self.tools / "credit_retries.py"), "snapshot"], env=self.env, text=True)
        return sorted(out.splitlines(), key=lambda r: int(r.split()[0]))

    def lines(self, name):
        path = self.root / name
        return path.read_text().splitlines() if path.exists() else []

    def calls(self):
        return [json.loads(line) for line in self.lines("site.log")]

    def sent(self):
        return [item["pr"] for call in self.calls() for item in call["items"]]

    def out(self):
        return "\n".join(self.lines("merger_out.txt"))

    def test_hundreds_in_one_pass_with_few_github_calls_and_fresh_tokens(self):
        self.go({n: pull(n) for n in range(1, 601)}, site_seconds=1.5)
        self.assertEqual(self.left(), [])
        self.assertEqual(sorted(self.sent()), list(range(1, 601)))
        calls = self.calls()
        self.assertTrue(all(len(c["items"]) <= 30 and c["url"] == "https://lefttosolve.com/api/verdict/batch" for c in calls))
        self.assertEqual(len({c["oidc"] for c in calls}), len(calls))
        self.assertEqual(self.lines("gh.log"), ["graphql"] * 40)  # 2 queries for 30 credits, no REST read
        level = peak = 0
        for _, d in sorted((t, d) for c in calls for t, d in zip(c["t"], (1, -1))):
            level += d
            peak = max(peak, level)
        self.assertLessEqual(peak, 4)
        self.assertGreater(peak, 1)
        self.assertEqual(sorted(json.loads(l)["pr"] for l in self.lines("ledger.jsonl")), list(range(1, 601)))
        journal = self.lines("credit_attempts.log")
        self.assertLess(journal.index("try 5"), journal.index("done 5"))

    def test_the_environment_never_changes_while_requests_are_starting(self):
        # A change while another thread starts curl can make that start fail (EFAULT): the chunk is then unconfirmed and
        # the pass ends with most of the list still owed.
        prs = {n: pull(n) for n in range(1, 91)}
        (self.root / "world.json").write_text(json.dumps({"prs": {str(n): p for n, p in prs.items()}}))
        self.inbox.write_text("".join(f"{n}\n" for n in prs))
        subprocess.run([sys.executable, "-I", "-c", WATCH, str(self.tools / "credit_retries.py"), "retry"], env=self.env,
                       cwd=self.root, check=True, timeout=120)
        changes = [line.split() for line in self.lines("env_changes.log")]
        self.assertIn(["os.putenv", "LEDGER_SOURCE", "1"], changes)
        self.assertEqual([change for change in changes if change[2] != "1"], [])
        self.assertEqual(self.left(), [])
        self.assertEqual(len(self.lines("ledger.jsonl")), 90)

    def test_payload_and_ledger_line_are_the_ones_of_credit_sh(self):
        prs = {1: pull(1), 2: pull(2, "reductions/X.R1.lean", text="def H1 : Prop := True\ndef H2 : Prop := True\n"),
               3: pull(3, "statements/S.lean"), 4: pull(4, files=[["proofs/M.lean", "modified"]]),
               5: pull(5, text="theorem OMA.disproof : True := trivial\n", body=""), 6: pull(6)}
        self.env["GITHUB_WORKSPACE"] = str(self.root)
        (self.root / "done").mkdir()
        (self.root / "done" / f"asreplace.6.{6:040x}").touch()
        self.go(prs)
        drained = {i["pr"]: i for c in self.calls() for i in c["items"]}
        ledger = {json.loads(l)["pr"]: json.loads(l) for l in self.lines("ledger.jsonl")}
        self.assertEqual((len(drained), len(ledger)), (6, 6))
        self.assertNotIn("source", drained[6])
        self.assertIn("source", drained[1])
        for n in prs:
            work = self.root / f"w{n}"
            work.mkdir()
            self.ledger.write_text("")
            # credit.sh leaves the file of a statement or replacement to a raw read: given here as its checkout's copy
            (work / "base" / prs[n]["files"][0][0]).parent.mkdir(parents=True)
            (work / "base" / prs[n]["files"][0][0]).write_text(prs[n]["text"])
            subprocess.run(["bash", str(self.tools / "credit.sh"), str(n)], cwd=work, check=True, stdout=subprocess.DEVNULL,
                           stderr=subprocess.DEVNULL, env={**self.env, "CREDIT_PREPARE": str(work / "item.json"), "CREDIT_RETRY_FILE": "/dev/null"})
            item = json.loads((work / "item.json").read_text())
            item.pop("oidc")
            self.assertEqual(drained[n], item, n)
            self.assertEqual(ledger[n], json.loads(self.ledger.read_text()), n)

    def test_refuses_to_run_without_the_hold_list_and_skips_held_numbers(self):
        prs = {n: pull(n) for n in range(1, 41)}
        for content in (None, "", "\n", "12\nx\n"):
            with self.subTest(content=content):
                self.hold.unlink(missing_ok=True)
                if content is not None:
                    self.hold.write_text(content)
                self.go(prs)
                self.assertEqual((self.sent(), len(self.left()), self.lines("gh.log")), ([], 40, []))
                self.assertIn("refused to run", self.out())
        self.hold.write_text("7\n30")  # an unfinished last line counts too
        receipt = f"30 {30:040x} {30:039x}f"
        self.go(prs, [n for n in prs if n != 30] + [receipt])
        self.assertEqual(self.left(), ["7", receipt])
        self.assertFalse({7, 30} & set(self.sent()))

    def test_hold_list_lost_during_the_pass_ends_it(self):
        self.go({n: pull(n) for n in range(1, 41)}, lose_hold=str(self.hold))
        self.assertEqual((self.sent(), len(self.left())), ([], 40))

    def test_parents_are_answered_before_children_are_sent(self):
        prs = {1: pull(1, "reductions/A.R1.lean"), 2: pull(2, "proofs/A.R1.H1.lean"), 3: pull(3, "reductions/A.R1.H2.R1.lean"),
               4: pull(4, "proofs/A.R1.H2.R1.H1.lean"), 5: pull(5), 6: pull(6, "proofs/B.R9.H1.lean")}
        self.go(prs)
        self.assertEqual(self.left(), ["6"])  # its reduction is not credited: owed, asked once
        self.assertEqual([[i["pr"] for i in c["items"]] for c in self.calls()], [[1, 5, 6], [2, 3], [4]])

    def test_children_of_an_owed_parent_are_not_sent(self):
        self.go({1: pull(1, "reductions/A.R1.lean"), 2: pull(2, "proofs/A.R1.H1.lean"), 3: pull(3), 4: pull(4)},
                answers={"1": [503, "github_unavailable"]})
        self.assertEqual((sorted(self.sent()), self.left()), ([1, 3, 4], ["1", "2"]))

    def test_steps_waiting_for_their_reduction_do_not_end_the_pass(self):
        prs = {n: pull(n, f"proofs/Z{n}.R1.H1.lean") for n in range(1, 121)}
        prs.update({n: pull(n) for n in range(121, 241)})
        self.go(prs)
        self.assertEqual(self.left(), [str(n) for n in range(1, 121)])
        self.assertIn("step_not_registered_yet=120", self.out())

    def test_stops_when_over_half_of_a_chunk_is_not_confirmed_and_drops_nothing(self):
        prs = {n: pull(n) for n in range(1, 301)}
        self.go(prs, answers={str(n): [400, "bad_request"] for n in prs})
        self.assertEqual((len(self.sent()), len(self.left())), (30, 300))
        self.assertIn("over half of a chunk not confirmed", self.out())

    def test_stops_at_once_on_a_site_error(self):
        prs = {n: pull(n) for n in range(1, 301)}
        for world, reason in (({"http": 429}, "503 batch_unconfirmed"), ({"http": 503}, "503 batch_unconfirmed"),
                              ({"answers": {"4": [503, "desk_unavailable"]}}, "503 desk_unavailable"),
                              ({"answers": {"4": [429, "slow_down"]}}, "429 slow_down")):
            with self.subTest(world=world):
                for name in ("site.log", "credit_attempts.log", "merger_out.txt", "credit_drain_asked.txt"):
                    (self.root / name).unlink(missing_ok=True)
                self.go(prs, **world)
                self.assertEqual(len(self.sent()), 30)
                self.assertEqual(len(self.left()), 300 if "http" in world else 271)
                self.assertIn(reason, self.out())

    def test_low_github_budget_or_graphql_error_sends_nothing(self):
        for world in ({"core": 2999}, {"graphql": 2999}, {"graphql_down": True}):
            with self.subTest(world=world):
                self.go({n: pull(n) for n in range(1, 41)}, **world)
                self.assertEqual((self.sent(), len(self.left())), ([], 40))

    def test_final_refusals_are_named_and_liftable_ones_stay_owed(self):
        self.go({n: pull(n) for n in range(1, 31)},
                answers={"3": [409, "bad_reduction"], "4": [409, "too_many_reductions"], "5": [409, "unknown_problem"]})
        self.assertEqual(self.left(), ["4", "5"])
        self.assertRegex(self.out(), r'refused #3 \(final\): \{"error":"bad_reduction"\}')
        self.assertRegex(self.out(), r'refused #4 \(still owed\): .*too_many_reductions')
        self.assertRegex(self.out(), r'refused #5 \(still owed\): .*unknown_problem')

    def test_unusual_pull_requests_take_the_serial_way(self):
        prs = {n: pull(n) for n in range(1, 31)}
        prs[2]["type"] = "Bot"
        prs[3]["truncated"] = True
        prs[4]["blob"] = "1" * 40
        prs[5]["message"] = "Other title (#77)"   # another pull request's merge: credit.sh's final answer
        prs[6]["merged"] = False
        prs[7]["files"].append(["proofs/Q.lean", "added"])
        prs[8]["type"] = "Bot"
        self.go(prs, [*prs, 31], answers={"8": [409, "unknown_problem"]})  # 31: not a pull request
        self.assertEqual(self.left(), ["6", "8", "31"])
        self.assertFalse({5, 6, 31} & set(self.sent()))
        rest = {line.split("/")[4] for line in self.lines("gh.log") if "/pulls/" in line}
        self.assertEqual(rest, {"2", "3", "4", "5", "7", "8", "31"})
        self.assertRegex(self.out(), r"refused #5 \(final\): #5: not credited: merge commit")
        self.assertRegex(self.out(), r"refused #8 \(still owed\)")

    def test_ascending_numbers_whatever_the_tries_and_each_asked_once_a_round(self):
        prs = {n: pull(n) for n in range(1, 101)}
        for n in range(1, 21):
            prs[n]["files"] = [[f"proofs/Z{n}.R1.H1.lean", "added"]]   # always waiting for their reduction
        self.control.write_text("drain 40 4102444800\n")
        (self.root / "credit_tries.txt").write_text("".join(f"9 {n}\n" for n in range(1, 61)))
        self.hold.write_text("".join(f"{n}\n" for n in range(1, 101) if n not in (50, 70)))
        self.go(prs, list(reversed(prs)))
        self.hold.write_text("60\n")   # the hold list shrinks: the lower numbers come first
        self.go(prs, list(reversed(prs)))
        self.go(prs, list(reversed(prs)))
        self.assertEqual(self.sent(), [50, 70, *(n for n in range(1, 84) if n not in (50, 60, 70))])
        # a new runner gets the list and the tries only: the round goes on where it was
        env = {**self.env}
        saved = subprocess.check_output([sys.executable, "-I", str(self.tools / "credit_retries.py"), "snapshot", str(self.root / "tries")], env=env, text=True)
        for name in ("credit_attempts.log", "credit_drain_asked.txt", "site.log"):
            (self.root / name).unlink()
        (self.root / "tries").replace(self.root / "credit_tries.txt")
        self.assertEqual(len(saved.split()), 38)
        self.go(prs, saved.split())
        self.go(prs, saved.split())   # all asked: the next round starts from the lowest
        self.assertEqual(self.sent(), [*range(84, 101), *range(1, 21)])

    def test_a_number_the_site_cannot_answer_does_not_hold_up_the_list(self):
        prs = {n: pull(n) for n in range(1, 61)}
        for _ in range(4):
            self.go(prs, answers={"2": [503, "desk_unavailable"]})
        self.assertEqual((self.left(), self.sent().count(2)), (["2"], 4))

    def test_exact_receipts_need_their_own_merge(self):
        good, bad = f"1 {1:040x} {1:039x}f", f"2 {2:040x} {'e' * 40}"
        self.go({n: pull(n) for n in range(1, 5)}, [good, bad, 3, 4])
        self.assertEqual((sorted(self.sent()), self.left()), ([1, 3, 4], [bad]))

    def test_hold_list_is_read_again_before_the_serial_way(self):
        prs = {n: pull(n) for n in range(1, 11)}
        prs[2]["type"] = prs[3]["type"] = "Bot"
        for new, left in (("2\n", ["2"]), ("", ["2", "3"])):
            with self.subTest(new=new):
                for name in ("gh.log", "site.log", "credit_attempts.log", "credit_drain_asked.txt"):
                    (self.root / name).unlink(missing_ok=True)
                self.hold.write_text("999999\n")
                self.go(prs, new_hold=new)
                self.assertEqual(self.left(), left)
                self.assertFalse({int(n) for n in left} & set(self.sent()))
                self.assertFalse([line for line in self.lines("gh.log") for n in left if f"/pulls/{n}" in line])

    def test_a_drain_line_that_is_not_live_sends_nothing_without_the_hold_list(self):
        prs = {n: pull(n) for n in range(1, 41)}
        for control, low, batch in (("drain 600 1000000000\n", False, "1"), ("drain 600 4102444800\n", True, "1"),
                                    ("drain x\n", False, "1"), ("drain 600 4102444800\n", False, "0")):
            for content in (None, ""):
                with self.subTest(control=control, low=low, batch=batch, content=content):
                    self.control.write_text(control)
                    self.env["OMA_CREDIT_BATCH"] = batch
                    (self.root / "budget_low").touch() if low else (self.root / "budget_low").unlink(missing_ok=True)
                    self.hold.unlink(missing_ok=True)
                    if content is not None:
                        self.hold.write_text(content)
                    self.go(prs)
                    self.assertEqual((self.sent(), len(self.left()), self.lines("gh.log")), ([], 40, []))
                    self.assertIn("refused to run", self.out())

    def test_a_small_first_setting(self):
        self.control.write_text("drain 60 4102444800\n")
        self.go({n: pull(n) for n in range(1, 101)})
        self.assertEqual(sorted(self.sent()), list(range(1, 61)))
        self.assertEqual(self.left(), [str(n) for n in range(61, 101)])

    def test_expired_control_keeps_the_ordinary_pass(self):
        self.env["OMA_SITE"] = "https://site.test"
        self.control.write_text("drain 600 1000000000\n")
        self.go({n: pull(n) for n in range(1, 101)})
        self.assertEqual(len(self.sent()), 30)

    def test_the_ordinary_pass_credits_a_replacement_as_one(self):
        self.env.update(OMA_SITE="https://site.test", GITHUB_WORKSPACE=str(self.root))
        (self.root / "done").mkdir()
        (self.root / "done" / f"asreplace.2.{2:040x}").touch()
        self.control.write_text("batch 60 4102444800\n")
        self.go({1: pull(1), 2: pull(2), 3: pull(3)})
        self.assertIn("graphql", self.lines("gh.log"))
        self.assertEqual({i["pr"]: i["files"][0]["status"] for c in self.calls() for i in c["items"]},
                         {1: "added", 2: "modified", 3: "added"})


if __name__ == "__main__":
    unittest.main()
