"""Offline batch transport, retry journal and shell integration tests (curl/gh are stubs)."""
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
def module(name):
    spec = importlib.util.spec_from_file_location(name, ROOT / f"tools/{name}.py")
    loaded = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(loaded)
    return loaded
batch = module("credit_batch")
retry = module("credit_retries")

def capped(run):
    """r10: credit_retries.child_run goes through run_capped(command, seconds, **options) (a session of its own, killed
    whole): the mocks written for subprocess.run(command, timeout=seconds, **options) see the same call."""
    return lambda command, seconds, **options: run(command, timeout=seconds, **options)


class Transport(unittest.TestCase):
    def test_10400_rows_chunked_30_and_correlated_by_index(self):
        sizes = []
        def send(items):
            sizes.append(len(items))
            self.assertTrue(all("oidc" not in item for item in items))
            return {"results": [{"index": i, "status": 200, "body": {"ok": True}}
                                for i in reversed(range(len(items)))]}
        results = batch.submit([{"id": str(i), "item": {"pr": i, "oidc": "discard"}} for i in range(10400)], send)
        self.assertEqual(sizes, [30] * 346 + [20])
        self.assertEqual([r["id"] for r in results], list(map(str, range(10400))))
        self.assertTrue(all(r["state"] == "ok" for r in results))

    def test_partial_malformed_and_envelope_answers_never_confirm(self):
        entries = [{"id": str(i), "item": {"pr": i}} for i in range(3)]
        rows = [{"index": 0, "status": 200, "body": {"ok": True}},
                {"index": 2, "status": 409, "body": {"error": "unknown_problem"}}]
        self.assertEqual([r["state"] for r in batch.submit(entries, lambda _: {"results": rows})], ["ok", "owed", "refused"])
        for response in ({"error": "bad_request"}, {"ok": True}, {"results": rows + [rows[0]]},
                         {"results": [{"index": -1}]}, {"results": [{"index": True}]}):
            self.assertTrue(all(r["state"] == "owed" for r in batch.submit(entries, lambda _: response)))
        for status, body in [(401, {"error": "bad_request"}), (503, {"ok": True}),
                             (409, {"error": "step_not_registered_yet"}), (429, {"error": "bad_request"})]:
            self.assertEqual(batch.state(status, body), "owed")

    def test_lost_response_is_safe_to_replay(self):
        entries = [{"id": "a", "item": {"pr": 1}}]
        with mock.patch.object(batch, "token", return_value="test"), mock.patch.object(batch.subprocess, "run", side_effect=OSError()):
            self.assertEqual(batch.submit(entries)[0]["state"], "owed")
        self.assertEqual(batch.submit(entries, lambda _: {"results": [{"index": 0, "status": 200, "body": {"ok": True}}]})[0]["state"], "ok")

    def test_disabled_batch_falls_back_to_singles_but_ambiguous_failures_do_not(self):
        entries = [{"id": str(i), "item": {"pr": i}} for i in range(31)]
        send = mock.Mock(return_value={"error": "batch_disabled"})
        single = mock.Mock(return_value=(200, {"ok": True}))
        results = batch.submit(entries, send, single)
        self.assertEqual(send.call_count, 1)
        self.assertEqual(single.call_count, 31)
        self.assertTrue(all(r["state"] == "ok" for r in results))
        for response in ({"error": "desk_unavailable"}, {}, {"error": "batch_disabled", "results": []}):
            single.reset_mock()
            results = batch.submit(entries, lambda _: response, single)
            single.assert_not_called()
            self.assertTrue(all(r["state"] == "owed" for r in results))
        single.side_effect = [(200, {"ok": True}), OSError(), (409, {"error": "unknown_problem"})]
        self.assertEqual([r["state"] for r in batch.submit(entries[:3], send, single)], ["ok", "owed", "refused"])

    def test_singles_stream_one_by_one_and_nothing_starts_past_the_deadline(self):
        # Round 1: with the server's switch off, each single's answer is yielded as soon as it comes (so the caller can
        # settle it), and no HTTP call starts unless it can end before DEADLINE: those items are yielded owed (unsent).
        entries = [{"id": str(i), "item": {"pr": i}} for i in range(40)]
        clock = [0.0]
        calls = []

        def single(item):
            calls.append(("single", item["pr"], clock[0]))
            clock[0] += 5
            return 200, {"ok": True}

        def send(items):
            calls.append(("batch", len(items), clock[0]))
            return {"error": "batch_disabled"}
        memo = {}
        with mock.patch.object(batch.time, "monotonic", side_effect=lambda: clock[0]), mock.patch.object(batch, "DEADLINE", 60):
            seen = []
            for answer in batch.iter_submit(entries, send, single, memo=memo):
                seen.append((answer["id"], answer["state"], answer.get("single"), len(calls)))
        self.assertEqual(memo, {"disabled": True})
        sent = [c for c in calls if c[0] == "single"]
        self.assertEqual(len(sent), 9)                       # 0, 5, ..., 40: each ends (+20 s at most) by 60
        self.assertTrue(all(at + batch.SINGLE_SECONDS <= 60 for _, _, at in sent))
        self.assertEqual([s[1] for s in seen[:9]], ["ok"] * 9)
        self.assertEqual([s[3] for s in seen[:9]], list(range(2, 11)))   # yielded right after its own call
        self.assertTrue(all(s[1] == "owed" for s in seen[9:]))
        self.assertTrue(all(s[2] is True for s in seen[:9]))   # sent alone: settle at once
        self.assertEqual(seen[-1][0], "39")
        # a batch call is not started when less than BATCH_MIN_SECONDS is left; no deadline: as before
        calls.clear()
        with mock.patch.object(batch.time, "monotonic", return_value=55.0), mock.patch.object(batch, "DEADLINE", 60):
            self.assertTrue(all(r["state"] == "owed" and r["body"] == {"error": "batch_unsent"}
                                for r in batch.submit(entries, send, single)))
        self.assertEqual(calls, [])
        self.assertEqual(batch.seconds_left(90), 90)

    def test_disabled_http_body_is_kept_and_single_fallback_carries_auth_and_status(self):
        with mock.patch.object(batch, "token", return_value="trusted"), mock.patch.object(batch.subprocess, "run") as curl:
            curl.return_value.stdout = b'{"error":"batch_disabled"}\n503'
            self.assertEqual(batch.post([{"pr": 1}]), {"error": "batch_disabled"})
            self.assertNotIn("-fsS", curl.call_args.args[0])
            curl.return_value.stdout = b'{"results":[{"index":0,"status":200,"body":{"ok":true}}]}\n500'
            self.assertEqual(batch.submit([{"id": "1", "item": {"pr": 1}}])[0]["state"], "owed")
            curl.return_value.stdout = b'{"error":"unknown_problem"}\n409'
            self.assertEqual(batch.post_single({"pr": 1, "oidc": "untrusted"}), (409, {"error": "unknown_problem"}))
            self.assertEqual(json.loads(curl.call_args.kwargs["input"]), {"pr": 1, "oidc": "trusted"})

    def test_disabled_fallback_keeps_child_first_retry_until_parent_is_registered(self):
        for error in ("unknown_step", "unknown_target"):
            with self.subTest(error=error), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                inbox = root / "credit_retry.txt"
                inbox.write_text("1\n2\n")
                # The parent has failed before, so attempt-count ordering sends its child first.
                (root / "credit_tries.txt").write_text("1 1\n")
                registered = False
                passes, singles = [], []

                def run(args, **kw):
                    nonlocal registered
                    if args[0] == "curl":
                        if any(str(arg).endswith("/api/verdict/batch") for arg in args):
                            reply = b'{"error":"batch_disabled"}\n503'
                        else:
                            pr = json.loads(kw["input"])["pr"]
                            singles.append(pr)
                            if pr == 1:
                                registered = True
                            reply = (b'{"ok":true}\n200' if registered else
                                     json.dumps({"error": error}).encode() + b"\n409")
                        return subprocess.CompletedProcess(args, 0, stdout=reply)
                    if args[2] == "--batch":
                        with mock.patch.object(batch.sys, "argv", ["credit_batch.py", "send", str(args[3]), str(args[4])]):
                            self.assertEqual(batch.main(), 0)
                        passes.append([json.loads(line) for line in Path(args[4]).read_text().splitlines()])
                    else:
                        Path(kw["env"]["CREDIT_PREPARE"]).write_text(json.dumps({"pr": int(args[2])}))
                    return subprocess.CompletedProcess(args, 0, stdout=b'{"prepared":true}')

                with mock.patch.dict(os.environ, {"OMA_CREDIT_BATCH": "1", "CREDIT_RETRY_FILE": str(inbox)}), \
                        mock.patch.object(retry.subprocess, "run", side_effect=run), \
                    mock.patch.object(retry, "run_capped", side_effect=capped(run)), \
                        mock.patch.object(batch, "token", return_value="fixture-token"):
                    waiting = retry.pending(root)
                    self.assertEqual(list(waiting), [b"2", b"1"])
                    retry.retry(root, waiting)
                    self.assertEqual([row["state"] for row in passes[0]], ["owed", "ok"])
                    self.assertEqual((passes[0][0]["status"], passes[0][0]["body"]), (409, {"error": error}))
                    self.assertEqual(list(retry.pending(root)), [b"2"])
                    self.assertEqual((root / "credit_attempts.log").read_bytes(), b"try 2\ntry 1\ndone 1\n")
                    retry.retry(root, retry.pending(root))
                    self.assertEqual([row["state"] for row in passes[1]], ["ok"])
                    self.assertEqual(retry.pending(root), {})
                self.assertEqual(singles, [2, 1, 2])
                self.assertTrue((root / "credit_attempts.log").read_bytes().endswith(b"try 2\ndone 2\n"))

    def test_send_remembers_disabled_across_chunks_and_flushes_progress(self):
        with tempfile.TemporaryDirectory() as tmp:
            source, output = Path(tmp) / "items.jsonl", Path(tmp) / "results.jsonl"
            entries = [{"id": str(i), "item": {"pr": i}} for i in range(2 * batch.MAX_ITEMS + 1)]
            source.write_text("".join(json.dumps(entry) + "\n" for entry in entries))
            probes, singles, tokens = [], [], []

            def curl(args, **kw):
                body = json.loads(kw["input"])
                tokens.append(body["oidc"])
                if any(arg.endswith("/api/verdict/batch") for arg in args):
                    probes.append(body)
                    reply = b'{"error":"batch_disabled"}\n503'
                else:
                    if len(singles) in (batch.MAX_ITEMS, 2 * batch.MAX_ITEMS):
                        self.assertEqual(len(output.read_text().splitlines()), len(singles))
                    singles.append(body["pr"])
                    reply = b'{"ok":true}\n200'
                return subprocess.CompletedProcess(args, 0, stdout=reply)

            with mock.patch.dict(os.environ, OMA_CREDIT_BATCH="1"), \
                    mock.patch.object(batch.sys, "argv", ["credit_batch.py", "send", str(source), str(output)]), \
                    mock.patch.object(batch.subprocess, "run", side_effect=curl), \
                    mock.patch.object(batch, "token", side_effect=(f"token-{i}" for i in range(100))) as token:
                self.assertEqual(batch.main(), 0)
            self.assertEqual(len(probes), 1)
            self.assertEqual(singles, list(range(len(entries))))
            self.assertEqual(token.call_count, 1 + len(entries))
            self.assertEqual(len(set(tokens)), len(tokens))
            answers = [json.loads(line) for line in output.read_text().splitlines()]
            self.assertEqual([row["id"] for row in answers], [entry["id"] for entry in entries])
            self.assertTrue(all(row["state"] == "ok" for row in answers))

    def test_send_keeps_flushed_chunk_when_later_chunk_is_interrupted(self):
        with tempfile.TemporaryDirectory() as tmp:
            source, output = Path(tmp) / "items.jsonl", Path(tmp) / "results.jsonl"
            entries = [{"id": str(i), "item": {"pr": i}} for i in range(batch.MAX_ITEMS + 1)]
            source.write_text("".join(json.dumps(entry) + "\n" for entry in entries))
            rows = [{"index": i, "status": 200, "body": {"ok": True}} for i in range(batch.MAX_ITEMS)]
            first = subprocess.CompletedProcess([], 0, stdout=json.dumps({"results": rows}).encode() + b"\n200")
            with mock.patch.dict(os.environ, OMA_CREDIT_BATCH="1"), \
                    mock.patch.object(batch.sys, "argv", ["credit_batch.py", "send", str(source), str(output)]), \
                    mock.patch.object(batch, "token", return_value="fixture-token"), \
                    mock.patch.object(batch.subprocess, "run", side_effect=[first, KeyboardInterrupt()]):
                with self.assertRaises(KeyboardInterrupt):
                    batch.main()
            answers = [json.loads(line) for line in output.read_text().splitlines()]
            self.assertEqual([row["id"] for row in answers], [entry["id"] for entry in entries[:-1]])
            self.assertTrue(all(row["state"] == "ok" for row in answers))

    def test_retry_bulk_keeps_exact_refusals_and_journals_only_individual_answers(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp); work = root / "work"; work.mkdir()
            record = b"4 " + b"a" * 40 + b" " + b"b" * 40
            inbox = root / "credit_retry.txt"; inbox.write_bytes(b"1\n2\n3\n" + record + b"\n")
            waiting = {r: 0 for r in [b"1", b"2", b"3", record]}
            def run(args, **kw):
                if args[2] == "--batch":
                    data = [json.loads(line) for line in Path(args[3]).read_text().splitlines()]
                    self.assertEqual(len(data), 4)
                    with Path(args[4]).open("w") as out:
                        for item in data:
                            state = {1: "ok", 2: "refused", 3: "owed", 4: "refused"}[item["item"]["pr"]]
                            print(json.dumps({"id": item["id"], "state": state}), file=out)
                else:
                    env = kw["env"]
                    if args[2] == b"4":
                        self.assertEqual(env["CREDIT_EXPECT_HEAD"], "a" * 40)
                        self.assertEqual(env["CREDIT_EXPECT_MERGE"], "b" * 40)
                    Path(env["CREDIT_PREPARE"]).write_text(json.dumps({"pr": int(args[2])}))
                return subprocess.CompletedProcess(args, 0, stdout=b'{"prepared":true}')
            with mock.patch.dict(os.environ, {"OMA_CREDIT_BATCH": "1", "CREDIT_RETRY_FILE": str(inbox)}), \
                    mock.patch.object(retry.subprocess, "run", side_effect=run), \
                    mock.patch.object(retry, "run_capped", side_effect=capped(run)):
                retry.retry(root, waiting)
                self.assertEqual(set(retry.pending(root)), {b"3", record})
            self.assertEqual((root / "credit_attempts.log").read_bytes().count(b"try "), 4)

    def test_interrupted_bulk_never_marks_preparation_done(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp); work = root / "work"; work.mkdir()
            def run(args, **kw):
                if args[2] == "--batch":
                    raise KeyboardInterrupt()
                Path(kw["env"]["CREDIT_PREPARE"]).write_text('{"pr":1}')
                return subprocess.CompletedProcess(args, 0, stdout=b'{"prepared":true}')
            with mock.patch.dict(os.environ, OMA_CREDIT_BATCH="1"), \
                    mock.patch.object(retry.subprocess, "run", side_effect=run), \
                    mock.patch.object(retry, "run_capped", side_effect=capped(run)):
                with self.assertRaises(KeyboardInterrupt):
                    retry.retry(root, {b"1": 0})
            self.assertEqual((root / "credit_attempts.log").read_bytes(), b"try 1\n")

    def test_retry_flushes_progress_before_a_later_group_is_interrupted(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp); work = root / "work"; work.mkdir()
            batches = []
            def run(args, **kw):
                if args[2] == "--batch":
                    items = [json.loads(line) for line in Path(args[3]).read_text().splitlines()]
                    batches.append(len(items))
                    if len(batches) == 2:
                        raise KeyboardInterrupt()
                    Path(args[4]).write_text("".join(json.dumps({"id": item["id"], "state": "ok"}) + "\n" for item in items))
                else:
                    Path(kw["env"]["CREDIT_PREPARE"]).write_text(json.dumps({"pr": int(args[2])}))
                return subprocess.CompletedProcess(args, 0, stdout=b'{"prepared":true}')
            with mock.patch.dict(os.environ, OMA_CREDIT_BATCH="1"), \
                    mock.patch.object(retry.subprocess, "run", side_effect=run), \
                    mock.patch.object(retry, "run_capped", side_effect=capped(run)):
                with self.assertRaises(KeyboardInterrupt):
                    retry.retry(root, {str(i).encode(): 0 for i in range(1, 101)})
            self.assertEqual(batches, [10, 10])
            self.assertEqual((root / "credit_attempts.log").read_bytes().count(b"done "), 10)


class CallerDeadline(unittest.TestCase):
    def test_send_reads_the_callers_credit_deadline(self):
        """r10 (Codex/Neon 4): `credit_batch.py send` takes its caller's CREDIT_DEADLINE (credit_retries child_run, the
        sweep's children): with less time left than a chunk call needs, nothing is sent and every item stays owed
        (batch_unsent). r9 ignored it: the chunk was sent (here, to no server: batch_unconfirmed)."""
        with tempfile.TemporaryDirectory() as tmp:
            source, output, calls = Path(tmp) / "in.jsonl", Path(tmp) / "out.jsonl", Path(tmp) / "calls"
            source.write_text("".join(json.dumps({"id": str(i), "item": {"pr": i}}) + "\n" for i in range(3)))
            (Path(tmp) / "curl").write_text(f'#!/bin/sh\necho curl >> "{calls}"\nexit 7\n')
            (Path(tmp) / "curl").chmod(0o755)
            env = {**os.environ, "OMA_CREDIT_BATCH": "1", "PATH": f"{tmp}:{os.environ['PATH']}",
                   "OMA_SITE": "http://127.0.0.1:9"}
            env.pop("CREDIT_BATCH_OIDC", None); env.pop("SITE_OIDC", None); env.pop("ACTIONS_ID_TOKEN_REQUEST_URL", None)
            for deadline, error, sent in ((str(int(time.time()) + 3), "batch_unsent", False),
                                          ("", "batch_unconfirmed", True)):
                with self.subTest(deadline=deadline):
                    calls.unlink(missing_ok=True)
                    subprocess.run(["python3", "-I", ROOT / "tools/credit_batch.py", "send", source, output],
                                   env={**env, "CREDIT_DEADLINE": deadline}, check=True, timeout=60)
                    answers = [json.loads(line) for line in output.read_text().splitlines()]
                    self.assertEqual([a["state"] for a in answers], ["owed"] * 3)
                    self.assertEqual({a["body"].get("error") for a in answers}, {error})
                    self.assertEqual(calls.exists(), sent)


class ShellIntegration(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(); self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name); bindir = self.root / "bin"; bindir.mkdir()
        self.env = {**os.environ, "PATH": str(bindir) + ":" + os.environ["PATH"],
                    "OMA_CREDIT_BATCH": "1", "SITE_OIDC": "fixture-token", "REPO": "o/r",
                    "OMA_SITE": "https://fixture.invalid", "CALLS": str(self.root / "calls"),
                    "CREDIT_RETRY_FILE": os.devnull, "MERGE_SHA": "a" * 40,
                    "ACTIONS_ID_TOKEN_REQUEST_URL": "", "ACTIONS_ID_TOKEN_REQUEST_TOKEN": "",
                    "CREDIT_BATCH_OIDC": "fixture-token", "LEDGER_FILE": "", "CREDIT_PREPARE": "",
                    "CREDIT_EXPECT_HEAD": "", "CREDIT_EXPECT_MERGE": ""}
        for name in ("gh", "git"):
            (bindir / name).write_text('#!/bin/sh\nexit 1\n'); (bindir / name).chmod(0o755)
        (bindir / "curl").write_text('''#!/usr/bin/env python3
import json,os,sys
with open(os.environ['CALLS'],'a') as f: f.write(json.dumps(sys.argv[1:])+'\\n')
if any(x.endswith('/api/verdict/batch') for x in sys.argv):
    body=json.load(sys.stdin)
    assert body['oidc']=='fixture-token'
    if os.environ.get('BATCH_DISABLED') == '1':
        print('{"error":"batch_disabled"}'); print('503', end='')
    else:
        print(json.dumps({'results':[{'index':i,'status':200,'body':{'ok':True}} for i in range(len(body['items']))]}))
        print('200', end='')
else:
    if '--write-out' in sys.argv:
        assert json.load(sys.stdin)['oidc']=='fixture-token'
    error=os.environ.get('SINGLE_ERROR')
    print(json.dumps({'error':error} if error else {'ok':True}, separators=(',',':')))
    if '--write-out' in sys.argv: print('409' if error else '200', end='')
'''); (bindir / "curl").chmod(0o755)
        self.pr = self.root / "pr.json"
        self.pr.write_text(json.dumps({"number": 7, "merged": True, "base": {"ref": "main"}, "user": {"login": "a"},
                                      "html_url": "https://github.com/o/r/pull/7"}))
        self.files = self.root / "files.json"
        self.files.write_text('[{"filename":"proofs/A.lean","status":"modified"}]')
        self.env.update(CREDIT_PR=str(self.pr), CREDIT_FILES=str(self.files))

    def shell(self, script, env=None):
        r = subprocess.run(["bash", "-c", script], cwd=self.root, env=env or self.env, text=True, capture_output=True)
        self.assertEqual(r.returncode, 0, r.stderr + r.stdout)
        return r.stdout

    def test_credit_shell_prepares_without_sending_and_default_stays_single(self):
        prepare = self.root / "prepared.json"
        env = {**self.env, "CREDIT_PREPARE": str(prepare)}
        self.shell(f'bash "{ROOT}/tools/credit.sh" 7', env)
        self.assertTrue(prepare.exists()); self.assertFalse((self.root / "calls").exists())
        self.shell(f'bash "{ROOT}/tools/credit.sh" 7', {**self.env, "OMA_CREDIT_BATCH": "0"})
        calls = [json.loads(line) for line in (self.root / "calls").read_text().splitlines()]
        self.assertIn("https://fixture.invalid/api/verdict", calls[0])
        self.shell(f'bash "{ROOT}/tools/credit.sh" 7')
        self.assertIn('/api/verdict/batch', (self.root / "calls").read_text())

    def test_batch_pr_loop_collects_multiple_files_before_one_send(self):
        source = (ROOT / "tools/batch_pr.sh").read_text()
        functions = source[source.index('declare -a CREDIT=()'):source.index('if (( CREDIT_ONLY )); then', source.index('declare -a CREDIT=()'))]
        script = f'''set -e
BC="{self.root}"
WS="{ROOT}"
PR=7
STATUS=(M M)
PATHS=(proofs/A.lean proofs/B.lean)
{functions}
credit_file 0 "$MERGE_SHA"
credit_file 1 "$MERGE_SHA"
[[ ! -f "$CALLS" ]]
credit_flush
[[ ${{CREDIT[0]}} == ok && ${{CREDIT[1]}} == ok ]]
'''
        self.shell(script)
        self.assertEqual(len((self.root / "calls").read_text().splitlines()), 1)

    def test_opted_in_shell_uses_single_when_server_batch_switch_is_off(self):
        self.shell(f'bash "{ROOT}/tools/credit.sh" 7', {**self.env, "BATCH_DISABLED": "1"})
        calls = [json.loads(line) for line in (self.root / "calls").read_text().splitlines()]
        self.assertEqual(len(calls), 2)
        self.assertIn("https://fixture.invalid/api/verdict/batch", calls[0])
        self.assertIn("https://fixture.invalid/api/verdict", calls[1])

    def test_shell_keeps_missing_dependency_retryable_only_when_opted_in(self):
        for error in ("unknown_step", "unknown_target"):
            for enabled in ("0", "1"):
                with self.subTest(error=error, enabled=enabled):
                    inbox = self.root / "retry.txt"
                    inbox.write_text("")
                    env = {**self.env, "OMA_CREDIT_BATCH": enabled, "BATCH_DISABLED": "1", "SINGLE_ERROR": error,
                           "CREDIT_RETRY_FILE": str(inbox)}
                    result = subprocess.run(["bash", ROOT / "tools/credit.sh", "7"], cwd=self.root,
                                            env=env, text=True, capture_output=True)
                    self.assertEqual(result.returncode, int(enabled), result.stderr)
                    self.assertEqual(json.loads(result.stdout), {"error": error})
                    self.assertEqual(inbox.read_text(), "7\n" if enabled == "1" else "")

    def test_site_loop_preserves_held_and_sends_due_receipts_together(self):
        source = (ROOT / "tools/site_batch.sh").read_text()
        begin = source.index('[[ ${OMA_CREDIT_BATCH:-0} != 1 ]] || : > "$BC/credit-batch.jsonl"')
        functions = source[begin:source.index('credit_json() {', begin)]
        script = f'''set -e
BC="{self.root}"
ROOT="{ROOT}"
SITE="$OMA_SITE"
G=(git)
held_due() {{ return 1; }}
token() {{ echo fixture-token; }}
{functions}
printf '8 %s\\n' "$(credit_one 8 proofs/A.lean "$MERGE_SHA" modified)" > "$BC/credits"
printf '9 %s\\n' "$(credit_one 9 proofs/B.lean "$MERGE_SHA" modified)" >> "$BC/credits"
echo '10 held 9999999999' >> "$BC/credits"
[[ ! -f "$CALLS" ]]
credit_flush
cat "$BC/credits"
'''
        # The actual site script uses set -uo (held_due intentionally returns 1).
        for error, state in (("", "ok"), ("unknown_step", "owed"), ("unknown_target", "owed"), ("unknown_problem", "refused")):
            with self.subTest(error=error):
                (self.root / "calls").write_text("")
                env = {**self.env, "BATCH_DISABLED": "1" if error else "0", "SINGLE_ERROR": error}
                output = self.shell(script.replace('set -e\n', 'set -uo pipefail\n'), env)
                self.assertEqual(output, f"8 {state}\n9 {state}\n10 held 9999999999\n")
                self.assertEqual(len((self.root / "calls").read_text().splitlines()), 3 if error else 1)

    def test_stale_success_cannot_acknowledge_a_new_batch_when_sender_fails(self):
        source = (ROOT / "tools/batch_pr.sh").read_text()
        begin = source.index('declare -a CREDIT=()')
        functions = source[begin:source.index('if (( CREDIT_ONLY )); then', begin)]
        script = f'''set -e
BC="{self.root}"
WS="{ROOT}"
PR=7
STATUS=(M)
PATHS=(proofs/A.lean)
{functions}
credit_file 0 "$MERGE_SHA"
echo '{{"id":"0","body":{{"ok":true}},"state":"ok"}}' > "$BC/credit-results.jsonl"
WS="$BC/missing"
credit_flush
[[ ${{CREDIT[0]}} == "no answer" ]]
'''
        self.shell(script)
        self.assertFalse((self.root / "calls").exists())
        source = (ROOT / "tools/site_batch.sh").read_text()
        begin = source.index('[[ ${OMA_CREDIT_BATCH:-0} != 1 ]]')
        functions = source[begin:source.index('credit_json() {', begin)]
        script = f'''set -uo pipefail
BC="{self.root}"
ROOT="$BC/missing"
SITE="$OMA_SITE"
G=(git)
held_due() {{ return 1; }}
token() {{ echo fixture-token; }}
{functions}
printf '8 %s\\n' "$(credit_one 8 proofs/A.lean "$MERGE_SHA" modified)" > "$BC/credits"
echo '{{"id":"8","body":{{"ok":true}},"state":"ok"}}' > "$BC/credit-results.jsonl"
credit_flush
cat "$BC/credits"
'''
        self.assertEqual(self.shell(script), "8 owed\n")


if __name__ == '__main__':
    unittest.main()
