#!/usr/bin/env python3
"""Offline regression tests for the retry state machine and its real shell hooks."""
import contextlib
import copy
import importlib.util
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

REPO = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True
sys.path.insert(0, str(REPO / 'tools'))
import merger_retry as retry
HEAD = 'a' * 40
FILE = 'proofs/example.lean'
REASON = 'checker produced no verdict: download HTTP 503'
BASH = shutil.which('bash')


def function(source, name):
    start = source.index('\n' + name + '() {') + 1
    return source[start:source.index('\n}', start) + 2]


class Fixture(retry.Retry):
    def __init__(self, root):
        super().__init__(root, now=1800000000)
        self.calls = []
        self.run = dict(id=91, run_attempt=1, status='completed', conclusion='failure',
                        path='.github/workflows/check-proof.yml', head_sha=HEAD, pull_requests=[dict(number=12)])
        self.pr = dict(state='open', head=dict(sha=HEAD), base=dict(ref='main'))
        self.other = []
        self.error = None
        self.comments = []

    def api(self, endpoint, method='GET', body=None):
        assert not self.lock_depth
        self.calls.append((endpoint, method, body))
        if method == 'POST':
            if self.error:
                raise retry.APIError(self.error)
            return None
        if endpoint.startswith('pulls/') and '/files' in endpoint:
            return [dict(filename=FILE)]
        if endpoint.startswith('pulls/'):
            return self.pr
        if endpoint.startswith('actions/workflows/'):
            return dict(workflow_runs=[self.run, *self.other])
        if endpoint.startswith('actions/runs/'):
            return self.run
        if endpoint.startswith('issues/'):
            return self.comments
        raise AssertionError(endpoint)

    def posts(self):
        return [c for c in self.calls if c[1] == 'POST']


class RetryTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        (self.root / 'base/.github').mkdir(parents=True)
        (self.root / 'base/tools').mkdir()
        (self.root / 'done').mkdir()
        for name in ('merger_retry.py', 'merger_retry.sh', 'credit_retries.py', 'merger_turn.py',
                     'merger_order.sh', 'batch_verdicts.sh'):
            shutil.copy(REPO / 'tools' / name, self.root / 'base/tools' / name)
        self.switch = self.root / 'base/.github/merger-retry'
        self.switch.touch()
        self.gate = self.root / 'gate'
        self.env = patch.dict(os.environ, REPO='o/r', OMA_RERUN_GATE=str(self.gate), OMA_RETRY_ROOT=str(self.root))
        self.env.start()
        self.addCleanup(self.env.stop)
        self.q = Fixture(self.root)

    def add(self, attempt=1, reason=REASON, run='91', kind='fault'):
        return self.q.add(12, HEAD, FILE, run, attempt, kind, reason)

    def due(self):
        self.q.now = max(r['due'] for r in self.q.rows.values())

    def test_startup_goes_to_batch_without_rerun_or_artifact(self):
        self.q.run['conclusion'] = 'startup_failure'
        self.q.run['pull_requests'] = []
        (self.root / 'open_all.jsonl').write_text(json.dumps(dict(number=12, head=HEAD)) + '\n')
        self.q.discover('91', HEAD, '1')
        r = next(iter(self.q.rows.values()))
        self.assertEqual((r['status'], r['attempts']), ('batch_wait', 0))
        queued_at, due = r['queued_at'], r['due']
        self.q.now += 10
        self.add(2, kind='startup')
        self.assertEqual((r['queued_at'], r['due']), (queued_at, due))
        self.due()
        self.assertEqual(self.q.prepare(), '')
        self.assertEqual(self.q.posts(), [])
        self.assertFalse(any('artifact' in c[0] for c in self.q.calls))

    def test_fault_rerun_and_gate_does_not_count(self):
        r = self.add()
        self.due()
        self.gate.write_text(str(self.q.now - 10))
        self.assertEqual(self.q.prepare(), '')
        self.assertEqual((r['attempts'], r['status']), (1, 'waiting'))
        self.q.now += 35
        key = self.q.prepare()
        self.assertEqual(key, r['key'])
        self.q.submit(key)
        self.assertEqual(self.q.posts()[0][:2], ('actions/runs/91/rerun', 'POST'))
        self.assertEqual(r['attempts'], 1)  # submission/queueing is not execution
        self.assertEqual(self.q.prepare(), '')
        self.assertEqual(len(self.q.posts()), 1)

    def test_gate_race_between_prepare_and_submit(self):
        r = self.add(); self.due()
        key = self.q.prepare()
        self.gate.write_text(str(self.q.now))
        self.q.submit(key)
        self.assertEqual((r['status'], r['attempts']), ('waiting', 1))
        self.assertFalse(self.q.posts())

    def test_shared_count_legacy_verdict_reruns(self):
        r = self.add(2); self.q.run['run_attempt'] = 2
        self.due(); key = self.q.prepare(); self.q.submit(key)
        self.q.run['run_attempt'] = 3
        self.q.now = r['poll_after']
        self.q.prepare()
        self.assertEqual(r['status'], 'result_wait')
        self.add(3)
        self.assertEqual((r['attempts'], r['status']), (3, 'exhausted'))
        self.q.prepare()
        self.assertEqual(len(self.q.posts()), 1)
        self.add(1, run='92')
        self.assertEqual(r['attempts'], 3)

    def test_queued_attempt_is_not_counted_until_job_starts(self):
        r = self.add(); self.due(); self.q.submit(self.q.prepare())
        self.q.run.update(run_attempt=2, status='queued')
        original = self.q.api
        jobs = []
        def api(endpoint, *args):
            if '/jobs?' in endpoint:
                return dict(jobs=jobs)
            return original(endpoint, *args)
        self.q.api = api
        self.q.now = r['poll_after']
        self.q.prepare()
        self.assertEqual(r['attempts'], 1)
        self.q.run['status'] = 'in_progress'
        jobs.append(dict(started_at='2026-12-23T12:00:00Z'))
        self.q.now = r['poll_after']
        self.q.prepare()
        self.assertEqual(r['attempts'], 2)
        self.q.run['status'] = 'completed'
        self.q.now += 1201
        self.q.prepare()
        self.assertEqual(r['status'], 'result_wait')
        self.q.now += 1200
        self.q.prepare()
        self.assertEqual(r['status'], 'human')
        self.assertEqual(len(self.q.posts()), 1)

    def test_slow_retry_completion_grace_survives_restart_and_consumes_late_result(self):
        r = self.add(); self.due(); self.q.submit(self.q.prepare())
        self.q.run.update(run_attempt=2, status='in_progress')
        self.q.now += 25 * 60
        self.q.prepare()
        self.assertEqual(r['status'], 'result_wait')
        self.assertNotIn('completed_at', r)
        self.q.run['status'] = 'completed'
        self.q.now += retry.POLL
        self.q.prepare()
        completed = self.q.now
        self.assertEqual((r['status'], r['completed_at']), ('result_wait', completed))
        self.q.path.write_text(retry.encoded(self.q.rows))
        q = Fixture(self.root); q.load(); q.run.update(run_attempt=2, status='completed')
        q.now = completed + 1199; q.prepare()
        r = q.rows[r['key']]
        self.assertEqual((r['status'], r['completed_at']), ('result_wait', completed))
        q.now = r['poll_after']; q.prepare(); q.commit()
        self.assertEqual(r['status'], 'human')
        # A restart after the timeout still accepts only the exact pending run/attempt.
        q.load(); r = q.rows[r['key']]
        before = copy.deepcopy(r)
        for run, attempt in (('92', 2), ('91', 1), ('91', 3)):
            q.add(12, HEAD, FILE, run, attempt, 'fault', REASON)
            self.assertEqual(r, before)
        q.add(12, HEAD, FILE, '91', 2, 'fault', REASON)
        self.assertEqual((r['status'], r['observed'], r['attempts']), ('waiting', 2, 2))
        self.assertEqual(r['due'], q.now + 1200)
        due = r['due']; q.now += 60
        q.add(12, HEAD, FILE, '91', 2, 'fault', REASON)
        self.assertEqual((r['due'], r['attempts']), (due, 2))
        q.now = due; q.submit(q.prepare())
        self.assertEqual(len(q.posts()), 1)  # the remaining third execution can be requested

    def test_slow_retry_result_during_completion_grace_keeps_remaining_attempt(self):
        r = self.add(); self.due(); self.q.submit(self.q.prepare())
        self.q.now += 25 * 60
        self.q.run.update(run_attempt=2, status='completed')
        self.q.prepare()
        self.assertEqual(r['status'], 'result_wait')
        self.add(2)
        self.assertEqual((r['status'], r['attempts']), ('waiting', 2))
        self.assertNotIn('awaiting_result', r)

    def test_late_completion_recorded_by_older_ledger_is_consumed(self):
        r = self.add()
        r.update(status='human', attempts=2, pending_at=self.q.now - 1500, watch_ready=2,
                 note='completed retry has no matched result; inspect its artifact')
        self.add(2)
        self.assertEqual((r['status'], r['observed'], r['attempts']), ('waiting', 2, 2))

    def test_repeated_and_old_results_do_not_reset_due_or_count(self):
        r = self.add(2)
        due = r['due']; self.q.now += 100
        self.add(2); self.add(1)
        self.assertEqual((r['due'], r['attempts']), (due, 2))
        self.add(1, run='92')
        self.assertEqual(r['status'], 'superseded')
        self.assertEqual(r['attempts'], 2)

    def test_backoff_is_five_then_twenty_minutes(self):
        r = self.add(); self.assertEqual(r['due'] - self.q.now, 300)
        self.add(2); self.assertEqual(r['due'] - self.q.now, 1200)

    def test_memory_and_nontransient_faults_are_held(self):
        r = self.add(reason='checker produced no verdict: out of memory')
        self.assertEqual(r['status'], 'memory-held')
        self.due(); self.q.prepare(); self.assertFalse(self.q.posts())
        self.q.rows = {}
        r = self.add(reason='checker produced no verdict: deterministically broken checker')
        self.assertEqual(r['status'], 'human')
        self.q.rows = {}
        r = self.q.add(335767, HEAD, FILE, '91', 1, 'startup')
        self.assertEqual(r['status'], 'batch_wait')

    def test_comment_switch_and_deduplication(self):
        r = self.add(3)
        self.q.run['run_attempt'] = 3
        self.assertEqual(self.q.prepare(), '')
        self.assertFalse(self.q.posts())
        (self.root / 'base/.github/merger-retry-comment').touch()
        key = self.q.prepare(); self.q.submit(key)
        posts = self.q.posts()
        self.assertEqual(len(posts), 1)
        self.assertIn('not a rejection', posts[0][2])
        self.assertIn(HEAD, posts[0][2]); self.assertIn(FILE, posts[0][2])
        self.q.prepare(); self.assertEqual(len(self.q.posts()), 1)
        r.pop('comment'); r.pop('intent', None)
        self.q.comments = [dict(body=posts[0][2])]
        self.q.submit(self.q.prepare())
        self.assertEqual(len(self.q.posts()), 1)

    def test_ambiguous_submission_is_reconciled_never_reposted(self):
        r = self.add(); self.due(); self.q.error = 'ambiguous timeout'
        self.q.submit(self.q.prepare())
        self.q.now += 1201; self.q.prepare()
        self.assertEqual(r['status'], 'human')
        self.assertEqual(len(self.q.posts()), 1)
        self.assertEqual(r['attempts'], 1)

    def test_permissions_stop_and_rate_limits_bounded_separately(self):
        r = self.add(); self.due(); self.q.error = 'HTTP 403 forbidden'
        self.q.submit(self.q.prepare())
        self.assertEqual(r['status'], 'human')
        self.q.rows = {}; self.q.calls = []; self.q.error = 'HTTP 429 rate limit'
        r = self.add()
        for _ in range(3):
            self.due(); self.q.submit(self.q.prepare())
        self.assertEqual((r['status'], r['attempts'], r['failures']), ('human', 1, 3))

    def test_live_guards(self):
        for guard in ('closed', 'head', 'other', 'settled', 'hold'):
            with self.subTest(guard=guard):
                self.q = Fixture(self.root)
                r = self.add(); self.due()
                if guard == 'closed': self.q.pr['state'] = 'closed'
                if guard == 'head': self.q.pr['head']['sha'] = 'b' * 40
                if guard == 'other': self.q.other = [dict(id=92, status='queued', head_sha=HEAD)]
                if guard == 'settled': (self.root / f'done/pr.12.{HEAD}').touch()
                if guard == 'hold':
                    (self.root / f'done/pr.12.{HEAD}').unlink(missing_ok=True)
                    (self.root / 'base/tools/merger_hold.txt').write_text('12 # manual review\n')
                self.assertEqual(self.q.prepare(), '')
                self.assertFalse(self.q.posts())

    def test_durable_pending_survives_reload(self):
        self.q.load()
        r = self.add(); self.due(); self.q.prepare(); self.q.commit()
        loaded = Fixture(self.root); loaded.now = self.q.now; loaded.load()
        self.assertEqual(loaded.prepare(), '')
        self.assertFalse(loaded.posts())
        self.assertEqual(loaded.rows[r['key']]['attempts'], 1)

    def test_batch_priority_off_switch_reservations_and_shared_budget(self):
        r = self.add(kind='startup')
        self.due()
        out = self.root / 'census'; out.mkdir()
        (out / 'tried.tsv').touch()
        (out / 'merger-retry.jsonl').write_text(retry.encoded(self.q.rows))
        first, blocked = retry.batch_candidates(out, self.q.base, self.q.now)
        self.assertIn(('12', HEAD), first); self.assertFalse(blocked)
        (out / 'tried.tsv').write_text(f'12\t{HEAD}\t1\t{self.q.now}\n')
        first, blocked = retry.batch_candidates(out, self.q.base, self.q.now)
        self.assertFalse(first); self.assertIn(('12', HEAD), blocked)
        for attempt in (1, 2, 3):
            self.q.add(12, HEAD, FILE, 'b12-head', 3, 'fault', REASON,
                       dict(parent=r['key'], attempt=attempt, run=str(100 + attempt)))
        self.assertEqual((r['attempts'], r['status']), (3, 'exhausted'))
        self.switch.unlink()
        self.assertEqual(retry.batch_candidates(out, self.q.base, self.q.now), ({}, set()))

    def test_real_fault_hook_off_byte_identical_and_on_no_comment(self):
        old = subprocess.check_output(['git', 'show', 'HEAD:tools/verdict_one.sh'], cwd=REPO, text=True)
        new = (REPO / 'tools/verdict_one.sh').read_text()
        def tail(s):
            start = s.rindex('\n  *)\n')
            return 'case fault in' + s[start:]
        self.switch.unlink()
        outputs = []
        for i, source in enumerate((old, new)):
            work = self.root / f'work{i}'; (work / 'artifact').mkdir(parents=True)
            (work / 'base').symlink_to(self.root / 'base', target_is_directory=True)
            (work / 'artifact/verdict.json').write_text('{"verdict":"fault"}')
            script = '''set -euo pipefail
PR=12; FPATH=proofs/example.lean; MODE=new
export HEAD_SHA="%s" RUN_ID=91 RUN_ATTEMPT=1 RUN_URL=https://example/91
REASON='%s'
request_rerun() { echo POST; return 0; }
comment() { printf 'COMMENT %%s\\n' "$1"; }
''' % (HEAD, REASON)
            result = subprocess.run([BASH, '-c', script + tail(source)], cwd=work, text=True, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            outputs.append((result.stdout, sorted(p.name for p in work.glob('*.flag'))))
        self.assertEqual(outputs[0], outputs[1])
        self.assertFalse((self.root / 'merger-retry.jsonl').exists())
        self.switch.touch()
        work = self.root / 'work1'; (work / 'rerun.flag').unlink()
        result = subprocess.run([BASH, '-c', script + tail(new)], cwd=work, text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertNotIn('POST', result.stdout); self.assertNotIn('COMMENT', result.stdout)
        self.assertTrue((work / 'proof-fault.flag').exists())
        row = next(iter(retry.read_rows(self.root / 'merger-retry.jsonl').values()))
        self.assertEqual(row['attempts'], 1)

    def test_explicit_seed_checks_exact_head_and_enters_batch_queue(self):
        self.q.seed()
        self.assertEqual(self.q.rows, {})
        seed = self.q.base / '.github/merger-retry-seed'
        seed.write_text(f'# PR HEAD RUN\n12 {HEAD} 91\ninvalid seed\n')
        with contextlib.redirect_stderr(io.StringIO()) as log:
            self.q.seed(); self.q.seed()
        self.assertEqual(log.getvalue().count('skipped bad line'), 1)
        self.q.run.update(conclusion='startup_failure', pull_requests=[], head_sha='')
        self.q.pr['head']['sha'] = 'b' * 40
        self.q.discover('91', HEAD, seed_pr=12)
        self.assertNotIn(retry.target(12, HEAD, FILE), self.q.rows)
        self.q.pr['head']['sha'] = HEAD
        self.q.prepare()
        r = self.q.rows[retry.target(12, HEAD, FILE)]
        self.assertEqual((r['pr'], r['head'], r['status'], r['attempts']),
                         (12, HEAD, 'batch_wait', 0))
        before = copy.deepcopy(self.q.rows)
        self.q.seed(); self.q.prepare()
        self.assertEqual(self.q.rows, before)
        self.assertFalse(self.q.posts())

    def test_empty_head_startup_is_captured_before_queue_validation(self):
        self.q.run['conclusion'] = 'startup_failure'
        self.q.run['pull_requests'] = [dict(number=12, head=dict(sha=HEAD))]
        path = self.root / 'spool.tsv'
        normal = f'92\t{HEAD}\t1\turl\tdate\tsuccess\tcheck-proof #12\n'
        path.write_text('91\t\t1\turl\tdate\tstartup_failure\t\n' + normal)
        kept = self.q.ingest(path)
        self.assertEqual(kept, normal)
        self.q.prepare()
        r = self.q.rows[retry.target(12, HEAD, FILE)]
        self.assertEqual((r['status'], r['attempts']), ('batch_wait', 0))
        self.assertFalse(self.q.posts())
        self.assertIn('merger_retry.py" ingest "$F"', (REPO / 'tools/merger_loop.sh').read_text())

    def test_artifact_from_an_older_attempt_is_never_consumed(self):
        self.add()
        self.q.run.update(run_attempt=2, run_started_at='2026-12-23T12:00:00Z')
        original = self.q.api
        def api(endpoint, *args):
            if '/artifacts' in endpoint:
                return dict(artifacts=[dict(id=44, name='verdict', expired=False, created_at='2026-12-23T11:00:00Z')])
            return original(endpoint, *args)
        self.q.api = api
        with self.assertRaises(retry.APIError): self.q.artifact('91', '1', HEAD)
        with self.assertRaises(retry.APIError): self.q.artifact('91', '2', HEAD)

    def test_real_batch_selector_and_worker_use_one_shared_attempt(self):
        r = self.add(kind='startup'); self.due()
        out = self.root / 'census'; out.mkdir()
        for name in ('tried.tsv', 'done.tsv', 'reviewed.tsv', 'green-queue.tsv', 'recheck.tsv', 'rej.tsv', 'memory.tsv'):
            (out / name).touch()
        (out / 'merger-retry.jsonl').write_text(retry.encoded(self.q.rows))
        selector = self.root / 'base/.github/batch_round.py'
        shutil.copy(REPO / '.github/batch_round.py', selector)
        spec = importlib.util.spec_from_file_location('retry_test_batch_round', selector)
        mod = importlib.util.module_from_spec(spec); spec.loader.exec_module(mod)
        chosen = mod.choose(out, {('11', 'b' * 40): 'm', ('12', HEAD): 'm'}, {}, {}, '', self.q.now, 2)
        self.assertEqual(chosen[0], ('12', HEAD))
        self.assertEqual(mod.size(0, 0, self.q.now), 0)  # rate=0 never dispatches work
        (out / 'memory.tsv').write_text(f'12\t{HEAD}\t1\t1\n')
        self.assertNotIn(('12', HEAD), mod.choose(out, {('12', HEAD): 'm'}, {}, {}, '', self.q.now, 1))
        (out / 'memory.tsv').write_text('')
        (out / 'round.tsv').write_text(f'0\t12\t{HEAD}\t{HEAD}\t{FILE}\n')
        work = self.root / 'check'; work.mkdir()
        (work / 'verdict.json').write_text(json.dumps(dict(verdict='fault', reason=REASON)))
        env = dict(os.environ, BC=str(out), WS=str(self.q.base), BATCH_ROUND=str(out / 'round.tsv'),
                   GITHUB_RUN_ID='201', SHARD='0', W=str(work), H=HEAD)
        source = (REPO / 'tools/batch_check.sh').read_text()
        script = ('set -euo pipefail\nlog() { :; }\n' + function(source, 'record') + '\n' + function(source, 'round_next') + '''\n
record "$W" 12 "$H" "$H"
[[ $RECORDED == 1 ]]
declare -A ROUND_RUNS=([12]=1) LANE_ITEM=()
SOLO=()
[[ -z $(round_next) ]]
printf '{"pr":12,"head":"%s","run":"91","due":"broken"}\n' "$H" >> "${BATCH_ROUND%/*}/merger-retry.jsonl"
[[ -z $(round_next) ]]
ROUND_RUNS[12]=0
if round_next > "$W/next"; then exit 1; fi
[[ ! -s "$W/next" ]]
''')
        result = subprocess.run([BASH, '-c', script], env=env, text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        v = json.loads((out / 'verdicts.jsonl').read_text())
        self.assertEqual(v['retry'], dict(parent=r['key'], attempt=1, run='201'))
        self.assertTrue(v['rechecked'])
        self.assertFalse((out / f'tries.12.{HEAD}').exists())

    def test_real_dispatcher_checkpoints_intent_and_uses_base_token_once(self):
        import time
        r = self.add(); r['due'] = int(time.time()) - 1
        (self.root / 'merger-retry.jsonl').write_text(retry.encoded(self.q.rows))
        (self.root / 'remote').mkdir()
        binary = self.root / 'gh'
        binary.write_text('''#!/usr/bin/env python3
import fcntl, json, os, pathlib, sys
root = pathlib.Path(os.environ['ROOT'])
with (root / 'merger-retry.lock').open('a') as lock:
    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
a = sys.argv[1:]; ep = a[1]
if '-X' in a:
    assert os.environ['GH_TOKEN'] == 'base-token'
    rows = [json.loads(l) for l in (root / 'remote/merger-retry.jsonl').read_text().splitlines()]
    assert rows[0]['intent'] == 'rerun'
    with (root / 'posts').open('a') as f: f.write(ep + '\\n')
elif '/files?' in ep: print(json.dumps([{'filename': 'proofs/example.lean'}]))
elif '/pulls/' in ep: print(json.dumps({'state': 'open', 'head': {'sha': 'a'*40}, 'base': {'ref': 'main'}}))
elif '/workflows/' in ep: print(json.dumps({'workflow_runs': [{'id': 91}]}))
else: print(json.dumps({'id': 91, 'run_attempt': 1, 'status': 'completed', 'conclusion': 'failure', 'path': '.github/workflows/check-proof.yml'}))
''')
        binary.chmod(0o755)
        env = dict(os.environ, ROOT=str(self.root), GH_BIN=str(binary), GH_TOKEN_BASE='base-token')
        script = '''set -euo pipefail
gh() { GH_TOKEN=app-token "$GH_BIN" "$@"; }; export -f gh
source "$ROOT/base/tools/merger_retry.sh"
merger_retry_cmd() {
  echo "$1" >> "$ROOT/commands"
  python3 -I "$ROOT/base/tools/merger_retry.py" "$@"
}
state_save() { merger_retry_cmd snapshot "$ROOT/remote"; }
merger_retry_tick
merger_retry_tick
'''
        result = subprocess.run([BASH, '-c', script], env=env, text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual((self.root / 'posts').read_text(), 'repos/o/r/actions/runs/91/rerun\n')
        self.assertEqual((self.root / 'commands').read_text().splitlines().count('prepare'), 1)
        self.assertEqual((self.root / 'watch.txt').read_text(), '')
        r = next(iter(retry.read_rows(self.root / 'merger-retry.jsonl').values()))
        self.assertEqual((r['status'], r['attempts']), ('pending', 1))
        r['status'] = 'waiting'
        r['due'] = int(time.time()) - 1
        r.pop('poll_after', None)
        (self.root / 'merger-retry-tick').unlink()
        (self.root / 'merger-retry.jsonl').write_text(retry.encoded({r['key']: r}))
        self.gate.unlink()
        refused = script.replace('merger_retry_cmd snapshot "$ROOT/remote";', 'return 1;')
        result = subprocess.run([BASH, '-c', refused], env=env, text=True, capture_output=True)
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertEqual((self.root / 'posts').read_text().count('rerun'), 1)
        r = next(iter(retry.read_rows(self.root / 'merger-retry.jsonl').values()))
        self.assertEqual((r['status'], r['attempts'], r['intent']), ('pending', 1, 'rerun'))
        self.assertFalse(r.get('checkpointed'))

    def test_off_cli_does_not_read_or_write_state(self):
        self.switch.unlink()
        (self.root / 'merger-retry.jsonl').write_bytes(b'not json\x00\n')
        before = {p.name: p.read_bytes() for p in self.root.iterdir() if p.is_file()}
        for command in ('prepare', 'watch', 'fault', 'discover', 'snapshot', 'restore', 'submit', 'cancel',
                        'artifact', 'ingest', 'batch-pending', 'checkpoint-needed', 'checkpointed', 'checkpoint-push'):
            p = subprocess.run([sys.executable, '-I', str(REPO / 'tools/merger_retry.py'), command], capture_output=True)
            self.assertEqual((p.returncode, p.stdout, p.stderr), (0, b'', b''))
        self.assertEqual(before, {p.name: p.read_bytes() for p in self.root.iterdir() if p.is_file()})

    def test_snapshot_off_byte_identical_and_old_checkpoint_restore(self):
        old = subprocess.check_output(['git', 'show', 'HEAD:tools/merger_loop.sh'], cwd=REPO, text=True)
        new = (REPO / 'tools/merger_loop.sh').read_text()
        self.switch.unlink()
        remote = self.root / 'remote'
        subprocess.run(['git', 'init', '-q', '--bare', str(remote)], check=True)
        base = self.root / 'base'
        subprocess.run(['git', 'init', '-q', str(base)], check=True)
        subprocess.run(['git', '-C', str(base), 'remote', 'add', 'origin', str(remote)], check=True)
        for d in ('remerge', 'review-rows'): (self.root / d).mkdir()
        for f in ('queue.tsv', 'publications.tsv', 'vlog.txt', 'merger_out.txt', 'credit_retry.txt'):
            (self.root / f).touch()
        env = dict(os.environ, ROOT=str(self.root), ORDER_ROWS=str(self.root / 'review-rows'),
                   CREDIT_RETRY_FILE=str(self.root / 'credit_retry.txt'))
        prefix = '''set -euo pipefail
restart_log() { echo "$*"; }
date() { if [[ $* == '-u +%s' ]]; then echo 1800000000; else command date "$@"; fi; }
'''
        trees = []
        for source in (old, new):
            result = subprocess.run([BASH, '-c', prefix + function(source, 'state_save') + '\nstate_save'], env=env, text=True, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            trees.append(subprocess.check_output(['git', '-C', str(remote), 'rev-parse', 'merger-state^{tree}']))
        self.assertEqual(trees[0], trees[1])  # every blob byte and filename identical
        self.switch.touch()
        with self.q.locked(): self.add(2)
        good = retry.encoded(self.q.rows).encode()
        with self.q.path.open('ab') as f: f.write(b'broken ledger\nnull\n')
        result = subprocess.run([BASH, '-c', prefix + function(new, 'state_save') + '\nstate_save'], env=env, text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        saved = retry.encoded(retry.read_rows(self.q.path)).encode()
        quarantine = (self.root / retry.QUARANTINE).read_bytes()
        self.assertEqual(quarantine, b'broken ledger\nnull\n')
        (self.root / retry.QUARANTINE).unlink()
        (self.root / 'merger-retry.jsonl').unlink()
        prefix = prefix.replace('1800000000', '1800100000')
        result = subprocess.run([BASH, '-c', prefix + 'END=1800200000\n' + function(new, 'state_load') + '\nstate_load'], env=env, text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('too old', result.stdout)
        self.assertEqual(saved, (self.root / 'merger-retry.jsonl').read_bytes())
        self.assertEqual(quarantine, (self.root / retry.QUARANTINE).read_bytes())
        self.q.load()
        # A corrupt blob on cold takeover must not stop startup, even when no
        # valid rows remain. Git is stubbed only for this optional saved blob.
        for blob in (saved + b'bad saved row\n', b'bad saved row\n'):
            poison = self.root / 'poison'; poison.write_bytes(blob)
            (self.root / 'merger-retry.jsonl').unlink(missing_ok=True)
            shim = 'git() { if [[ $3 == show && $4 == *:merger-retry.jsonl ]]; then cat "$ROOT/poison"; else command git "$@"; fi; }\n'
            result = subprocess.run([BASH, '-c', prefix + shim + 'END=1800200000\n' + function(new, 'state_load') + '\nstate_load'],
                                    env=env, text=True, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn('too old', result.stdout)
            self.assertEqual(retry.read_rows(self.q.path), self.q.rows if blob.startswith(saved) else {})

    def census(self):
        out = self.root / 'census'; out.mkdir(exist_ok=True)
        previous = self.root / 'previous'; previous.mkdir(exist_ok=True)
        (out / 'tried.tsv').write_text(f'12\t{HEAD}\t1\t{self.q.now}\n')
        (out / 'merger-retry.jsonl').write_text(retry.encoded(self.q.rows))
        return out, previous

    def test_non_batch_wait_rows_without_queued_at_never_break_census(self):
        for pr, reason, attempt, status in (
                (16, 'out of memory', 1, 'memory-held'), (13, 'out of memory', 1, 'memory-held'),
                (14, REASON, 3, 'exhausted'), (15, 'deterministically broken', 1, 'human')):
            r = self.q.add(pr, HEAD, FILE, '91', attempt, 'fault', reason)
            self.assertEqual(r['status'], status)
            self.assertNotIn('queued_at', r)
        eligible = self.add(kind='startup'); self.due()
        out, previous = self.census()
        held = [r for r in self.q.rows.values() if r['pr'] != 12]
        (out / 'tried.tsv').write_text(''.join(f"{r['pr']}\t{HEAD}\t1\t{self.q.now}\n" for r in held))
        (previous / 'round.tsv').write_text(''.join(f"0\t{r['pr']}\t{HEAD}\t{HEAD}\t{FILE}\n" for r in held))
        for reconciled in (False, True):
            if reconciled:
                result = subprocess.run([sys.executable, '-I', str(REPO / 'tools/merger_retry.py'),
                    'batch-reconcile', str(out), str(previous)], env=dict(os.environ, WS=str(self.q.base)),
                    text=True, capture_output=True)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(retry.reservation_rows(out), {})
            first, blocked = retry.batch_candidates(out, self.q.base, self.q.now)
            self.assertEqual(set(first), {('12', HEAD)})
            self.assertEqual(blocked, {(str(r['pr']), HEAD) for r in held})
        self.assertEqual(eligible['attempts'], 0)

    def batch_receipt(self, r, attempt=1, run='201'):
        return dict(pr=r['pr'], head=r['head'], t=self.q.now, verdict='fault', reason=REASON,
                    rechecked=True, retry=dict(parent=r['key'], attempt=attempt, run=run))

    def test_boolean_result_reservation_expires_without_a_receipt(self):
        r = self.add(kind='startup'); self.due()
        out, previous = self.census()
        at = self.q.now
        reservation = dict(key=r['key'], run='201', at=at, attempt=1, result=True,
                           poll_after=at + 60 * 86400)
        (previous / 'retry-batches.jsonl').write_text(retry.encoded({r['key']: reservation}))
        for elapsed, reserved in ((0, True), (retry.BATCH_LEASE - 1, True),
                                  (retry.BATCH_LEASE, False), (30 * 86400, False)):
            with self.subTest(elapsed=elapsed):
                self.q.now = at + elapsed
                shutil.copy(previous / 'retry-batches.jsonl', out / 'retry-batches.jsonl')
                first, blocked = retry.batch_candidates(out, self.q.base, self.q.now)
                self.assertIn(('12', HEAD), blocked if reserved else first)
                retry.reconcile_batches(self.q, out, previous)
                self.assertEqual(bool(retry.reservation_rows(out)), reserved)
                first, blocked = retry.batch_candidates(out, self.q.base, self.q.now)
                self.assertIn(('12', HEAD), blocked if reserved else first)
        self.assertEqual(r['attempts'], 0)
        self.assertFalse(self.q.calls)

    def test_batch_result_replays_after_expiry_and_restart_until_acknowledged(self):
        r = self.add(kind='startup'); self.due()
        out, previous = self.census()
        receipt = self.batch_receipt(r)
        (out / 'verdicts.jsonl').write_text(json.dumps(receipt) + '\n')
        retry.reconcile_batches(self.q, out, previous)
        for elapsed in (retry.BATCH_LEASE + 1, 30 * 86400):
            shutil.copytree(out, previous, dirs_exist_ok=True)
            (out / 'verdicts.jsonl').write_text('')  # normal census age cutoff
            self.q = Fixture(self.root); self.q.now = receipt['t'] + elapsed
            retry.reconcile_batches(self.q, out, previous)
            self.assertEqual(json.loads((out / 'verdicts.jsonl').read_text()), receipt)
            self.assertEqual(retry.reservation_rows(out)[r['key']]['receipt'], receipt)
            self.assertIn(('12', HEAD), retry.batch_candidates(out, self.q.base, self.q.now)[1])
            self.assertFalse(self.q.calls)
        self.q.rows = retry.read_rows(out / 'merger-retry.jsonl')
        self.q.add(12, HEAD, FILE, 'b12-head', 3, 'fault', REASON, receipt['retry'])
        self.due()
        shutil.copytree(out, previous, dirs_exist_ok=True)
        (out / 'merger-retry.jsonl').write_text(retry.encoded(self.q.rows))
        (out / 'verdicts.jsonl').write_text('')
        retry.reconcile_batches(self.q, out, previous)
        self.assertEqual(retry.reservation_rows(out), {})
        self.assertEqual((out / 'verdicts.jsonl').read_text(), '')
        self.assertIn(('12', HEAD), retry.batch_candidates(out, self.q.base, self.q.now)[0])
        self.assertEqual(self.q.rows[r['key']]['attempts'], 1)

    def test_census_recovers_first_receipt_even_if_ordinary_merge_expired_it(self):
        r = self.add(kind='startup'); self.due()
        out, previous = self.census()
        receipt = self.batch_receipt(r)
        (out / 'tmp').mkdir()
        (out / 'tmp/verdicts.jsonl').write_text(json.dumps(receipt) + '\n')
        (out / 'verdicts.jsonl').write_text('')
        self.q.now += 30 * 86400
        retry.reconcile_batches(self.q, out, previous)
        self.assertEqual(json.loads((out / 'verdicts.jsonl').read_text()), receipt)
        self.assertEqual(retry.reservation_rows(out)[r['key']]['receipt'], receipt)

    def test_unmatched_durable_receipt_cannot_pin_a_reservation(self):
        r = self.add(kind='startup'); self.due()
        out, previous = self.census()
        receipt = self.batch_receipt(r)
        for field, value in (('run', '202'), ('attempt', 2), ('parent', 'wrong')):
            with self.subTest(field=field):
                wrong = copy.deepcopy(receipt); wrong['retry'][field] = value
                reservation = dict(key=r['key'], run='201', at=receipt['t'], attempt=1,
                                   result=True, receipt=wrong)
                (previous / 'retry-batches.jsonl').write_text(retry.encoded({r['key']: reservation}))
                self.q.now = receipt['t'] + 30 * 86400
                retry.reconcile_batches(self.q, out, previous)
                self.assertEqual(retry.reservation_rows(out), {})
                self.assertIn(('12', HEAD), retry.batch_candidates(out, self.q.base, self.q.now)[0])

    def test_census_verdict_merge_newest_attempt_time_and_off_byte_identity(self):
        r = self.add(kind='startup')
        one = self.batch_receipt(r)
        two = self.batch_receipt(r, attempt=2, run='202'); two['t'] += 10
        later = copy.deepcopy(two); later['t'] += 10; later['reason'] = 'newest receipt'
        old = subprocess.check_output(['git', 'show', 'HEAD:tools/batch_census.sh'], cwd=REPO, text=True)
        new = (REPO / 'tools/batch_census.sh').read_text()
        def merge(source, rows):
            out = self.root / 'merge'; out.mkdir(exist_ok=True)
            (out / 'verdicts.jsonl').write_text(''.join(json.dumps(v) + '\n' for v in rows))
            block = source[source.index('seen, lines, now ='):source.index('with open(os.path.join(out, "done.tsv")')]
            prefix = 'import json, os, sys, time\nsys.path.insert(0, sys.argv[2])\nt = sys.argv[1]\ntime.time = lambda: ' + str(self.q.now) + '\n'
            result = subprocess.run([sys.executable, '-I', '-c', prefix + block + '\nprint("".join(lines), end="")',
                                     str(out), str(REPO / 'tools')], cwd=self.q.base, text=True, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            return result.stdout
        for rows in ([one, two, later], [later, one, two], [two, later, one]):
            self.assertEqual(json.loads(merge(new, rows)), later)
        # Attempt order also wins when the older attempt's clock is ahead.
        one['t'] = later['t'] + 100
        self.assertEqual(json.loads(merge(new, [one, two])), two)
        stock = dict(pr=20, head=HEAD, t=self.q.now, verdict='accepted', checker='remote')
        recheck = dict(stock, checker='stock', verdict='rejected')
        newer = dict(pr=21, head=HEAD, t=self.q.now + 1, verdict='rejected')
        older = dict(newer, t=self.q.now, verdict='fault')
        self.assertEqual(json.loads(merge(new, [older, newer])), newer)
        # Feed the actual merged second result into reservation reconciliation:
        # a completed owner must not release/re-dispatch this unconsumed attempt.
        self.q.add(12, HEAD, FILE, 'b12-head', 3, 'fault', REASON, one['retry'])
        self.due()
        out, previous = self.census()
        (out / 'verdicts.jsonl').write_text(merge(new, [one, two, later]))
        reservation = dict(key=r['key'], run='202', shard=0, at=self.q.now, attempt=2)
        (previous / 'retry-batches.jsonl').write_text(retry.encoded({r['key']: reservation}))
        retry.reconcile_batches(self.q, out, previous)
        self.assertEqual(retry.reservation_rows(out)[r['key']]['receipt'], later)
        self.assertIn(('12', HEAD), retry.batch_candidates(out, self.q.base, self.q.now)[1])
        self.switch.unlink()
        for rows in ([one, two, later], [later, one, two], [stock, recheck], [older, newer]):
            self.assertEqual(merge(new, rows), merge(old, rows))

    def test_old_batch_replay_reaches_merger_only_for_unacknowledged_target(self):
        r = self.add(kind='startup')
        receipt = self.batch_receipt(r)
        self.q.path.write_text(retry.encoded(self.q.rows))
        d = self.root / 'batchv'; (d / 'art').mkdir(parents=True)
        (d / 'cur.bcensus').write_text('1\thttps://github.com/o/r/actions/runs/301\n')
        (d / 'art/1.jsonl').write_text(json.dumps(receipt) + '\n')
        refs = self.root / 'refs'
        refs.write_text(f'{HEAD}\trefs/pull/12/head\n{HEAD}\trefs/pull/12/merge\n')
        source = (REPO / 'tools/batch_verdicts.sh').read_text()
        body = source[source.index("<<'PY'\n") + len("<<'PY'\n"):source.rindex('\nPY')]
        def deliver():
            result = subprocess.run([sys.executable, '-I', '-', str(d), str(self.root),
                str(self.q.now + 30 * 86400), str(self.q.now + 30 * 86400), str(refs)],
                input=body, text=True, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            return result.stdout
        delivered = deliver()
        self.assertIn(f'b12-{HEAD[:12]}-r{receipt["t"]}', delivered)
        self.assertEqual(deliver(), delivered)  # stable receipt identity, no timestamp refresh
        self.switch.unlink(); self.assertEqual(deliver(), '')
        self.switch.touch()
        self.q.add(12, HEAD, FILE, 'b12-head', 3, 'fault', REASON, receipt['retry'])
        self.q.path.write_text(retry.encoded(self.q.rows))
        self.assertEqual(deliver(), '')

    def cold_batch_receipt(self):
        import datetime
        import time
        self.q.now = int(time.time()) - 4 * 3600 - 300
        r = self.add(kind='startup'); self.due()
        receipt = self.batch_receipt(r)
        out, previous = self.census()
        (out / 'verdicts.jsonl').write_text(json.dumps(receipt) + '\n')
        retry.reconcile_batches(self.q, out, previous)
        shutil.copytree(out, previous, dirs_exist_ok=True)
        (out / 'verdicts.jsonl').write_text('')
        self.q = Fixture(self.root); self.q.now = receipt['t'] + 4 * 3600
        retry.reconcile_batches(self.q, out, previous)
        shutil.copy(out / 'merger-retry.jsonl', self.q.path)
        self.q.load()
        d = self.root / 'batchv'; (d / 'art').mkdir(parents=True)
        shutil.copy(out / 'verdicts.jsonl', d / 'art/1.jsonl')
        (d / 'cur.bcensus').write_text('1\thttps://github.com/o/r/actions/runs/301\n')
        (d / 'refs.txt').write_text(f'{HEAD}\trefs/pull/12/head\n{HEAD}\trefs/pull/12/merge\n')
        vid = f'b12-{HEAD[:12]}-r{receipt["t"]}'
        when = datetime.datetime.fromtimestamp(receipt['t'], datetime.timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')
        row = '\t'.join((vid, HEAD, '3', f'https://github.com/o/r/actions/runs/301#pr-12-{HEAD[:12]}',
                         when, 'failure', 'batch #12', 'batch')) + '\n'
        (self.root / 'review-rows').mkdir()
        (self.root / 'queue.tsv').write_text(row)
        (self.root / 'restored-queue.tsv').write_text(row)
        return receipt, vid, row, out, previous

    def deliver_cold_batch(self, source=None):
        if source is None:
            source = (REPO / 'tools/batch_verdicts.sh').read_text()
        body = source[source.index("<<'PY'\n") + len("<<'PY'\n"):source.rindex('\nPY')]
        d = self.root / 'batchv'
        result = subprocess.run([sys.executable, '-I', '-', str(d), str(self.root),
            str(self.q.now - 10800), str(self.q.now), str(d / 'refs.txt')],
            input=body, text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        return result.stdout

    def dispatch_missing_batch(self, row):
        script = '''set -euo pipefail
source "$ROOT/base/tools/merger_order.sh"
ORDER_ROWS="$ROOT/review-rows"; ORDER_DIR=""; ORDER_SEQ=0
defer_open_credit_once() { return 1; }
late_credit_without_artifact() { return 1; }
verdict() { missing_batch_verdict "$@"; }
IFS=$'\\t' read -r id sha att url upd conc title mode <<< "$ROW"
reserve_merger_turn "$ROW" "$id.$att"
touch "$ROOT/done/$id.$att"
( ordered_verdict "$id" "$sha" "$att" "$url" "$title" )
exec {ORDER_FD}>&-
'''
        result = subprocess.run([BASH, '-c', script], env=dict(os.environ, ROOT=str(self.root),
            START=str(self.q.now), ROW=row.rstrip('\n')), text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_four_hour_receipt_survives_cold_dispatch_and_is_consumed_once(self):
        receipt, vid, row, out, previous = self.cold_batch_receipt()
        saved = self.root / 'review-rows' / (vid + '.3')
        marker = self.root / 'done' / (vid + '.3')
        self.dispatch_missing_batch(row)
        self.assertTrue(saved.is_file())
        self.assertFalse(marker.exists())
        self.assertEqual(self.deliver_cold_batch(), row)
        artifact = self.root / 'batch' / vid
        self.assertEqual(json.loads((artifact / 'verdict.json').read_text())['retry'], receipt['retry'])
        # The real worker hook acknowledges this exact receipt in the durable ledger.
        work = self.root / 'work'; work.mkdir()
        shutil.copytree(artifact, work / 'artifact')
        result = subprocess.run([sys.executable, '-I', str(self.root / 'base/tools/merger_retry.py'), 'fault'],
            cwd=work, env=dict(os.environ, PR='12', HEAD_SHA=HEAD, FPATH=FILE, RUN_ID=vid,
                RUN_ATTEMPT='3', VERDICT_MODE='batch', REASON=REASON), text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.q.load()
        self.assertEqual(self.q.rows[receipt['retry']['parent']]['attempts'], 1)
        marker.touch(); saved.unlink()
        self.assertEqual(self.deliver_cold_batch(), '')
        self.dispatch_missing_batch(row)
        self.assertFalse(saved.exists())  # consumption also ends cold-row retention
        self.assertTrue(marker.exists())
        shutil.copy(self.q.path, out / 'merger-retry.jsonl')
        (out / 'verdicts.jsonl').write_text('')
        retry.reconcile_batches(self.q, out, previous)
        self.assertEqual(retry.reservation_rows(out), {})
        self.assertEqual((out / 'verdicts.jsonl').read_text(), '')
        self.due()
        self.assertIn(('12', HEAD), retry.batch_candidates(out, self.q.base, self.q.now)[0])

    def test_cold_replay_distinguishes_dropped_active_and_acknowledged_markers(self):
        receipt, vid, row, _, _ = self.cold_batch_receipt()
        marker = self.root / 'done' / (vid + '.3'); marker.touch()
        saved = self.root / 'review-rows' / marker.name
        saved.write_text(row)
        self.assertEqual(self.deliver_cold_batch(), '')  # active worker: hydrate, no duplicate
        artifact = self.root / 'batch' / vid / 'verdict.json'
        self.assertTrue(artifact.is_file())
        self.assertTrue(marker.exists())
        saved.unlink()
        turn = self.root / 'writer-turns' / marker.name
        turn.parent.mkdir(); turn.write_text(f'12\t{FILE}\n')
        self.assertEqual(self.deliver_cold_batch(), '')
        self.assertTrue(marker.exists())
        turn.unlink()
        settled = self.root / 'done' / f'pr.12.{HEAD}'; settled.touch()
        self.assertEqual(self.deliver_cold_batch(), '')
        self.assertTrue(marker.exists())
        settled.unlink()
        self.assertEqual(self.deliver_cold_batch(), row)  # old dropped-row marker is not an acknowledgement
        self.assertFalse(marker.exists())
        marker.touch()
        self.q.add(12, HEAD, FILE, vid, 3, 'fault', REASON, receipt['retry'])
        self.q.path.write_text(retry.encoded(self.q.rows))
        self.assertEqual(self.deliver_cold_batch(), '')
        self.assertTrue(marker.exists())

    def test_cold_retry_recovery_off_keeps_original_drop_and_marker(self):
        _, vid, row, _, _ = self.cold_batch_receipt()
        self.switch.unlink()
        self.dispatch_missing_batch(row)
        self.assertFalse((self.root / 'review-rows' / (vid + '.3')).exists())
        self.assertTrue((self.root / 'done' / (vid + '.3')).exists())
        self.assertEqual(self.deliver_cold_batch(), '')
        self.assertFalse((self.root / 'batch' / vid / 'verdict.json').exists())

    def test_batch_delivery_off_matches_head_queue_and_artifact_bytes(self):
        receipt, vid, _, _, _ = self.cold_batch_receipt()
        self.switch.unlink()
        d = self.root / 'batchv'
        (d / 'cur.bv-0').write_text((d / 'cur.bcensus').read_text())
        receipt.update(verdict='accepted', reason='', problem='example', kind='proof', polarity='positive')
        (d / 'art/1.jsonl').write_text(json.dumps(receipt) + '\n')
        old = subprocess.check_output(['git', 'show', 'HEAD:tools/batch_verdicts.sh'], cwd=REPO, text=True)
        marker = self.root / 'done' / (vid + '.3')
        batch = self.root / 'batch'
        for age, marked in ((4 * 3600, False), (60, False), (60, True)):
            with self.subTest(age=age, marked=marked):
                self.q.now = receipt['t'] + age
                if marked: marker.touch()
                results = []
                for source in (old, None):
                    shutil.rmtree(batch, ignore_errors=True)
                    output = self.deliver_cold_batch(source)
                    results.append((output.encode(), {p.relative_to(batch): p.read_bytes()
                                                      for p in batch.rglob('*') if p.is_file()}))
                self.assertEqual(results[0], results[1])
                self.assertEqual(bool(results[1][0]), age == 60 and not marked)

    def test_merger_downloads_durable_census_receipt_without_any_shard(self):
        import time
        import zipfile
        r = self.add(kind='startup')
        receipt = self.batch_receipt(r); receipt['t'] = int(time.time()) - 30 * 86400
        self.q.path.write_text(retry.encoded(self.q.rows))
        with zipfile.ZipFile(self.root / 'census.zip', 'w') as archive:
            archive.writestr('verdicts.jsonl', json.dumps(receipt) + '\n')
        refs = self.root / 'refs'
        refs.write_text(f'{HEAD}\trefs/pull/12/head\n{HEAD}\trefs/pull/12/merge\n')
        for source in ('recent', 'full'):
            with self.subTest(source=source):
                d = self.root / 'batchv'
                shutil.rmtree(d, ignore_errors=True); d.mkdir()
                if source == 'recent': (d / 'last_full').write_text(str(int(time.time())))
                script = '''set -uo pipefail
gh() {
  printf '%s\\n' "$*" >> "$ROOT/calls"
  case "$2" in
    *'/actions/artifacts?per_page=100')
      [[ "$*" == *bcensus* ]] || return 1
      if [[ $SOURCE == recent ]]; then printf '1\\tbcensus\\t301\\n'; fi ;;
    *'/actions/artifacts?name=bcensus&per_page=3') printf '1\\tbcensus\\t301\\n' ;;
    *'/actions/artifacts?name=bv-'*) : ;;
    *'/actions/runs/301') echo 'https://github.com/o/r/actions/runs/301' ;;
    *'/actions/artifacts/1/zip') cat "$ROOT/census.zip" ;;
    *) return 91 ;;
  esac
}
timeout() { shift; [[ $1 == 5 ]] && shift; shift; [[ $1 == git && $2 == ls-remote ]] || return 92; cat "$ROOT/refs"; }
export -f gh timeout
source "$ROOT/base/tools/batch_verdicts.sh"
'''
                result = subprocess.run([BASH, '-c', script], env=dict(os.environ, ROOT=str(self.root),
                    REPO='o/r', FLOOR=str(int(time.time())), START=str(int(time.time())), SOURCE=source),
                    text=True, capture_output=True)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn(f'b12-{HEAD[:12]}-r{receipt["t"]}', result.stdout)
                self.assertEqual((d / 'art/1.jsonl').read_text(), json.dumps(receipt) + '\n')

    def test_abandoned_legacy_reservation_expires_without_execution(self):
        r = self.add(kind='startup'); self.due()
        out, _ = self.census()
        self.assertIn(('12', HEAD), retry.batch_candidates(out, self.q.base, self.q.now)[1])
        self.q.now += 30 * 86400
        self.assertIn(('12', HEAD), retry.batch_candidates(out, self.q.base, self.q.now)[0])
        self.assertEqual(r['attempts'], 0)

    def test_dropped_round_entries_are_released_not_reserved_by_tried(self):
        r = self.add(kind='startup'); self.due()
        out, previous = self.census()
        for why in ('STALE', 'budget_full', 'not prepared (Failed)', 'no merge ref'):
            with self.subTest(why=why):
                (previous / 'round.tsv').write_text('')
                (previous / 'deferred.tsv').write_text(f'12\t{HEAD}\t{why}\n')
                retry.reserve_batch(previous, self.q.base, [], 0, self.q.now, '201')
                retry.reconcile_batches(self.q, out, previous)
                self.assertIn(('12', HEAD), retry.batch_candidates(out, self.q.base, self.q.now)[0])
                self.assertFalse(self.q.calls)
                self.assertEqual(r['attempts'], 0)

    def test_a_round_with_one_to_check_alone_keeps_each_ones_own_job(self):
        self.add(kind='startup'); self.due()
        out, previous = self.census()
        shutil.copy(out / 'merger-retry.jsonl', previous / 'merger-retry.jsonl')
        retry.reserve_batch(previous, self.q.base, [('12', HEAD, HEAD, FILE)], [7], self.q.now, '201')
        self.assertEqual([row['shard'] for row in retry.reservation_rows(previous).values()], [7])
        (previous / 'retry-batches.jsonl').unlink()
        (previous / 'round.tsv').write_text(f'7\t12\t{HEAD}\t{HEAD}\t{FILE}\talone\n')
        (previous / 'retry-source-run').write_text('201\n')
        (out / 'tried.tsv').write_text(f'12\t{HEAD}\t1\t{self.q.now}\n')
        self.q.api = lambda endpoint: dict(jobs=[]) if '/jobs?' in endpoint else {'status': 'in_progress'}
        retry.reconcile_batches(self.q, out, previous)
        self.assertEqual([row['shard'] for row in retry.reservation_rows(out).values()], [7])

    def test_cancelled_runs_and_dead_shards_release_only_unanswered_reservations(self):
        r = self.add(kind='startup'); self.due()
        out, previous = self.census()
        shutil.copy(out / 'merger-retry.jsonl', previous / 'merger-retry.jsonl')
        selected = [('12', HEAD, HEAD, FILE)]
        retry.reserve_batch(previous, self.q.base, selected, 1, self.q.now, '201')
        run, jobs = {'status': 'in_progress'}, []
        self.q.api = lambda endpoint: dict(jobs=jobs) if '/jobs?' in endpoint else run
        for status, job_status, reserved in (
                ('in_progress', 'in_progress', True), ('completed', 'cancelled', False),
                ('in_progress', 'completed', False), ('completed', 'failure', False)):
            with self.subTest(run=status, job=job_status):
                run['status'] = status
                jobs[:] = [dict(name='check (0)', status=job_status, conclusion='cancelled')]
                retry.reconcile_batches(self.q, out, previous)
                first, blocked = retry.batch_candidates(out, self.q.base, self.q.now)
                self.assertIn(('12', HEAD), blocked if reserved else first)
                self.assertEqual(r['attempts'], 0)
        # A real result awaiting ingestion still owns its execution budget.
        (out / 'verdicts.jsonl').write_text(json.dumps(dict(pr=12, head=HEAD, verdict='fault',
            retry=dict(parent=r['key'], attempt=1, run='201'))) + '\n')
        retry.reconcile_batches(self.q, out, previous)
        self.assertIn(('12', HEAD), retry.batch_candidates(out, self.q.base, self.q.now)[1])
        self.q.add(12, HEAD, FILE, 'b12-head', 3, 'fault', REASON,
                   dict(parent=r['key'], attempt=1, run='201'))
        self.due()
        (out / 'merger-retry.jsonl').write_text(retry.encoded(self.q.rows))
        retry.reconcile_batches(self.q, out, previous)
        self.assertIn(('12', HEAD), retry.batch_candidates(out, self.q.base, self.q.now)[0])
        self.assertEqual(r['attempts'], 1)

    def test_legacy_round_owner_is_reconciled_and_read_errors_remain_retryable(self):
        r = self.add(kind='startup'); self.due()
        out, previous = self.census()
        (previous / 'round.tsv').write_text(f'0\t12\t{HEAD}\t{HEAD}\t{FILE}\n')
        (previous / 'retry-source-run').write_text('201\n')
        def refused(endpoint):
            raise retry.APIError('HTTP 429 rate limit')
        self.q.api = refused
        retry.reconcile_batches(self.q, out, previous)
        reservation = retry.reservation_rows(out)[r['key']]
        self.assertEqual(reservation['read_failures'], 1)
        self.assertEqual(reservation['poll_after'], self.q.now + retry.POLL)
        self.assertIn(('12', HEAD), retry.batch_candidates(out, self.q.base, self.q.now)[1])
        self.q.api = lambda endpoint: dict(status='completed', conclusion='cancelled')
        retry.reconcile_batches(self.q, out, previous)
        self.assertIn(('12', HEAD), retry.batch_candidates(out, self.q.base, self.q.now)[0])
        self.assertEqual(r['attempts'], 0)

    def test_only_newer_or_active_same_head_checks_supersede(self):
        for rid, status, conclusion, head, superseded in (
                (90, 'completed', 'failure', HEAD, False),
                (90, 'completed', 'cancelled', HEAD, False),
                (92, 'completed', 'cancelled', HEAD, False),
                (92, 'queued', None, 'b' * 40, False),
                (92, 'completed', 'failure', HEAD, True),
                (90, 'in_progress', None, HEAD, True)):
            with self.subTest(run=rid, status=status, conclusion=conclusion, head=head):
                self.q = Fixture(self.root)
                r = self.add(2); self.q.run['run_attempt'] = 2; self.due()
                self.q.other = [dict(id=rid, status=status, conclusion=conclusion, head_sha=head)]
                self.q.prepare()
                self.assertEqual(r['status'] == 'superseded', superseded)
                self.assertEqual(r['attempts'], 2)
        self.q = Fixture(self.root)
        r = self.add(2); before = copy.deepcopy(r)
        self.add(1, run='90')
        self.assertEqual(r, before)
        self.q.rows = {}
        r = self.add(kind='startup'); self.due()
        self.q.run.update(status='completed', conclusion='cancelled', run_attempt=2)
        self.assertTrue(self.q.guard(r))
        self.assertEqual((r['status'], r['attempts']), ('batch_wait', 0))

    def test_pending_poll_deadline_survives_restart_and_watch_is_bounded(self):
        r = self.add(); self.due(); self.q.submit(self.q.prepare())
        self.q.run.update(run_attempt=2, status='queued')
        self.q.now = r['poll_after']
        self.q.calls.clear()
        self.q.prepare()
        # Just the run and its jobs, with no repeated PR/files/workflow guard.
        self.assertEqual(len(self.q.calls), 2)
        self.q.commit()
        (self.root / 'merger-retry.jsonl').write_text(retry.encoded(self.q.rows))
        q = Fixture(self.root); q.now = self.q.now + 10; q.load()
        q.prepare()
        self.assertEqual(q.calls, [])
        for _ in range(10):
            with contextlib.redirect_stdout(io.StringIO()) as buf:
                q.watch()
            self.assertEqual(buf.getvalue(), '')
        q.now = r['poll_after']; q.run.update(run_attempt=2, status='completed')
        q.prepare()
        with contextlib.redirect_stdout(io.StringIO()) as buf:
            q.watch(); q.watch()
        self.assertEqual(buf.getvalue(), '91\n')

    def test_read_429_and_timeouts_back_off_without_spending_executions(self):
        for error in ('HTTP 429 rate limit', 'ambiguous timeout', 'HTTP 403 API rate limit exceeded'):
            with self.subTest(error=error):
                self.q = Fixture(self.root)
                r = self.add(); self.due(); self.q.submit(self.q.prepare())
                def refused(endpoint, *args):
                    self.q.calls.append(endpoint)
                    raise retry.APIError(error)
                self.q.api = refused
                self.q.calls.clear()
                for expected in (300, 1200, 3600):
                    self.q.now = r['poll_after']
                    self.q.prepare()
                    self.assertEqual(r['poll_after'] - self.q.now, expected)
                    count = len(self.q.calls)
                    self.q.now += 10; self.q.prepare()
                    self.assertEqual(len(self.q.calls), count)
                self.assertEqual((r['status'], r['attempts'], r['read_failures']), ('pending', 1, 3))
                self.gate.unlink(missing_ok=True)

    def test_prepost_hold_and_read_refusal_restore_unsubmitted_intent(self):
        for refusal in ('budget_low', 'HTTP 429 rate limit', 'ambiguous timeout'):
            with self.subTest(refusal=refusal):
                self.q = Fixture(self.root)
                r = self.add(); self.due(); key = self.q.prepare()
                original = self.q.api
                if refusal == 'budget_low':
                    (self.root / 'budget_low').touch()
                else:
                    def refused(*args): raise retry.APIError(refusal)
                    self.q.api = refused
                self.q.submit(key)
                self.assertEqual((r['status'], r['attempts']), ('waiting', 1))
                self.assertNotIn('intent', r); self.assertNotIn('pending_at', r)
                self.assertFalse(self.q.posts())
                (self.root / 'budget_low').unlink(missing_ok=True)
                self.q.api = original; self.q.now = r['poll_after']
                self.q.submit(self.q.prepare())
                self.assertEqual(len(self.q.posts()), 1)
                self.gate.unlink(missing_ok=True)

    def test_concurrent_result_wins_prepare_and_prepost_revalidation(self):
        for operation in ('prepare', 'submit'):
            with self.subTest(operation=operation):
                self.q = Fixture(self.root)
                r = self.add(); self.due()
                if operation == 'submit': self.q.prepare()
                self.q.path.write_text(retry.encoded(self.q.rows)); self.q.load()
                original = self.q.api
                updated = False
                def api(endpoint, *args):
                    nonlocal updated
                    if not updated:
                        updated = True
                        other = Fixture(self.root); other.now = self.q.now
                        with other.locked():
                            other.add(12, HEAD, FILE, '91', 2, 'fault', REASON)
                    return original(endpoint, *args)
                self.q.api = api
                if operation == 'prepare': self.q.prepare()
                else: self.q.submit(r['key'])
                self.q.commit()
                saved = retry.read_rows(self.q.path)[r['key']]
                self.assertEqual((saved['attempts'], saved['observed'], saved['status']), (2, 2, 'waiting'))
                self.assertFalse(self.q.posts())

    def test_unmanaged_batch_fault_does_not_open_or_change_ledger(self):
        work = self.root / 'fault'; (work / 'artifact').mkdir(parents=True)
        (work / 'artifact/verdict.json').write_text('{"verdict":"fault"}')
        env = dict(os.environ, VERDICT_MODE='batch', RUN_ID='b12-' + HEAD, RUN_ATTEMPT='3',
                   PR='12', HEAD_SHA=HEAD, FPATH=FILE, REASON=REASON)
        self.add()
        for content in (None, retry.encoded(self.q.rows), 'broken ledger\n'):
            with self.subTest(content=content):
                self.q.path.unlink(missing_ok=True)
                if content is not None: self.q.path.write_text(content)
                before = {p.name: p.read_bytes() for p in self.root.iterdir() if p.is_file()}
                result = subprocess.run([sys.executable, '-I', str(REPO / 'tools/merger_retry.py'), 'fault'],
                                        env=env, cwd=work, text=True, capture_output=True)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(before, {p.name: p.read_bytes() for p in self.root.iterdir() if p.is_file()})
        source = (REPO / 'tools/verdict_one.sh').read_text()
        tail = 'case fault in' + source[source.rindex('\n  *)\n'):]
        script = 'set -euo pipefail\nrequest_rerun() { exit 33; }\ncomment() { exit 34; }\n' + tail
        before = self.q.path.read_bytes()
        result = subprocess.run([BASH, '-c', script], env=env, cwd=work, text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.q.path.read_bytes(), before)
        self.assertTrue((work / 'proof-fault.flag').exists())
        self.q.rows.clear()
        self.assertIsNone(self.add(run='b12-head'))
        self.assertEqual(self.q.rows, {})

    def test_nonretry_verdict_and_artifact_have_no_extra_gh_calls(self):
        self.add(run='92')
        self.q.path.write_text(retry.encoded(self.q.rows))
        self.q.artifact('91', '1', HEAD)
        self.assertFalse(self.q.calls)
        (self.root / f'done/pr.12.{HEAD}').touch()
        source = (REPO / 'tools/merger_loop.sh').read_text()
        script = '''set -euo pipefail
source "$ROOT/base/tools/merger_retry.sh"
late_credit_without_artifact() { return 0; }
gh() {
  printf '%s\\n' "$*" >> "$ROOT/calls"
  if [[ $1 == api ]]; then echo 1
  else
    mkdir -p "$W/artifact"
    printf '12\\n' > "$W/artifact/pr.txt"
    printf '{"verdict":"fault"}\\n' > "$W/artifact/verdict.json"
  fi
}
''' + function(source, 'verdict') + '\nverdict 91 "$H" 1 url 0 1 "$CONC" "check-proof #12"\n'
        for conclusion in ('success', 'failure'):
            calls = []
            for switched in (False, True):
                if switched: self.switch.touch()
                else: self.switch.unlink(missing_ok=True)
                (self.root / 'calls').write_text('')
                result = subprocess.run([BASH, '-c', script], env=dict(os.environ, ROOT=str(self.root),
                    H=HEAD, CONC=conclusion), text=True, capture_output=True)
                self.assertEqual(result.returncode, 0, result.stderr)
                calls.append((self.root / 'calls').read_text())
            self.assertEqual(calls[0], calls[1])
            self.assertEqual(len(calls[1].splitlines()), 1)

    def test_failed_ingestion_preserves_spool_and_replays_startup(self):
        source = (REPO / 'tools/merger_loop.sh').read_text()
        (self.root / 'spool').mkdir()
        raw = f'91\t\t1\turl\tdate\tstartup_failure\t\n92\t{HEAD}\t1\turl\tdate\tsuccess\tcheck-proof #12\n'
        self.q.path.mkdir()  # simulate a genuine persistence failure
        script = 'set -euo pipefail\nSPOOL="$ROOT/spool"\n' + function(source, 'spool') + '\nspool\n'
        result = subprocess.run([BASH, '-c', script], input=raw, env=dict(os.environ, ROOT=str(self.root)),
                                text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual([p.read_text() for p in (self.root / 'spool').glob('c.*')], [raw])
        deferred = list(self.root.glob('retry-ingest.*'))
        self.assertEqual([p.read_text() for p in deferred], [raw])
        # Replay captures startup discovery before removing the deferred file.
        self.q.path.rmdir()
        self.q.path.write_text('')
        result = subprocess.run([sys.executable, '-I', str(REPO / 'tools/merger_retry.py'), 'ingest', str(deferred[0])],
                                text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('discover:91.1', retry.read_rows(self.q.path))

    def test_corrupt_ledger_keeps_good_rows_and_logs_each_bad_line_once(self):
        r = self.add()
        good = retry.encoded(self.q.rows).encode()
        another = self.q.add(13, HEAD, FILE, '92', 1, 'startup')
        corrupt = [b'{', b'null', b'[]', b'"text"', b'123', b'{}', b'\xff', b'[' * 2000,
                   json.dumps(dict(r, due='bad')).encode(),
                   json.dumps(dict(r, attempts=True)).encode(),
                   json.dumps(dict(r, links={})).encode()]
        self.q.path.write_bytes(good + b'\n'.join(corrupt) + b'\n' + good +
                                retry.encoded({another['key']: another}).encode())
        dest = self.root / 'snapshot'; dest.mkdir()
        for index in range(2):
            result = subprocess.run([sys.executable, '-I', str(REPO / 'tools/merger_retry.py'), 'snapshot', str(dest)],
                                    text=True, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stderr.count('skipped bad line'), len(corrupt) + 1 if index == 0 else 0)
            expected = {k: dict(v, needs_reconciliation=True) if k == r['key'] else v
                        for k, v in self.q.rows.items()}
            self.assertEqual(retry.read_rows(dest / self.q.path.name), expected)
            self.assertEqual((dest / retry.QUARANTINE).read_bytes(), b'\n'.join(corrupt) + b'\n' + good)
        self.q.load(); self.q.rows[r['key']]['attempts'] = 2; self.q.commit()
        self.assertEqual(len(retry.read_rows(self.q.path)), 2)
        self.assertNotIn(b'bad', self.q.path.read_bytes())

    def test_prepare_timeout_defers_across_restart_and_visits_other_target(self):
        r = self.add(); self.due()
        other = self.q.add(13, HEAD, FILE, '92', 1, 'fault', REASON)
        self.due()
        self.q.path.write_text(retry.encoded(self.q.rows))
        self.q.load()
        before = copy.deepcopy(self.q.rows)
        with patch.object(self.q, 'api', side_effect=retry.BudgetExpired('budget')) as api:
            self.assertEqual(self.q.prepare(), '')
        self.assertEqual(api.call_count, 1)
        expected = dict(before[r['key']], poll_after=self.q.now + retry.POLL, note='budget', selected_at=self.q.now)
        self.assertEqual(self.q.rows[r['key']], expected)
        self.assertEqual(self.q.rows[other['key']], before[other['key']])
        self.q.commit()
        q = Fixture(self.root); q.load(); q.now = self.q.now + 60
        q.run['id'] = 92
        self.assertEqual(q.prepare(), other['key'])
        self.assertFalse(any(c[0] == 'pulls/12' for c in q.calls))
        self.assertEqual(q.rows[r['key']], expected)

    def test_discovery_timeout_defers_across_restart_and_visits_other_target(self):
        incoming = self.root / 'incoming'
        incoming.write_text('91\t\t1\tu\td\tstartup_failure\t\n92\t\t1\tu\td\tstartup_failure\t\n')
        self.q.ingest(incoming)
        active = self.q.add(13, HEAD, FILE, '93', 1, 'fault', REASON)
        self.due()
        self.q.path.write_text(retry.encoded(self.q.rows)); self.q.load()
        with patch.object(self.q, 'discover', side_effect=retry.BudgetExpired('slow discovery')):
            self.assertEqual(self.q.prepare(), '')
        self.q.commit()
        q = Fixture(self.root); q.load(); q.now = self.q.now + 60; q.run['id'] = 93
        with patch.object(q, 'discover') as discover:
            self.assertEqual(q.prepare(), active['key'])
        self.assertEqual(discover.call_args.args[0], '92')
        self.assertEqual(discover.call_count, 1)
        self.assertEqual(q.rows['discover:91.1']['poll_after'], self.q.now + retry.POLL)
        self.assertEqual(q.rows['discover:92.1']['status'], 'discovered')

    def test_quarantined_target_survives_snapshot_and_rediscovery_fails_closed(self):
        r = self.add(kind='startup')
        raw = json.dumps(dict(r, due='garbled')).encode() + b'\n'
        marker = dict(key='discover:91.1', discovery=True, run='91', head=HEAD, observed=1,
                      status='discovered', due=self.q.now, failures=0)
        self.q.path.write_bytes(raw + retry.encoded({marker['key']: marker}).encode())
        dest = self.root / 'snapshot'; dest.mkdir()
        cli = [sys.executable, '-I', str(REPO / 'tools/merger_retry.py')]
        result = subprocess.run(cli + ['snapshot', str(dest)], capture_output=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual((dest / retry.QUARANTINE).read_bytes(), raw)
        saved = retry.read_rows(dest / self.q.path.name)
        self.assertEqual(saved[marker['key']]['status'], 'discovery')
        self.assertTrue(saved[marker['key']]['needs_reconciliation'])
        self.q.path.unlink(); (self.root / retry.QUARANTINE).unlink()
        result = subprocess.run(cli + ['restore', str(dest / self.q.path.name)], capture_output=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.q.load(); self.q.run['conclusion'] = 'startup_failure'
        self.assertEqual(self.q.prepare(), '')
        self.q.commit()
        rebuilt = self.q.rows[r['key']]
        self.assertEqual(rebuilt['status'], 'human')
        self.assertTrue(rebuilt['needs_reconciliation'])
        self.assertEqual(self.q.rows[marker['key']]['status'], 'discovered')
        self.assertTrue(self.q.managed('91', HEAD))
        self.assertEqual((self.root / retry.QUARANTINE).read_bytes(), raw)
        for command in (['run-managed', '91', HEAD], ['artifact', '91', '1', HEAD]):
            result = subprocess.run(cli + command, capture_output=True)
            self.assertEqual(result.returncode, 2, result.stderr)
            self.assertIn(b'quarantined', result.stderr)
        unrelated = subprocess.run(cli + ['run-managed', '99', 'b' * 40], capture_output=True)
        self.assertEqual(unrelated.returncode, 1, unrelated.stderr)
        self.assertFalse(self.q.posts())

    def test_quarantine_write_failure_does_not_return_partial_ledger(self):
        self.add(); self.q.path.write_text(retry.encoded(self.q.rows) + 'broken\n')
        before = self.q.path.read_bytes()
        with patch.object(retry, 'atomic', side_effect=OSError('disk full')):
            with self.assertRaisesRegex(OSError, 'disk full'):
                self.q.load()
        self.assertEqual(self.q.path.read_bytes(), before)

    def test_unterminated_rejected_line_is_quarantined_only_once(self):
        self.q.path.write_bytes(b'\xff')
        for _ in range(3):
            self.q.load()
            self.assertEqual((self.root / retry.QUARANTINE).read_bytes(), b'\xff\n')

    def test_quarantined_missing_target_cannot_fall_back_to_ordinary_batch(self):
        r = self.add(kind='startup')
        self.q.path.write_text(json.dumps(dict(r, due='bad')) + '\n')
        candidates = {('12', HEAD), ('13', 'b' * 40)}
        first, blocked = retry.batch_candidates(self.root, self.q.base, self.q.now, candidates)
        self.assertEqual(first, {})
        self.assertEqual(blocked, {('12', HEAD)})
        with self.assertRaisesRegex(retry.APIError, 'quarantined'):
            retry.batch_row(self.root, 12, HEAD)
        # A surviving row is also barred from reservations and result replay.
        self.q.path.write_text(retry.encoded(self.q.rows))
        saved = retry.read_rows(self.q.path)[r['key']]
        verdict = dict(pr=12, head=HEAD, retry=dict(parent=r['key'], attempt=1, run='201'))
        self.assertFalse(retry.matching_batch_result(saved, verdict))
        retry.reserve_batch(self.root, self.q.base, [('12', HEAD, HEAD, FILE)], 1, self.q.now, '201')
        self.assertEqual(retry.reservation_rows(self.root), {})
        # Unidentifiable corruption does not widen the known target's hold.
        with self.q.path.open('ab') as ledger:
            ledger.write(b'\xff\n')
        first, blocked = retry.batch_candidates(self.root, self.q.base, self.q.now, candidates)
        self.assertEqual(first, {})
        self.assertEqual(blocked, {('12', HEAD)})

    def test_unknown_quarantine_keeps_all_five_heads_eligible_and_runs_unblocked(self):
        r = self.add(kind='startup'); self.due()
        candidates = {('12', HEAD): 'm', **{(str(n), f'{n:040x}'): 'm' for n in range(13, 17)}}
        selector = self.q.base / '.github/batch_round.py'
        shutil.copy(REPO / '.github/batch_round.py', selector)
        spec = importlib.util.spec_from_file_location('unknown_quarantine_round', selector)
        mod = importlib.util.module_from_spec(spec); spec.loader.exec_module(mod)
        cli = [sys.executable, '-I', str(REPO / 'tools/merger_retry.py')]
        for raw in (b'broken ledger', b'null', b'[]', b'{}', b'\xff', b'{"pr": ' + b'9' * 5000):
            with self.subTest(raw=raw):
                (self.root / retry.QUARANTINE).unlink(missing_ok=True)
                self.q.path.write_bytes(retry.encoded({r['key']: r}).encode() + raw + b'\n')
                warnings = io.StringIO()
                with contextlib.redirect_stderr(warnings):
                    for _ in range(2):
                        self.q.load()
                self.assertEqual(warnings.getvalue().count('skipped bad line'), 1)
                self.assertEqual((self.root / retry.QUARANTINE).read_bytes(), raw + b'\n')
                self.assertEqual(set(mod.choose(self.root, candidates, {}, {}, '', self.q.now, 5)), set(candidates))
                self.assertNotIn('needs_reconciliation', self.q.rows[r['key']])
                self.assertEqual(retry.batch_row(self.root, 12, HEAD), r)
                for run, head, status in (('91', HEAD, 0), ('99', 'b' * 40, 1)):
                    result = subprocess.run(cli + ['run-managed', run, head], capture_output=True)
                    self.assertEqual((result.returncode, result.stderr), (status, b''))

    def test_unknown_quarantine_does_not_fail_run_managed_cli(self):
        self.add(); self.q.path.write_text(retry.encoded(self.q.rows) + 'not JSON\nnull\n')
        cli = [sys.executable, '-I', str(REPO / 'tools/merger_retry.py'), 'run-managed']
        for run, head, status in (('91', HEAD, 0), ('99', 'b' * 40, 1)):
            with self.subTest(run=run):
                result = subprocess.run(cli + [run, head], capture_output=True, text=True)
                self.assertEqual(result.returncode, status, result.stderr)
                self.assertNotIn('requires reconciliation', result.stderr)

    def test_recovered_quarantine_identity_blocks_only_its_pr_head_and_run(self):
        r = self.add(kind='startup')
        candidates = {('12', HEAD), ('13', HEAD), ('12', 'b' * 40), ('14', 'c' * 40)}
        invalid = json.dumps(dict(r, due='bad')).encode() + b'\n'
        garbled = b'{"pr": 12, "head": "' + HEAD.encode() + b'", "run": "91", "due": broken\xff\n'
        cli = [sys.executable, '-I', str(REPO / 'tools/merger_retry.py')]
        for raw in (invalid, garbled):
            with self.subTest(raw=raw):
                (self.root / retry.QUARANTINE).unlink(missing_ok=True)
                self.q.path.write_bytes(raw)
                first, blocked = retry.batch_candidates(self.root, self.q.base, self.q.now, candidates)
                self.assertEqual((first, blocked), ({}, {('12', HEAD)}))
                self.assertEqual((self.root / retry.QUARANTINE).read_bytes(), raw)
                for run, head, status in (('91', HEAD, 2), ('92', HEAD, 1), ('91', 'b' * 40, 1)):
                    result = subprocess.run(cli + ['run-managed', run, head], capture_output=True)
                    self.assertEqual(result.returncode, status, result.stderr)
                # The recovered identity still prevents recreating a lost retry
                # with a fresh execution budget after a ledger rewrite.
                self.q.rows = {}; self.q.path.write_text('')
                rebuilt = self.add(kind='startup')
                self.assertEqual(rebuilt['status'], 'human')
                self.assertTrue(rebuilt['needs_reconciliation'])

    def test_fix1_restore_never_replays_checkpointed_intent(self):
        cli = [sys.executable, '-I', str(REPO / 'tools/merger_retry.py')]
        dest = self.root / 'remote'; dest.mkdir()
        for comment in (False, True):
            for error in (None, 'ambiguous timeout'):
                with self.subTest(comment=comment, error=error):
                    self.gate.unlink(missing_ok=True)
                    self.q = Fixture(self.root)
                    (self.q.base / '.github/merger-retry-comment').touch()
                    r = self.add(3 if comment else 1); self.due()
                    self.q.run['run_attempt'] = r['observed']
                    key = self.q.prepare()
                    # Also snapshot locally completed validation, if supported.
                    self.q.deadline = time.monotonic() + 1
                    self.q.submit(key)
                    self.assertFalse(self.q.posts())
                    self.q.deadline = time.monotonic() + retry.COMMAND_BUDGET
                    self.q.path.write_text(retry.encoded(self.q.rows))
                    subprocess.run(cli + ['snapshot', str(dest)], check=True, capture_output=True)
                    self.q.error = error; self.q.submit(key)
                    self.assertEqual(len(self.q.posts()), 1)
                    # Lose every local write after the pre-POST checkpoint.
                    subprocess.run(cli + ['restore', str(dest / self.q.path.name)], check=True, capture_output=True)
                    restored = Fixture(self.root); restored.load()
                    restored.now = self.q.now + 1201
                    key = restored.prepare()
                    if key: restored.submit(key)
                    self.assertFalse(restored.posts())
                    saved = restored.rows[r['key']]
                    self.assertNotIn('intent', saved)
                    self.assertTrue(saved.get('comment') == 'uncertain' if comment else saved['status'] == 'human')
                    self.assertEqual(saved['attempts'], r['attempts'])

    def test_fix1_target_quarantine_survives_newer_and_batch_runs(self):
        lost = copy.deepcopy(self.add(3))
        self.q.path.write_text(json.dumps(dict(lost, due='bad')) + '\n')
        self.q.load()
        for surviving in (False, True):
            for run, batch in (('92', None), ('b12-head', dict(parent=lost['key'], attempt=2, run='201'))):
                with self.subTest(surviving=surviving, run=run):
                    self.q.rows = {lost['key']: dict(lost, status='batch_wait', attempts=1)} if surviving else {}
                    r = self.q.add(12, HEAD, FILE, run, 1, 'fault', REASON, batch)
                    self.assertEqual(r['status'], 'human')
                    self.assertTrue(r.get('needs_reconciliation'))
                    self.q.path.write_text(retry.encoded(self.q.rows))
                    saved = retry.read_rows(self.q.path)
                    self.assertIn(lost['key'], saved)  # synthetic batch run must not corrupt the hold
                    self.assertTrue(saved[lost['key']]['needs_reconciliation'])
        newer = dict(lost, run='92', status='waiting', attempts=1)
        self.q.path.write_text(retry.encoded({newer['key']: newer}))
        self.assertTrue(retry.read_rows(self.q.path)[newer['key']].get('needs_reconciliation'))
        self.assertFalse(retry.quarantine_matches(retry.quarantine_lines(self.q.path), run='92', head=HEAD))
        self.assertFalse(retry.quarantine_matches(retry.quarantine_lines(self.q.path), pr=13, head=HEAD))

    def test_fix1_empty_head_discovery_keeps_quarantined_target_visible(self):
        lost = self.add(3)
        marker = dict(key='discover:91.1', discovery=True, run='91', head='', observed=1,
                      status='discovered', due=100, poll_after=9999999999, failures=0)
        self.q.path.write_text(json.dumps(dict(lost, due='bad')) + '\n' + json.dumps(marker) + '\n')
        saved = retry.read_rows(self.q.path)[marker['key']]
        self.assertTrue(saved.get('needs_reconciliation'))
        self.assertEqual((saved['status'], saved['due']), ('discovery', 0))
        self.assertNotIn('poll_after', saved)

    def test_fix1_unfinished_intent_rotates_and_stops(self):
        r = self.add(); self.due(); key = self.q.prepare()
        other = self.q.add(13, HEAD, FILE, '91', 1, 'fault', REASON)
        other['due'] = self.q.now
        with patch.object(self.q, 'api', side_effect=retry.BudgetExpired('slow listing')):
            self.q.submit(key)
        self.q.now += 60
        self.assertEqual(self.q.prepare(), other['key'])
        self.q.submit(other['key'])
        self.assertEqual(len(self.q.posts()), 1)
        # Always incomplete listings cannot retain an intent forever.
        for _ in range(8):
            self.q.now += retry.POLL + 1
            with patch.object(self.q, 'api', side_effect=retry.BudgetExpired('slow listing')):
                key = self.q.prepare()
                if key: self.q.submit(key)
        self.assertEqual(r['status'], 'human')
        self.assertTrue(r.get('needs_reconciliation'))
        self.assertNotIn('intent', r)
        self.assertEqual(r['attempts'], 1)

    def test_prepared_submission_expires_and_respects_local_holds(self):
        for change in ('hold', 'settled', 'expired', 'concurrent result'):
            with self.subTest(change=change):
                self.q = Fixture(self.root)
                r = self.add(); self.due(); key = self.q.prepare()
                self.q.deadline = time.monotonic() + 1
                self.q.submit(key)  # finish reads, without enough POST reserve
                self.assertFalse(self.q.posts())
                self.assertIn('validated_at', r)
                self.q.path.write_text(retry.encoded(self.q.rows)); self.q.load()
                self.q.now += 60
                self.q.deadline = time.monotonic() + retry.COMMAND_BUDGET
                self.q.calls.clear()
                if change == 'hold': (self.root / 'budget_low').touch()
                if change == 'settled': (self.root / f'done/pr.12.{HEAD}').touch()
                if change == 'expired':
                    self.q.now += 120
                    self.q.pr['state'] = 'closed'
                if change == 'concurrent result':
                    other = Fixture(self.root)
                    with other.locked(): other.add(12, HEAD, FILE, '91', 2, 'fault', REASON)
                self.q.submit(key); self.q.commit()
                self.assertFalse(self.q.posts())
                if change == 'expired':
                    self.assertEqual(self.q.rows[key]['status'], 'stale')
                    self.assertTrue(self.q.calls)
                else:
                    self.assertEqual([c[:2] for c in self.q.calls], [('actions/runs/91', 'GET')])
                if change == 'concurrent result':
                    self.assertEqual(retry.read_rows(self.q.path)[key]['attempts'], 2)
                (self.root / 'budget_low').unlink(missing_ok=True)
                (self.root / f'done/pr.12.{HEAD}').unlink(missing_ok=True)

    def test_fix1_checkpoint_push_uses_remaining_tick_deadline(self):
        import signal
        # Exercise the real state_save function, including its Git push branch.
        base = self.root / 'base'
        subprocess.run(['git', 'init', '-q', str(base)], check=True)
        for d in ('remerge', 'review-rows'): (self.root / d).mkdir()
        for f in ('queue.tsv', 'publications.tsv', 'vlog.txt', 'merger_out.txt', 'credit_retry.txt'):
            (self.root / f).touch()
        binary = self.root / 'git'
        binary.write_text('#!/bin/sh\ncase " $* " in *" push "*) echo $$ > "$PUSH_ROOT/slow-push"; sleep 30 & wait;; *) exec ' + shutil.which('git') + ' "$@";; esac\n')
        binary.chmod(0o755)
        source = (REPO / 'tools/merger_loop.sh').read_text()
        script = 'set -euo pipefail\nexport -n ROOT; unset OMA_RETRY_ROOT\nrestart_log() { echo "$*"; }\n' + function(source, 'state_save') + '\nstate_save'
        start = time.monotonic()
        env = dict(os.environ, ROOT=str(self.root), PUSH_ROOT=str(self.root), ORDER_ROWS=str(self.root / 'review-rows'),
                   CREDIT_RETRY_FILE=str(self.root / 'credit_retry.txt'),
                   PATH=str(self.root) + ':' + os.environ['PATH'], OMA_RETRY_DEADLINE=str(start + 0.6))
        with subprocess.Popen([BASH, '-c', script], env=env, text=True, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, start_new_session=True) as process:
            try:
                stdout, stderr = process.communicate(timeout=3)
            except subprocess.TimeoutExpired:
                # GNU timeout in the old implementation creates another group.
                child = self.root / 'slow-push'
                if child.exists():
                    with contextlib.suppress(ProcessLookupError):
                        os.killpg(os.getpgid(int(child.read_text())), signal.SIGKILL)
                os.killpg(process.pid, signal.SIGKILL)
                process.communicate()
                self.fail('state_save push exceeded the shared tick deadline')
        self.assertEqual(process.returncode, 1, (stdout, stderr))
        self.assertLess(time.monotonic() - start, 2)

    def test_fix2_busy_checkpoint_locks_skip_save_and_post_this_tick(self):
        import fcntl
        import signal
        base = self.root / 'base'
        subprocess.run(['git', 'init', '-q', str(base)], check=True)
        for d in ('remerge', 'review-rows'): (self.root / d).mkdir()
        for f in ('queue.tsv', 'publications.tsv', 'vlog.txt', 'merger_out.txt', 'credit_retry.txt'):
            (self.root / f).touch()
        r = self.add(); self.due(); self.q.prepare()
        r['poll_after'] = 0
        source = (REPO / 'tools/merger_loop.sh').read_text()
        script = '''set -euo pipefail
source "$ROOT/base/tools/merger_retry.sh"
restart_log() { echo "$*"; }
merger_retry_cmd() {
  echo "$1" >> "$ROOT/commands"
  OMA_RETRY_ROOT="$ROOT" python3 -I "$ROOT/base/tools/merger_retry.py" "$@"
}
''' + function(source, 'state_save') + '\nmerger_retry_tick'
        env = dict(os.environ, ROOT=str(self.root), ORDER_ROWS=str(self.root / 'review-rows'),
                   CREDIT_RETRY_FILE=str(self.root / 'credit_retry.txt'))
        for name in ('review-checkpoint.lock', 'publications.tsv', 'writer-receipt.lock'):
            with self.subTest(lock=name):
                self.q.path.write_text(retry.encoded(self.q.rows))
                (self.root / 'commands').write_text('')
                (self.root / 'merger-retry-tick').unlink(missing_ok=True)
                with (self.root / name).open('a') as lock:
                    fcntl.flock(lock, fcntl.LOCK_EX)
                    start = time.monotonic()
                    with subprocess.Popen([BASH, '-c', script], env=env, text=True, stdout=subprocess.PIPE,
                                          stderr=subprocess.PIPE, start_new_session=True) as process:
                        timed_out = False
                        try:
                            stdout, stderr = process.communicate(timeout=2)
                        except subprocess.TimeoutExpired:
                            timed_out = True
                            os.killpg(process.pid, signal.SIGKILL)
                            stdout, stderr = process.communicate()
                    elapsed = time.monotonic() - start
                print(f'busy checkpoint: lock={name}, seconds={elapsed:.3f}, timed_out={timed_out}')
                self.assertFalse(timed_out, f'{name} waited beyond the short checkpoint budget')
                self.assertLess(elapsed, 2)
                self.assertNotEqual(process.returncode, 0, (stdout, stderr))
                self.assertEqual((self.root / 'commands').read_text().splitlines(),
                                 ['prepare', 'checkpoint-needed'])
                saved = retry.read_rows(self.q.path)[r['key']]
                self.assertEqual(saved['intent'], 'rerun')
                self.assertFalse(saved.get('checkpointed'))
                self.assertFalse(self.gate.exists())

    def test_cached_validation_rechecks_run_only_before_rerun_posts(self):
        for comment in (False, True):
            for change in ('unchanged', 'new queued', 'new completed', 'running', 'success',
                           'unreadable', 'malformed', 'HTTP 429', 'HTTP 403', 'timeout'):
                with self.subTest(comment=comment, change=change):
                    self.gate.unlink(missing_ok=True)
                    self.q = Fixture(self.root)
                    (self.q.base / '.github/merger-retry-comment').touch()
                    attempt = 3 if comment else 1
                    self.q.run['run_attempt'] = attempt
                    r = self.add(attempt); self.due(); key = self.q.prepare()
                    self.q.deadline = time.monotonic() + 1
                    self.q.submit(key)
                    self.assertFalse(self.q.posts())
                    self.assertIn('validated_at', r)
                    r['checkpointed'] = True
                    self.q.now += 60
                    self.q.deadline = time.monotonic() + retry.COMMAND_BUDGET
                    self.q.calls.clear()
                    if change.startswith('new '):
                        self.q.run.update(run_attempt=attempt + 1, jobs=[dict(started_at='2026-12-23T00:00:00Z')],
                                          status='queued' if change == 'new queued' else 'completed',
                                          conclusion=None if change == 'new queued' else 'success')
                    if change == 'running': self.q.run.update(status='in_progress', conclusion=None)
                    if change == 'success': self.q.run['conclusion'] = 'success'
                    original = self.q.api
                    def api(endpoint, method='GET', body=None):
                        if endpoint == 'actions/runs/91' and method == 'GET':
                            if change == 'unreadable':
                                self.q.calls.append((endpoint, method, body)); return None
                            if change == 'malformed':
                                self.q.calls.append((endpoint, method, body)); return {}
                            if change.startswith('HTTP ') or change == 'timeout':
                                self.q.calls.append((endpoint, method, body))
                                raise (retry.BudgetExpired if change == 'timeout' else retry.APIError)(change)
                        return original(endpoint, method, body)
                    with patch.object(self.q, 'api', side_effect=api):
                        self.q.submit(key)
                    if comment:
                        self.assertEqual(len(self.q.calls), 1)
                        self.assertEqual(self.q.calls[0][:2], ('issues/12/comments', 'POST'))
                        self.assertEqual(r['comment'], 'sent')
                        self.assertNotIn('intent', r)
                        continue
                    self.assertEqual(self.q.calls[0][:2], ('actions/runs/91', 'GET'))
                    self.assertEqual(len(self.q.posts()), int(change == 'unchanged'))
                    if change == 'unchanged':
                        self.assertEqual(len(self.q.calls), 2)  # fresh run read, then POST
                    elif change == 'timeout':
                        self.assertEqual(r['intent'], 'comment' if comment else 'rerun')
                        self.assertEqual(r['poll_after'], self.q.now + 60)
                    else:
                        self.assertNotIn('intent', r)
                        self.assertNotIn('validated_at', r)
                        self.assertEqual(r['attempts'], attempt)
                    if not comment and change == 'new completed':
                        self.q.now = r['poll_after']
                        self.assertFalse(self.q.prepare())
                        self.assertEqual((r['status'], r['attempts'], r['watch_ready']),
                                         ('result_wait', attempt + 1, attempt + 1))
                        self.assertFalse(self.q.posts())

    def test_fix3_exhausted_batch_posts_comment_with_original_startup_failure(self):
        (self.q.base / '.github/merger-retry-comment').touch()
        self.q.run['conclusion'] = 'startup_failure'
        r = self.add(kind='startup')
        for attempt in range(1, 4):
            self.q.add(12, HEAD, FILE, 'batch', 3, 'fault', REASON,
                       batch=dict(parent=r['key'], attempt=attempt, run=str(200 + attempt)))
        self.assertEqual((r['status'], r['kind'], r['run'], r['observed'], r['attempts']),
                         ('exhausted', 'batch', '91', 1, 3))
        key = self.q.prepare()
        self.assertEqual(key, r['key'])
        r['checkpointed'] = True
        self.q.calls.clear()
        self.q.submit(key)
        self.assertEqual(len(self.q.posts()), 1)
        self.assertEqual(self.q.posts()[0][:2], ('issues/12/comments', 'POST'))
        self.assertNotIn(('actions/runs/91', 'GET', None), self.q.calls)
        self.assertEqual(r['comment'], 'sent')
        self.assertNotIn('intent', r)
        for run in ('91', '201', '202', '203'):
            self.assertIn(f'/actions/runs/{run}', self.q.posts()[0][2])
        self.q.path.write_text(retry.encoded(self.q.rows))
        self.q.load()
        for _ in range(3):
            self.q.now += retry.POLL
            self.assertEqual(self.q.prepare(), '')
        self.assertEqual(len(self.q.posts()), 1)
        self.assertEqual(self.q.rows[key]['status'], 'exhausted')

    def test_fix3_slow_comment_validation_resumes_after_four_reads(self):
        (self.q.base / '.github/merger-retry-comment').touch()
        r = self.add(3)
        self.q.run['run_attempt'] = 3
        key = self.q.prepare()
        self.assertEqual(key, r['key'])
        r['checkpointed'] = True
        self.q.path.write_text(retry.encoded(self.q.rows))
        clock, requests, elapsed = [1000.0], [], []
        fixture = self.q

        class Request:
            returncode, pid = 0, 999999

            def __init__(self, cmd, **kwargs):
                self.endpoint = cmd[cmd.index('api') + 1].removeprefix('repos/o/r/')
                self.method = 'POST' if '-X' in cmd else 'GET'
                self.finished = False
                requests.append((self.method, self.endpoint))

            def __enter__(self): return self
            def __exit__(self, *args): pass

            def communicate(self, timeout=None):
                if self.finished: return '', ''
                self.finished = True
                duration = min(1.65, timeout)
                clock[0] += duration
                if duration < 1.65:
                    raise subprocess.TimeoutExpired(self.endpoint, timeout)
                return json.dumps(fixture.api(self.endpoint, self.method)), ''

        with patch.object(retry.time, 'monotonic', side_effect=lambda: clock[0]), \
                patch.object(retry.subprocess, 'Popen', Request), patch.object(retry.os, 'killpg'):
            for tick in range(retry.MAX_RESUMES + 1):
                start = clock[0] = 1000.0 + 100 * tick
                now = fixture.now + retry.POLL + 60 * tick
                with patch.dict(os.environ, OMA_RETRY_DEADLINE=str(start + retry.COMMAND_BUDGET)):
                    q = retry.Retry(self.root, now=now); q.load()
                    prepared = q.prepare(); q.commit()
                    if prepared:
                        q = retry.Retry(self.root, now=now); q.load()
                        q.submit(prepared); q.commit()
                    elapsed.append(round(clock[0] - start, 3))
                    self.assertLessEqual(clock[0] - start, retry.COMMAND_BUDGET + 0.000001)
                if any(method == 'POST' for method, _ in requests):
                    break
        saved = retry.read_rows(self.q.path)[key]
        self.assertEqual([x for x in requests if x[0] == 'POST'],
                         [('POST', 'issues/12/comments')], saved)
        self.assertEqual(elapsed, [6.6, 1.65])
        self.assertEqual(sum(method == 'GET' for method, _ in requests), 4)
        self.assertNotIn(('GET', 'actions/runs/91'), requests)
        self.assertEqual((saved['status'], saved['comment'], saved['attempts']), ('exhausted', 'sent', 3))
        self.assertNotIn('intent', saved)
        self.assertFalse(saved.get('needs_reconciliation'))

    def test_fix2_ready_intents_lead_rotation_without_reordering_the_rest(self):
        r = self.add(); self.due(); self.q.prepare()
        r.update(checkpointed=True, validated_at=self.q.now, selected_at=self.q.now, poll_after=self.q.now + 60)
        others = [self.q.add(n, HEAD, FILE, '91', 1, 'fault', REASON) for n in (13, 14)]
        for other in others: other['due'] = self.q.now
        self.q.now += 60
        self.assertEqual(self.q.prepare(), r['key'])
        self.q.submit(r['key'])
        self.assertEqual(len(self.q.posts()), 1)
        self.q.now += 60
        self.assertEqual(self.q.prepare(), others[0]['key'])
        self.q.now += 60
        self.assertEqual(self.q.prepare(), others[1]['key'])

    def test_fix2_real_ticks_include_checkpoint_time_and_drain_three_rows(self):
        # A shared deterministic clock follows every real shell/CLI invocation.
        # Only gh processes and the checkpoint service are simulated.
        driver = self.root / 'python3'
        driver.write_text("#!" + sys.executable + "\n" + r'''
import json, os, pathlib, subprocess, sys
root = pathlib.Path(os.environ['ROOT'])
sys.path.insert(0, str(root / 'base/tools'))
import merger_retry as retry
clock = root / 'clock'
def monotonic(): return float(clock.read_text())
retry.time.monotonic = monotonic
retry.time.time = lambda: int(os.environ['NOW'])
class Request:
    returncode, pid = 0, 999999
    def __init__(self, cmd, **kwargs):
        self.endpoint = cmd[cmd.index('api') + 1]
        self.method = 'POST' if '-X' in cmd else 'GET'
        self.finished = False
        with (root / 'requests').open('a') as f: f.write(self.method + ' ' + self.endpoint + '\n')
    def __enter__(self): return self
    def __exit__(self, *args): pass
    def communicate(self, timeout=None):
        if self.finished: return '', ''
        self.finished = True
        latency = float(os.environ['LATENCY'])
        duration = min(latency, timeout)
        clock.write_text(str(monotonic() + duration))
        if duration < latency: raise subprocess.TimeoutExpired(self.endpoint, timeout)
        if self.method == 'POST': data = None
        elif '/files?' in self.endpoint: data = [{'filename': 'proofs/example.lean'}]
        elif '/pulls/' in self.endpoint: data = {'state': 'open', 'head': {'sha': 'a'*40}, 'base': {'ref': 'main'}}
        elif '/workflows/' in self.endpoint: data = {'workflow_runs': []}
        else: data = {'id': int(self.endpoint.rsplit('/', 1)[1]), 'run_attempt': 1, 'status': 'completed', 'conclusion': 'failure', 'path': '.github/workflows/check-proof.yml'}
        return json.dumps(data), ''
retry.subprocess.Popen = Request
retry.os.killpg = lambda *args: None
sys.argv = sys.argv[2:]
if sys.argv[0] == '-c': exec(sys.argv[1])
else:
    try: sys.exit(retry.main())
    except retry.APIError as error:
        print(error, file=sys.stderr); sys.exit(2)
''')
        driver.chmod(0o755)
        script = '''set -euo pipefail
source "$ROOT/base/tools/merger_retry.sh"
date() { echo "$NOW"; }
state_save() {
  echo save >> "$ROOT/saves"
  merger_retry_cmd snapshot "$ROOT/remote"
  python3 -I -c 'clock.write_text(str(monotonic() + 1.4))'
}
merger_retry_tick
'''
        (self.root / 'remote').mkdir()
        for latency, cadence, count in ((1.4, 60, 1), (1.65, 60, 3), (1.65, 65, 3)):
            with self.subTest(latency=latency, cadence=cadence, rows=count):
                self.gate.unlink(missing_ok=True)
                self.q = Fixture(self.root)
                now = int(time.time())
                rows = [self.q.add(12 + n, HEAD, FILE, str(91 + n), 1, 'fault', REASON) for n in range(count)]
                for r in rows: r['due'] = now - 1
                self.q.path.write_text(retry.encoded(self.q.rows))
                (self.root / 'requests').write_text('')
                (self.root / 'saves').write_text('')
                elapsed = []
                for tick in range(18):
                    (self.root / 'merger-retry-tick').unlink(missing_ok=True)
                    (self.root / 'clock').write_text('1000')
                    env = dict(os.environ, ROOT=str(self.root), LATENCY=str(latency), NOW=str(now + cadence * tick),
                               PATH=str(self.root) + ':' + os.environ['PATH'])
                    result = subprocess.run([BASH, '-c', script], env=env, capture_output=True, text=True)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    elapsed.append(round(float((self.root / 'clock').read_text()) - 1000, 3))
                    self.assertLessEqual(elapsed[-1], 8.000001)
                    requests = (self.root / 'requests').read_text().splitlines()
                    if sum(x.startswith('POST ') for x in requests) == count: break
                posts = [x for x in requests if x.startswith('POST ')]
                saves = (self.root / 'saves').read_text().splitlines()
                print(f'checkpoint simulation: latency={latency}, cadence={cadence}, rows={count}, '
                      f'ticks={elapsed}, saves={len(saves)}, POSTs={len(posts)}')
                self.assertEqual(set(posts), {f"POST repos/o/r/actions/runs/{r['run']}/rerun" for r in rows})
                self.assertEqual(len(posts), count)
                self.assertEqual(len(saves), count)
                saved = retry.read_rows(self.q.path)
                for r in rows:
                    self.assertNotIn('intent', saved[r['key']])
                    self.assertFalse(saved[r['key']].get('needs_reconciliation'))
                    self.assertEqual(saved[r['key']]['status'], 'pending')
                    self.assertEqual(saved[r['key']]['attempts'], 1)

    def test_post_requires_minimum_budget_for_reruns_and_comments(self):
        for remaining in (0, 0.25, 1.499):
            with self.subTest(remaining=remaining):
                q = retry.Retry(self.root); q.deadline = 100 + remaining
                with patch.object(retry.time, 'monotonic', return_value=100), \
                        patch.object(retry.subprocess, 'Popen') as popen:
                    with self.assertRaises(retry.BudgetExpired):
                        q.api('example', 'POST')
                    popen.assert_not_called()
        for comment in (False, True):
            q = Fixture(self.root)
            r = q.add(12, HEAD, FILE, '91', 3 if comment else 1, 'fault', REASON)
            q.run['run_attempt'] = r['observed']
            (q.base / '.github/merger-retry-comment').touch()
            q.now = r['due']; key = q.prepare()
            q.deadline = time.monotonic() + 1
            q.submit(key)
            self.assertFalse(q.posts())
            self.assertEqual(r['intent'], 'comment' if comment else 'rerun')
            self.assertIn('pending_at', r)
            self.assertEqual(r.get('comment'), 'pending' if comment else None)
            self.assertEqual(r['status'], 'exhausted' if comment else 'pending')
            self.assertFalse(self.gate.exists())
            q.now = r['poll_after']; q.deadline = time.monotonic() + retry.COMMAND_BUDGET
            q.submit(q.prepare())
            self.assertEqual(len(q.posts()), 1)
            self.gate.unlink(missing_ok=True)

    def test_expired_submit_keeps_unclaimed_intent_for_next_tick(self):
        r = self.add(); self.due(); key = self.q.prepare()
        with patch.object(self.q, 'api', side_effect=retry.BudgetExpired('budget')):
            self.q.submit(key)
        self.assertEqual((r['status'], r['attempts'], r['intent']), ('pending', 1, 'rerun'))
        self.assertEqual(r['poll_after'], self.q.now + 60)
        self.assertFalse(self.q.posts())
        # Expiry immediately after the durable claim is also known not to
        # have sent a request; real POST timeouts remain ambiguous elsewhere.
        self.q.now = r['poll_after']; key = self.q.prepare()
        original = self.q.api
        def api(endpoint, method='GET', body=None):
            if method == 'POST':
                raise retry.BudgetExpired('budget')
            return original(endpoint, method, body)
        with patch.object(self.q, 'api', side_effect=api):
            self.q.submit(key)
        self.assertEqual((r['status'], r['attempts']), ('waiting', 1))
        self.assertNotIn('pending_at', r)
        self.assertFalse(self.q.posts())

    def test_runner_latency_eventually_posts_within_shared_eight_second_ticks(self):
        # Exercise real api()/prepare()/submit() across fresh CLI-like objects.
        # Requests take 1.4 s, including each of the four validation reads.
        r = self.add(); self.due()
        self.q.path.write_text(retry.encoded(self.q.rows))
        clock, requests, elapsed = [1000.0], [], []
        fixture = self.q

        class Request:
            returncode, pid = 0, 999999

            def __init__(self, cmd, **kwargs):
                self.endpoint = cmd[cmd.index('api') + 1].removeprefix('repos/o/r/')
                self.method = 'POST' if '-X' in cmd else 'GET'
                self.finished = False
                requests.append((self.method, self.endpoint))

            def __enter__(self): return self
            def __exit__(self, *args): pass

            def communicate(self, timeout=None):
                if self.finished: return '', ''  # drain after killing a timed-out child
                self.finished = True
                duration = min(1.4, timeout)
                clock[0] += duration
                if duration < 1.4:
                    raise subprocess.TimeoutExpired(self.endpoint, timeout)
                return json.dumps(fixture.api(self.endpoint, self.method)), ''

        with patch.object(retry.time, 'monotonic', side_effect=lambda: clock[0]), \
                patch.object(retry.subprocess, 'Popen', Request), patch.object(retry.os, 'killpg'):
            for tick in range(3):
                start = clock[0] = 1000.0 + 100 * tick
                with patch.dict(os.environ, OMA_RETRY_DEADLINE=str(start + 8)):
                    now = self.q.now + (retry.POLL + 1) * tick
                    prepare = retry.Retry(self.root, now=now); prepare.load()
                    key = prepare.prepare(); prepare.commit()
                    if key:
                        submit = retry.Retry(self.root, now=now); submit.load()
                        submit.submit(key); submit.commit()
                    elapsed.append(round(clock[0] - start, 3))
                    self.assertLessEqual(clock[0] - start, 8.000001)
                if any(method == 'POST' for method, _ in requests):
                    break
        posts = sum(method == 'POST' for method, _ in requests)
        print(f'budget simulation: ticks={elapsed}, GETs={len(requests) - posts}, POSTs={posts}')
        self.assertEqual(posts, 1)
        self.assertEqual(elapsed, [8.0, 7.0])
        saved = retry.read_rows(self.q.path)[r['key']]
        self.assertEqual((saved['status'], saved['attempts']), ('pending', 1))
        self.assertNotIn('intent', saved)  # the claimed POST cannot be replayed

    def test_api_deadline_kills_shell_children_and_bounds_shared_tick(self):
        # An inherited pipe held by a grandchild used to defeat shell timeout.
        binary = self.root / 'slow-gh'
        binary.write_text('#!/bin/sh\nsleep 30 &\nwait\n')
        binary.chmod(0o755)
        start = time.monotonic()
        with patch.dict(os.environ, GH_BIN=str(binary)), patch.object(retry, 'API_TIMEOUT', 0.2):
            q = retry.Retry(self.root)
            with self.assertRaisesRegex(retry.APIError, 'ambiguous timeout'):
                q.api('example', 'POST')
        self.assertLess(time.monotonic() - start, 2)
        deadline = time.monotonic() + 0.25
        with patch.dict(os.environ, OMA_RETRY_DEADLINE=str(deadline)), \
                patch.object(retry.subprocess, 'Popen') as popen:
            for _ in range(3):
                self.assertLessEqual(retry.Retry(self.root).deadline, deadline)
            with patch.object(retry.time, 'monotonic', return_value=deadline + 1):
                with self.assertRaises(retry.BudgetExpired):
                    retry.Retry(self.root).api('example')
            popen.assert_not_called()
        self.assertLessEqual(retry.Retry(self.root).deadline - time.monotonic(), 8)

    def test_slow_api_tick_is_bounded_and_retries_without_spending_attempts(self):
        r = self.add(); r['due'] = int(time.time()) - 1
        self.q.path.write_text(retry.encoded(self.q.rows))
        script = '''set -euo pipefail
gh() { sleep 30; }; export -f gh
source "$ROOT/base/tools/merger_retry.sh"
state_save() { echo unexpected-save; return 1; }
merger_retry_tick
'''
        start = time.monotonic()
        result = subprocess.run([BASH, '-c', script], env=dict(os.environ, ROOT=str(self.root)),
                                capture_output=True, text=True, timeout=6)
        self.assertLess(time.monotonic() - start, 4)
        self.assertEqual((result.returncode, result.stdout), (0, ''), result.stderr)
        saved = retry.read_rows(self.q.path)[r['key']]
        self.assertEqual((saved['status'], saved['attempts']), (r['status'], r['attempts']))
        self.assertGreater(saved['poll_after'], int(time.time()))
        self.assertEqual(saved['note'], 'retry read timed out; retry next tick')
        self.assertEqual((self.root / 'watch.txt').read_text(), '')

    def test_busy_ledger_lock_defers_without_waiting(self):
        import fcntl
        with (self.root / 'merger-retry.lock').open('a') as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            start = time.monotonic()
            with self.assertRaisesRegex(retry.APIError, 'busy'):
                with self.q.locked():
                    self.fail('lock acquired')
            self.assertLess(time.monotonic() - start, 1)

    def test_network_readers_leave_ledger_unlocked_and_readonly(self):
        self.add(); self.q.path.write_text(retry.encoded(self.q.rows))
        self.q.load()
        original = self.q.api
        def api(endpoint, *args):
            # Another process must be able to ingest while this request waits.
            path = self.root / 'incoming'; path.write_text('92\t\t1\turl\tdate\tstartup_failure\t\n')
            result = subprocess.run([sys.executable, '-I', str(REPO / 'tools/merger_retry.py'), 'ingest', str(path)],
                                    text=True, capture_output=True, timeout=3)
            self.assertEqual(result.returncode, 0, result.stderr)
            return original(endpoint, *args)
        self.q.api = api; self.due(); self.q.prepare(); self.q.commit()
        self.assertIn('discover:92.1', retry.read_rows(self.q.path))
        before = self.q.path.stat().st_mtime_ns
        dest = self.root / 'snapshot'; dest.mkdir()
        for command in (['snapshot', str(dest)], ['run-managed', '91', HEAD], ['artifact', '99', '1', HEAD]):
            result = subprocess.run([sys.executable, '-I', str(REPO / 'tools/merger_retry.py'), *command],
                                    text=True, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.q.path.stat().st_mtime_ns, before)


    def test_real_round_reserves_selected_heads_but_not_left_entries(self):
        r = self.add(kind='startup')
        left_head = 'b' * 40
        self.q.add(13, left_head, FILE, '93', 1, 'startup')
        self.due()
        out, previous = self.census()
        selector = self.q.base / '.github/batch_round.py'
        shutil.copy(REPO / '.github/batch_round.py', selector)
        (selector.parent / 'batch-check-round').write_text('20\n')
        spec = importlib.util.spec_from_file_location('retry_round_publish', selector)
        mod = importlib.util.module_from_spec(spec); spec.loader.exec_module(mod)
        import batch_routes
        selected = [('12', HEAD, HEAD, FILE)]
        with patch.dict(os.environ, OUT=str(out), SOURCE=str(out / 'source'), GITHUB_RUN_ID='201',
                        GITHUB_OUTPUT=str(out / 'output')), patch.object(mod, 'complete_census'), \
                patch.object(mod, 'size', return_value=2), patch.object(mod.time, 'time', return_value=self.q.now), \
                patch.object(mod, 'read_round', return_value=(selected, [], {('13', left_head): mod.STALE})), \
                patch.object(mod, 'pack', return_value=HEAD), patch.object(mod, 'local', return_value=HEAD), \
                patch.object(batch_routes, 'hints', return_value={}):
            mod.main()
        reservations = retry.reservation_rows(out)
        self.assertEqual(set(reservations), {r['key']})
        self.assertEqual((reservations[r['key']]['run'], reservations[r['key']]['shard']), ('201', 0))
        # Both rows enter tried.tsv; only the actual selection is reserved.
        self.assertIn(f'13\t{left_head}', (out / 'tried.tsv').read_text())
        first, blocked = retry.batch_candidates(out, self.q.base, self.q.now)
        self.assertIn(('13', left_head), first)
        self.assertIn(('12', HEAD), blocked)
        self.assertEqual(r['attempts'], 0)

    def test_cli_discovery_and_artifact_network_are_outside_ledger_lock(self):
        binary = self.root / 'gh'
        binary.write_text('''#!/usr/bin/env python3
import fcntl, json, os, pathlib, sys
root = pathlib.Path(os.environ['OMA_RETRY_ROOT'])
with (root / 'merger-retry.lock').open('a') as lock:
    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
ep = sys.argv[2]
h = 'a' * 40
if '/files?' in ep: data = [{'filename':'proofs/example.lean'}]
elif '/pulls/' in ep: data = {'state':'open', 'head':{'sha':h}, 'base':{'ref':'main'}}
elif '/artifacts?' in ep: data = {'artifacts':[{'id':44, 'name':'verdict', 'expired':False, 'created_at':'2026-12-23T12:00:00Z'}]}
else: data = {'id':91, 'run_attempt':1, 'status':'completed', 'conclusion':'startup_failure',
    'path':'.github/workflows/check-proof.yml', 'head_sha':h, 'run_started_at':'2026-12-23T12:00:00Z',
    'pull_requests':[{'number':12, 'head':{'sha':h}}]}
print(json.dumps(data))
''')
        binary.chmod(0o755)
        env = dict(os.environ, PATH=str(self.root) + os.pathsep + os.environ['PATH'])
        cmd = [sys.executable, '-I', str(REPO / 'tools/merger_retry.py')]
        result = subprocess.run(cmd + ['discover', '91', HEAD, '1'], env=env, text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        saved = self.q.path.read_bytes(); stamp = self.q.path.stat().st_mtime_ns
        self.assertEqual(next(iter(retry.read_rows(self.q.path).values()))['status'], 'batch_wait')
        result = subprocess.run(cmd + ['artifact', '91', '1', HEAD], env=env, text=True, capture_output=True)
        self.assertEqual((result.returncode, result.stdout), (0, '44\n'), result.stderr)
        self.assertEqual(self.q.path.read_bytes(), saved)
        self.assertEqual(self.q.path.stat().st_mtime_ns, stamp)



if __name__ == '__main__':
    unittest.main(verbosity=2)
