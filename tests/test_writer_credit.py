"""Ensure durable settlement only releases credits with a site acknowledgement.

Phase C1b: with OMA_CREDIT_BATCH=1 the claimed rows go through the bulk credit path (credit.sh CREDIT_PREPARE, then
credit_batch's chunks of 30 with per-item answers) and are acknowledged in one statement per chunk. The DB cases
(OMA_TEST_HANDOFF_DB=1, an isolated Postgres with migration 028 or 035) run the real claim and acknowledgement."""
import contextlib
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import threading
import time
from types import SimpleNamespace
import unittest
from unittest.mock import patch
from uuid import uuid4

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import credit_batch
import writer_credit as credit

HANDOFF_DB = os.environ.get('OMA_TEST_HANDOFF_DB') == '1'
PSQL = ['psql', '-XAtq', '-v', 'ON_ERROR_STOP=1']


def sql(query):
    return subprocess.check_output(PSQL, input=query, text=True).strip()


def has_store():
    return HANDOFF_DB and sql("select to_regclass('merger_handoff.credit') is not null;") == 't'


def rows_of(numbers):
    return [dict(id=n, pr=1000 + n, head=f'{n:040x}', merge=f'{n + 5000:040x}') for n in numbers]


def answer_all(states):
    """A fake /api/verdict/batch: answers each chunk item by the PR's wanted state ('ok', 'refused', 'owed' or None
    for an item the server leaves out of its answer)."""
    sent = []

    def post(items):
        sent.append([item['pr'] for item in items])
        results = []
        for index, item in enumerate(items):
            state = states.get(item['pr'], 'ok')
            if state == 'ok':
                results.append({'index': index, 'status': 200, 'body': {'ok': True}})
            elif state == 'refused':
                results.append({'index': index, 'status': 409, 'body': {'error': 'unknown_problem'}})
            elif state == 'owed':
                results.append({'index': index, 'status': 503, 'body': {'error': 'db_busy'}})
        return {'results': results}
    return post, sent


def failing_github(directory):
    """Round 8: a fake gh in PATH that answers every call with a failure (no network) and logs it, one line a call.
    Returns (the environment to patch in, a function counting the calls so far)."""
    directory = Path(directory)
    (directory / 'bin').mkdir()
    (directory / 'bin/gh').write_text('#!/bin/bash\necho "$*" >> "$GH_LOG"\ncat > /dev/null\nexit 1\n')
    (directory / 'bin/gh').chmod(0o755)
    log = directory / 'gh.log'
    env = dict(REPO='o/r', GH_LOG=str(log), PATH=f"{directory / 'bin'}:{os.environ['PATH']}")
    return env, lambda: len(log.read_text().splitlines()) if log.exists() else 0


def prepared(root, row, inputs, **_):
    return {'pr': row['pr'], 'oidc': '', 'merged': True, 'files': []}


class DurableCreditTest(unittest.TestCase):
    def setUp(self):
        for name in ('OMA_CREDIT_BATCH', 'OMA_WRITER_CREDIT_CLAIM'):
            patcher = patch.dict(os.environ)
            patcher.start()
            self.addCleanup(patcher.stop)
            os.environ.pop(name, None)
        # Round 7: these cases run on a fake store with 037's queue; release and defer are recorded here (the real
        # statements run in CreditQueueStoreTest).
        self.released, self.deferred = [], []
        for name, mock in (
                ('queue_ready', dict(return_value='ready')),
                ('release', dict(side_effect=lambda rows, token: (rows and self.released.append(
                    sorted(r['id'] for r in rows))) or len(rows))),
                ('defer', dict(side_effect=lambda ids, token: (ids and self.deferred.append(sorted(ids))) or {})),
                ('unresolved', dict(return_value=0))):
            patcher = patch.object(credit, name, create=True, **mock)   # (create: to run these against older tools)
            setattr(self, name, patcher.start())
            self.addCleanup(patcher.stop)

    def test_match_and_retry_are_bounded(self):
        rows = [dict(id=n, pr=n, head='a' * 40, merge=f'{n:040x}') for n in range(1, 10)]
        matched = {b'9': ({}, [])}
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            with (patch.object(credit, 'claim', return_value=rows) as claim,
                  patch.object(credit, 'batch_inputs', return_value=matched) as batch,
                  patch.object(credit, 'settle', side_effect=lambda root, row, inputs, **_: row['pr'] == 9) as settle,
                  patch.object(credit, 'store', return_value='t') as store):
                self.assertEqual(credit.process(root), (9, 1))
                self.assertEqual(sorted(call.args[1]['pr'] for call in settle.call_args_list), [1, 2, 3, 4, 9])
                self.assertEqual(batch.call_args.kwargs['exact'][b'9'], ('a' * 40, f'{9:040x}'))
                store.assert_called_once_with(f"SELECT merger_handoff.acknowledge_credit(9, {credit.literal(claim.call_args.args[0])}::uuid);")
                self.assertEqual(claim.call_args.args[1], 32)   # switch off: today's claim
                (root / 'budget_low').touch()
                self.assertEqual(credit.process(root), (0, 0))
                claim.assert_called_once()

    def test_claim_size(self):
        self.assertEqual(credit.claim_size(), 32)
        os.environ['OMA_CREDIT_BATCH'] = '1'
        self.assertEqual(credit.claim_size(), 400)
        for value, size in (('450', 450), ('9999', 500), ('1', 1), ('0', 400), ('-5', 400), ('x', 400), ('', 400)):
            os.environ['OMA_WRITER_CREDIT_CLAIM'] = value
            self.assertEqual(credit.claim_size(), size, value)
        os.environ['OMA_CREDIT_BATCH'] = '0'
        os.environ['OMA_WRITER_CREDIT_CLAIM'] = '64'
        self.assertEqual(credit.claim_size(), 32)   # (round 7: the variable is read only with the switch on)
        with patch.object(credit, 'store', return_value='') as store:
            credit.claim('t', 400)
        self.assertIn('claim_credit(', store.call_args.args[0])
        self.assertTrue(store.call_args.args[0].endswith('::uuid, 400) c;'))

    def test_bulk_partial_failure_keeps_each_items_own_answer(self):
        # 70 rows: three chunks of 30/30/10. Row 3 cannot be prepared, row 5 is refused, row 40 stays owed and row 64 is
        # missing from its chunk's answer: none of them is acknowledged; every other row is, one statement per chunk.
        os.environ['OMA_CREDIT_BATCH'] = '1'
        rows = rows_of(range(1, 71))
        post, sent = answer_all({1005: 'refused', 1040: 'owed', 1064: None})
        acked = []

        def store(query):
            if 'claim_credit' in query:
                return '\n'.join(json.dumps(row) for row in rows)
            acked.append(query)
            ids = query.split('ARRAY[')[1].split(']')[0].split(',')
            return '\n'.join(ids)
        everything = {str(row['pr']).encode(): ({}, []) for row in rows}
        with TemporaryDirectory() as temporary, \
                patch.object(credit, 'store', side_effect=store), \
                patch.object(credit, 'batch_inputs', side_effect=lambda numbers, exact, **_: {n: everything[n] for n in numbers}), \
                patch.object(credit, 'prepare', side_effect=lambda root, row, inputs, **_: None if row["pr"] == 1003 else prepared(root, row, inputs)), \
                patch.object(credit_batch, 'post', side_effect=post), \
                patch.object(credit, 'settle', side_effect=AssertionError('no per-row credit.sh send under bulk')):
            self.assertEqual(credit.process(Path(temporary)), (70, 70 - 4))
        # chunks of 30 claimed rows: row 3 is not prepared, so the first chunk sends 29 items
        self.assertEqual([len(chunk) for chunk in sent], [29, 30, 10])
        self.assertEqual(len(acked), 3)
        settled = {int(i) for query in acked for i in query.split('ARRAY[')[1].split(']')[0].split(',')}
        self.assertEqual(settled, set(range(1, 71)) - {3, 5, 40, 64})
        self.assertTrue(all('acknowledge_credit(a.i, ' in query for query in acked))

    def test_bulk_transport_error_acknowledges_nothing_and_disabled_server_falls_back(self):
        os.environ['OMA_CREDIT_BATCH'] = '1'
        rows = rows_of(range(1, 4))
        inputs = {str(row['pr']).encode(): ({}, []) for row in rows}

        def run(post, single):
            acked = []

            def store(query):
                if 'claim_credit' in query:
                    return '\n'.join(json.dumps(row) for row in rows)
                acked.append(query)
                return '\n'.join(query.split('ARRAY[')[1].split(']')[0].split(','))
            with TemporaryDirectory() as temporary, patch.object(credit, 'store', side_effect=store), \
                    patch.object(credit, 'batch_inputs', return_value=inputs), \
                    patch.object(credit, 'prepare', side_effect=prepared), \
                    patch.object(credit_batch, 'post', side_effect=post), \
                    patch.object(credit_batch, 'post_single', side_effect=single):
                return credit.process(Path(temporary)), acked

        def broken(items):
            raise subprocess.CalledProcessError(28, 'curl')
        (claimed, settled), acked = run(broken, AssertionError)
        self.assertEqual((claimed, settled), (3, 0))
        self.assertEqual(acked, [])
        # batch_disabled (server switch off): the single endpoint per item, per-item answers kept
        singles = []

        def single(item):
            singles.append(item['pr'])
            return (200, {'ok': True}) if item['pr'] != 1002 else (503, {'error': 'db_busy'})
        (claimed, settled), acked = run(lambda items: {'error': 'batch_disabled'}, single)
        self.assertEqual((claimed, settled), (3, 2))
        self.assertEqual(singles, [1001, 1002, 1003])
        # each single acknowledged as soon as it is confirmed (round 1), not after the whole chunk
        self.assertEqual(len(acked), 2)
        self.assertIn('ARRAY[1]', acked[0])
        self.assertIn('ARRAY[3]', acked[1])

    def test_bulk_stops_sending_after_its_deadline(self):
        os.environ['OMA_CREDIT_BATCH'] = '1'
        rows = rows_of(range(1, 91))
        post, sent = answer_all({})
        inputs = {str(row['pr']).encode(): ({}, []) for row in rows}
        with TemporaryDirectory() as temporary, \
                patch.object(credit, 'store', side_effect=lambda q: '\n'.join(json.dumps(r) for r in rows) if 'claim_credit' in q
                             else '\n'.join(q.split('ARRAY[')[1].split(']')[0].split(','))), \
                patch.object(credit, 'batch_inputs', return_value=inputs), \
                patch.object(credit, 'prepare', side_effect=prepared) as prepare, \
                patch.object(credit_batch, 'post', side_effect=post):
            with patch.object(credit, 'SEND_SECONDS', credit.CHUNK_ESTIMATE - 1):
                self.assertEqual(credit.process(Path(temporary)), (90, 0))   # no time for a chunk: nothing starts
            prepare.assert_not_called()
            self.assertEqual(sent, [])
            # (round 3: 70, not 60: with the server's batch switch not known yet, the reserve is a batch call and a single,
            # 35 s, and the GraphQL reads, 2 x 15 s, must end before it; round 10: 80, not 70: the second read group, 50
            # rows here, starts only if PREP_MIN_SECONDS, 10 s, of preparation are left after its reads' 30 s)
            with patch.object(credit, 'SEND_SECONDS', 80):
                self.assertEqual(credit.process(Path(temporary)), (90, 90))
        self.assertEqual(len(sent), 3)

    def clocked(self, rows, prepare_seconds, post=None, single=None, store=None):
        """Run a bulk pass on a fake clock: each preparation costs prepare_seconds of one of 8 workers, each HTTP call
        what post/single charge. Returns (result, events): ('prepare'|'send'|'single'|'ack', clock, detail)."""
        clock = [1000.0]
        events = []
        lock = threading.Lock()

        def monotonic():
            with lock:
                return clock[0]

        def advance(seconds):
            with lock:
                clock[0] += seconds

        def prepare(root, row, inputs, deadline=None, **_):
            with lock:
                events.append(('prepare', clock[0], row['id']))
                if deadline is not None:
                    self.assertLess(clock[0], deadline)
            advance(prepare_seconds / 8)
            return prepared(root, row, inputs)

        def acked(query):
            if 'claim_credit' in query:
                return '\n'.join(json.dumps(row) for row in rows)
            if store:
                store(query)
            ids = query.split('ARRAY[')[1].split(']')[0].split(',')
            events.append(('ack', clock[0], [int(i) for i in ids]))
            return '\n'.join(ids)
        inputs = {str(row['pr']).encode(): ({}, []) for row in rows}
        with TemporaryDirectory() as temporary, patch.object(credit.time, 'monotonic', side_effect=monotonic), \
                patch.object(credit, 'store', side_effect=acked), \
                patch.object(credit, 'batch_inputs', side_effect=lambda numbers, exact, **_: {n: inputs[n] for n in numbers}), \
                patch.object(credit, 'prepare', side_effect=prepare), \
                patch.object(credit_batch, 'post', side_effect=lambda items: post(items, events, clock, advance)), \
                patch.object(credit_batch, 'post_single', side_effect=lambda item: single(item, events, clock, advance)):
            result = credit.process(Path(temporary))
        return result, events, clock[0] - 1000.0

    def test_bulk_400_rows_slow_preparation_settles_chunk_by_chunk_within_the_deadline(self):
        # Round 1 blocker: 400 rows prepared at ~3 s each (credit.sh reading GitHub) took 150 s before anything was
        # sent, past the callers' 130 s kill. Now each chunk of 30 is prepared, sent and acknowledged before the next,
        # and no chunk starts unless it can finish before the deadline.
        os.environ['OMA_CREDIT_BATCH'] = '1'
        rows = rows_of(range(1, 401))

        def post(items, events, clock, advance):
            events.append(('send', clock[0], [item['pr'] - 1000 for item in items]))
            advance(4)
            return {'results': [{'index': i, 'status': 200, 'body': {'ok': True}} for i in range(len(items))]}
        (claimed, settled), events, elapsed = self.clocked(rows, 3.0, post=post)
        kinds = [kind for kind, _, _ in events]
        self.assertEqual(kinds.index('send'), 30)                 # the first send follows the first 30 preparations
        self.assertEqual(kinds[:32], ['prepare'] * 30 + ['send', 'ack'])
        sends = [detail for kind, _, detail in events if kind == 'send']
        acks = [detail for kind, _, detail in events if kind == 'ack']
        self.assertEqual(sends, acks)                              # every chunk sent is acknowledged, before the next
        self.assertEqual(claimed, 400)
        # (round 2: a GraphQL read must end by the reserve point too; round 5: every 100-row group is read, at once,
        # before the first chunk, so that the whole claim can be ordered)
        self.assertEqual(settled, sum(len(sent) for sent in sends))
        self.assertTrue(0 < settled < 400)
        prepared_ids = [detail for kind, _, detail in events if kind == 'prepare']
        self.assertEqual(len(prepared_ids), settled)               # nothing prepared and then abandoned
        # every GitHub read, preparation and send ends before the deadline; the pass ends well before the 130 s kill
        self.assertLessEqual(max(at for kind, at, _ in events if kind != 'ack'), 1000 + credit.SEND_SECONDS)
        self.assertLess(elapsed, 130 - 10)

    def test_bulk_fallback_acknowledges_each_single_and_respects_the_deadline(self):
        # Round 1 blocker: with the server's batch switch off, 30 singles of ~5 s each were all sent before any was
        # acknowledged (150 s). Each confirmed single is now acknowledged at once, and no single starts past the deadline.
        os.environ['OMA_CREDIT_BATCH'] = '1'
        rows = rows_of(range(1, 61))

        def post(items, events, clock, advance):
            events.append(('send', clock[0], len(items)))
            advance(1)
            return {'error': 'batch_disabled'}

        def single(item, events, clock, advance):
            events.append(('single', clock[0], item['pr'] - 1000))
            advance(5)
            return (200, {'ok': True}) if item['pr'] != 1004 else (503, {'error': 'db_busy'})
        (claimed, settled), events, elapsed = self.clocked(rows, 0.5, post=post, single=single)
        singles = [(at, detail) for kind, at, detail in events if kind == 'single']
        self.assertEqual(len([e for e in events if e[0] == 'send']), 1)     # the switch is remembered across chunks
        for at, pr in singles:
            self.assertLessEqual(at + getattr(credit_batch, "SINGLE_SECONDS", 20), 1000 + credit.SEND_SECONDS)
        self.assertLess(len(singles), 60)
        self.assertEqual(settled, len(singles) - 1)
        # each ok single is followed by its own acknowledgement, before the next single
        order = [(kind, detail) for kind, _, detail in events if kind in ('single', 'ack')]
        for (kind, detail), following in zip(order, order[1:] + [(None, None)]):
            if kind == 'single' and detail != 4:
                self.assertEqual(following, ('ack', [detail]))
        self.assertLess(elapsed, 130 - 10)
        self.assertIsNone(credit_batch.DEADLINE)

    def test_bulk_slow_github_still_settles_rows_every_pass(self):
        # Round 2 blocker: with the merged-file GraphQL query timing out, every row prepares through the slow path
        # (credit.sh's REST read and ledger_entry.py's raw read, 16-22 s each) and the 30 rows of a chunk finished
        # after the last moment a send could start: 0 of them settled, pass after pass. Real processes and a real
        # clock, every duration a fifth of production's: 90 s pass, 15 s GraphQL timeout, 22 s per slow row, one row
        # whose GitHub read hangs, a 20 s first-chunk estimate, 10 s least batch call, 5 s acknowledgement, 25 s cap on a slow row.
        os.environ['OMA_CREDIT_BATCH'] = '1'
        rows = rows_of(range(1, 31))
        inputs = {str(row['pr']).encode(): ({}, [{'filename': f"proofs/P{row['pr']}.lean", 'status': 'added'}])
                  for row in rows}
        sends, acks = [], []

        def post(items):
            sends.append((time.monotonic(), [item['pr'] for item in items]))
            return {'results': [{'index': i, 'status': 200, 'body': {'ok': True}} for i in range(len(items))]}

        def store(query):
            if 'claim_credit' in query:
                return '\n'.join(json.dumps(row) for row in rows)
            ids = query.split('ARRAY[')[1].split(']')[0].split(',')
            acks.append(ids)
            return '\n'.join(ids)
        with TemporaryDirectory() as temporary:
            root, bin_dir, pids = Path(temporary), Path(temporary) / 'bin', Path(temporary) / 'pids'
            (root / 'base/tools').mkdir(parents=True)
            bin_dir.mkdir()
            # gh: the merged-file query never answers (GitHub slow); its sleep is recorded to check it is stopped.
            (bin_dir / 'gh').write_text('#!/bin/bash\nsleep 60 & echo $! >> "$PIDS"; wait\n')
            # credit.sh: no bulk copy of the merged file, so the slow path: 4.4 s a row (22 s / 5), and PR 1001 hangs.
            (root / 'base/tools/credit.sh').write_text(
                '#!/bin/bash\n[[ -z ${CREDIT_SOURCE_FILE:-} ]] || exit 9\n'
                'if [[ $1 == 1001 ]]; then sleep 60 & echo $! >> "$PIDS"; wait; fi\n'
                'sleep 4.4 & echo $! >> "$PIDS"; wait\nprintf \'{"pr": %s}\' "$1" > "$CREDIT_PREPARE"\n'
                'echo not_needed > "$CREDIT_PREPARE.ledger"\n')   # (round 4: its ledger step done)
            (bin_dir / 'gh').chmod(0o755)
            try:
                with patch.dict(os.environ, REPO='o/r', PIDS=str(pids), PATH=f"{bin_dir}:{os.environ['PATH']}"), \
                        patch.object(credit, 'SEND_SECONDS', 18), patch.object(credit, 'GRAPHQL_SECONDS', 3), \
                        patch.object(credit, 'CHUNK_ESTIMATE', 4), \
                        patch.object(credit, 'ACK_SECONDS', 1, create=True), \
                        patch.object(credit, 'FALLBACK_SECONDS', 5, create=True), \
                        patch.object(credit_batch, 'BATCH_MIN_SECONDS', 2), patch.object(credit_batch, 'SINGLE_SECONDS', 4), \
                        patch.object(credit, 'store', side_effect=store), \
                        patch.object(credit, 'batch_inputs', side_effect=lambda numbers, exact, **_: {n: inputs[n] for n in numbers}), \
                        patch.object(credit_batch, 'post', side_effect=post), \
                        patch.object(credit_batch, 'token', return_value=''):
                    began = time.monotonic()
                    claimed, settled = credit.process(root)
                    ended = time.monotonic()
                time.sleep(0.5)
                alive = []
                for pid in map(int, pids.read_text().split()):
                    try:
                        os.kill(pid, 0)
                        if Path(f'/proc/{pid}/stat').read_text().rsplit(')', 1)[1].split()[0] != 'Z':
                            alive.append(pid)   # (a killed orphan nobody reaped is a zombie here: dead)
                    except (ProcessLookupError, FileNotFoundError):
                        pass
            finally:
                for pid in map(int, pids.read_text().split()) if pids.exists() else []:
                    try:
                        os.kill(pid, 9)
                    except ProcessLookupError:
                        pass
        self.assertEqual(claimed, 30)
        self.assertGreater(settled, 0)                        # 0 on 69b07c99: everything was ready too late
        # what was ready at the reserve point: about 16 at 19e97288; round 3, about 7, as the first pass does not know
        # the server's batch switch yet and also reserves a single (the next passes know it: MODE_FILE)
        self.assertGreaterEqual(settled, 5)
        self.assertLess(settled, 30)                          # the rest (still preparing) is left to the lease
        self.assertEqual(len(sends), 1)
        self.assertEqual(sorted(int(i) for ack in acks for i in ack), sorted(pr - 1000 for pr in sends[0][1]))
        self.assertNotIn(1001, sends[0][1])                   # the hung row was stopped at its cap
        # the send started with its reserved time left, and the pass ended on time
        self.assertLessEqual(sends[0][0] + 2, began + 18)
        self.assertLess(ended - began, 18 + 2)
        self.assertEqual(alive, [])                           # every stopped preparation's children are gone too

    @staticmethod
    def alive(pids):
        """The pids (a file of them, one a line) still running: a killed orphan nobody reaped is a zombie here, dead."""
        found = []
        for pid in map(int, pids.read_text().split()) if pids.exists() else []:
            try:
                if Path(f'/proc/{pid}/stat').read_text().rsplit(')', 1)[1].split()[0] != 'Z':
                    found.append(pid)
            except (FileNotFoundError, ProcessLookupError):
                pass
        return found

    @staticmethod
    def kill_all(pids):
        for pid in map(int, pids.read_text().split()) if pids.exists() else []:
            try:
                os.kill(pid, 9)
            except ProcessLookupError:
                pass

    def test_bulk_switch_off_and_slow_github_settle_rows_on_consecutive_passes(self):
        # Round 3 (P2): with the server's batch switch off and GitHub slow, each pass forgot the switch, reserved only a
        # batch call (15 s), learned "off" at the reserve point, and then had less than the 20 s a single needs: 0 rows
        # settled, pass after pass. A pass that does not know the switch now reserves a batch call and a single, and the
        # switch a pass learned is kept for the next ones (MODE_FILE, MODE_SECONDS). Real processes and a real clock,
        # every duration a fifth of production's (90 s pass, 15 s GraphQL timeout, 22 s per slow row, 20 s single).
        os.environ['OMA_CREDIT_BATCH'] = '1'
        rows = rows_of(range(1, 31))
        inputs = {str(row['pr']).encode(): ({}, [{'filename': f"proofs/P{row['pr']}.lean", 'status': 'added'}])
                  for row in rows}
        batches, singles, acks = [], [], []

        def post(items):
            batches.append(time.monotonic())
            return {'error': 'batch_disabled'}

        def single(item):
            time.sleep(0.1)
            singles.append(item['pr'])
            return 200, {'ok': True}

        def store(query):
            if 'claim_credit' in query:
                return '\n'.join(json.dumps(row) for row in rows)
            ids = query.split('ARRAY[')[1].split(']')[0].split(',')
            acks.append(ids)
            return '\n'.join(ids)
        with TemporaryDirectory() as temporary:
            root, bin_dir, pids = Path(temporary), Path(temporary) / 'bin', Path(temporary) / 'pids'
            (root / 'base/tools').mkdir(parents=True)
            bin_dir.mkdir()
            # gh: the merged-file query never answers (GitHub slow), so every row prepares through the slow path
            (bin_dir / 'gh').write_text('#!/bin/bash\nsleep 60 & echo $! >> "$PIDS"; wait\n')
            (bin_dir / 'gh').chmod(0o755)
            (root / 'base/tools/credit.sh').write_text(
                '#!/bin/bash\n[[ -z ${CREDIT_SOURCE_FILE:-} ]] || exit 9\n'
                'sleep 4.4 & echo $! >> "$PIDS"; wait\nprintf \'{"pr": %s}\' "$1" > "$CREDIT_PREPARE"\n'
                'echo not_needed > "$CREDIT_PREPARE.ledger"\n')   # (round 4: its ledger step done)
            settled = []
            try:
                with patch.dict(os.environ, REPO='o/r', PIDS=str(pids), PATH=f"{bin_dir}:{os.environ['PATH']}"), \
                        patch.object(credit, 'SEND_SECONDS', 18), patch.object(credit, 'GRAPHQL_SECONDS', 3), \
                        patch.object(credit, 'CHUNK_ESTIMATE', 4), patch.object(credit, 'ACK_SECONDS', 1), \
                        patch.object(credit, 'FALLBACK_SECONDS', 5), \
                        patch.object(credit_batch, 'BATCH_MIN_SECONDS', 2), patch.object(credit_batch, 'SINGLE_SECONDS', 4), \
                        patch.object(credit, 'store', side_effect=store), \
                        patch.object(credit, 'batch_inputs', side_effect=lambda numbers, exact, **_: {n: inputs[n] for n in numbers}), \
                        patch.object(credit_batch, 'post', side_effect=post), \
                        patch.object(credit_batch, 'post_single', side_effect=single), \
                        patch.object(credit_batch, 'token', return_value=''):
                    for _ in range(2):
                        began = time.monotonic()
                        claimed, done = credit.process(root)
                        self.assertEqual(claimed, 30)
                        self.assertLess(time.monotonic() - began, 18 + 2)
                        settled.append(done)
                state = root / getattr(credit, 'MODE_FILE', 'credit-batch-mode')
                mode = state.read_text().split() if state.exists() else []
            finally:
                self.kill_all(pids)
        self.assertGreater(settled[0], 0)                     # 0 and 0 on 19e97288
        self.assertGreater(settled[1], 0)
        self.assertEqual(len(batches), 1)                     # the second pass knew the switch was off: no batch call
        self.assertEqual(mode[:1], ['off'])
        self.assertEqual(sum(settled), len(singles))
        self.assertEqual(sorted(int(i) for ack in acks for i in ack), sorted(pr - 1000 for pr in singles))
        # the remembered switch lasts MODE_SECONDS; an "off" carried over is not refreshed without a batch call
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            self.assertIsNone(credit.read_mode(root))
            credit.write_mode(root, True)
            self.assertIs(credit.read_mode(root), True)
            credit.write_mode(root, False)
            self.assertIs(credit.read_mode(root), False)
            (root / credit.MODE_FILE).write_text(f'off {time.time() - credit.MODE_SECONDS - 1}\n')
            self.assertIsNone(credit.read_mode(root))
            (root / credit.MODE_FILE).write_text(f'off {time.time() - 60}\n')
            with patch.object(credit.Pass, 'chunk'):
                credit.Pass(root, rows, 't', time.monotonic() + 100).run()
            self.assertLess(float((root / credit.MODE_FILE).read_text().split()[1]), time.time() - 59)

    def test_bulk_slow_commit_api_and_slow_ledger_still_settle(self):
        # Round 3 (P2): credit.sh could spend 8 s on the commit API and 20 s on the optional ledger read before it wrote
        # its payload, and the 25 s cap on a slow-path row killed a credit that would have succeeded. The payload is now
        # written before the ledger step, which gets only the time left. The real credit.sh, a fake gh whose commit read
        # takes 1.6 s, and a fake ledger_entry.py taking 6 s (a fifth of production's: a 5 s cap).
        # Round 4: the 6 s is the raw read only, which a row with its merged file checked locally never needs: rows 1001
        # and 1002 write their ledger line from it and settle. Row 1003's patch does not hash (no local file): its raw
        # read is cut, and with no ledger line it is not sent (it stays claimed for a later pass).
        os.environ['OMA_CREDIT_BATCH'] = '1'
        rows = rows_of(range(1, 4))
        text = 'theorem t : True := trivial\n'
        blob = hashlib.sha1(b'blob %d\0' % len(text) + text.encode()).hexdigest()
        pr = lambda row: dict(number=row['pr'], merged=True, merge_commit_sha=row['merge'], base={'ref': 'main'},
                              user={'login': 'someone'}, body='', html_url=f"https://github.com/o/r/pull/{row['pr']}",
                              created_at='2026-12-01T00:00:00Z', merged_at='2026-12-01T00:01:00Z')
        inputs = {str(row['pr']).encode(): (pr(row), [{'filename': f"proofs/P{row['pr']}.lean", 'status': 'added'}])
                  for row in rows}
        commit = {'parents': [{'sha': 'f' * 40}], 'files': [
            {'filename': f'proofs/P{n}.lean', 'status': 'added', 'sha': blob, 'patch': '@@ -0,0 +1 @@\n+' + text[:-1]}
            for n in (1001, 1002)] + [
            {'filename': 'proofs/P1003.lean', 'status': 'added', 'sha': blob, 'patch': '@@ -0,0 +1 @@\n+other'}]}
        items, acks = [], []

        def post(batch):
            items.extend(batch)
            return {'results': [{'index': i, 'status': 200, 'body': {'ok': True}} for i in range(len(batch))]}

        def store(query):
            if 'claim_credit' in query:
                return '\n'.join(json.dumps(row) for row in rows)
            ids = query.split('ARRAY[')[1].split(']')[0].split(',')
            acks.append(ids)
            return '\n'.join(ids)
        with TemporaryDirectory() as temporary:
            root, bin_dir, pids = Path(temporary), Path(temporary) / 'bin', Path(temporary) / 'pids'
            (root / 'base/tools').mkdir(parents=True)
            bin_dir.mkdir()
            (root / 'base/tools/credit.sh').write_bytes((ROOT / 'tools/credit.sh').read_bytes())
            (root / 'commit.json').write_text(json.dumps(commit))
            # gh: the bulk merged-file query fails at once (no bulk copy: the slow path); the commit read takes 1.6 s
            (bin_dir / 'gh').write_text(
                '#!/bin/bash\n[[ $2 == graphql ]] && exit 1\n'
                'if [[ $2 == repos/o/r/commits/* ]]; then sleep 1.6 & echo $! >> "$PIDS"; wait; cat "$COMMIT"; exit 0; fi\n'
                'exit 1\n')
            (bin_dir / 'gh').chmod(0o755)
            # ledger_entry.py: the checked local file (LEDGER_SOURCE) at once, else a raw read that takes 6 s (and a
            # child of its own, to see it stopped)
            (root / 'base/tools/ledger_entry.py').write_text(
                'import json, os, subprocess, sys, time\n'
                'if os.environ.get("LEDGER_SOURCE"):\n'
                '    pr = json.load(open(sys.argv[1]))["number"]\n'
                '    open(os.environ["LEDGER_FILE"], "a").write(json.dumps({"pr": pr}) + "\\n")\n'
                '    sys.exit(0)\n'
                'child = subprocess.Popen(["sleep", "60"])\n'
                'open(os.environ["PIDS"], "a").write(f"{os.getpid()}\\n{child.pid}\\n")\n'
                'time.sleep(6)\n'
                'open(os.environ["LEDGER_FILE"], "a").write("late\\n")\n')
            try:
                with patch.dict(os.environ, REPO='o/r', PIDS=str(pids), COMMIT=str(root / 'commit.json'),
                                LEDGER_FILE=str(root / 'ledger.jsonl'), GIT_CEILING_DIRECTORIES=str(root),
                                PATH=f"{bin_dir}:{os.environ['PATH']}"), \
                        patch.object(credit, 'SEND_SECONDS', 18), patch.object(credit, 'GRAPHQL_SECONDS', 3), \
                        patch.object(credit, 'CHUNK_ESTIMATE', 4), patch.object(credit, 'ACK_SECONDS', 1), \
                        patch.object(credit, 'FALLBACK_SECONDS', 5), \
                        patch.object(credit_batch, 'BATCH_MIN_SECONDS', 2), patch.object(credit_batch, 'SINGLE_SECONDS', 4), \
                        patch.object(credit, 'store', side_effect=store), \
                        patch.object(credit, 'batch_inputs', side_effect=lambda numbers, exact, **_: {n: inputs[n] for n in numbers}), \
                        patch.object(credit_batch, 'post', side_effect=post), \
                        patch.object(credit_batch, 'token', return_value=''):
                    claimed, settled = credit.process(root)
                time.sleep(0.5)
                alive = self.alive(pids)
            finally:
                self.kill_all(pids)
            ledger = (root / 'ledger.jsonl').read_text().splitlines()
        self.assertEqual((claimed, settled), (3, 2))          # (3, 0) on 19e97288: each row killed at its 5 s cap
        self.assertEqual(sorted(item['pr'] for item in items), [1001, 1002])   # 1003 too on f5f75c5, without its line
        self.assertTrue(all(item.get('sourceBlob') == blob and item.get('source') == text for item in items))
        self.assertEqual(sorted(int(i) for ack in acks for i in ack), [1, 2])
        self.assertEqual(sorted(json.loads(line)['pr'] for line in ledger), [1001, 1002])
        self.assertEqual(alive, [])                           # the cut ledger step and its child are gone

    def test_run_capped_also_stops_what_gnu_timeout_started(self):
        # Round 3: GNU timeout (credit.sh's `timeout 20 git`, `timeout 40 python3 ledger_entry.py`) moves itself and
        # its command to a process group of its own, so killing the script's group left them running. run_capped now
        # kills the script's whole session and its descendants.
        with TemporaryDirectory() as temporary:
            pids = Path(temporary) / 'pids'
            try:
                began = time.monotonic()
                with self.assertRaises(subprocess.TimeoutExpired):
                    credit.run_capped(['bash', '-c', 'timeout 30 bash -c \'echo $$ >> "$1"; exec sleep 60\' _ "$0"; sleep 60',
                                       str(pids)], 1)
                self.assertLess(time.monotonic() - began, 1 + 3)
                time.sleep(0.3)
                self.assertEqual(len(pids.read_text().split()), 1)
                self.assertEqual(self.alive(pids), [])            # the sleep under timeout ran on, on 19e97288
            finally:
                self.kill_all(pids)

    def test_bulk_reconnects_a_lost_psql_session_once_and_goes_on(self):
        os.environ['OMA_CREDIT_BATCH'] = '1'
        rows = rows_of(range(1, 91))

        def post(items, events, clock, advance):
            events.append(('send', clock[0], len(items)))
            return {'results': [{'index': i, 'status': 200, 'body': {'ok': True}} for i in range(len(items))]}
        failures = [1]

        def store(query):
            if failures[0]:
                failures[0] -= 1
                raise RuntimeError('durable acknowledgement could not be confirmed')
        (claimed, settled), events, _ = self.clocked(rows, 0.1, post=post, store=store)
        self.assertEqual((claimed, settled), (90, 90))
        self.assertEqual(len([e for e in events if e[0] == 'send']), 3)
        failures[0] = 2   # lost again after the one reconnect: the pass stops, the rest stays claimed (lease)
        with self.assertRaises(RuntimeError):
            self.clocked(rows, 0.1, post=post, store=store)

    def test_bulk_inputs_are_read_in_chunks_of_100(self):
        rows = rows_of(range(1, 251))
        with patch.object(credit, 'batch_inputs', return_value={}) as batch:
            credit.inputs_for(rows)
        self.assertEqual([len(call.args[0]) for call in batch.call_args_list], [100, 100, 50])
        for call in batch.call_args_list:
            self.assertEqual(set(call.kwargs['exact']), set(call.args[0]))

    def test_bulk_prepares_with_the_real_credit_sh(self):
        # credit.sh itself prepares the item (CREDIT_PREPARE, no send, no GitHub read with the batch's inputs); the item
        # goes to the batch transport, and only its own ok acknowledges the row.
        os.environ['OMA_CREDIT_BATCH'] = '1'
        rows = rows_of(range(1, 4))
        pr = lambda row: dict(number=row['pr'], merged=True, merge_commit_sha=row['merge'], base={'ref': 'main'},
                              user={'login': 'someone'}, body='Agent: a', html_url=f"https://github.com/o/r/pull/{row['pr']}",
                              created_at='2026-12-01T00:00:00Z', merged_at='2026-12-01T00:01:00Z')
        inputs = {str(row['pr']).encode(): (pr(row), [{'filename': f"proofs/P{row['pr']}.lean", 'status': 'added'}])
                  for row in rows}
        post, sent = answer_all({1002: 'owed'})
        items = []

        def keep(batch):
            items.extend(batch)
            return post(batch)
        acked = []

        def store(query):
            if 'claim_credit' in query:
                return '\n'.join(json.dumps(row) for row in rows)
            acked.append(query)
            return '\n'.join(query.split('ARRAY[')[1].split(']')[0].split(','))
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / 'base/tools').mkdir(parents=True)   # (a copy: no git repository around it, nothing to read)
            (root / 'base/tools/credit.sh').write_bytes((ROOT / 'tools/credit.sh').read_bytes())
            with patch.dict(os.environ, GIT_CEILING_DIRECTORIES=str(root)), patch.object(credit, 'store', side_effect=store), patch.object(credit, 'batch_inputs', return_value=inputs), \
                    patch.object(credit_batch, 'post', side_effect=keep):
                self.assertEqual(credit.process(root), (3, 2))
        self.assertEqual([item['pr'] for item in items], [1001, 1002, 1003])
        self.assertEqual(items[0]['files'], [{'filename': 'proofs/P1001.lean', 'status': 'added'}])
        self.assertEqual(items[0]['mergeSha'], rows[0]['merge'])
        self.assertNotIn('oidc', items[0])
        self.assertIn('ARRAY[1,3]', acked[0])

    def test_bulk_reads_the_merged_files_in_one_graphql_query_and_credit_sh_reads_no_github(self):
        # Round 1: credit.sh read the merge commit from the REST API (commits/<merge>) and ledger_entry.py read the file
        # from raw.githubusercontent.com, ~3 s per row. The merged files now come with the bulk read (one GraphQL query
        # for up to 100 rows, the blob at <merge>:<path>), kept only when they hash to the blob id; a row whose bytes do
        # not hash reads GitHub as before.
        os.environ['OMA_CREDIT_BATCH'] = '1'
        rows = rows_of(range(1, 4))
        texts = {1001: 'def H1 : Prop := True\ndef H2 : Prop := True\ntheorem OMA.r : H1 -> H2 := fun _ => trivial\n',
                 1002: 'theorem OMA.disproof : 1 = 1 := rfl\n', 1003: 'def H1 : Prop := True\n'}
        paths = {1001: 'reductions/A.R1.lean', 1002: 'proofs/B.lean', 1003: 'reductions/C.R1.lean'}
        oid = lambda text: hashlib.sha1(b'blob %d\0' % len(text.encode()) + text.encode()).hexdigest()
        pr = lambda row: dict(number=row['pr'], merged=True, merge_commit_sha=row['merge'], base={'ref': 'main'},
                              user={'login': 'someone'}, body='Agent: a', html_url=f"https://github.com/o/r/pull/{row['pr']}",
                              created_at='2026-12-01T00:00:00Z', merged_at='2026-12-01T00:01:00Z')
        inputs = {str(row['pr']).encode(): (pr(row), [{'filename': paths[row['pr']], 'status': 'added'}]) for row in rows}
        blobs = {f"{row['merge']}:{paths[row['pr']]}": {
            'oid': oid(texts[row['pr']]) if row['pr'] != 1003 else '0' * 40,   # 1003: bytes that do not hash
            'text': texts[row['pr']], 'isBinary': False, 'isTruncated': False} for row in rows}
        items = []

        def post(batch):
            items.extend(batch)
            return {'results': [{'index': i, 'status': 200, 'body': {'ok': True}} for i in range(len(batch))]}

        def store(query):
            if 'claim_credit' in query:
                return '\n'.join(json.dumps(row) for row in rows)
            return '\n'.join(query.split('ARRAY[')[1].split(']')[0].split(','))
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / 'base/tools').mkdir(parents=True)
            for tool in ('credit.sh', 'ledger_entry.py', 'prooflen.py'):
                (root / 'base/tools' / tool).write_bytes((ROOT / 'tools' / tool).read_bytes())
            (root / 'bin').mkdir()
            (root / 'blobs.json').write_text(json.dumps(blobs))
            gh = root / 'bin/gh'
            gh.write_text('#!/usr/bin/env python3\n'
                          'import json, sys\n'
                          f'log = open({str(root / "gh.log")!r}, "a")\n'
                          'log.write(" ".join(sys.argv[1:]) + "\\n")\n'
                          'if sys.argv[1:] != ["api", "graphql", "--input", "-"]: sys.exit(1)\n'
                          'request = json.load(sys.stdin)\n'
                          f'blobs = json.load(open({str(root / "blobs.json")!r}))\n'
                          'v = request["variables"]\n'
                          'repo = {"nameWithOwner": v["owner"] + "/" + v["name"]}\n'
                          'repo.update({"s" + k[1:]: blobs.get(e) for k, e in v.items() if k.startswith("e")})\n'
                          'log.write("query " + " ".join(sorted(k for k in v if k.startswith("e"))) + "\\n")\n'
                          'print(json.dumps({"data": {"rateLimit": {"remaining": 4000}, "repository": repo}}))\n')
            gh.chmod(0o755)
            env = dict(GIT_CEILING_DIRECTORIES=str(root), PATH=f"{root / 'bin'}:{os.environ['PATH']}", REPO='o/r',
                       LEDGER_FILE=str(root / 'ledger.jsonl'), HTTPS_PROXY='http://127.0.0.1:9',
                       https_proxy='http://127.0.0.1:9', NO_PROXY='', no_proxy='')
            with patch.dict(os.environ, env), patch.object(credit, 'store', side_effect=store), \
                    patch.object(credit, 'batch_inputs', return_value=inputs), \
                    patch.object(credit_batch, 'post', side_effect=post):
                self.assertEqual(credit.process(root), (3, 3))
            calls = (root / 'gh.log').read_text().splitlines()
            ledger = {entry['pr']: entry for entry in map(json.loads, (root / 'ledger.jsonl').read_text().splitlines())}
        # one GraphQL query for the three merged files; a REST read only for the row whose bytes did not hash
        self.assertEqual(calls.count('api graphql --input -'), 1)
        self.assertIn('query e0 e1 e2', calls)
        self.assertEqual([call for call in calls if call.startswith('api repos/')],
                         [f"api repos/o/r/commits/{rows[2]['merge']}"])
        by_pr = {item['pr']: item for item in items}
        self.assertEqual((by_pr[1001]['source'], by_pr[1001]['sourceBlob']), (texts[1001], oid(texts[1001])))
        self.assertEqual((by_pr[1002]['source'], by_pr[1002]['sourceBlob']), (texts[1002], oid(texts[1002])))
        self.assertNotIn('source', by_pr[1003])
        # the ledger read the merged file from the work directory, not raw.githubusercontent.com (unreachable here)
        self.assertEqual(ledger[1001]['hyps'], 2)
        self.assertEqual(ledger[1002]['polarity'], 'disproof')
        self.assertIsNone(ledger[1003]['hyps'])

    def ledger_fixture(self, root, text, hashes=True, ledger_entry=None):
        """Round 4: one claimed reduction (PR 1001, reductions/A.R1.lean) prepared by the real credit.sh in root, its
        merged file read in bulk by a fake gh (GraphQL only: every REST read fails) and kept when it hashes; the real
        ledger_entry.py (or the given source in its place, with the real one at ledger_real.py), no network."""
        rows = rows_of([1])
        path = 'reductions/A.R1.lean'
        oid = hashlib.sha1(b'blob %d\0' % len(text.encode()) + text.encode()).hexdigest()
        pr = dict(number=1001, merged=True, merge_commit_sha=rows[0]['merge'], base={'ref': 'main'},
                  user={'login': 'someone'}, body='Agent: a', html_url='https://github.com/o/r/pull/1001',
                  created_at='2026-12-01T00:00:00Z', merged_at='2026-12-01T00:01:00Z')
        inputs = {b'1001': (pr, [{'filename': path, 'status': 'added'}])}
        blobs = {f"{rows[0]['merge']}:{path}": {'oid': oid if hashes else '0' * 40, 'text': text,
                                                  'isBinary': False, 'isTruncated': False}}
        (root / 'base/tools').mkdir(parents=True)
        for tool in ('credit.sh', 'ledger_entry.py', 'prooflen.py'):
            (root / 'base/tools' / tool).write_bytes((ROOT / 'tools' / tool).read_bytes())
        if ledger_entry is not None:
            (root / 'base/tools/ledger_real.py').write_bytes((ROOT / 'tools/ledger_entry.py').read_bytes())
            (root / 'base/tools/ledger_entry.py').write_text(ledger_entry)
        (root / 'bin').mkdir()
        (root / 'blobs.json').write_text(json.dumps(blobs))
        gh = root / 'bin/gh'
        gh.write_text('#!/usr/bin/env python3\n'
                      'import json, sys\n'
                      'if sys.argv[1:] != ["api", "graphql", "--input", "-"]: sys.exit(1)\n'
                      'v = json.load(sys.stdin)["variables"]\n'
                      f'blobs = json.load(open({str(root / "blobs.json")!r}))\n'
                      'repo = {"nameWithOwner": v["owner"] + "/" + v["name"]}\n'
                      'repo.update({"s" + k[1:]: blobs.get(e) for k, e in v.items() if k.startswith("e")})\n'
                      'print(json.dumps({"data": {"rateLimit": {"remaining": 4000}, "repository": repo}}))\n')
        gh.chmod(0o755)
        items = []

        def post(batch):
            items.extend(batch)
            return {'results': [{'index': i, 'status': 200, 'body': {'ok': True}} for i in range(len(batch))]}

        def store(query):
            if 'claim_credit' in query:
                return '\n'.join(json.dumps(row) for row in rows)
            return '\n'.join(query.split('ARRAY[')[1].split(']')[0].split(','))
        env = dict(GIT_CEILING_DIRECTORIES=str(root), PATH=f"{root / 'bin'}:{os.environ['PATH']}", REPO='o/r',
                   LEDGER_FILE=str(root / 'ledger.jsonl'), HTTPS_PROXY='http://127.0.0.1:9',
                   https_proxy='http://127.0.0.1:9', NO_PROXY='', no_proxy='')
        patches = [patch.dict(os.environ, env), patch.object(credit, 'store', side_effect=store),
                   patch.object(credit, 'batch_inputs', return_value=inputs),
                   patch.object(credit_batch, 'post', side_effect=post),
                   patch.object(credit_batch, 'token', return_value='')]
        return patches, items

    @staticmethod
    def no_time_left():
        """writer_credit's clock for CREDIT_PREPARE_UNTIL_US only (time.time) 100 s behind: credit.sh sees its cap long
        past once the payload is written, while the real cap (run_capped, time.monotonic) is untouched."""
        return patch.object(credit, 'time', SimpleNamespace(time=lambda: time.time() - 100, monotonic=time.monotonic,
                                                            sleep=time.sleep))

    def ledger_lines(self, root):
        path = root / 'ledger.jsonl'
        return [json.loads(line) for line in path.read_text().splitlines()] if path.exists() else []

    def test_bulk_no_time_left_still_writes_the_ledger_line_from_the_local_file_and_sends(self):
        # Round 4 (P2): with under ~1.1 s left once the payload was written, credit.sh skipped the ledger step and the
        # credit was still sent: a reduction with no ledger line, whose steps' points the site then paid out (19 points
        # instead of 0 held). With the merged file checked locally the ledger line takes milliseconds: always written.
        os.environ['OMA_CREDIT_BATCH'] = '1'
        text = 'def H1 : Prop := True\ndef H2 : Prop := True\ntheorem OMA.r : H1 -> H2 := fun _ => trivial\n'
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            patches, items = self.ledger_fixture(root, text)
            with contextlib.ExitStack() as stack:
                for item in patches + [self.no_time_left()]:
                    stack.enter_context(item)
                self.assertEqual(credit.process(root), (1, 1))
            ledger = self.ledger_lines(root)
        self.assertEqual([item['pr'] for item in items], [1001])
        self.assertEqual(items[0]['sourceBlob'], hashlib.sha1(b'blob %d\0' % len(text) + text.encode()).hexdigest())
        # f5f75c5: [] (the ledger step skipped, the credit sent anyway)
        self.assertEqual([(entry['pr'], entry['kind'], entry['hyps']) for entry in ledger], [(1001, 'reduction', 2)])

    def test_bulk_row_without_local_file_and_without_time_is_not_sent(self):
        # Round 4: no checked local file (the bulk bytes do not hash, the REST read fails) and no time left for the
        # ledger's raw read: no ledger line, so the credit is not sent; the row stays claimed for a later pass.
        os.environ['OMA_CREDIT_BATCH'] = '1'
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            patches, items = self.ledger_fixture(root, 'def H1 : Prop := True\n', hashes=False)
            with contextlib.ExitStack() as stack:
                for item in patches + [self.no_time_left()]:
                    stack.enter_context(item)
                self.assertEqual(credit.process(root), (1, 0))     # (1, 1) on f5f75c5
            self.assertEqual(self.ledger_lines(root), [])
        self.assertEqual(items, [])

    def test_bulk_kill_during_the_ledger_step_leaves_the_row_unsent_until_a_pass_writes_its_line(self):
        # Round 4: the caller's cap kills credit.sh during the ledger step (here a ledger_entry.py that hangs on its
        # first run). No line, so no item: nothing sent, the row stays claimed. The next pass writes the line, then sends.
        os.environ['OMA_CREDIT_BATCH'] = '1'
        text = 'def H1 : Prop := True\ntheorem OMA.r : H1 -> False := fun _ => sorry\n'
        hang = '\n'.join([
            'import os, runpy, sys, time',
            'flag = os.environ["LEDGER_HANG"]',
            'if not os.path.exists(flag):',
            '    open(flag, "w").write(str(os.getpid()))',
            '    time.sleep(60)',
            'real = os.path.join(os.path.dirname(os.path.abspath(__file__)), "ledger_real.py")',
            'sys.argv[0] = real',
            'runpy.run_path(real, run_name="__main__")', ''])
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            patches, items = self.ledger_fixture(root, text, ledger_entry=hang)
            flag = root / 'hung'
            with contextlib.ExitStack() as stack:
                for item in patches + [patch.dict(os.environ, LEDGER_HANG=str(flag)),
                                       patch.object(credit, 'PREPARE_SECONDS', 3)]:
                    stack.enter_context(item)
                began = time.monotonic()
                first = credit.process(root)
                self.assertLess(time.monotonic() - began, 3 + 8)
                self.assertTrue(flag.exists())                     # the ledger step did start, and was killed
                time.sleep(0.3)
                self.assertEqual(self.alive(flag), [])
                first_items, first_ledger = list(items), self.ledger_lines(root)
                second = credit.process(root)
            ledger = self.ledger_lines(root)
        self.assertEqual(first, (1, 0))                            # (1, 1) on f5f75c5: sent without its line
        self.assertEqual((first_items, first_ledger), ([], []))
        self.assertEqual(second, (1, 1))
        self.assertEqual([item['pr'] for item in items], [1001])
        self.assertEqual([(entry['pr'], entry['kind'], entry['hyps']) for entry in ledger], [(1001, 'reduction', 1)])

    @staticmethod
    @contextlib.contextmanager
    def silent_proxy():
        """An HTTPS proxy that takes connections and never answers (a raw read that hangs): its URL."""
        import socket
        listener = socket.socket()
        listener.bind(('127.0.0.1', 0))
        listener.listen(64)
        url = f'http://127.0.0.1:{listener.getsockname()[1]}'
        try:
            with patch.dict(os.environ, HTTPS_PROXY=url, https_proxy=url, NO_PROXY='', no_proxy=''):
                yield url
        finally:
            listener.close()

    def test_bulk_unreadable_rows_at_the_head_of_the_claim_do_not_use_up_the_pass(self):
        # Round 5 (P2): rows were ordered (merged file checked locally first) only within each 30-row chunk. A claim
        # whose first 30 rows cannot be read (no checked local file, a raw read that hangs: each held to its cap, then
        # unsent) used the whole pass on its first chunk, and the healthy rows behind them never started. The whole
        # claim is now ordered before chunking. Real processes and a real clock, every duration a fifth of production's.
        os.environ['OMA_CREDIT_BATCH'] = '1'
        rows = rows_of(range(1, 121))
        inputs = {str(row['pr']).encode(): ({}, [{'filename': f"proofs/P{row['pr']}.lean", 'status': 'added'}])
                  for row in rows}
        sources = {str(row['pr']).encode(): (f"proofs/P{row['pr']}.lean", '0' * 40, b'theorem t : True := trivial\n')
                   for row in rows if row['id'] > 30}
        sends, acks = [], []

        def post(items):
            sends.append([item['pr'] for item in items])
            return {'results': [{'index': i, 'status': 200, 'body': {'ok': True}} for i in range(len(items))]}

        def store(query):
            if 'claim_credit' in query:
                return '\n'.join(json.dumps(row) for row in rows)
            ids = query.split('ARRAY[')[1].split(']')[0].split(',')
            acks.append(ids)
            return '\n'.join(ids)
        with TemporaryDirectory() as temporary:
            root, pids, started = Path(temporary), Path(temporary) / 'pids', Path(temporary) / 'started'
            (root / 'base/tools').mkdir(parents=True)
            # credit.sh: a row without its checked local file hangs (its reads never end) until its cap kills it
            (root / 'base/tools/credit.sh').write_text(
                '#!/bin/bash\necho "$1" >> "$STARTED"\n'
                'if [[ -z ${CREDIT_SOURCE_FILE:-} ]]; then sleep 60 & echo $! >> "$PIDS"; wait; exit 75; fi\n'
                'printf \'{"pr": %s}\' "$1" > "$CREDIT_PREPARE"\necho not_needed > "$CREDIT_PREPARE.ledger"\n')
            try:
                with patch.dict(os.environ, REPO='o/r', PIDS=str(pids), STARTED=str(started)), \
                        patch.object(credit, 'SEND_SECONDS', 18), patch.object(credit, 'GRAPHQL_SECONDS', 3), \
                        patch.object(credit, 'CHUNK_ESTIMATE', 4), patch.object(credit, 'ACK_SECONDS', 1), \
                        patch.object(credit, 'FALLBACK_SECONDS', 5), \
                        patch.object(credit, 'PREP_MIN_SECONDS', 2, create=True), \
                        patch.object(credit_batch, 'BATCH_MIN_SECONDS', 2), patch.object(credit_batch, 'SINGLE_SECONDS', 4), \
                        patch.object(credit, 'store', side_effect=store), \
                        patch.object(credit, 'batch_inputs', side_effect=lambda numbers, exact, **_: {n: inputs[n] for n in numbers}), \
                        patch.object(credit, 'merged_sources', side_effect=lambda group, found, **_: {
                            n: sources[n] for n in (str(row['pr']).encode() for row in group) if n in sources and n in found}), \
                        patch.object(credit_batch, 'post', side_effect=post), \
                        patch.object(credit_batch, 'token', return_value=''):
                    began = time.monotonic()
                    claimed, settled = credit.process(root)
                    ended = time.monotonic()
                time.sleep(0.5)
                alive = self.alive(pids)
            finally:
                self.kill_all(pids)
            started_prs = [int(line) for line in started.read_text().split()]
        self.assertEqual(claimed, 120)
        self.assertEqual(settled, 90)                                     # 0 on 0edf78f: the first chunk used the pass
        self.assertEqual(sorted(pr for sent in sends for pr in sent), list(range(1031, 1121)))
        self.assertEqual(sorted(int(i) for ack in acks for i in ack), list(range(31, 121)))
        # round 8: the 4 oldest unreadable rows (1-4) go first, then the healthy rows in the claim's order; 1-4 are held
        # to their cap and unsent
        self.assertEqual(sends[0], list(range(1031, 1057)))
        self.assertLessEqual(len([pr for pr in started_prs if pr <= 1030]), 30)
        self.assertLessEqual({1001, 1002, 1003, 1004}, set(started_prs[:8]))   # (round 8: the oldest slow rows first)
        self.assertLess(ended - began, 18 + 2)
        self.assertEqual(alive, [])

    def test_bulk_rows_without_a_checked_local_file_are_capped_per_pass(self):
        # Round 5: at most NO_SOURCE_PER_PASS (one chunk) of the rows that may read GitHub are prepared in a pass, after
        # every row that reads nothing (a checked local file, or no source file to read); the rest stays claimed.
        # Round 8: the OLDEST_SLOW oldest of them go first, ahead of the fast rows. (The slow rows here, 1-35, are
        # fewer than READ_AHEAD, so the whole claim is read: see the GraphQL bound tests for more.)
        os.environ['OMA_CREDIT_BATCH'] = '1'
        rows = rows_of(range(1, 51))
        inputs = {str(row['pr']).encode(): ({}, [] if row['id'] > 45 else
                                                [{'filename': f"proofs/P{row['pr']}.lean", 'status': 'added'}])
                  for row in rows}
        sources = {str(row['pr']).encode(): (f"proofs/P{row['pr']}.lean", '0' * 40, b'x')
                   for row in rows if 35 < row['id'] <= 45}
        calls = []

        def prepare(root, row, entry, deadline=None, source=None):
            calls.append((row['id'], source is not None))
            return prepared(root, row, entry)
        post, sent = answer_all({})
        with TemporaryDirectory() as temporary, \
                patch.object(credit, 'store', side_effect=lambda q: '\n'.join(json.dumps(r) for r in rows) if 'claim_credit' in q
                             else '\n'.join(q.split('ARRAY[')[1].split(']')[0].split(','))), \
                patch.object(credit, 'batch_inputs', side_effect=lambda numbers, exact, **_: {n: inputs[n] for n in numbers}), \
                patch.object(credit, 'merged_sources', side_effect=lambda group, found, **_: {
                    n: sources[n] for n in (str(row['pr']).encode() for row in group) if n in sources}), \
                patch.object(credit, 'prepare', side_effect=prepare), \
                patch.object(credit_batch, 'post', side_effect=post):
            self.assertEqual(credit.process(Path(temporary)), (50, 45))
        self.assertEqual(credit.NO_SOURCE_PER_PASS, credit.CHUNK)
        self.assertEqual(credit.OLDEST_SLOW, 4)
        # the 4 oldest slow rows (1-4), the rows that read nothing (36-50), then the next 26 slow rows (5-30); 31-35 are
        # released (a chunk's rows are prepared by 8 workers at once: compare each chunk's set)
        ids = [row for row, _ in calls]
        self.assertEqual(len(ids), 45)
        self.assertEqual(set(ids[:30]), set(range(1, 16)) | set(range(36, 51)))
        self.assertEqual(set(ids[30:]), set(range(16, 31)))
        self.assertEqual([pr - 1000 for pr in sent[0]], list(range(1, 5)) + list(range(36, 51)) + list(range(5, 16)))
        self.assertEqual(sorted(pr - 1000 for chunk in sent for pr in chunk), list(range(1, 31)) + list(range(36, 51)))
        self.assertEqual(self.released, [list(range(31, 36))])

    @staticmethod
    def proof_inputs(rows):
        return {str(row['pr']).encode(): ({}, [{'filename': f"proofs/P{row['pr']}.lean", 'status': 'added'}])
                for row in rows}

    def test_bulk_rest_fallback_limit_applies_before_the_per_pass_slots(self):
        # Round 6: rows 1-10 have no GraphQL inputs (REST fallback, at most REST_PER_PASS a pass) and rows 11-50 need a
        # raw read. Before, the 30 slots were filled first (1-30) and bounded() then dropped 5-10: 24 rows prepared.
        # The limit is applied while the slots are filled: 30 rows, every one prepared. Round 7: the rows left out are
        # released to the store's queue (in their place), and the 30 that failed are deferred.
        os.environ['OMA_CREDIT_BATCH'] = '1'
        rows = rows_of(range(1, 51))
        inputs = self.proof_inputs(rows[10:])
        tried = []

        def prepare(root, row, entry, deadline=None, source=None):
            tried.append(row['id'])
        with TemporaryDirectory() as temporary, \
                patch.object(credit, 'store', side_effect=lambda q: '\n'.join(json.dumps(r) for r in rows)), \
                patch.object(credit, 'batch_inputs', side_effect=lambda numbers, exact, **_: {
                    n: inputs[n] for n in numbers if n in inputs}), \
                patch.object(credit, 'merged_sources', return_value={}), \
                patch.object(credit, 'prepare', side_effect=prepare):
            self.assertEqual(credit.process(Path(temporary)), (50, 0))
        self.assertEqual(sorted(tried), list(range(1, 5)) + list(range(11, 37)))     # 24 rows on 3267482
        self.assertEqual(credit.REST_PER_PASS, 4)
        self.assertEqual(self.deferred, [sorted(tried)])
        self.assertEqual(self.released, [list(range(5, 11)) + list(range(37, 51))])

    def test_bulk_graphql_reads_per_pass_are_bounded_by_the_slots_not_the_claim(self):
        # Round 8: every GitHub read fails (a fake gh) and each pass gets the same 400 rows back (as 998ae9d released
        # them, due at once). 998ae9d read the whole claim every pass: 4 GraphQL queries (one per 100 rows) to start
        # REST_PER_PASS rows. Now a pass reads READ_AHEAD rows (the 30 slots and a margin) and stops: one query (no
        # merged-file query without inputs). With every read answered, the whole claim is still read when its rows
        # read nothing more (they are started): READ_AHEAD, then INPUT_CHUNK rows at a time.
        os.environ['OMA_CREDIT_BATCH'] = '1'
        rows = rows_of(range(1, 401))
        tried = []

        def prepare(root, row, entry, deadline=None, source=None):
            tried.append(row['id'])
        with TemporaryDirectory() as temporary:
            github, queries = failing_github(temporary)
            root = Path(temporary) / 'root'
            root.mkdir()
            per_pass = []
            with patch.dict(os.environ, github), \
                    patch.object(credit, 'store', side_effect=lambda q: '\n'.join(json.dumps(r) for r in rows)), \
                    patch.object(credit, 'prepare', side_effect=prepare):
                for _ in range(10):
                    before = queries()
                    self.assertEqual(credit.process(root), (400, 0))
                    per_pass.append(queries() - before)
        self.assertEqual(per_pass, [1] * 10)                     # [4] * 10 on 998ae9d
        self.assertEqual(sorted(set(tried)), [1, 2, 3, 4])        # REST_PER_PASS a pass, deferred each time
        self.assertEqual(self.released[0], list(range(5, 401)))
        # every read answered and every row fast (a checked merged file): read in groups of 40, then 100
        groups = []

        def inputs(numbers, exact, **_):
            groups.append(len(numbers))
            return {n: ({}, [{'filename': f'proofs/P{n.decode()}.lean', 'status': 'added'}]) for n in numbers}
        with TemporaryDirectory() as temporary, \
                patch.object(credit, 'store', side_effect=lambda q: '\n'.join(json.dumps(r) for r in rows)
                             if 'claim_credit' in q else '\n'.join(q.split('ARRAY[')[1].split(']')[0].split(','))), \
                patch.object(credit, 'batch_inputs', side_effect=inputs), \
                patch.object(credit, 'merged_sources', side_effect=lambda group, found, **_: {
                    str(row['pr']).encode(): (f"proofs/P{row['pr']}.lean", '0' * 40, b'x') for row in group}), \
                patch.object(credit, 'prepare', side_effect=prepared), \
                patch.object(credit_batch, 'post', side_effect=answer_all({})[0]):
            self.assertEqual(credit.process(Path(temporary)), (400, 400))
        self.assertEqual(groups, [40, 100, 100, 100, 60])

    def test_no_further_read_group_without_time_for_a_whole_chunk_after_it(self):
        # Round 9: a short pass (SEND_SECONDS 6, the server's batch switch known on: reserve point 4.5 s in), each
        # GraphQL read 1.5 s (GRAPHQL_SECONDS 1, so a group's two reads are given 2 s), CHUNK_ESTIMATE 3. After the first
        # group (1.5 s in) a second group's reads could end by the reserve point (3.5 s), but a chunk after them would
        # end at 6.5 s, past the deadline: 973cbea read it anyway (2 groups, the second's rows never started). Now only
        # the first group is read, and its rows are sent.
        os.environ['OMA_CREDIT_BATCH'] = '1'
        rows = rows_of(range(1, 401))
        groups = []

        def inputs(numbers, exact, **_):
            groups.append(len(numbers))
            time.sleep(1.5)
            return {n: ({}, [{'filename': f'proofs/P{n.decode()}.lean', 'status': 'added'}]) for n in numbers}
        with TemporaryDirectory() as temporary, \
                patch.object(credit, 'SEND_SECONDS', 6), patch.object(credit, 'GRAPHQL_SECONDS', 1), \
                patch.object(credit, 'CHUNK_ESTIMATE', 3), patch.object(credit, 'ACK_SECONDS', 0.5), \
                patch.object(credit_batch, 'BATCH_MIN_SECONDS', 1), patch.object(credit_batch, 'SINGLE_SECONDS', 1), \
                patch.object(credit, 'store', side_effect=lambda q: '\n'.join(json.dumps(r) for r in rows)
                             if 'claim_credit' in q else '\n'.join(q.split('ARRAY[')[1].split(']')[0].split(','))), \
                patch.object(credit, 'batch_inputs', side_effect=inputs), \
                patch.object(credit, 'merged_sources', side_effect=lambda group, found, **_: {
                    str(row['pr']).encode(): (f"proofs/P{row['pr']}.lean", '0' * 40, b'x') for row in group}), \
                patch.object(credit, 'prepare', side_effect=prepared), \
                patch.object(credit_batch, 'post', side_effect=answer_all({})[0]):
            root = Path(temporary)
            credit.write_mode(root, False)
            claimed, settled = credit.process(root)
        self.assertEqual(groups, [credit.READ_AHEAD])            # [40, 100] on 973cbea
        self.assertEqual(claimed, 400)
        self.assertGreater(settled, 0)

    def read_groups(self, mode, send_seconds):
        """Round 10: a scaled pass (each GraphQL read 1 s, GRAPHQL_SECONDS 1 so a group's reads are given 2 s,
        CHUNK_ESTIMATE 3, PREP_MIN_SECONDS 4, BATCH_MIN_SECONDS and SINGLE_SECONDS 1, ACK_SECONDS 0.5) with the server's
        batch switch as this pass knows it (mode: None unknown, True off, False on). Returns (the groups read, settled)."""
        os.environ['OMA_CREDIT_BATCH'] = '1'
        rows = rows_of(range(1, 401))
        groups = []

        def inputs(numbers, exact, **_):
            groups.append(len(numbers))
            time.sleep(1)
            return {n: ({}, [{'filename': f'proofs/P{n.decode()}.lean', 'status': 'added'}]) for n in numbers}
        with TemporaryDirectory() as temporary, \
                patch.object(credit, 'SEND_SECONDS', send_seconds), patch.object(credit, 'GRAPHQL_SECONDS', 1), \
                patch.object(credit, 'CHUNK_ESTIMATE', 3), patch.object(credit, 'ACK_SECONDS', 0.5), \
                patch.object(credit, 'PREP_MIN_SECONDS', 4, create=True), \
                patch.object(credit_batch, 'BATCH_MIN_SECONDS', 1), patch.object(credit_batch, 'SINGLE_SECONDS', 1), \
                patch.object(credit, 'store', side_effect=lambda q: '\n'.join(json.dumps(r) for r in rows)
                             if 'claim_credit' in q else '\n'.join(q.split('ARRAY[')[1].split(']')[0].split(','))), \
                patch.object(credit, 'batch_inputs', side_effect=inputs), \
                patch.object(credit, 'merged_sources', side_effect=lambda group, found, **_: {
                    str(row['pr']).encode(): (f"proofs/P{row['pr']}.lean", '0' * 40, b'x') for row in group}), \
                patch.object(credit, 'prepare', side_effect=prepared), \
                patch.object(credit_batch, 'post', side_effect=answer_all({})[0]), \
                patch.object(credit_batch, 'post_single', side_effect=lambda item: (200, {'ok': True})):
            root = Path(temporary)
            if mode is not None:
                credit.write_mode(root, mode)
            claimed, settled = credit.process(root)
        self.assertEqual(claimed, 400)
        return groups, settled

    def test_no_further_read_group_without_preparation_time_while_the_switch_is_unknown(self):
        # Round 10: SEND_SECONDS 8, switch unknown: reserve point 8 - (1 + 1) - 0.5 = 5.5 s. After the first group (~1 s
        # in) a second group's reads could end at 3 s: a chunk fits before the deadline (6 <= 8) and b95deb9's 1 s
        # before the reserve point (4 <= 5.5), so it read a second (and third) group and left ~0.5 s to prepare. Now the
        # 4 s of preparation (PREP_MIN_SECONDS) no longer fit (7 > 5.5): only the first group is read.
        groups, settled = self.read_groups(None, 8)
        self.assertEqual(groups, [credit.READ_AHEAD])            # [40, 100, 100] on b95deb9
        self.assertGreater(settled, 0)

    def test_no_further_read_group_without_preparation_time_with_bulk_off_on_the_server(self):
        # Round 10: the same pass with the server's batch switch known off: reserve point 8 - 1 - 0.5 = 6.5 s. A second
        # group's reads could end at 3 s (b95deb9: 4 <= 6.5, read, and a third after it); 3 + 4 > 6.5 now: only the
        # first group is read.
        groups, settled = self.read_groups(True, 8)
        self.assertEqual(groups, [credit.READ_AHEAD])            # [40, 100, 100] on b95deb9
        self.assertGreater(settled, 0)

    def test_further_read_group_with_preparation_time_left(self):
        # Round 10: the check still lets a group start when there is time to prepare after it: switch off, SEND_SECONDS
        # 9.4 (reserve point 7.9 s): the second group (reads end by 3 s, 3 + 4 <= 7.9, 0.9 s to spare for a late wait in
        # CI) is read, a third (reads end by 4 s or later, 4 + 4 > 7.9) is not.
        groups, settled = self.read_groups(True, 9.4)
        self.assertEqual(groups, [credit.READ_AHEAD, credit.INPUT_CHUNK])   # [40, 100, 100, 100] on b95deb9
        self.assertGreater(settled, 0)

    def test_claim_variable_is_ignored_with_the_switch_off(self):
        # Round 7 (Codex nit): with OMA_CREDIT_BATCH off, OMA_WRITER_CREDIT_CLAIM changes nothing: base's claim of 32,
        # through claim_credit (never the queue), whatever the variable says.
        for value in ('64', '400', '1', '500'):
            os.environ['OMA_WRITER_CREDIT_CLAIM'] = value
            for switch in (None, '0', ''):
                if switch is None:
                    os.environ.pop('OMA_CREDIT_BATCH', None)
                else:
                    os.environ['OMA_CREDIT_BATCH'] = switch
                self.assertEqual(credit.claim_size(), 32, (value, switch))
                with TemporaryDirectory() as temporary, \
                        patch.object(credit, 'store', return_value='') as store:
                    self.assertEqual(credit.process(Path(temporary)), (0, 0))
                store.assert_called_once()
                self.assertIn('merger_handoff.claim_credit(', store.call_args.args[0])
                self.assertTrue(store.call_args.args[0].endswith('::uuid, 32) c;'), store.call_args.args[0])
        self.queue_ready.assert_not_called()

    def test_bulk_without_the_queue_runs_the_per_row_path(self):
        # Round 7: a store without 037 (no claim_credit_queue): the bulk switch runs base's per-row path (claim 32,
        # credit.sh per row, one acknowledgement each), and says so; no bulk pass, no release or deferral.
        os.environ['OMA_CREDIT_BATCH'] = '1'
        os.environ['OMA_WRITER_CREDIT_CLAIM'] = '400'
        self.queue_ready.return_value = 'missing'
        rows = rows_of(range(1, 4))
        errors = io.StringIO()
        with TemporaryDirectory() as temporary, \
                patch.object(credit, 'store', side_effect=lambda q: '\n'.join(json.dumps(r) for r in rows)
                             if 'claim_credit' in q else 't') as store, \
                patch.object(credit, 'batch_inputs', return_value={}), \
                patch.object(credit, 'settle', side_effect=lambda root, row, inputs, **_: row['id'] != 2) as settle, \
                patch.object(credit, 'prepare', side_effect=AssertionError('no bulk preparation')), \
                contextlib.redirect_stderr(errors):
            self.assertEqual(credit.process(Path(temporary)), (3, 2))
        self.assertTrue(store.call_args_list[0].args[0].endswith('::uuid, 32) c;'))
        self.assertIn('.claim_credit(', store.call_args_list[0].args[0])
        self.assertEqual(settle.call_count, 3)
        self.assertIn('needs migration 037', errors.getvalue())
        self.assertEqual((self.released, self.deferred), ([], []))

    def test_ledger_raw_read_ends_by_its_end_and_writes_no_line(self):
        # Round 5: the raw read had its own 20 s timeout, longer than the time a row had left (25 s cap, less the REST
        # read): it ran into credit.sh's `timeout` and the caller's cap. With LEDGER_READ_UNTIL_US it ends by then on
        # its own (all of it: connect, proxy, every byte), writes no line and exits 3.
        tool = ROOT / 'tools/ledger_entry.py'
        with TemporaryDirectory() as temporary, self.silent_proxy():
            work = Path(temporary)
            (work / 'pr.json').write_text(json.dumps(dict(number=1001, merge_commit_sha='a' * 40, body='',
                                                          user={'login': 'someone'})))
            (work / 'files.json').write_text(json.dumps([{'filename': 'reductions/A.R1.lean', 'status': 'added'}]))
            env = dict(os.environ, REPO='o/r', LEDGER_FILE=str(work / 'ledger.jsonl'))
            env.pop('LEDGER_SOURCE', None)
            for budget in (1.5, 0.05):
                env['LEDGER_READ_UNTIL_US'] = str(int((time.time() + budget) * 1_000_000))
                began = time.monotonic()
                result = subprocess.run([sys.executable, '-I', str(tool), 'pr.json', 'files.json'], cwd=work, env=env,
                                        capture_output=True, timeout=10)   # (0edf78f: the 20 s read, then a line)
                self.assertEqual(result.returncode, 3, result.stderr)
                self.assertLess(time.monotonic() - began, budget + 1)
            self.assertFalse((work / 'ledger.jsonl').exists())

    def test_bulk_slow_raw_read_falls_through_before_the_cap_and_the_row_is_not_sent(self):
        # Round 5: a row with no checked local file whose raw read hangs. credit.sh gives the read an end 2 s before the
        # caller's cap; ledger_entry.py stops there with no line, and credit.sh exits 75 on its own ("read timed out")
        # before the cap: nothing is killed, nothing is sent, the row stays claimed.
        os.environ['OMA_CREDIT_BATCH'] = '1'
        runs = []
        real = credit.run_capped

        def capped(command, seconds, **options):
            began = time.monotonic()
            try:
                result = real(command, seconds, **options)
            except subprocess.TimeoutExpired:
                runs.append((command, seconds, time.monotonic() - began, 'killed', b''))
                raise
            runs.append((command, seconds, time.monotonic() - began, result.returncode, result.stdout))
            return result
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            patches, items = self.ledger_fixture(root, 'def H1 : Prop := True\n', hashes=False)
            with contextlib.ExitStack() as stack:
                for item in patches:
                    stack.enter_context(item)
                stack.enter_context(self.silent_proxy())
                stack.enter_context(patch.object(credit, 'FALLBACK_SECONDS', 5))
                stack.enter_context(patch.object(credit, 'run_capped', side_effect=capped))
                self.assertEqual(credit.process(root), (1, 0))
            self.assertEqual(self.ledger_lines(root), [])
        self.assertEqual(items, [])
        prepares = [run for run in runs if 'credit.sh' in ' '.join(map(str, run[0]))]
        self.assertEqual(len(prepares), 1)
        _, seconds, took, status, stdout = prepares[0]
        self.assertEqual(status, 75)
        self.assertIn(b'"ledger":"read timed out"', stdout)            # 0edf78f: "failed" (its `timeout` killed it)
        self.assertLess(took, seconds - 1.5)

    def test_merged_sources_keeps_only_blobs_that_hash(self):
        rows = rows_of(range(1, 6))
        inputs = {str(row['pr']).encode(): ({}, [{'filename': f"proofs/P{row['pr']}.lean", 'status': 'added'}])
                  for row in rows}
        inputs[b'1005'] = ({}, [{'filename': '../evil.lean', 'status': 'added'}])
        good = 'theorem t : True := trivial\n'
        oid = hashlib.sha1(b'blob %d\0' % len(good) + good.encode()).hexdigest()
        answers = {'s0': {'oid': oid, 'text': good, 'isBinary': False, 'isTruncated': False},
                   's1': {'oid': oid, 'text': good + ' ', 'isBinary': False, 'isTruncated': False},
                   's2': {'oid': oid, 'text': good, 'isBinary': False, 'isTruncated': True},
                   's3': None}
        seen = []

        def run(args, seconds, input, **kw):   # (round 2: merged_sources runs gh in its own process group)
            seen.append(json.loads(input))
            repo = {'nameWithOwner': 'o/r', **answers}
            return subprocess.CompletedProcess(args, 0, stdout=json.dumps({'data': {'rateLimit': {'remaining': 5000},
                                                                                   'repository': repo}}))
        with patch.dict(os.environ, REPO='o/r'), patch.object(credit, 'run_capped', side_effect=run):
            found = credit.merged_sources(rows, inputs)
        self.assertEqual(found, {b'1001': ('proofs/P1001.lean', oid, good.encode())})
        self.assertEqual(len(seen), 1)
        self.assertEqual(seen[0]['variables']['e0'], f"{rows[0]['merge']}:proofs/P1001.lean")
        self.assertNotIn('e4', seen[0]['variables'])             # an unsafe path is never asked for
        with patch.dict(os.environ, REPO='o/r'), patch.object(credit, 'run_capped', side_effect=OSError):
            self.assertEqual(credit.merged_sources(rows, inputs), {})


@unittest.skipUnless(has_store(), 'requires isolated Postgres fixture with migration 028 or 035')
class BulkAcknowledgementStoreTest(unittest.TestCase):
    def setUp(self):
        self.v035 = sql("select to_regclass('merger_handoff.review_file') is not null;") == 't'
        self.reset()
        self.addCleanup(self.reset)

    def reset(self):
        sql('TRUNCATE merger_handoff.credit, merger_handoff.review RESTART IDENTITY CASCADE;')
        if self.v035:
            sql('DELETE FROM merger_handoff.publisher_limits; INSERT INTO merger_handoff.publisher_limits DEFAULT VALUES;')

    def credits(self, count):
        extra_columns = ', ref_key, filing_at, files, parents' if self.v035 else ''
        values = []
        for n in range(1, count + 1):
            head, blob = f'{n:040x}', f'{n + 7000:040x}'
            extra = (f", '{n}', now(), jsonb_build_array(jsonb_build_object('path', 'proofs/p{n}.lean', 'blob', '{blob}', "
                     f"'mode', 'new')), ARRAY['{head}']") if self.v035 else ''
            values.append(f"({n}, '{head}', '{'b' * 40}', '{'c' * 40}', '{blob}', 'proofs/p{n}.lean', 'new', "
                          f"'{n}' || chr(9) || '{head}' || chr(9) || '1'{extra})")
        sql('INSERT INTO merger_handoff.review (pr, head, checked_base, policy_tree, blob, path, mode, queue_row'
            f"{extra_columns}) VALUES {', '.join(values)};"
            "INSERT INTO merger_handoff.credit (review_id, merge, next_attempt_at) "
            "SELECT id, lpad(to_hex(id + 90000), 40, '0'), now() - interval '1 minute' FROM merger_handoff.review;")

    def test_one_statement_acknowledges_only_our_claimed_credits(self):
        self.credits(40)
        token, other = str(uuid4()), str(uuid4())
        with credit.persistent():
            rows = credit.claim(token, 400)
            self.assertEqual(len(rows), 32)   # the store's cap while the sole publisher is not in use (028's)
            theirs = credit.claim(other, 400)
            self.assertEqual(len(theirs), 8)
            mine = [row['id'] for row in rows]
            acknowledged = credit.acknowledge(mine[:20] + [theirs[0]['id'], 999], token)
            self.assertEqual(acknowledged, set(mine[:20]))
            self.assertEqual(credit.acknowledge(mine[:5], token), set())   # already acknowledged
            self.assertEqual(credit.acknowledge([theirs[1]['id']], other), {theirs[1]['id']})
        self.assertEqual(sql('SELECT count(*) FROM merger_handoff.credit WHERE acknowledged_at IS NOT NULL;'), '21')

    def test_claim_size_in_use_is_capped_by_the_store(self):
        if not self.v035:
            self.skipTest('publisher_limits needs migration 035')
        self.credits(450)
        self.assertEqual(sql("SELECT merger_handoff.admission(now() + interval '10 minutes', true);"), 't')
        token = str(uuid4())
        with credit.persistent():
            self.assertEqual(len(credit.claim(token, 400)), 400)
            sql('UPDATE merger_handoff.publisher_limits SET credit_claim_batch = 30;')
            self.assertEqual(len(credit.claim(str(uuid4()), 400)), 30)
        sql('SELECT merger_handoff.admission(NULL);')

    def test_bulk_process_end_to_end_with_partial_failure(self):
        self.credits(45)
        if self.v035:
            self.assertEqual(sql("SELECT merger_handoff.admission(now() + interval '10 minutes', true);"), 't')
        # (round 7: without 037 the bulk switch runs the per-row path: base's claim of 32, credit.sh per row)
        queue = has_queue()
        rows_wanted = 45 if self.v035 and queue else 32
        post, sent = answer_all({2: 'refused', 7: 'owed', 33: None})
        with patch.dict(os.environ, OMA_CREDIT_BATCH='1'), TemporaryDirectory() as temporary, \
                patch.object(credit, 'batch_inputs', side_effect=lambda numbers, exact, **_: {n: ({}, []) for n in numbers}), \
                patch.object(credit, 'prepare', side_effect=prepared), patch.object(credit_batch, 'post', side_effect=post), \
                patch.object(credit, 'settle', side_effect=lambda root, row, inputs, **_: queue is False
                             and row['pr'] not in (2, 7, 33)), \
                contextlib.redirect_stderr(io.StringIO()):
            os.environ.pop('OMA_WRITER_CREDIT_CLAIM', None)
            claimed, settled = credit.process(Path(temporary))
        failing = {pr for pr in (2, 7, 33) if pr <= rows_wanted}
        self.assertEqual((claimed, settled), (rows_wanted, rows_wanted - len(failing)))
        self.assertEqual(sql('SELECT string_agg(r.pr::text, \',\' ORDER BY r.pr) FROM merger_handoff.credit c '
                             'JOIN merger_handoff.review r ON r.id = c.review_id WHERE c.acknowledged_at IS NULL '
                             f'AND r.pr <= {rows_wanted};'), ','.join(map(str, sorted(failing))))
        if self.v035:
            sql('SELECT merger_handoff.admission(NULL);')


def has_queue():
    return has_store() and sql("select to_regprocedure('merger_handoff.claim_credit_queue(uuid,integer)') is not null;") == 't'


# Round 7: a pass run as its own process (a handover: a new merger, nothing local kept), with fake GitHub reads, a fake
# preparation (credited when the PR is in GOOD) and a site that answers ok. Prints [[claimed, settled], prepared ids].
HANDOVER_PASS = '''
import json, os, sys
from pathlib import Path
sys.path.insert(0, os.environ['TOOLS'])
import credit_batch
import writer_credit as credit
good = set(json.loads(os.environ['GOOD']))
credit.batch_inputs = lambda numbers, exact, **_: {
    n: ({}, [{'filename': 'proofs/P%s.lean' % n.decode(), 'status': 'added'}]) for n in numbers}
credit.merged_sources = lambda group, inputs, **_: {}
tried = []
def prepare(root, row, inputs, deadline=None, source=None):
    tried.append(row['id'])
    return {'pr': row['pr'], 'oidc': '', 'merged': True, 'files': []} if row['pr'] in good else None
credit.prepare = prepare
credit_batch.post = lambda items: {'results': [{'index': i, 'status': 200, 'body': {'ok': True}} for i in range(len(items))]}
print(json.dumps([credit.process(Path(sys.argv[1])), sorted(tried)]))
'''


@unittest.skipUnless(has_queue(), 'requires isolated Postgres fixture with migration 028 or 035, and 037')
class CreditQueueStoreTest(unittest.TestCase):
    """Round 7: the order across passes is the store's (037_credit_queue.sql). Real claims, releases and deferrals on
    PostgreSQL; time passes by moving every unacknowledged row's times back (advance)."""

    def setUp(self):
        self.v035 = sql("select to_regclass('merger_handoff.review_file') is not null;") == 't'
        self.reset()
        self.addCleanup(self.reset)
        if self.v035:   # (the sole publisher in use: claims of up to publisher_limits.credit_claim_batch)
            self.assertEqual(sql("SELECT merger_handoff.admission(now() + interval '1 hour', true);"), 't')
        self.cap = 400 if self.v035 else 32
        for name, value in (('OMA_CREDIT_BATCH', '1'), ('OMA_WRITER_CREDIT_CLAIM', None)):
            patcher = patch.dict(os.environ)
            patcher.start()
            self.addCleanup(patcher.stop)
            os.environ.pop(name, None)
            if value:
                os.environ[name] = value

    def reset(self):
        sql('TRUNCATE merger_handoff.credit, merger_handoff.review RESTART IDENTITY CASCADE;')
        if self.v035:
            sql('SELECT merger_handoff.admission(NULL); DELETE FROM merger_handoff.publisher_limits; '
                'INSERT INTO merger_handoff.publisher_limits DEFAULT VALUES;')

    def credits(self, first, count):
        """count new PR-lane credits, PRs (and ids) first.., due since a second ago (newest last)."""
        extra_columns = ', ref_key, filing_at, files, parents' if self.v035 else ''
        values = []
        for n in range(first, first + count):
            head, blob = f'{n:040x}', f'{n + 7000:040x}'
            extra = (f", '{n}', now(), jsonb_build_array(jsonb_build_object('path', 'proofs/p{n}.lean', 'blob', '{blob}', "
                     f"'mode', 'new')), ARRAY['{head}']") if self.v035 else ''
            values.append(f"({n}, '{head}', '{'b' * 40}', '{'c' * 40}', '{blob}', 'proofs/p{n}.lean', 'new', "
                          f"'{n}' || chr(9) || '{head}' || chr(9) || '1'{extra})")
        sql('INSERT INTO merger_handoff.review (pr, head, checked_base, policy_tree, blob, path, mode, queue_row'
            f"{extra_columns}) VALUES {', '.join(values)};"
            "INSERT INTO merger_handoff.credit (review_id, merge, next_attempt_at) "
            "SELECT r.id, lpad(to_hex(r.id + 90000), 40, '0'), clock_timestamp() - interval '1 second' "
            f"FROM merger_handoff.review r WHERE r.pr >= {first} ORDER BY r.id;")

    @staticmethod
    def advance(seconds):
        """Let `seconds` pass: every unacknowledged row's times move back by that much (leases end, deferrals fall due)."""
        sql(f"UPDATE merger_handoff.credit SET next_attempt_at = next_attempt_at - interval '{seconds} seconds' "
            'WHERE acknowledged_at IS NULL;')
        if sql("select count(*) from information_schema.columns where table_schema = 'merger_handoff' "
               "and table_name = 'credit' and column_name = 'first_failed_at';") == '1':
            sql(f"UPDATE merger_handoff.credit SET first_failed_at = first_failed_at - interval '{seconds} seconds' "
                'WHERE acknowledged_at IS NULL;')
        if sql("select count(*) from information_schema.columns where table_schema = 'merger_handoff' "
               "and table_name = 'credit' and column_name = 'place';") == '1':   # (round 8: a released row's place)
            sql(f"UPDATE merger_handoff.credit SET place = place - interval '{seconds} seconds' "
                'WHERE acknowledged_at IS NULL;')

    @staticmethod
    def acknowledged():
        return {int(i) for i in sql('SELECT review_id FROM merger_handoff.credit WHERE acknowledged_at IS NOT NULL;').split()}

    def run_pass(self, root, good, slow=()):
        """One bulk pass in this process: every row needs a GitHub read (one proof file, no checked copy); a PR in
        `slow` holds its worker until just past the reserve point and fails; a PR for which good(pr) is true is credited, the
        others fail at once. Returns (claimed, settled, the ids whose preparation started, stderr)."""
        started = []

        def prepare(root, row, inputs, deadline=None, source=None):
            started.append(row['id'])
            if row['pr'] in slow:   # (held until just past its cap, as credit.sh is until its timeout kills it)
                time.sleep(max(0.0, deadline + 0.5 - time.monotonic()))
                return None
            return prepared(root, row, inputs) if good(row['pr']) else None
        post, _ = answer_all({})
        errors = io.StringIO()
        with patch.object(credit, 'batch_inputs', side_effect=lambda numbers, exact, **_: {
                    n: ({}, [{'filename': f'proofs/P{n.decode()}.lean', 'status': 'added'}]) for n in numbers}), \
                patch.object(credit, 'merged_sources', return_value={}), \
                patch.object(credit, 'prepare', side_effect=prepare), \
                patch.object(credit_batch, 'post', side_effect=post), \
                contextlib.redirect_stderr(errors):
            claimed, settled = credit.process(root)
        return claimed, settled, sorted(started), errors.getvalue()

    def test_stuck_rows_ahead_of_healthy_rows_do_not_starve_them(self):
        # 60 rows that fail every try (1-60), then 30 healthy rows (61-90), all reading GitHub (NO_SOURCE_PER_PASS = 30
        # a pass), one pass every 20 s. At 912500f every claimed row was leased 5 minutes, so passes 2 and 3 found
        # nothing due and the healthy rows waited (and the order lived in a state file). Now the rows not started are
        # released in their place, the failed ones deferred behind: 1-30, then 31-60, then 61-90 credited.
        # Round 8: a released row cools down for RELEASE_COOLDOWN (60 s), so the passes here are a minute apart. On
        # 028 (a claim of 32) the claim of pass 2 skips 31-32, which are cooling down (claim_credit picks by due time),
        # and pass 3 takes them first (their place): 31-90 are all tried by pass 3 either way.
        self.credits(1, 90)
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            results = []
            for _ in range(3):
                results.append(self.run_pass(root, lambda pr: pr > 60))
                self.advance(credit.RELEASE_COOLDOWN)
        started = [started for _, _, started, _ in results]
        self.assertEqual(started[0], list(range(1, 31)))
        if self.v035:
            self.assertEqual(started[1:], [list(range(31, 61)), list(range(61, 91))])
        else:
            self.assertEqual(started[1:], [list(range(33, 63)), [31, 32] + list(range(63, 91))])
        self.assertEqual(self.acknowledged(), set(range(61, 91)))
        # the stuck rows: each tried once, deferred (5 minutes after the first failure), none dropped
        self.assertEqual(sql('SELECT string_agg(DISTINCT tries::text, \',\') FROM merger_handoff.credit '
                             'WHERE acknowledged_at IS NULL;'), '1')
        self.assertEqual(sql('SELECT count(*) FROM merger_handoff.credit WHERE acknowledged_at IS NULL '
                             'AND claim IS NULL AND next_attempt_at > now();'), '60')

    def test_slow_rows_filling_the_workers_do_not_mark_the_rows_behind_them_as_tried(self):
        # 8 slow rows (1-8) take all 8 workers until the reserve point; rows 9-30 are never started. At 912500f the whole
        # chunk counted as tried and stayed leased: the next pass, 20 s later, claimed nothing. Now 9-30 are released
        # (no try counted, in their place) and credited by the next pass; 1-8 are deferred.
        self.credits(1, 30)
        with TemporaryDirectory() as temporary, patch.object(credit, 'SEND_SECONDS', 8), \
                patch.object(credit, 'GRAPHQL_SECONDS', 1), patch.object(credit, 'CHUNK_ESTIMATE', 1), \
                patch.object(credit, 'ACK_SECONDS', 0.5), patch.object(credit_batch, 'BATCH_MIN_SECONDS', 1), \
                patch.object(credit_batch, 'SINGLE_SECONDS', 1):
            root = Path(temporary)
            claimed, settled, started, _ = self.run_pass(root, lambda pr: True, slow=range(1, 9))
            self.assertEqual((claimed, settled, started), (30, 0, list(range(1, 9))))
            # (round 8: released to cool down RELEASE_COOLDOWN seconds, their place kept)
            due = sql('SELECT string_agg(review_id::text, \',\' ORDER BY review_id) FROM merger_handoff.credit '
                      "WHERE claim IS NULL AND next_attempt_at BETWEEN now() + interval '50 seconds' "
                      "AND now() + interval '60 seconds' AND place < now() - interval '1 second';")
            self.advance(credit.RELEASE_COOLDOWN)
            claimed, settled, started, _ = self.run_pass(root, lambda pr: True)
        self.assertEqual((claimed, settled, started), (22, 22, list(range(9, 31))))
        self.assertEqual(self.acknowledged(), set(range(9, 31)))
        # after pass 1: 9-30 were released (due after the cooldown, in their place), with no try counted; 1-8 had one
        # failed try each
        self.assertEqual(due, ','.join(map(str, range(9, 31))))
        self.assertEqual(sql('SELECT string_agg(review_id || \':\' || tries, \',\' ORDER BY review_id) '
                             'FROM merger_handoff.credit WHERE tries > 0 OR review_id > 8;'),
                         ','.join([f'{i}:1' for i in range(1, 9)] + [f'{i}:0' for i in range(9, 31)]))

    def test_new_slow_rows_every_pass_do_not_starve_a_once_failed_row(self):
        # Row 1 fails once. Then 35 new rows that read GitHub and fail every try arrive before every pass (more than the
        # 30 a pass prepares). Round 6 put rows never tried ahead of every retry, so row 1 never came back. Now it comes
        # back in its place (its failure + 5 minutes): behind the rows placed before it, ahead of all later ones.
        self.credits(1, 1)
        failed_once = {'done': False}

        def good(pr):
            return pr == 1 and failed_once['done']
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            _, _, started, _ = self.run_pass(root, good)
            self.assertEqual(started, [1])
            failed_once['done'] = True
            first_new, credited_at, tried_new, placed_before, released = 2, None, set(), set(), set()
            for index in range(1, 31):
                self.advance(20)
                self.credits(first_new, 35)
                placed_before |= {int(i) for i in sql(
                    f'SELECT review_id FROM merger_handoff.credit WHERE review_id >= {first_new} AND next_attempt_at < '
                    '(SELECT next_attempt_at FROM merger_handoff.credit WHERE review_id = 1);').split()}
                first_new += 35
                _, _, started, _ = self.run_pass(root, good)
                # (round 8: the rows this pass released, cooling down)
                released |= {int(i) for i in sql(
                    'SELECT review_id FROM merger_handoff.credit WHERE acknowledged_at IS NULL AND claim IS NULL '
                    'AND tries = 0 AND next_attempt_at > now();').split()}
                tried_new |= set(started) - {1}
                if 1 in self.acknowledged():
                    credited_at = index
                    break
        # due about 15 passes after its failure; the (about 15 x 35) rows placed before it are prepared 30 a pass first
        self.assertIsNotNone(credited_at, 'the once-failed row was never retried')
        self.assertLessEqual(credited_at, 20)
        # and new work is not starved either: every row that arrived before the retry fell due was prepared first,
        # except (round 8) rows a pass released: they cool down for RELEASE_COOLDOWN, and claim_credit (by due time)
        # then claims them behind the rows that fell due before their cooldown ended, so the retry may come first. They
        # keep their place once claimed. (028: the 2 of a 32-row claim not started; 035: the rows after READ_AHEAD.)
        self.assertGreater(len(placed_before), 35 * 12)
        self.assertLessEqual(placed_before - tried_new, released)
        self.assertLessEqual(credited_at, -(-(len(placed_before) + 1) // credit.NO_SOURCE_PER_PASS))

    def test_the_order_survives_a_handover(self):
        # Each pass is a new process with a new root (a handover: nothing kept locally). Rows 1-30 fail, 31-60 are
        # healthy; 6 minutes pass between the two (the leases end, row 1-30's first deferral falls due too). At 912500f
        # the new process had no state, took the claim in id order and tried 1-30 again: 31-60 waited. Now their
        # places (unchanged since they were released) put them first.
        self.credits(1, 60)
        outputs = []
        with TemporaryDirectory() as temporary:
            (Path(temporary) / 'pass.py').write_text(HANDOVER_PASS)
            env = dict(os.environ, TOOLS=str(ROOT / 'tools'), GOOD=json.dumps(list(range(31, 61))))
            for index in range(2):
                root = Path(temporary) / f'root{index}'
                root.mkdir()
                output = subprocess.run([sys.executable, '-I', str(Path(temporary) / 'pass.py'), str(root)], env=env,
                                        capture_output=True, text=True, timeout=120, check=True)
                outputs.append(json.loads(output.stdout.splitlines()[-1]))
                self.advance(360)
        claimed = min(60, self.cap)
        self.assertEqual(outputs[0], [[claimed, 0], list(range(1, 31))])
        self.assertEqual(outputs[1], [[claimed, 30], list(range(31, 61))])
        self.assertEqual(self.acknowledged(), set(range(31, 61)))

    def test_alert_and_unresolved_list_after_the_thresholds(self):
        # A row that fails every try is deferred 5, 10, 20, 40, 80 minutes...: after its 6th failed try, an ALERT and a
        # line in credit-unresolved, kept on every pass (each in a new root: the list comes from the store). A row whose
        # first failure is 24 h old is held at its next failed try whatever its count. Once credited, both leave the list.
        self.credits(1, 2)
        sql("UPDATE merger_handoff.credit SET tries = 1, first_failed_at = now() - interval '25 hours', "
            "next_attempt_at = now() + interval '10 years' WHERE review_id = 2;")
        delays, alerts, texts = [], [], []
        with TemporaryDirectory() as temporary:
            for index in range(7):
                root = Path(temporary) / f'root{index}'
                root.mkdir()
                _, _, started, errors = self.run_pass(root, lambda pr: False)
                self.assertEqual(started, [1])
                alerts.append(errors.count('ALERT'))
                texts.append(errors)
                delays.append(int(float(sql("SELECT extract(epoch FROM next_attempt_at - now()) FROM merger_handoff.credit "
                                            'WHERE review_id = 1;'))))
                listed = (root / credit.UNRESOLVED_FILE).read_text().split('\n')
                self.assertEqual([line.split()[:3] for line in listed if line.startswith('1 ')],
                                 [['1', '1', str(index + 1)]] if index + 1 >= credit.HOLD_TRIES else [])
                if index < 6:
                    self.advance(delays[-1] + 1)
            self.assertIn('ALERT writer credit 1 (PR 1): not credited after 6 tries since', texts[5])
            self.assertIn(f'listed in {credit.UNRESOLVED_FILE}', texts[5])
            self.assertEqual(alerts, [0, 0, 0, 0, 0, 1, 1])
            # 5, 10, 20, 40, 80, 160, 320 minutes (at most 6 h)
            self.assertEqual([round(d / 60) for d in delays], [5, 10, 20, 40, 80, 160, 320])
            # a pass that claims nothing still lists it (from the store)
            root = Path(temporary) / 'idle'
            root.mkdir()
            self.assertEqual(self.run_pass(root, lambda pr: False)[:3], (0, 0, []))
            self.assertEqual([line.split()[:3] for line in (root / credit.UNRESOLVED_FILE).read_text().splitlines()],
                             [['2', '2', '1'], ['1', '1', '7']])   # (row 2: first failure over 24 h ago, 1 try)
            # the 24 h rule: row 2 (1 try, first failure 25 h ago) fails once more
            sql("UPDATE merger_handoff.credit SET next_attempt_at = now() - interval '1 second' WHERE review_id = 2;")
            root = Path(temporary) / 'day'
            root.mkdir()
            _, _, started, errors = self.run_pass(root, lambda pr: False)
            self.assertEqual(started, [2])
            self.assertIn('ALERT writer credit 2 (PR 2): not credited after 2 tries since', errors)
            self.assertEqual([line.split()[:3] for line in (root / credit.UNRESOLVED_FILE).read_text().splitlines()],
                             [['2', '2', '2'], ['1', '1', '7']])
            # credited: the list empties (rows are never dropped before that)
            self.advance(7 * 3600)
            root = Path(temporary) / 'paid'
            root.mkdir()
            self.assertEqual(self.run_pass(root, lambda pr: True)[:2], (2, 2))
            self.assertEqual((root / credit.UNRESOLVED_FILE).read_text(), '')
        self.assertEqual(self.acknowledged(), {1, 2})

    def test_unstarted_rows_cool_down_and_are_not_read_from_github_every_pass(self):
        # Round 8: 400 rows, every GitHub read fails (a fake gh: no network), a pass every 20 s for 3 minutes. At
        # 998ae9d each pass claimed and read all of them again (4 GraphQL queries, 36 in all) and started 4 (REST).
        # Now a pass reads READ_AHEAD rows (1 query); the rows not started are released in their place and cool down
        # RELEASE_COOLDOWN (60 s): passes 2-3 claim nothing and read nothing, pass 4 goes on at row 5.
        if not self.v035:
            self.skipTest("028's claim_credit caps a claim at 32 rows, one read group; the fake-store test covers it")
        self.credits(1, 400)
        per_pass, started = [], []
        with TemporaryDirectory() as temporary:
            github, queries = failing_github(temporary)
            for index in range(9):
                root = Path(temporary) / f'root{index}'
                root.mkdir()
                tried = []

                def prepare(root, row, inputs, deadline=None, source=None):
                    tried.append(row['id'])
                before = queries()
                with patch.dict(os.environ, github), patch.object(credit, 'prepare', side_effect=prepare), \
                        contextlib.redirect_stderr(io.StringIO()):
                    credit.process(root)
                per_pass.append(queries() - before)
                started.append(sorted(tried))
                if index == 0:   # released: no try, due after the cooldown, the place kept
                    released = sql(
                        'SELECT count(*) FROM merger_handoff.credit c WHERE review_id > 4 AND claim IS NULL AND tries = 0 '
                        "AND next_attempt_at > now() + interval '50 seconds' "
                        "AND (to_jsonb(c) ->> 'place')::timestamptz < now();")
                self.advance(20)
        self.assertEqual(per_pass, [1, 0, 0, 1, 0, 0, 1, 0, 0])           # [4] * 9 on 998ae9d
        self.assertEqual(released, '396')
        self.assertEqual(started, [[1, 2, 3, 4], [], [], [5, 6, 7, 8], [], [], [9, 10, 11, 12], [], []])

    def run_load_pass(self, root, slow_prs, started):
        """Round 8: one pass in which the rows of slow_prs need a GitHub read (no checked merged file) and every other row
        reads nothing more (1.4 s of preparation each); every row is credited. A short pass (SEND_SECONDS 6, the server's
        batch switch known to be on: the reserve point 4.5 s in): three rounds of the 8 workers (24 rows) in the first
        chunk, and no time for a second."""
        def prepare(root, row, inputs, deadline=None, source=None):
            started.append(row['id'])
            if row['pr'] not in slow_prs:
                time.sleep(1.4)
            return prepared(root, row, inputs)
        credit.write_mode(root, False)
        with patch.object(credit, 'SEND_SECONDS', 6), patch.object(credit, 'GRAPHQL_SECONDS', 0.2), \
                patch.object(credit, 'CHUNK_ESTIMATE', 1), patch.object(credit, 'ACK_SECONDS', 0.5), \
                patch.object(credit_batch, 'BATCH_MIN_SECONDS', 1), patch.object(credit_batch, 'SINGLE_SECONDS', 1), \
                patch.object(credit, 'batch_inputs', side_effect=lambda numbers, exact, **_: {
                    n: ({}, [{'filename': f'proofs/P{n.decode()}.lean', 'status': 'added'}]) for n in numbers}), \
                patch.object(credit, 'merged_sources', side_effect=lambda group, inputs, **_: {
                    str(row['pr']).encode(): (f"proofs/P{row['pr']}.lean", '0' * 40, b'x')
                    for row in group if row['pr'] not in slow_prs}), \
                patch.object(credit, 'prepare', side_effect=prepare), \
                patch.object(credit_batch, 'post', side_effect=answer_all({})[0]), \
                contextlib.redirect_stderr(io.StringIO()):
            return credit.process(root)

    def test_the_oldest_slow_row_starts_under_heavy_fast_load(self):
        # Round 8: row 1 needs a GitHub read; 60 rows that read nothing are behind it and 40 more arrive before every
        # pass, more than a pass prepares (24). At 998ae9d the fast rows always went first, the pass ran out of
        # time before row 1, and row 1 was released in its place, pass after pass: never started. Now the OLDEST_SLOW
        # oldest rows that need a read go first: row 1 starts in the first pass.
        self.credits(1, 61)
        first_new, started_at = 62, None
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            for index in range(1, 6):
                started = []
                self.run_load_pass(root, {1}, started)
                if 1 in started:
                    started_at = index
                    break
                self.advance(credit.RELEASE_COOLDOWN if hasattr(credit, 'RELEASE_COOLDOWN') else 20)
                self.credits(first_new, 40)
                first_new += 40
        self.assertEqual(started_at, 1, 'the oldest slow row never started')   # None on 998ae9d
        self.assertIn(1, self.acknowledged())

    def test_alert_when_a_claimed_rows_place_is_hours_old(self):
        # Round 8: a row that has waited PLACE_ALERT_SECONDS (2 h) in its place raises one ALERT line in the pass that
        # claims it (naming the oldest); a pass without such a row raises none.
        self.credits(1, 3)
        sql("UPDATE merger_handoff.credit SET next_attempt_at = now() - interval '3 hours' WHERE review_id IN (1, 2);")
        sql("UPDATE merger_handoff.credit SET next_attempt_at = now() - interval '4 hours' WHERE review_id = 2;")
        with TemporaryDirectory() as temporary:
            _, _, started, errors = self.run_pass(Path(temporary), lambda pr: pr == 3)
            self.assertEqual(started, [1, 2, 3])
            self.assertEqual(errors.count('ALERT writer credit:'), 1)
            self.assertIn('ALERT writer credit: 2 claimed rows placed over 2 h ago; oldest 2 (PR 2) placed ', errors)
            self.advance(3600)   # (rows 1 and 2 deferred 5 minutes: their places are now their new due times)
            _, _, started, errors = self.run_pass(Path(temporary), lambda pr: True)
        self.assertEqual(started, [1, 2])
        self.assertNotIn('ALERT', errors)

    def test_role_without_execute_on_the_queue_runs_the_per_row_path(self):
        # Round 8: the merger's role can read and write the tables and run 028/035's functions, but not all of 037's
        # (not granted). At 998ae9d queue_ready checked only that the functions exist: claim_credit_queue failed with
        # permission denied and the pass credited nothing, every pass. Now has_function_privilege is checked on every
        # one of them: without EXECUTE on any, the pass runs the per-row path and says so in one line.
        role = 'oma_credit_test_noexec'
        # (round 9: with a password, as CI's Postgres service authenticates every TCP login by password)
        password = 'writer-test'

        def drop():
            if sql(f"select count(*) from pg_roles where rolname = '{role}';") == '1':
                sql(f'DROP OWNED BY {role}; DROP ROLE {role};')
        drop()
        self.addCleanup(drop)
        sql(f"CREATE ROLE {role} LOGIN PASSWORD '{password}'; "
            f'GRANT USAGE ON SCHEMA merger_handoff TO {role}; '
            f'GRANT SELECT, INSERT, UPDATE, DELETE ON ALL TABLES IN SCHEMA merger_handoff TO {role}; '
            f'GRANT USAGE, SELECT ON ALL SEQUENCES IN SCHEMA merger_handoff TO {role};')
        for revoked in (credit.QUEUE_FUNCTIONS, ('release_credit(bigint,uuid,timestamptz)',)):
            self.reset()
            self.credits(1, 40)
            sql(f'GRANT EXECUTE ON ALL FUNCTIONS IN SCHEMA merger_handoff TO {role};'
                + ''.join(f'REVOKE EXECUTE ON FUNCTION merger_handoff.{name} FROM {role};' for name in revoked))
            errors = io.StringIO()
            with TemporaryDirectory() as temporary, patch.dict(os.environ, PGUSER=role, PGPASSWORD=password), \
                    patch.object(credit, 'batch_inputs', side_effect=lambda numbers, exact, **_: {n: ({}, []) for n in numbers}), \
                    patch.object(credit, 'settle', side_effect=lambda root, row, inputs, **_: row['pr'] % 2 == 0), \
                    patch.object(credit, 'prepare', side_effect=AssertionError('no bulk preparation')), \
                    contextlib.redirect_stderr(errors):
                self.assertEqual(credit.process(Path(temporary)), (32, 16), revoked)
            self.assertEqual(errors.getvalue().count('\n'), 1)
            self.assertIn("needs EXECUTE on migration 037's functions for this role; this pass runs the per-row path",
                          errors.getvalue())
            self.assertEqual(sql('SELECT count(*) FROM merger_handoff.credit WHERE tries > 0;'), '0')

    def test_switch_off_never_touches_the_queue(self):
        # With the switch off (and OMA_WRITER_CREDIT_CLAIM set), the pass is base's: claim_credit with 32, no tries,
        # no release, no deferral: a failed row keeps its claim and 5-minute lease.
        os.environ['OMA_CREDIT_BATCH'] = '0'
        os.environ['OMA_WRITER_CREDIT_CLAIM'] = '400'
        self.credits(1, 40)
        with TemporaryDirectory() as temporary, \
                patch.object(credit, 'batch_inputs', side_effect=lambda numbers, exact, **_: {n: ({}, []) for n in numbers}), \
                patch.object(credit, 'settle', side_effect=lambda root, row, inputs, **_: row['pr'] % 2 == 0), \
                patch.object(credit, 'queue_ready', create=True, side_effect=AssertionError('the queue is not asked')):
            self.assertEqual(credit.process(Path(temporary)), (32, 16))
            self.assertFalse((Path(temporary) / credit.UNRESOLVED_FILE).exists())
        self.assertEqual(sql('SELECT count(*) FROM merger_handoff.credit WHERE tries > 0 OR first_failed_at IS NOT NULL;'),
                         '0')
        self.assertEqual(sql('SELECT count(*) FROM merger_handoff.credit WHERE acknowledged_at IS NULL AND claim IS NOT NULL '
                             "AND next_attempt_at BETWEEN now() + interval '4 minutes' AND now() + interval '5 minutes';"),
                         '16')


class ThrottledReadsTest(unittest.TestCase):
    """r7 (Codex/Neon A): a throttled GraphQL read is not "missing": the pass sends none of its rows to credit.sh's REST
    reads (the seal chain's REST walk is up to 32 calls a row), and every read of a group ends by the group's deadline."""

    def rows(self, numbers):
        return [dict(pr=n, head=f'{n:040x}', merge=f'{n + 1000:040x}', id=n, place=n) for n in numbers]

    def test_a_throttled_read_sends_no_row_to_the_rest_fallback(self):
        rows = self.rows([11, 12, 13])
        seen = {}

        def throttled(numbers, exact, deadline=None, report=None):
            seen['deadline'] = deadline
            report['throttled'] = True
            return {b'11': ({'merge_commit_sha': rows[0]['merge']}, [{'filename': 'README.md', 'status': 'added'}])}   # (needs no read)
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            pass_ = credit.Pass(root, rows, 'token', time.monotonic() + credit.SEND_SECONDS)
            with patch.object(credit, 'batch_inputs', side_effect=throttled), \
                    patch.object(credit, 'merged_sources', side_effect=AssertionError('no read after a throttled one')):
                started = time.monotonic()
                pass_.read_inputs()
            self.assertTrue(pass_.throttled)
            # (the group's reads end by its budget: an absolute deadline, 2 x GRAPHQL_SECONDS from the start at most)
            self.assertLessEqual(seen['deadline'], started + 2 * credit.GRAPHQL_SECONDS + 0.5)
            self.assertEqual(pass_.used[0], credit.REST_PER_PASS)
            # (12 and 13 have no inputs: they are neither prepared through REST nor counted against the bounded fallback)
            self.assertEqual([row['pr'] for row in pass_.order()], [11])
            self.assertEqual(credit.bounded(rows[1:], pass_.inputs, pass_.used), [])

    def test_missing_inputs_still_take_the_bounded_rest_fallback(self):
        rows = self.rows([21, 22])
        with TemporaryDirectory() as tmp:
            pass_ = credit.Pass(Path(tmp), rows, 'token', time.monotonic() + credit.SEND_SECONDS)
            with patch.object(credit, 'batch_inputs', return_value={}), patch.object(credit, 'merged_sources', return_value={}):
                pass_.read_inputs()
            self.assertFalse(pass_.throttled)
            self.assertEqual([row['pr'] for row in pass_.order()], [21, 22])

    def test_merged_sources_read_ends_by_the_deadline(self):
        rows = self.rows([31])
        inputs = {b'31': ({'merge_commit_sha': rows[0]['merge']}, [{'filename': 'proofs/a.lean', 'status': 'added'}])}
        with patch.dict(os.environ, REPO='o/r'), patch.object(credit, 'run_capped') as run:
            run.return_value = SimpleNamespace(returncode=1, stdout=b'')
            credit.merged_sources(rows, inputs, deadline=time.monotonic() + 4)
            self.assertLessEqual(run.call_args.args[1], 4)
            run.reset_mock()
            credit.merged_sources(rows, inputs, deadline=time.monotonic() + 0.5)
            run.assert_not_called()


class ThrottlingEverywhereTest(unittest.TestCase):
    """r8 (Codex/Neon): every credit path under GitHub's throttling. The merged files' query answered HTTP 429 (or 403,
    RATE_LIMITED, too few points) is "throttled", not "no answer": no row of the pass goes to credit.sh's REST reads; the
    per-row path (bulk off) runs within an absolute deadline too, and a throttled read sends it no REST fallback."""

    def rows(self, numbers):
        return [dict(pr=n, head=f'{n:040x}', merge=f'{n + 1000:040x}', id=n, place=n) for n in numbers]

    def test_a_429_on_the_merged_files_query_is_throttled(self):
        rows = self.rows([41, 42])
        inputs = {str(n).encode(): ({'merge_commit_sha': rows[i]['merge']}, [{'filename': f'proofs/P{n}.lean', 'status': 'added'}])
                  for i, n in enumerate((41, 42))}
        for stderr, stdout in ((b'gh: HTTP 429: too many requests', b''), (b'HTTP 403: secondary rate limit', b''),
                               (b'', json.dumps(dict(errors=[dict(type='RATE_LIMITED')])).encode()),
                               (b'', json.dumps(dict(data=dict(rateLimit=dict(remaining=5), repository={}))).encode())):
            with patch.dict(os.environ, REPO='o/r'), patch.object(credit, 'run_capped') as run:
                run.return_value = SimpleNamespace(returncode=1 if stderr else 0, stdout=stdout, stderr=stderr)
                report = {}
                self.assertEqual(credit.merged_sources(rows, inputs, report=report), {})
                self.assertEqual(report, {'throttled': True}, stderr or stdout)
            with TemporaryDirectory() as tmp:
                pass_ = credit.Pass(Path(tmp), rows, 'token', time.monotonic() + credit.SEND_SECONDS)
                with patch.object(credit, 'batch_inputs', return_value=dict(inputs)), \
                        patch.object(credit, 'merged_sources', side_effect=lambda group, found, deadline=None, report=None:
                                     report.update(throttled=True) or {}):
                    pass_.read_inputs()
                self.assertTrue(pass_.throttled)
                self.assertEqual(pass_.used[0], credit.REST_PER_PASS)
                # (both rows would read their merged file from GitHub: none is prepared this pass)
                self.assertEqual(pass_.order(), [])
        # (a failure that is not GitHub's throttling, a 502 or a timeout: "no answer", as before: credit.sh reads it)
        with patch.dict(os.environ, REPO='o/r'), patch.object(credit, 'run_capped') as run:
            for effect in (SimpleNamespace(returncode=1, stdout=b'', stderr=b'HTTP 502: Bad Gateway'),
                           subprocess.TimeoutExpired('gh', 15)):
                run.side_effect = [effect]
                report = {}
                self.assertEqual(credit.merged_sources(rows, inputs, report=report), {})
                self.assertEqual(report, {})

    def test_the_per_row_path_has_an_absolute_deadline(self):
        rows = self.rows([51, 52, 53])
        seen = []

        def settle(root, row, inputs, deadline=None):
            seen.append((row['pr'], deadline))
            return True
        with TemporaryDirectory() as tmp, patch.object(credit, 'bulk_on', return_value=False), \
                patch.object(credit, 'claim', return_value=rows), patch.object(credit, 'store', return_value='t'), \
                patch.object(credit, 'settle', side_effect=settle):
            began = time.monotonic()
            # (inputs throttled: r10 (Codex/Neon), no row is settled, not even the one with inputs, whose credit.sh
            # would read its sources from GitHub (r9: (3, 1), #51 settled); no REST fallback for the others)
            with patch.object(credit, 'batch_inputs', side_effect=lambda numbers, exact, deadline=None, report=None:
                              (report.update(throttled=True), {b'51': ({}, [])})[1]) as read:
                self.assertEqual(credit.process(Path(tmp)), (3, 0))
            self.assertEqual(seen, [])
            self.assertLessEqual(read.call_args.kwargs['deadline'], began + 2 * credit.GRAPHQL_SECONDS + 1)
            # (not throttled: the bounded REST fallback as before, every row within the same deadline)
            seen.clear()
            with patch.object(credit, 'batch_inputs', return_value={}):
                self.assertEqual(credit.process(Path(tmp)), (3, 3))
            self.assertEqual(sorted(pr for pr, _ in seen), [51, 52, 53])
            self.assertEqual(len({deadline for _, deadline in seen}), 1)
            self.assertLessEqual(seen[0][1], began + credit.SEND_SECONDS + 1)

    def test_settle_ends_by_the_deadline(self):
        row = self.rows([61])[0]
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / 'base/tools').mkdir(parents=True)
            (root / 'base/tools/credit.sh').write_text('echo "$CREDIT_DEADLINE" > "$OUT"; echo \'{"ok":true}\'\n')
            with patch.object(credit, 'run_capped', wraps=credit.run_capped) as run, \
                    patch.dict(os.environ, OUT=str(root / 'deadline')):
                self.assertFalse(credit.settle(root, row, None, deadline=time.monotonic() + 0.5))
                run.assert_not_called()
                credit.settle(root, row, None, deadline=time.monotonic() + 20)
                self.assertLessEqual(run.call_args.args[1], 20)   # (r10: run_capped, killed whole at its time)
                self.assertLessEqual(int((root / 'deadline').read_text()), time.time() + 21)


if __name__ == '__main__':
    unittest.main()
