"""Offline coverage for complete bounded blob hydration and byte-sized budgets."""
import ast
from contextlib import contextmanager, redirect_stdout
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import threading
import time
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / 'tests'), str(ROOT / 'tools')]
import test_writer_publish_r9 as fixture
import test_writer_handoff as handoff_fixture
import writer_handoff as handoff
import writer_mirror as mirror
import writer_publish as writer


class PublisherR13Test(unittest.TestCase):
    setUp = fixture.PublisherR9Test.setUp
    publisher = fixture.PublisherR9Test.publisher

    @contextmanager
    def blobs(self, count, workers=4, failure=None):
        data = {}
        for n in range(count):
            body = f'blob-{n}'.encode()
            data[hashlib.sha1(b'blob %d\0' % len(body) + body).hexdigest()] = body
        ordered = sorted(data)
        rows = [dict(id=n, lane='site', head='a' * 40, checked_base='b' * 40, offered_at=1,
                     files=[dict(blob=blob)]) for n, blob in enumerate(ordered, 1)]
        state = SimpleNamespace(data=data, ordered=ordered, rows=rows, present=set(), reads=[],
                                active=0, peak=0, log=io.StringIO())
        lock = threading.Lock()

        def read(url, token, deadline):
            blob = url.rsplit('/', 1)[1]
            with lock:
                state.active += 1
                state.peak = max(state.peak, state.active)
                state.reads.append(blob)
            try:
                time.sleep(.001)
                return failure(blob, deadline, state) if failure else data[blob]
            finally:
                with lock:
                    state.active -= 1

        def write(command, *, input, **kwargs):
            self.assertIn('hash-object', command)
            self.assertEqual(kwargs['timeout'], 10)
            blob = hashlib.sha1(b'blob %d\0' % len(input) + input).hexdigest()
            state.present.add(blob)
            return subprocess.CompletedProcess(command, 0, (blob + '\n').encode(), b'')

        with patch.dict(os.environ, OMA_SITE_BLOB_URL='https://fixture.example/{blob}',
                        OMA_SITE_BLOB_WORKERS=str(workers)), \
                patch.object(writer, 'missing_blobs', side_effect=lambda repo, blobs: set(blobs) - state.present), \
                patch.object(writer, 'site_blob_read', side_effect=read), \
                patch.object(writer.subprocess, 'run', side_effect=write), redirect_stdout(state.log):
            yield state

    def test_every_blob_is_fetched_at_300_and_beyond_old_mirror_cap(self):
        for count in (300, 1501):
            with self.subTest(count=count), self.blobs(count) as state:
                self.assertEqual(writer.site_blobs_from_store(self.repo, state.rows), count)
                self.assertEqual(set(state.reads), set(state.data))
                self.assertEqual(len(state.reads), count)
                self.assertEqual(state.present, set(state.data))
                self.assertEqual(state.log.getvalue(), '')

    def test_concurrency_respects_existing_worker_knob(self):
        for workers in (1, 3, 8, 40, 0):
            with self.subTest(workers=workers), self.blobs(100, workers) as state:
                self.assertEqual(writer.site_blobs_from_store(self.repo, state.rows), 100)
                self.assertLessEqual(state.peak, max(1, min(32, workers)))
                if workers > 1:
                    self.assertGreater(state.peak, 1)

    def test_no_batch_deadline_and_each_read_gets_its_full_bound(self):
        clock = [0]
        def read(blob, deadline, state):
            self.assertEqual(deadline - clock[0], writer.SITE_BLOB_READ_SECONDS)
            clock[0] += 9
            return state.data[blob]
        with self.blobs(300, workers=1, failure=read) as state, \
                patch.object(writer.time, 'monotonic', side_effect=lambda: clock[0]):
            self.assertEqual(writer.site_blobs_from_store(self.repo, state.rows), 300)
            self.assertGreater(clock[0], writer.SITE_BLOB_SECONDS)

    def test_one_unreadable_blob_holds_its_row_and_logs_reason(self):
        def read(blob, deadline, state):
            return None if blob == state.ordered[2] else state.data[blob]
        with self.blobs(300, failure=read) as state, \
                patch.object(writer, 'lane_problem', return_value=None), \
                patch.object(writer, 'local_commits', side_effect=lambda repo, commits: commits):
            self.assertEqual(writer.site_blobs_from_store(self.repo, state.rows), 299)
            publisher = self.publisher()
            publisher.expire_lane_waits = Mock()
            publisher.hold_lanes(state.rows)
            self.assertEqual(set(publisher.lane_waits), {writer.wait_key(state.rows[2])})
            self.assertEqual(publisher.lane_inputs_missing(state.rows[2]), 'objects-missing')
            saved = json.loads((self.root / writer.FETCH_WAITS).read_text())
            self.assertTrue(saved['lanes'])
            self.assertIn('site row 3 holds: 1 blobs unavailable', state.log.getvalue())
            self.assertIn('read-unavailable-or-timeout (10s bound)', state.log.getvalue())

    def test_hash_mismatch_and_write_timeout_are_explicit_holds(self):
        for problem in ('hash', 'write'):
            with self.subTest(problem=problem), self.blobs(1) as state:
                if problem == 'hash':
                    writer.site_blob_read.side_effect = lambda *args: b'wrong blob'
                else:
                    writer.subprocess.run.side_effect = subprocess.TimeoutExpired(['git'], 10)
                self.assertEqual(writer.site_blobs_from_store(self.repo, state.rows), 0)
                self.assertTrue(writer.lane_objects_missing(self.repo, state.rows[0]))
                self.assertIn('hash-mismatch' if problem == 'hash' else 'write-failed', state.log.getvalue())

    def test_inventory_failure_is_an_explicit_hold(self):
        with self.blobs(1) as state:
            writer.missing_blobs.side_effect = subprocess.TimeoutExpired(['git'], 25)
            with self.assertRaisesRegex(mirror.Hold, 'site blob inventory unavailable; rows held'):
                writer.site_blobs_from_store(self.repo, state.rows)

    def test_mid_batch_429_stops_pass_and_persists_backoff(self):
        def read(blob, deadline, state):
            if blob == state.ordered[5]:
                raise mirror.DownloadFailure('rate')
            return state.data[blob]
        with self.blobs(300, workers=1, failure=read) as state, \
                patch.object(writer.time, 'time', return_value=fixture.NOW), \
                patch.object(writer.random, 'uniform', return_value=0), \
                patch.object(writer, 'lane_problem', return_value=None), \
                patch.object(mirror, 'hydrate_packs'), patch.object(mirror, 'git') as git:
            publisher = self.publisher()
            publisher.lanes = state.rows
            with self.assertRaises(mirror.DownloadFailure) as caught:
                publisher.mirror_inputs([])
            self.assertEqual(caught.exception.kind, 'rate')
            self.assertEqual(state.reads, state.ordered[:6])
            git.assert_not_called()  # No later ref read or fetch in the pass.
            publisher.remote_failed(caught.exception)
            restarted = self.publisher()
            self.assertEqual(restarted.fetch_not_before, fixture.NOW + 300)
            self.assertEqual(restarted.fetch_backoff_kind, 'rate')
            self.assertIn('rate-stop', state.log.getvalue())

    def test_rate_wins_over_an_earlier_unreadable_blob(self):
        def read(blob, deadline, state):
            if blob == state.ordered[0]:
                return None
            raise mirror.DownloadFailure('rate')
        with self.blobs(20, workers=1, failure=read) as state:
            with self.assertRaises(mirror.DownloadFailure) as caught:
                writer.site_blobs_from_store(self.repo, state.rows)
            self.assertEqual(caught.exception.kind, 'rate')
            self.assertEqual(len(state.reads), 2)

    def test_turn_byte_defaults_and_overrides_in_all_modes(self):
        for mode in (None, '0', '1'):
            with self.subTest(mode=mode), patch.dict(os.environ):
                os.environ.pop('OMA_PUBLISHER_MIRROR', None)
                if mode is not None:
                    os.environ['OMA_PUBLISHER_MIRROR'] = mode
                default = 150_000_000 if mode == '1' else 40_000_000   # OFF keeps c90ff80's 40 MB
                for value, expected in (('', default), ('bad', default),
                                        ('40000000', 40_000_000), ('0', 0)):
                    os.environ['OMA_PUBLISHER_TURN_BYTES'] = value
                    self.assertEqual(writer.turn_bytes(), expected)

    def test_transfer_timeout_scaling_and_rounding(self):
        for size in (40_000_000, 120_000_000, 150_000_000, 200_000_000):
            with self.subTest(size=size), patch.dict(os.environ, OMA_PUBLISHER_TURN_BYTES=str(size)):
                for base in (30, 150, 180, 300):
                    self.assertEqual(mirror.turn_timeout(base), (base * size + 39_999_999) // 40_000_000)
                self.assertEqual(writer.turn_kill(150, 60), mirror.turn_timeout(150))
                self.assertEqual(writer.turn_kill(150, 200), mirror.turn_timeout(300))
        with patch.dict(os.environ, OMA_PUBLISHER_TURN_BYTES='0'):
            self.assertEqual(mirror.turn_timeout(300), 1125)
            self.assertEqual(mirror.turn_timeout(300, 200_000_000), 1500)

    def test_long_push_transport_and_clock_are_covered_by_handoff(self):
        with patch.dict(os.environ, OMA_PUBLISHER_TURN_BYTES=''), \
                patch.object(writer.time, 'time', return_value=fixture.NOW), \
                patch.object(writer.subprocess, 'run', return_value=subprocess.CompletedProcess([], 0)) as run:
            for commits, expected in ((60, 563), (200, 1125)):
                kill = writer.turn_kill(150, commits)
                self.assertEqual(kill, expected)
                writer.push_transport(self.repo, kill)('push')
                self.assertEqual(run.call_args.args[0][:4], ['timeout', '-k', '5', str(kill)])
                self.assertEqual(run.call_args.kwargs['timeout'], kill + 20)
                deadline = writer.mirror_barrier(self.root, pushing=True, kill=kill)
                self.assertEqual(deadline, fixture.NOW + kill + 30)
                self.assertEqual(writer.mirror_barrier(self.root), deadline)
                clock = writer.PushClock(self.root / 'clock')
                clock.begin(kill)
                self.assertLessEqual(clock.read()[1], deadline)

    def test_unknown_long_push_keeps_its_full_deadline_after_staging(self):
        plan = dict(main_before='a' * 40, journal_before='b' * 40, owner_before='c' * 40,
                    main_after='d' * 40, journal_after='e' * 40, owner_after='f' * 40, members=[dict(id=1)])
        before = dict(zip(writer.REFS, (plan['main_before'], plan['journal_before'], plan['owner_before'])))
        clock = writer.PushClock(self.root / 'clock')
        def transport(*args):
            self.assertEqual(writer.mirror_barrier(self.root), fixture.NOW + 1155)
            self.assertEqual(clock.read()[1], fixture.NOW + 1135)
            raise subprocess.TimeoutExpired(['git', 'push'], 1125)
        with patch.object(writer.time, 'time', return_value=fixture.NOW), \
                patch.object(writer, 'git', return_value='tools/merge_by_git'), \
                patch.object(writer, 'store_members', return_value='t'), \
                patch.object(writer, 'remote_tips', return_value=before), \
                patch.object(writer, 'reconcile', return_value=False), \
                patch.object(writer, 'current_plan', return_value=plan):
            self.assertFalse(writer._publish_chain(self.repo, plan, self.root, transport, 300, 1125, clock))
            self.assertTrue((self.root / 'writer-block-main').exists())
            self.assertEqual(writer.mirror_barrier(self.root), fixture.NOW + 1155)
            self.assertIsInstance(clock.failure, subprocess.TimeoutExpired)

    def test_switch_off_reader_and_timeouts_match_baseline(self):
        result = subprocess.run(['git', '--no-lazy-fetch', 'show', '5cb9ea8:tools/writer_publish.py'],
                                cwd=ROOT, capture_output=True, text=True)
        if result.returncode:
            self.skipTest('5cb9ea8 baseline objects unavailable offline')
        source = result.stdout
        names = ('site_blobs_from_store', 'turn_kill')
        scope = dict(vars(writer))
        nodes = [node for node in ast.parse(source).body if isinstance(node, ast.FunctionDef) and node.name in names]
        exec(compile(ast.Module(body=nodes, type_ignores=[]), '<baseline>', 'exec'), scope)
        for mode in (None, '0'):
            with self.subTest(mode=mode), patch.dict(os.environ):
                os.environ.pop('OMA_PUBLISHER_MIRROR', None)
                if mode is not None:
                    os.environ['OMA_PUBLISHER_MIRROR'] = mode
                outcomes = []
                for function in (scope['site_blobs_from_store'], writer.site_blobs_from_store):
                    with self.blobs(300) as state:
                        scope.update(missing_blobs=writer.missing_blobs, site_blob_read=writer.site_blob_read)
                        outcomes.append((function(self.repo, state.rows), state.reads, state.peak))
                self.assertEqual(*outcomes)
                self.assertEqual(outcomes[0][0], 256)
                for kill in (90, 150, 300):
                    for count in (1, 60, 200):
                        self.assertEqual(writer.turn_kill(kill, count), scope['turn_kill'](kill, count))
                self.assertEqual(mirror.turn_timeout(300, 500_000_000), 300)


class HandoffR13Test(unittest.TestCase):
    setUp = handoff_fixture.HandoffTest.setUp
    git = handoff_fixture.HandoffTest.git
    offer = handoff_fixture.HandoffTest.offer
    hydrate = handoff_fixture.HandoffTest.hydrate

    def check_budgets(self, size, pack_seconds, index_seconds, read_seconds):
        with patch.dict(os.environ, OMA_PUBLISHER_TURN_BYTES=str(size)), \
                patch.object(handoff, '_stream', wraps=handoff._stream) as stream, \
                patch.object(handoff, 'download', wraps=handoff.download) as download:
            digest = self.offer()
            self.hydrate(digest)
        pack = [call for call in stream.call_args_list if call.args[1][0] == 'pack-objects']
        indexes = [call for call in stream.call_args_list if call.args[1][0] in ('index-pack', 'verify-pack')]
        self.assertEqual(len(pack), 1)
        self.assertEqual(pack[0].kwargs['timeout'], pack_seconds)
        self.assertEqual(len(indexes), 5)  # Producer validation, consumer validation and install.
        self.assertTrue(all(call.kwargs['timeout'] == index_seconds for call in indexes))
        self.assertEqual(len(download.call_args_list), 2)
        self.assertTrue(all(call.kwargs['seconds'] == read_seconds for call in download.call_args_list))
        self.assertEqual(self.git(self.consumer, 'cat-file', '-p', self.blob), 'by\n  exact True.intro')

    def test_150mb_pack_build_validation_install_and_download_budgets(self):
        self.check_budgets(150_000_000, 1125, 675, 113)

    def test_40mb_pack_budgets_keep_the_original_margin(self):
        self.check_budgets(40_000_000, 300, 180, 30)


if __name__ == '__main__':
    unittest.main()
