"""Local object plumbing only: no network, commits to a branch, or pushes."""
import hashlib
import json
import os
from pathlib import Path
import random
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory
import time
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import writer_handoff as handoff


class HandoffTest(unittest.TestCase):
    def setUp(self):
        self.temporary = TemporaryDirectory(dir=ROOT)
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.producer, self.consumer = self.root / 'producer', self.root / 'consumer'
        self.spool = self.root / 'spool'
        self.environment = patch.dict(os.environ, {
            'OMA_PUBLISHER_MIRROR': '1', 'OMA_PUBLISHER_TURN_BYTES': '', 'OMA_LANE_OBJECT_DIR': str(self.spool),
            'OMA_LANE_OBJECT_URL': str(self.spool), 'GIT_ALLOW_PROTOCOL': 'file', 'GIT_TERMINAL_PROMPT': '0',
            'GIT_AUTHOR_NAME': 'Fixture', 'GIT_AUTHOR_EMAIL': 'fixture@example.test',
            'GIT_COMMITTER_NAME': 'Fixture', 'GIT_COMMITTER_EMAIL': 'fixture@example.test'})
        self.environment.start()
        self.addCleanup(self.environment.stop)
        for repo in (self.producer, self.consumer):
            self.git(self.root, 'init', '-q', repo)
        self.blob = self.git(self.producer, 'hash-object', '-w', '--stdin', data=b'by\n  exact True.intro\n')
        self.request = self.root / 'request.json'
        self.request.write_text(json.dumps({'files': [{'path': 'proofs/fixture.lean', 'blob': self.blob}]}))

    def git(self, repo, *args, data=None):
        return subprocess.run(['git', '--no-lazy-fetch', '-C', str(repo), *map(str, args)], input=data,
                              capture_output=True, check=True).stdout.decode().strip()

    def offer(self, lane='site', head=''):
        handoff.offer_pack(self.producer, lane, head, self.request)
        return json.loads(self.request.read_text())['object_pack']

    def hydrate(self, digest):
        handoff.hydrate_packs(self.consumer, [{'landing': {'object_pack': digest}}])

    def test_separate_lane_and_publisher_inbox_roundtrip(self):
        inbox = self.root / 'publisher-inbox'
        with patch.dict(os.environ, {'OMA_LANE_OBJECT_URL': str(inbox)}):
            digest = self.offer()
            self.assertTrue((inbox / (digest + '.pack')).is_file())
            # The publisher cannot access the producer's private spool.
            (self.spool / (digest + '.pack')).unlink()
            self.hydrate(digest)
        self.assertEqual(self.git(self.consumer, 'cat-file', '-p', self.blob), 'by\n  exact True.intro')

    def test_missing_upload_config_never_admits_local_pack(self):
        original = self.request.read_bytes()
        with patch.dict(os.environ, {'OMA_LANE_OBJECT_URL': ''}), self.assertRaises(handoff.Hold):
            self.offer()
        self.assertEqual(self.request.read_bytes(), original)

    def test_r2_upload_failure_or_bad_readback_never_admits(self):
        original = self.request.read_bytes()
        real_run = subprocess.run
        for failure in ('upload', 'readback'):
            with self.subTest(failure=failure):
                calls = []

                def run(command, **kwargs):
                    if command[0] != 'aws':
                        return real_run(command, **kwargs)
                    calls.append(command)
                    return subprocess.CompletedProcess(command, 1 if failure == 'upload' else 0)

                with patch.dict(os.environ, {'OMA_LANE_OBJECT_URL': 'https://inbox.example/publisher-inbox',
                                            'OMA_LANE_OBJECT_ENDPOINT': 'https://r2.example',
                                            'OMA_LANE_OBJECT_BUCKET': 'fixture-bucket'}), \
                        patch.object(handoff.subprocess, 'run', side_effect=run), \
                        patch.object(handoff, 'download', side_effect=handoff.Hold('checksum mismatch')), \
                        self.assertRaises(handoff.Hold):
                    self.offer()
                self.assertEqual(len(calls), 1)
                self.assertEqual(self.request.read_bytes(), original)

    def test_r2_upload_precedes_verified_admission(self):
        real_run = subprocess.run
        events = []

        def run(command, **kwargs):
            if command[0] != 'aws':
                return real_run(command, **kwargs)
            events.append('upload')
            self.assertEqual(kwargs['timeout'], 1125)
            self.assertNotIn('object_pack', json.loads(self.request.read_text()))
            return subprocess.CompletedProcess(command, 0)

        def readback(url, target, limit, digest, **kwargs):
            events.append('readback')
            self.assertEqual(events, ['upload', 'readback'])
            self.assertTrue(url.endswith(digest + '.pack'))
            self.assertEqual(hashlib.sha256((self.spool / (digest + '.pack')).read_bytes()).hexdigest(), digest)

        with patch.dict(os.environ, {'OMA_LANE_OBJECT_URL': 'https://inbox.example/publisher-inbox',
                                    'OMA_LANE_OBJECT_ENDPOINT': 'https://r2.example',
                                    'OMA_LANE_OBJECT_BUCKET': 'fixture-bucket'}), \
                patch.object(handoff.subprocess, 'run', side_effect=run), \
                patch.object(handoff, 'download', side_effect=readback):
            self.offer()
        self.assertEqual(events, ['upload', 'readback'])

    def test_roundtrip_and_replay(self):
        digest = self.offer()
        self.assertEqual(hashlib.sha256((self.spool / (digest + '.pack')).read_bytes()).hexdigest(), digest)
        self.hydrate(digest)
        self.assertEqual(self.git(self.consumer, 'cat-file', '-p', self.blob), 'by\n  exact True.intro')
        with patch.object(handoff, 'download', side_effect=AssertionError('replay downloaded')):
            self.hydrate(digest)
        self.assertEqual(len(list((self.consumer / '.git/objects/pack').glob('*.pack'))), 1)

    def test_disabled_is_no_io(self):
        with patch.dict(os.environ, {'OMA_PUBLISHER_MIRROR': '0'}):
            handoff.offer_pack('/missing', 'site', '', '/missing')
            handoff.hydrate_packs('/missing', [])
            self.assertEqual(handoff.prune_spool([], complete=True), 0)
        self.assertFalse(self.spool.exists())

    def test_missing_objects_do_not_lazy_fetch_or_admit(self):
        self.git(self.producer, 'remote', 'add', 'origin', 'https://invalid.example/repo')
        self.git(self.producer, 'config', 'remote.origin.promisor', 'true')
        self.git(self.producer, 'config', 'extensions.partialClone', 'origin')
        self.request.write_text(json.dumps({'files': [{'blob': '0' * 40}]}))
        original = self.request.read_bytes()
        with self.assertRaises(handoff.Hold):
            self.offer()
        self.assertEqual(self.request.read_bytes(), original)
        self.assertFalse(list(self.spool.glob('*.pack')))

    def test_every_git_child_disables_lazy_fetch(self):
        original = handoff.subprocess.Popen
        calls = []

        def track(command, **kwargs):
            calls.append((command, kwargs))
            return original(command, **kwargs)

        with patch.object(handoff.subprocess, 'Popen', side_effect=track):
            self.hydrate(self.offer())
        self.assertTrue(calls)
        for command, kwargs in calls:
            self.assertIn('--no-lazy-fetch', command)
            self.assertEqual(kwargs['env']['GIT_NO_LAZY_FETCH'], '1')

    def test_producer_byte_limit_leaves_request_unchanged(self):
        original = self.request.read_bytes()
        with patch.object(handoff, 'MAX_PACK_BYTES', 32):
            with self.assertRaisesRegex(handoff.Hold, 'bound'):
                self.offer()
        self.assertEqual(self.request.read_bytes(), original)
        self.assertFalse(list(self.spool.glob('*.pack')))

    def test_consumer_uses_same_byte_limit(self):
        digest = self.offer()
        with patch.object(handoff, 'MAX_PACK_BYTES', 32):
            with self.assertRaises(handoff.Hold):
                self.hydrate(digest)
        self.assertFalse((self.consumer / '.git' / ('oma-pack-' + digest)).exists())

    def test_same_expanded_limit_applies_at_producer_and_consumer(self):
        original = self.request.read_bytes()
        with patch.object(handoff, 'MAX_EXPANDED_BYTES', 1):
            with self.assertRaisesRegex(handoff.Hold, 'expanded'):
                self.offer()
        self.assertEqual(self.request.read_bytes(), original)
        digest = self.offer()
        with patch.object(handoff, 'MAX_EXPANDED_BYTES', 1):
            with self.assertRaisesRegex(handoff.Hold, 'expanded'):
                self.hydrate(digest)

    def test_object_count_bound_during_enumeration(self):
        other = self.git(self.producer, 'hash-object', '-w', '--stdin', data=b'other')
        self.request.write_text(json.dumps({'files': [{'blob': self.blob}, {'blob': other}]}))
        with patch.object(handoff, 'MAX_PACK_OBJECTS', 1):
            with self.assertRaisesRegex(handoff.Hold, 'count'):
                self.offer()
        self.assertFalse(self.spool.exists())

    def test_bad_pack_header_cannot_bypass_consumer_count_limit(self):
        self.spool.mkdir()
        packed = struct.pack('>4sII', b'PACK', 2, handoff.MAX_PACK_OBJECTS + 1) + b'0' * 20
        digest = hashlib.sha256(packed).hexdigest()
        (self.spool / (digest + '.pack')).write_bytes(packed)
        with self.assertRaisesRegex(handoff.Hold, 'bounds'):
            self.hydrate(digest)

    def test_corrupt_pack_is_not_imported(self):
        digest = self.offer()
        packed = (self.spool / (digest + '.pack')).read_bytes()
        corrupt = packed[:15] + bytes([packed[15] ^ 1]) + packed[16:]
        bad_digest = hashlib.sha256(corrupt).hexdigest()
        (self.spool / (bad_digest + '.pack')).write_bytes(corrupt)
        with self.assertRaises(handoff.Hold):
            self.hydrate(bad_digest)
        self.assertFalse(list((self.consumer / '.git/objects/pack').glob('*.pack')))

    def test_aggregate_spool_cap_before_admission(self):
        self.spool.mkdir()
        (self.spool / 'reserved').write_bytes(b'x' * 128)
        with patch.object(handoff, 'MAX_SPOOL_BYTES', 128):
            with self.assertRaisesRegex(handoff.Hold, 'capacity'):
                self.offer()
        self.assertNotIn('object_pack', json.loads(self.request.read_text()))

    def test_import_object_bytes_and_pack_count_caps(self):
        digest = self.offer()
        for key in ('MAX_REPO_BYTES', 'MAX_REPO_PACKS'):
            with self.subTest(key=key), patch.object(handoff, key, 0):
                with self.assertRaisesRegex(handoff.Hold, 'capacity'):
                    self.hydrate(digest)
        self.assertFalse(list((self.consumer / '.git/objects/pack').glob('*.pack')))

    def test_marker_without_pack_rehydrates(self):
        digest = self.offer()
        marker = self.consumer / '.git' / ('oma-pack-' + digest)
        marker.write_text('0' * 40 + '\n')
        self.hydrate(digest)
        self.assertNotEqual(marker.read_text().strip(), '0' * 40)

    def test_batch_history_handoff_does_not_make_checkout_shallow(self):
        base_tree = self.git(self.producer, 'mktree', data=b'')
        base = self.git(self.producer, 'commit-tree', base_tree, '-m', 'base')
        # The base is independently supplied by the publisher mirror.
        self.assertEqual(self.git(self.consumer, 'mktree', data=b''), base_tree)
        # Fixed timestamps keep the independently created base object identical.
        self.git(self.consumer, 'hash-object', '-t', 'commit', '-w', '--stdin',
                 data=subprocess.run(['git', '-C', str(self.producer), 'cat-file', 'commit', base],
                                     capture_output=True, check=True).stdout)
        tree = self.git(self.producer, 'mktree', data=f'100644 blob {self.blob}\tfixture.lean\n'.encode())
        head = self.git(self.producer, 'commit-tree', tree, '-p', base, '-m', 'head')
        request = json.loads(self.request.read_text())
        request['checked_base'] = base
        self.request.write_text(json.dumps(request))
        self.hydrate(self.offer('batch', head))
        self.assertEqual(self.git(self.consumer, 'rev-parse', head + '^'), base)
        self.assertFalse((self.consumer / '.git/shallow').exists())

    def test_retirement_requires_complete_set_and_protects_pending_and_new(self):
        digest = self.offer()
        old = self.spool / (digest + '.pack')
        now = time.time()
        os.utime(old, (now - 7200, now - 7200))
        self.assertEqual(handoff.prune_spool([], now=now), 0)
        self.assertEqual(handoff.prune_spool([digest], complete=True, now=now), 0)
        self.assertTrue(old.exists())
        recent = self.spool / ('1' * 64 + '.pack')
        recent.write_bytes(b'new')
        self.assertEqual(handoff.prune_spool([], complete=True, now=now), 1)
        self.assertTrue(recent.exists())

    def test_offer_reuses_and_refreshes_existing_digest(self):
        digest = self.offer()
        packed = self.spool / (digest + '.pack')
        os.utime(packed, (1, 1))
        self.assertEqual(self.offer(), digest)
        self.assertGreater(packed.stat().st_mtime, time.time() - 5)
        self.assertEqual(len(list(self.spool.glob('*.pack'))), 1)

    def test_stale_producer_temporaries_are_reclaimed_under_lock(self):
        self.spool.mkdir()
        orphan = self.spool / 'oma-handoff-verify-tmporphan'
        orphan.mkdir()
        (orphan / 'pack.idx').write_bytes(b'x')
        temporary = self.spool / 'oma-handoff-pack-tmporphan.tmp'
        temporary.write_bytes(b'x')
        self.offer()
        self.assertFalse(orphan.exists())
        self.assertFalse(temporary.exists())

    def test_many_completed_packs_compact_and_preserve_pending_unreferenced_objects(self):
        blobs, digests = [], []
        with patch.object(handoff, 'MAX_REPO_PACKS', 3):
            for n in range(10):
                blob = self.git(self.producer, 'hash-object', '-w', '--stdin', data=f'object {n}'.encode())
                blobs.append(blob)
                self.request.write_text(json.dumps({'files': [{'blob': blob}]}))
                digests.append(self.offer())
                self.hydrate(digests[-1])
            self.assertLessEqual(len(list((self.consumer / '.git/objects/pack').glob('*.pack'))), 3)
        for n, blob in enumerate(blobs):
            self.assertEqual(self.git(self.consumer, 'cat-file', 'blob', blob), f'object {n}')
        with patch.object(handoff, 'download', side_effect=AssertionError('compacted marker downloaded')):
            for digest in digests:
                self.hydrate(digest)

    def test_compaction_failure_keeps_every_old_pack_and_retries(self):
        first = self.offer()
        self.hydrate(first)
        blob = self.git(self.producer, 'hash-object', '-w', '--stdin', data=b'second')
        self.request.write_text(json.dumps({'files': [{'blob': blob}]}))
        second = self.offer()
        self.hydrate(second)
        self.git(self.consumer, 'multi-pack-index', 'write')
        self.assertTrue((self.consumer / '.git/objects/pack/multi-pack-index').exists())
        old = set((self.consumer / '.git/objects/pack').glob('*.pack'))
        first_marker = self.consumer / '.git' / ('oma-pack-' + first)
        os.utime(first_marker, (1, 1))
        with patch.object(handoff.os, 'replace', side_effect=OSError('interrupted install')):
            with self.assertRaises(OSError):
                handoff.compact_packs(self.consumer)
        self.assertTrue(all(path.exists() for path in old))
        handoff.compact_packs(self.consumer)
        self.assertFalse((self.consumer / '.git/objects/pack/multi-pack-index').exists())
        self.assertEqual(len(list((self.consumer / '.git/objects/pack').glob('*.pack'))), 1)
        self.assertEqual(self.git(self.consumer, 'cat-file', 'blob', blob), 'second')
        self.assertTrue(self.git(self.consumer, 'cat-file', 'blob', self.blob))
        self.assertEqual(first_marker.stat().st_mtime, 1)
        handoff.prune_spool([second], complete=True, repo=self.consumer)
        self.assertFalse(first_marker.exists())
        self.assertTrue((self.consumer / '.git' / ('oma-pack-' + second)).exists())

    def test_routine_compaction_reuses_base_deltas_and_compresses_new_objects(self):
        base = random.Random(0).randbytes(128 * 1024)
        values = [number.to_bytes(4, 'big') + base[4:] for number in range(22)]
        oids = [self.git(self.consumer, 'hash-object', '-w', '--stdin', data=value) for value in values[:20]]

        def pack(objects):
            packed = subprocess.run(handoff._command(self.consumer, 'pack-objects', '--stdout'),
                                    input=('\n'.join(objects) + '\n').encode(),
                                    capture_output=True, check=True).stdout
            self.git(self.consumer, 'index-pack', '--stdin', data=packed)
            return len(packed)

        baseline = pack(oids)
        self.assertLess(baseline, len(base) * 2)
        self.git(self.consumer, 'prune-packed')
        for value in values[20:]:
            oids.append(self.git(self.consumer, 'hash-object', '-w', '--stdin', data=value))
        pack(oids[-1:])  # Both a small separate pack and a loose object join the base.
        stream = handoff._stream
        with patch.object(handoff, '_stream', wraps=stream) as commands, \
                patch.object(handoff, 'MAX_REPO_PACKS', 2):
            handoff.check_repo_capacity(self.consumer)
        compact = next(call for call in commands.call_args_list if 'pack-objects' in call.args[1])
        self.assertNotIn('--no-reuse-delta', compact.args[1])
        self.assertGreater(compact.kwargs['timeout'], 180)
        self.assertLessEqual(compact.kwargs['timeout'], handoff.COMPACT_SECONDS)
        self.assertNotIn('--stdout', compact.args[1])
        self.assertFalse(any('index-pack' in call.args[1] for call in commands.call_args_list))
        packs = list((self.consumer / '.git/objects/pack').glob('*.pack'))
        self.assertEqual(len(packs), 1)
        self.assertLess(packs[0].stat().st_size, baseline + 4096)
        for oid, value in zip(oids, values):
            actual = subprocess.run(handoff._command(self.consumer, 'cat-file', 'blob', oid),
                                    capture_output=True, check=True).stdout
            self.assertEqual(actual, value)

    def test_loose_only_repository_compacts_before_cap_and_after_bounded_overshoot(self):
        objects = self.consumer / '.git/objects'
        blobs = []
        with patch.object(handoff, 'MAX_REPO_FILES', 20):
            for expected_packs, count in enumerate((10, 24), 1):
                for n in range(count):
                    data = f'unreferenced object {len(blobs)}'
                    blobs.append((self.git(self.consumer, 'hash-object', '-w', '--stdin', data=data.encode()), data))
                before = handoff._inventory(objects, recursive=True)[1]
                self.assertGreaterEqual(before, count)
                handoff.check_repo_capacity(self.consumer)
                self.assertEqual(handoff._inventory(objects, recursive=True)[1:],
                                 (2 * expected_packs, expected_packs))
        for oid, data in blobs:
            self.assertEqual(self.git(self.consumer, 'cat-file', 'blob', oid), data)
            self.assertFalse((objects / oid[:2] / oid[2:]).exists())

    def test_interrupted_compaction_preserves_loose_objects_until_pack_is_durable(self):
        blob = self.git(self.consumer, 'hash-object', '-w', '--stdin', data=b'pending loose object')
        path = self.consumer / '.git/objects' / blob[:2] / blob[2:]
        with patch.object(handoff.os, 'replace', side_effect=OSError('interrupted install')):
            with self.assertRaises(OSError):
                handoff.compact_packs(self.consumer)
        self.assertTrue(path.exists())
        handoff.compact_packs(self.consumer)
        self.assertFalse(path.exists())
        self.assertEqual(self.git(self.consumer, 'cat-file', 'blob', blob), 'pending loose object')

    def test_leftover_git_temp_objects_do_not_stall_capacity_compaction(self):
        objects = self.consumer / '.git/objects'
        blobs = [self.git(self.consumer, 'hash-object', '-w', '--stdin', data=f'pending {n}'.encode())
                 for n in range(4)]
        for blob in blobs:
            os.utime(objects / blob[:2] / blob[2:], (1, 1))
        (objects / '3b').mkdir(exist_ok=True)
        # On-disk residue from the reviewer's killed hash-object -w --stdin.
        stale = objects / '3b/tmp_obj_uVXxoh'
        stale.write_bytes(b'partial loose object')
        os.utime(stale, (1, 1))
        recent = objects / '3b/tmp_obj_ABC123'
        recent.write_bytes(b'recent partial object')
        unknown = objects / '3b/not-an-object'
        unknown.write_bytes(b'leave untouched')
        with patch.object(handoff, 'MAX_REPO_FILES', 10):
            handoff.check_repo_capacity(self.consumer)
            handoff.check_repo_capacity(self.consumer)
        self.assertFalse(stale.exists())
        self.assertEqual(recent.read_bytes(), b'recent partial object')
        self.assertEqual(unknown.read_bytes(), b'leave untouched')
        self.assertFalse((self.consumer / '.git/oma-compaction-retry').exists())
        self.assertEqual(len(list((objects / 'pack').glob('pack-*.pack'))), 1)
        for n, blob in enumerate(blobs):
            self.assertEqual(self.git(self.consumer, 'cat-file', 'blob', blob), f'pending {n}')
            self.assertFalse((objects / blob[:2] / blob[2:]).exists())

    def test_stale_git_temps_reclaimed_before_caps_even_during_retry_backoff(self):
        objects = self.consumer / '.git/objects'
        (objects / '3b').mkdir()
        now = time.time()
        retained = [objects / name for name in ('3b/tmp_obj_new123', 'pack/tmp_pack_new123',
                                                '3b/tmp_obj_bound1', 'pack/tmp_obj_other1')]
        for path in retained:
            path.write_bytes(b'x')
            os.utime(path, (now, now))
        boundary = now - handoff.GIT_TEMP_GRACE
        os.utime(retained[2], (boundary, boundary))
        os.utime(retained[3], (boundary - 1, boundary - 1))
        stale = [objects / (f'3b/tmp_obj_{n:06d}' if n % 2 else f'pack/tmp_pack_{n:06d}')
                 for n in range(12)]
        for path in stale:
            path.write_bytes(b'x' * 128)
            os.utime(path, (boundary - 1, boundary - 1))
        retry = self.consumer / '.git/oma-compaction-retry'
        retry.touch()
        os.utime(retry, (now, now))
        with patch.object(handoff.time, 'time', return_value=now), \
                patch.object(handoff, 'MAX_REPO_BYTES', 4), patch.object(handoff, 'MAX_REPO_FILES', 4), \
                patch.object(handoff, 'compact_packs', side_effect=AssertionError('retry backoff')):
            handoff.check_repo_capacity(self.consumer)
            for extra in ({'extra_files': 1}, {'extra_bytes': 1}):
                with self.assertRaisesRegex(handoff.Hold, 'capacity'):
                    handoff.check_repo_capacity(self.consumer, **extra)
        self.assertTrue(all(not path.exists() for path in stale))
        self.assertTrue(all(path.read_bytes() == b'x' for path in retained))
        self.assertTrue(retry.exists())

    def test_direct_compaction_reclaims_stale_git_temps_without_objects(self):
        objects = self.consumer / '.git/objects'
        (objects / '3b').mkdir()
        stale = [objects / name for name in ('3b/tmp_obj_uVXxoh', 'pack/tmp_pack_aBC123')]
        for path in stale:
            path.write_bytes(b'partial')
            os.utime(path, (1, 1))
        handoff.compact_packs(self.consumer)
        self.assertTrue(all(not path.exists() for path in stale))
        self.assertFalse((self.consumer / '.git/oma-compaction').exists())

    def test_git_temp_cleanup_does_not_follow_symlinks(self):
        outside = self.root / 'outside'
        outside.mkdir()
        target = outside / 'tmp_obj_uVXxoh'
        target.write_bytes(b'untouched')
        os.utime(target, (1, 1))
        directory = self.consumer / '.git/objects/3b'
        directory.symlink_to(outside, target_is_directory=True)
        with self.assertRaisesRegex(handoff.Hold, 'unsafe'):
            handoff.check_repo_capacity(self.consumer)
        self.assertEqual(target.read_bytes(), b'untouched')
        directory.unlink()
        directory.mkdir()
        link = directory / target.name
        link.symlink_to(target)
        with self.assertRaisesRegex(handoff.Hold, 'unsafe'):
            handoff.check_repo_capacity(self.consumer)
        self.assertTrue(link.is_symlink())
        self.assertEqual(target.read_bytes(), b'untouched')

    def test_disabled_compaction_does_not_touch_loose_objects(self):
        blob = self.git(self.consumer, 'hash-object', '-w', '--stdin', data=b'loose')
        gitdir = self.consumer / '.git'
        for name in (f'objects/{blob[:2]}/tmp_obj_uVXxoh', 'objects/pack/tmp_pack_aBC123'):
            path = gitdir / name
            path.write_bytes(b'partial')
            os.utime(path, (1, 1))

        def snapshot():
            return {str(path.relative_to(gitdir)): (path.read_bytes(), path.stat().st_mtime_ns)
                    for path in gitdir.rglob('*') if path.is_file()}

        original = snapshot()
        for value in (None, '0'):
            with self.subTest(switch=value), patch.dict(os.environ), \
                    patch.object(handoff, '_stream', side_effect=AssertionError('maintenance')):
                os.environ.pop('OMA_PUBLISHER_MIRROR', None)
                if value is not None:
                    os.environ['OMA_PUBLISHER_MIRROR'] = value
                handoff.compact_packs(self.consumer)
                handoff.check_repo_capacity(self.consumer)
                with patch.object(handoff, 'MAX_REPO_BYTES', 1):
                    with self.assertRaisesRegex(handoff.Hold, 'capacity'):
                        handoff.check_repo_capacity(self.consumer)
            self.assertEqual(snapshot(), original)

    def test_incremental_compaction_leaves_large_base_bytes_and_index_untouched(self):
        base = random.Random(7).randbytes(256 * 1024)
        oid = self.git(self.consumer, 'hash-object', '-w', '--stdin', data=base)
        handoff.compact_packs(self.consumer)
        base_pack = next((self.consumer / '.git/objects/pack').glob('*.pack'))
        original = [(path, path.read_bytes(), path.stat().st_mtime_ns)
                    for path in (base_pack, base_pack.with_suffix('.idx'))]
        for number in range(3):
            self.request.write_text(json.dumps({'files': [{'blob': self.git(
                self.producer, 'hash-object', '-w', '--stdin', data=f'small {number}'.encode())}]}))
            self.hydrate(self.offer())
        loose = self.git(self.consumer, 'hash-object', '-w', '--stdin', data=b'new loose')
        stream = handoff._stream
        packed_inputs = []

        def track(repo, args, consume, **kwargs):
            if 'pack-objects' in args:
                handle = kwargs['stdin']
                packed_inputs.extend(handle.read().decode().splitlines())
                handle.seek(0)
            return stream(repo, args, consume, **kwargs)

        with patch.object(handoff, '_stream', side_effect=track):
            handoff.compact_packs(self.consumer)
        self.assertNotIn(oid, packed_inputs)
        self.assertIn(loose, packed_inputs)
        self.assertEqual(len(packed_inputs), 4)
        self.assertEqual(len(list(base_pack.parent.glob('*.pack'))), 2)
        for path, data, mtime in original:
            self.assertEqual(path.read_bytes(), data)
            self.assertEqual(path.stat().st_mtime_ns, mtime)

    def test_compaction_timeout_allows_publication_and_backs_off_across_restarts(self):
        blob = self.git(self.consumer, 'hash-object', '-w', '--stdin', data=b'pending')
        stream = handoff._stream

        def timeout(repo, args, consume, **kwargs):
            if 'pack-objects' in args:
                (self.consumer / '.git/objects/pack/tmp_pack_fixture').write_bytes(b'partial')
                raise handoff.ObjectTimeout('fixture compaction timeout')
            return stream(repo, args, consume, **kwargs)

        with patch.object(handoff, 'MAX_REPO_FILES', 2), \
                patch.object(handoff, '_stream', side_effect=timeout) as commands:
            handoff.check_repo_capacity(self.consumer)
            calls = commands.call_count
            self.assertFalse((self.consumer / '.git/objects/pack/tmp_pack_fixture').exists())
            # Retry state lives on disk, not on a publisher instance.
            (self.consumer / '.git/objects/pack/tmp_pack_restart').write_bytes(b'orphan')
            handoff.check_repo_capacity(self.consumer)
            self.assertFalse((self.consumer / '.git/objects/pack/tmp_pack_restart').exists())
            self.assertEqual(commands.call_count, calls)
            self.assertTrue((self.consumer / '.git/oma-compaction-retry').exists())
            with self.assertRaisesRegex(handoff.Hold, 'capacity'):
                handoff.check_repo_capacity(self.consumer, extra_files=2)
        retry = self.consumer / '.git/oma-compaction-retry'
        os.utime(retry, (0, 0))
        with patch.object(handoff, 'MAX_REPO_FILES', 4):
            handoff.check_repo_capacity(self.consumer, extra_files=1)
        self.assertFalse(retry.exists())
        self.assertEqual(self.git(self.consumer, 'cat-file', 'blob', blob), 'pending')

    def test_completed_geometric_repack_resumes_install_without_repacking(self):
        blobs = []
        for number in range(3):
            blob = self.git(self.producer, 'hash-object', '-w', '--stdin', data=f'object {number}'.encode())
            blobs.append(blob)
            self.request.write_text(json.dumps({'files': [{'blob': blob}]}))
            self.hydrate(self.offer())
        replace = handoff.os.replace

        def interrupt(source, destination):
            if Path(source).name == 'oma-handoff-install-tmp.idx':
                raise OSError('interrupted index install')
            return replace(source, destination)

        with patch.object(handoff.os, 'replace', side_effect=interrupt):
            with self.assertRaisesRegex(OSError, 'interrupted'):
                handoff.compact_packs(self.consumer)
        for blob in blobs:
            self.assertTrue(self.git(self.consumer, 'cat-file', 'blob', blob))
        stream = handoff._stream
        with patch.object(handoff, '_stream', wraps=stream) as commands:
            handoff.compact_packs(self.consumer)
        self.assertFalse(any('pack-objects' in call.args[1] for call in commands.call_args_list))
        self.assertFalse((self.consumer / '.git/oma-compaction').exists())
        self.assertEqual(len(list((self.consumer / '.git/objects/pack').glob('*.pack'))), 1)
        for blob in blobs:
            self.assertTrue(self.git(self.consumer, 'cat-file', 'blob', blob))

    def test_real_compaction_timeout_kills_child_and_keeps_local_objects_usable(self):
        blob = self.git(self.consumer, 'hash-object', '-w', '--stdin', data=b'pending loose')
        children = []
        popen = subprocess.Popen

        def spawn(*args, **kwargs):
            child = popen(*args, **kwargs)
            children.append(child)
            return child

        with patch.object(handoff, 'MAX_REPO_FILES', 2), patch.object(handoff, 'COMPACT_SECONDS', .1), \
                patch.object(handoff, '_command', return_value=[sys.executable, '-I', '-c',
                                                               'import time; time.sleep(10)']), \
                patch.object(handoff.subprocess, 'Popen', side_effect=spawn):
            handoff.check_repo_capacity(self.consumer)
        self.assertEqual(len(children), 1)
        self.assertLess(children[0].returncode, 0)
        self.assertEqual(self.git(self.consumer, 'cat-file', 'blob', blob), 'pending loose')

    def test_real_proofs_trees_delta_compress_on_byte_pressure(self):
        # Read only the opaque tree object, never enumerate proof paths/blobs.
        result = subprocess.run(['git', '--no-lazy-fetch', '-C', str(ROOT), 'cat-file', 'tree', 'HEAD:proofs'],
                                capture_output=True)
        if result.returncode:
            self.skipTest('real HEAD:proofs tree is not available locally')
        tree = result.stdout
        self.assertGreater(len(tree), 100000)
        variants = [tree[:-20] + bytes.fromhex(f'{number:040x}') for number in range(1, 9)]
        oids = [self.git(self.consumer, 'hash-object', '-t', 'tree', '-w', '--stdin', data=data)
                for data in variants]
        packed = subprocess.run(handoff._command(self.consumer, 'pack-objects', '--stdout',
                                                 '--threads=1', '--window=0'),
                                input=('\n'.join(oids) + '\n').encode(), capture_output=True, check=True).stdout
        baseline = len(packed)
        # Lane imports bring small separate packs alongside the delta-packed
        # base bundle; routine compaction must delta-compress those new trees.
        for oid in oids:
            single = subprocess.run(handoff._command(self.consumer, 'pack-objects', '--stdout', '--window=0'),
                                    input=(oid + '\n').encode(), capture_output=True, check=True).stdout
            self.git(self.producer, 'index-pack', '--stdin', data=single)
        for repo, state in ((self.consumer, 'loose'), (self.producer, 'separate tree packs')):
            with self.subTest(state=state):
                objects = repo / '.git/objects'
                total, count, packs = handoff._inventory(objects, recursive=True)
                self.assertLess(count, 10000)
                self.assertLess(packs, 128)
                # Only byte pressure can trigger this maintenance; both current
                # size and a pending import must fit after delta compression.
                with patch.object(handoff, 'MAX_REPO_BYTES', baseline // 2):
                    handoff.check_repo_capacity(repo, extra_bytes=1024)
                compacted = next((objects / 'pack').glob('pack-*.pack'))
                self.assertLess(compacted.stat().st_size, baseline // 4)
                records = self.git(repo, 'verify-pack', '-v', compacted.with_suffix('.idx')).splitlines()
                deltas = [line.split() for line in records if len(line.split()) == 7]
                self.assertGreaterEqual(len(deltas), len(variants) - 1)
                for oid, expected in zip(oids, variants):
                    actual = subprocess.run(handoff._command(repo, 'cat-file', 'tree', oid),
                                            capture_output=True, check=True).stdout
                    self.assertEqual(actual, expected)
                    self.assertFalse((objects / oid[:2] / oid[2:]).exists())
                print(f'Real proofs tree ({state}): raw={len(tree)} bytes, trees={len(variants)}, '
                      f'window=0 pack={baseline} bytes, compacted={compacted.stat().st_size} bytes, '
                      f'deltas={len(deltas)}, delta bytes={sum(int(row[3]) for row in deltas)}', flush=True)

    def test_multicommit_partial_clone_handoff_requires_only_checked_blobs(self):
        tree = self.git(self.producer, 'mktree', data=b'')
        base = self.git(self.producer, 'commit-tree', tree, '-m', 'base')
        skipped = self.git(self.producer, 'hash-object', '-w', '--stdin', data=b'unchecked history')
        tree = self.git(self.producer, 'mktree', data=f'100644 blob {skipped}\told.txt\n'.encode())
        first = self.git(self.producer, 'commit-tree', tree, '-p', base, '-m', 'first')
        tree = self.git(self.producer, 'mktree', data=f'100644 blob {self.blob}\tfixture.lean\n'.encode())
        head = self.git(self.producer, 'commit-tree', tree, '-p', first, '-m', 'head')
        (self.producer / '.git/objects' / skipped[:2] / skipped[2:]).unlink()
        self.git(self.producer, 'remote', 'add', 'origin', 'https://invalid.example/repo')
        self.git(self.producer, 'config', 'remote.origin.promisor', 'true')
        self.request.write_text(json.dumps({'checked_base': base, 'files': [{'blob': self.blob}]}))
        self.hydrate(self.offer('batch', head))
        # No incomplete head commit may suppress the publisher's named-ref fetch.
        result = self.git(self.consumer, 'cat-file', '--batch-check', data=(head + '\n').encode())
        self.assertTrue(result.endswith(' missing'))
        self.assertTrue(self.git(self.consumer, 'cat-file', 'blob', self.blob))
        self.assertFalse((self.consumer / '.git/shallow').exists())

    def test_retirement_is_bounded_and_repeats_until_capacity_is_available(self):
        self.spool.mkdir()
        for n in range(300):
            path = self.spool / (f'{n:064x}.pack')
            path.write_bytes(b'completed')
            os.utime(path, (1, 1))
        self.assertEqual(handoff.prune_spool([], complete=True), 256)
        self.assertEqual(handoff.prune_spool([], complete=True), 44)
        self.assertFalse(list(self.spool.glob('*.pack')))

    def test_busy_handoff_lock_holds_without_waiting_or_removing_inode(self):
        self.spool.mkdir()
        path = self.spool / '.handoff.lock'
        with handoff.locked(path):
            inode = path.stat().st_ino
            with self.assertRaisesRegex(handoff.Hold, 'busy'):
                self.offer()
            self.assertEqual(path.stat().st_ino, inode)
        self.offer()


if __name__ == '__main__':
    unittest.main()
