"""Offline HTTP request, idle warm-up and bounded recovery regressions."""
from contextlib import contextmanager
import ast
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import time
import unittest
from unittest.mock import Mock, patch
from urllib.error import HTTPError

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import writer_handoff as handoff
import writer_mirror as mirror
import writer_publish as writer

NOW = 1_800_000_000


class PublisherR9Test(unittest.TestCase):
    def setUp(self):
        temporary = TemporaryDirectory(dir=ROOT)
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.repo = self.root / 'private/repo'
        self.env = patch.dict(os.environ, OMA_PUBLISHER_MIRROR='1',
                              OMA_MIRROR_URL='https://mirror.example', OMA_MIRROR_TOKEN='',
                              OMA_TEST_HANDOFF_DB='0', GIT_ALLOW_PROTOCOL='file', GIT_NO_LAZY_FETCH='1')
        self.env.start()
        self.addCleanup(self.env.stop)

    def publisher(self):
        publisher = writer.SolePublisher(self.root, self.root / 'orders', self.repo, 'fixture/repo',
                                         NOW + 7200, Mock(), pool=Mock(), heartbeat=Mock(), credit=Mock())
        publisher.drained = publisher.admission_closed = True
        publisher.log = Mock()
        return publisher

    @contextmanager
    def responses(self, bodies, headers):
        def open_request(request, **kwargs):
            headers.append((request.full_url, dict(request.header_items())))
            response = io.BytesIO(bodies[request.full_url])
            response.headers = {'Content-Length': str(len(response.getvalue()))}
            response.status = 200
            return response
        with patch.object(mirror.urllib.request, 'build_opener', return_value=Mock(open=open_request)):
            yield

    def test_named_user_agent_for_manifest_bundle_head_index_lane_readback_and_site_blob(self):
        bundle, pack = b'bundle fixture', b'pack fixture'
        digest = hashlib.sha256(bundle).hexdigest()
        pack_digest = hashlib.sha256(pack).hexdigest()
        manifest = dict(fetched_at=time.time(), base=dict(url='base.bundle', sha256=digest, tip='a' * 40), chain=[])
        heads = dict(version=1, complete=True, main_tip='a' * 40, prs=[],
                     **dict.fromkeys(('generated_at', 'heads_observed_at', 'list_started_at', 'watermark'), time.time()))
        bodies = {'https://mirror.example/manifest.json': json.dumps(manifest).encode(),
                  'https://mirror.example/base.bundle': bundle,
                  'https://heads.example/heads.json': json.dumps(heads).encode(),
                  f'https://lane.example/publisher-inbox/{pack_digest}.pack': pack,
                  'https://site.example/blob': b'site blob'}
        headers = []
        (self.repo / '.git').mkdir(parents=True)
        source = self.root / 'offer.pack'
        source.write_bytes(pack)
        with self.responses(bodies, headers), \
                patch.dict(os.environ, OMA_HEAD_INDEX_URL='https://heads.example/heads.json',
                           OMA_LANE_OBJECT_URL='https://lane.example/publisher-inbox',
                           OMA_LANE_OBJECT_ENDPOINT='https://r2.example', OMA_LANE_OBJECT_BUCKET='fixture-bucket',
                           OMA_LANE_OBJECT_PREFIX='publisher-inbox'), \
                patch.object(mirror, 'git', side_effect=lambda repo, *args, **kw:
                             'a' * 40 + ' refs/heads/main' if 'list-heads' in args else 'false'), \
                patch.object(mirror.Mirror, 'check_storage'), \
                patch.object(handoff.subprocess, 'run', return_value=Mock(returncode=0)):
            mirror.Mirror(self.repo).refresh()
            mirror.HeadIndex.load()
            handoff.upload_pack(source, pack_digest)
            self.assertEqual(writer.site_blob_read('https://site.example/blob', '', time.monotonic() + 10), b'site blob')
        self.assertEqual({url for url, _ in headers}, set(bodies))
        self.assertEqual(len(headers), 5)
        for url, request_headers in headers:
            self.assertEqual(request_headers['User-agent'], mirror.USER_AGENT, url)

    def test_empty_lane_prefix_remains_refused_and_default_is_publisher_inbox(self):
        path = self.root / 'pack'
        path.write_bytes(b'pack')
        with patch.dict(os.environ, OMA_LANE_OBJECT_URL='https://lane.example/publisher-inbox',
                        OMA_LANE_OBJECT_ENDPOINT='https://r2.example', OMA_LANE_OBJECT_BUCKET='fixture-bucket'), \
                patch.object(handoff.subprocess, 'run', return_value=Mock(returncode=0)) as upload, \
                patch.object(handoff, 'download'):
            os.environ['OMA_LANE_OBJECT_PREFIX'] = ''
            with self.assertRaises(mirror.Hold):
                handoff.upload_pack(path, 'a' * 64)
            upload.assert_not_called()
            os.environ.pop('OMA_LANE_OBJECT_PREFIX')
            handoff.upload_pack(path, 'a' * 64)
            self.assertIn('s3://fixture-bucket/publisher-inbox/' + 'a' * 64 + '.pack', upload.call_args.args[0])

    def test_off_http_requests_keep_identical_headers_and_bodies(self):
        for switch in (None, '0'):
            with self.subTest(switch=switch), patch.dict(os.environ):
                os.environ.pop('OMA_PUBLISHER_MIRROR', None)
                if switch is not None:
                    os.environ['OMA_PUBLISHER_MIRROR'] = switch
                headers = []
                url = 'https://fixture.example/input'
                target = self.root / 'body'
                with self.responses({url: b'unchanged\n'}, headers):
                    mirror.download(url, target, 100)
                    result = writer.site_blob_read(url, '', time.monotonic() + 10)
                self.assertEqual(target.read_bytes(), result)
                self.assertEqual(headers, [(url, {}), (url, {})])

    def test_off_step_matches_head_file_bytes_and_publication_calls(self):
        source = subprocess.check_output(['git', 'show', 'HEAD:tools/writer_publish.py'], cwd=ROOT).decode()
        original = next(node for cls in ast.parse(source).body if isinstance(cls, ast.ClassDef)
                        and cls.name == 'SolePublisher' for node in cls.body
                        if isinstance(node, ast.FunctionDef) and node.name == 'step')
        namespace = vars(writer).copy()
        exec(compile(ast.Module(body=[original], type_ignores=[]), '<HEAD step>', 'exec'), namespace)
        baseline = namespace['step']
        for switch in (None, '0'):
            for config in (None, (60, NOW + 7200)):
                results = []
                for step in (baseline, writer.SolePublisher.step):
                    with self.subTest(switch=switch, config=config), patch.dict(os.environ):
                        os.environ.pop('OMA_PUBLISHER_MIRROR', None)
                        if switch is not None:
                            os.environ['OMA_PUBLISHER_MIRROR'] = switch
                        publisher = self.publisher()
                        publisher.tips = dict.fromkeys(writer.REFS, 'a' * 40)
                        publisher.spacing = Mock(return_value=(0, 1))
                        publisher.turn = Mock()
                        publisher.log = Mock()
                        with patch.object(writer.time, 'time', return_value=NOW), \
                                patch.object(writer, 'publisher_control', return_value=config), \
                                patch.object(writer, 'current_plan', return_value=None), \
                                patch.object(writer, 'store', return_value='') as store, \
                                patch.object(writer, 'waiting', return_value=[]), \
                                patch.object(writer, 'return_to_review'), patch.object(writer, 'return_lane'):
                            namespace.update(vars(writer))
                            result = step(publisher)
                        files = {p.name: p.read_bytes() for p in self.root.iterdir() if p.is_file()}
                        results.append((result, files, store.call_args_list, publisher.turn.call_args_list,
                                        publisher.heartbeat.mock_calls, publisher.log.call_args_list))
                        for p in self.root.iterdir():
                            if p.is_file():
                                p.unlink()
                self.assertEqual(results[0], results[1])

    def test_http_failures_preserve_safe_backoff_classification(self):
        for status, kind in ((403, 'error'), (429, 'rate'), (503, 'server'), (404, 'error')):
            with self.subTest(status=status):
                error = HTTPError('https://fixture.example/input', status, 'fixture', {}, io.BytesIO())
                with patch.object(mirror.urllib.request, 'build_opener',
                                  return_value=Mock(open=Mock(side_effect=error))):
                    with self.assertRaises(mirror.DownloadFailure) as caught:
                        mirror.download('https://fixture.example/input', self.root / 'body', 100)
                self.assertEqual(caught.exception.kind, kind)
                self.assertEqual(str(caught.exception), 'input download unavailable')
                self.assertTrue(error.closed)

    def test_warmup_cadence_backoff_and_restart_bound_http_requests(self):
        (self.repo / '.git').mkdir(parents=True)
        calls = []

        def refused(request, **kwargs):
            calls.append(clock.return_value)
            raise HTTPError(request.full_url, 429, 'fixture', {}, None)

        with patch.object(writer.time, 'time', return_value=NOW) as clock, \
                patch.object(writer.random, 'uniform', return_value=0), \
                patch.object(writer, 'publisher_control', return_value=None), \
                patch.object(writer, 'current_plan', return_value=None), \
                patch.object(writer, 'store', side_effect=AssertionError('warm-up SQL')), \
                patch.object(writer, 'mirror_barrier', side_effect=AssertionError('warm-up barrier')), \
                patch.object(mirror.Mirror, 'check_storage'), \
                patch.object(mirror.urllib.request, 'build_opener', return_value=Mock(open=refused)):
            for second in range(0, 3600, 5):
                clock.return_value = NOW + second
                publisher = self.publisher()  # Persisted cooldown must survive every restart.
                publisher.step()
                self.assertFalse((self.root / 'writer-block-main').exists())
                self.assertFalse((self.root / writer.HANDOFF_DEADLINE).exists())
            self.assertEqual(calls, [NOW + n for n in (0, 300, 900, 1500, 2100, 2700, 3300)])
            self.assertEqual(publisher.fetch_backoff_kind, 'rate')
            # Control ON cannot bypass the same cooldown, even with a cold checkout.
            (self.repo / '.git').rmdir()
            with patch.object(writer, 'publisher_control', return_value=(60, NOW + 7200)), \
                    patch.object(publisher, 'hold_offline'), patch.object(publisher, 'retire_packs'), \
                    patch.object(mirror, 'git', side_effect=AssertionError('cold backoff bypass')):
                publisher.step()
            self.assertEqual(len(calls), 7)

    def test_non_rate_failures_and_successful_refresh_obey_idle_cadence(self):
        (self.repo / '.git').mkdir(parents=True)
        with patch.object(writer.time, 'time', return_value=NOW) as clock:
            publisher = self.publisher()
            with patch.object(publisher.mirror, 'refresh', side_effect=[mirror.DownloadFailure('server'), None]) as refresh:
                publisher.warm_mirror()
                self.assertEqual(publisher.fetch_backoff, 30)
                for elapsed in (1, 29, 30, 59):
                    clock.return_value = NOW + elapsed
                    publisher.warm_mirror()
                refresh.assert_called_once()
                clock.return_value = NOW + 60
                publisher.warm_mirror()
                self.assertEqual(refresh.call_count, 2)

    def test_switch_off_never_starts_warmup_and_preserves_idle_files(self):
        for switch in (None, '0'):
            with self.subTest(switch=switch), patch.dict(os.environ):
                os.environ.pop('OMA_PUBLISHER_MIRROR', None)
                if switch is not None:
                    os.environ['OMA_PUBLISHER_MIRROR'] = switch
                with patch.object(mirror, 'Mirror', side_effect=AssertionError('mirror constructed')), \
                        patch.object(writer, 'publisher_control', return_value=None), \
                        patch.object(writer, 'current_plan', return_value=None):
                    publisher = self.publisher()
                    publisher.drain = Mock()
                    publisher.warm_mirror = Mock(side_effect=AssertionError('warm-up with switch off'))
                    self.assertIsNone(publisher.step())
                    publisher.drain.assert_called_once()
                    self.assertEqual((self.root / 'writer-block-main').read_bytes(), b'')
                    self.assertFalse((self.root / writer.HANDOFF_DEADLINE).exists())

    def git(self, *args, data=None):
        return subprocess.check_output(['git', '--no-lazy-fetch', '-C', str(self.root), *args],
                                       input=data, stderr=subprocess.DEVNULL).decode().strip()

    def history(self, count):
        self.git('init', '-q')
        stream = ''.join(f'commit refs/heads/fixture\nmark :{n}\n'
                         f'committer Fixture <fixture@example.test> {NOW + n} +0000\n'
                         f'data {len(str(n))}\n{n}\n\n' for n in range(1, count + 1))
        self.git('fast-import', '--quiet', data=stream.encode())
        return self.git('rev-list', 'refs/heads/fixture').splitlines()

    def test_long_main_and_journal_history_hold_instead_of_retiring_attempt(self):
        chain = self.history(writer.RECOVERY_DEPTH + 2)
        for ref in (writer.MAIN, writer.JOURNAL):
            for deep in (False, True):
                with self.subTest(ref=ref, deep=deep):
                    plan = dict(main_after=chain[-1], journal_after=chain[-1], journal_before=None)
                    tips = {writer.MAIN: chain[-1], writer.JOURNAL: chain[-1]}
                    tips[ref] = chain[0]
                    with patch.object(writer, 'fetch_refs', side_effect=AssertionError('mirror fetched')), \
                            patch.object(writer, 'store_members', side_effect=AssertionError('incomplete confirmation')):
                        with self.assertRaisesRegex(mirror.Hold, 'scan incomplete'):
                            writer.reconcile(self.root, plan, tips, deep)
        publisher = self.publisher()
        publisher.repo = self.root
        with patch.object(publisher.mirror, 'sync', return_value=tips), \
                patch.object(writer, 'fence', side_effect=AssertionError('incomplete scan fenced')), \
                patch.object(writer, 'store', side_effect=AssertionError('incomplete scan retired')):
            with self.assertRaisesRegex(mirror.Hold, 'scan incomplete'):
                publisher._recover(plan)
            self.assertIs(publisher.inflight, plan)
        with patch.dict(os.environ, OMA_PUBLISHER_MIRROR='0'), patch.object(writer, 'fetch_refs') as fetch:
            self.assertFalse(writer.landed(self.root, plan, tips, True))
            self.assertEqual([call.kwargs['depth'] for call in fetch.call_args_list], [512, 2048])

    def test_shallow_or_missing_history_holds_but_complete_absence_is_false(self):
        chain = self.history(4)
        plan = dict(main_after='f' * 40, journal_after=chain[0], journal_before=None)
        tips = {writer.MAIN: chain[0], writer.JOURNAL: chain[0]}
        self.assertFalse(writer.landed(self.root, plan, tips, True))
        (self.root / '.git/shallow').write_text(chain[1] + '\n')
        with self.assertRaisesRegex(mirror.Hold, 'scan incomplete'):
            writer.landed(self.root, plan, tips, True)
        (self.root / '.git/shallow').unlink()
        with patch.object(writer, 'local_commits', return_value=set()):
            with self.assertRaisesRegex(mirror.Hold, 'not local'):
                writer.landed(self.root, plan, tips, True)
        with patch.object(writer, 'git', side_effect=subprocess.TimeoutExpired(['git', 'log'], 25)):
            with self.assertRaises(mirror.Hold):
                writer.landed(self.root, plan, tips, True)
        plan['main_after'] = chain[1]
        self.assertTrue(writer.landed(self.root, plan, tips, True))


if __name__ == '__main__':
    unittest.main()
