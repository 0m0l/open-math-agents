"""Offline regressions for throttled publisher inputs and bounded recovery."""
import io
import json
import os
from pathlib import Path
import subprocess
import sys
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch
from urllib.error import HTTPError

sys.path[:0] = [str(Path(__file__).resolve().parent), str(Path(__file__).resolve().parents[1] / 'tools')]
import test_writer_publish_r9 as fixture
import writer_handoff as handoff
import writer_mirror as mirror
import writer_paths
import writer_publish as writer

NOW = fixture.NOW


class PublisherR10Test(unittest.TestCase):
    setUp = fixture.PublisherR9Test.setUp
    publisher = fixture.PublisherR9Test.publisher
    git = fixture.PublisherR9Test.git
    history = fixture.PublisherR9Test.history

    def throttle_passes(self, phase):
        (self.repo / '.git').mkdir(parents=True)
        tips = dict(zip(writer.REFS, (c * 40 for c in 'abc')))
        requests, throttled = [], []
        manifest_url = 'https://mirror.example/manifest.json'
        index_url = 'https://heads.example/heads.json'

        def response(request, **kwargs):
            url = request.full_url
            requests.append((clock.return_value, url))
            if url.endswith('.pack') or phase != 'lane' and url == index_url:
                throttled.append(clock.return_value)
                raise HTTPError(url, 429, 'fixture', {}, None)
            body = (dict(fetched_at=clock.return_value) if url == manifest_url else
                    dict(version=1, complete=True, main_tip=tips[writer.MAIN], prs=[],
                         **dict.fromkeys(('generated_at', 'heads_observed_at', 'list_started_at', 'watermark'),
                                         clock.return_value)))
            result = io.BytesIO(json.dumps(body).encode())
            result.headers = {}
            return result

        with patch.object(writer.time, 'time', return_value=NOW) as clock, \
                patch.object(writer, 'time', SimpleNamespace(**{**vars(writer.time), 'sleep': lambda delay:
                             setattr(clock, 'return_value', clock.return_value + delay)})), \
                patch.object(writer.random, 'uniform', return_value=0), \
                patch.dict(os.environ, OMA_HEAD_INDEX_URL=index_url,
                           OMA_LANE_OBJECT_URL='https://lane.example/publisher-inbox'), \
                patch.object(mirror.urllib.request, 'build_opener', return_value=Mock(open=response)), \
                patch.object(writer, 'published_by_guard', return_value=None), \
                patch.object(writer, 'stale_checkout_lock', return_value=None), \
                patch.object(writer, 'publisher_control', return_value=(60, NOW + 7200)), \
                patch.object(writer, 'current_plan', return_value=None), \
                patch.object(writer, 'lane_problem', return_value=None), \
                patch.object(handoff, 'check_repo_capacity'):
            for elapsed in (0, 60, 120, 299, 300, 899, 900):
                clock.return_value = NOW + elapsed
                publisher = self.publisher()  # Reload the persisted backoff on every pass.
                publisher.deadline = clock.return_value + 1
                publisher.auth_ready = True
                publisher.tips, publisher.owner = dict(tips), tips[writer.OWNER]
                publisher.clock = Mock(due=Mock(return_value=0))
                publisher.spacing = Mock(return_value=(60, 1))
                for name in ('hold_offline', 'retire_packs', 'expire_lane_waits', 'drain_unknown_filing',
                             'finalize_confirmed', 'shutdown_barrier'):
                    setattr(publisher, name, Mock())
                publisher.select = Mock(return_value=[])
                publisher._prepare = Mock(side_effect=AssertionError('prepared after throttling'))
                publisher.live_prs = Mock(side_effect=AssertionError('live read after throttling'))
                def sync(*args, **kwargs):
                    self.assertNotIn(clock.return_value, throttled, 'live read after throttling')
                    return tips
                publisher.mirror.sync = Mock(side_effect=sync)
                publisher.mirror.tips = Mock(return_value=tips)
                publisher.lanes = [dict(lane='site', landing=dict(object_pack=f'{n:064x}'), files=[])
                                   for n in range(64)]

                def refresh():
                    publisher.mirror.manifest = mirror.read_json(manifest_url)
                publisher.mirror.refresh = Mock(side_effect=refresh)
                if phase == 'final':
                    def turn(*args):
                        publisher.mirror.refresh()
                        publisher.final_check(tips[writer.MAIN], [], set(), [])
                    publisher.turn = turn
                before = len(requests)
                publisher._run()  # Exercise the real error handler and disk persistence.
                if elapsed not in (0, 300, 900):
                    self.assertEqual(len(requests), before)
                else:
                    self.assertEqual(len(throttled), (0, 300, 900).index(elapsed) + 1)
                    self.assertEqual(requests[before][1], manifest_url)
                    if phase != 'lane':
                        publisher.mirror.sync.assert_called_once_with(tips, read_all=True, fetch=False)
                    saved = json.loads((self.root / writer.FETCH_WAITS).read_text())
                    self.assertEqual(saved['backoff_kind'], 'rate')
                    self.assertEqual(saved['backoff'], 300 if elapsed == 0 else 600)
                    self.assertEqual(saved['not_before'], NOW + elapsed + saved['backoff'])
                publisher._prepare.assert_not_called()
                publisher.live_prs.assert_not_called()
        self.assertEqual(throttled, [NOW, NOW + 300, NOW + 900])

    def test_control_on_lane_429_stops_after_one_pack_and_persists_backoff(self):
        self.throttle_passes('lane')

    def test_turn_head_index_429_never_retries_before_persisted_window(self):
        self.throttle_passes('turn')

    def test_final_head_index_429_never_retries_before_persisted_window(self):
        self.throttle_passes('final')

    def test_final_check_does_not_read_index_after_an_earlier_rate_failure(self):
        with patch.object(writer.time, 'time', return_value=NOW), \
                patch.object(writer.random, 'uniform', return_value=0):
            publisher = self.publisher()
            publisher.remote_failed(mirror.DownloadFailure('rate'))
            with patch.object(mirror.HeadIndex, 'load', side_effect=AssertionError('read during backoff')):
                self.assertFalse(publisher.final_check('a' * 40, [], set(), []))

    def test_site_blob_rate_failure_keeps_legacy_none_with_switch_off(self):
        for switch in (None, '0'):
            with self.subTest(switch=switch), patch.dict(os.environ):
                os.environ.pop('OMA_PUBLISHER_MIRROR', None)
                if switch is not None:
                    os.environ['OMA_PUBLISHER_MIRROR'] = switch
                error = HTTPError('https://site.example/blob', 429, 'fixture', {}, io.BytesIO())
                with patch.object(mirror.urllib.request, 'build_opener', return_value=Mock(open=Mock(side_effect=error))):
                    self.assertIsNone(writer.site_blob_read('https://site.example/blob', '',
                                                           writer.time.monotonic() + 10))
                error.close()

    def test_site_blob_throttling_stops_queued_reads_and_reaches_backoff(self):
        for status in (403, 429):
            with self.subTest(status=status):
                (self.root / writer.FETCH_WAITS).unlink(missing_ok=True)
                blobs = {f'{n:040x}' for n in range(64)}
                rows = [dict(lane='site', files=[dict(blob=b) for b in blobs])]
                error = HTTPError('https://site.example/blob', status, 'fixture', {'Retry-After': '300'}, io.BytesIO())
                opened = Mock(side_effect=error)
                with patch.dict(os.environ, OMA_SITE_BLOB_URL='https://site.example/{blob}',
                                OMA_SITE_BLOB_WORKERS='1'), \
                        patch.object(writer, 'missing_blobs', return_value=blobs), \
                        patch.object(mirror.urllib.request, 'build_opener', return_value=Mock(open=opened)), \
                        patch.object(writer.time, 'time', return_value=NOW), \
                        patch.object(writer.random, 'uniform', return_value=0):
                    with self.assertRaises(mirror.DownloadFailure) as caught:
                        writer.site_blobs_from_store(self.repo, rows)
                    self.assertEqual(caught.exception.kind, 'rate')
                    publisher = self.publisher()
                    publisher.remote_failed(caught.exception)
                    self.assertEqual(self.publisher().fetch_not_before, NOW + 300)
                opened.assert_called_once()
                self.assertTrue(error.closed)

    def test_rest_429_keeps_its_classification_and_stops_optional_ref_reads(self):
        failure = mirror.GitFailure(128, ['git', 'ls-remote'], stderr=b'HTTP 503')
        with patch.object(mirror, 'git', side_effect=[failure] * 3 + ['https://github.com/fixture/repo']), \
                patch.object(mirror.time, 'sleep'), \
                patch.object(mirror.subprocess, 'run', return_value=subprocess.CompletedProcess(
                    ['gh'], 1, b'', b'HTTP 429')) as rest, \
                patch.object(writer.time, 'time', return_value=NOW), \
                patch.object(writer.random, 'uniform', return_value=0):
            with self.assertRaises(mirror.DownloadFailure) as caught:
                mirror.publication_refs(self.repo)
            self.assertEqual(caught.exception.kind, 'rate')
            self.publisher().remote_failed(caught.exception)
            self.assertEqual(self.publisher().fetch_not_before, NOW + 300)
        rest.assert_called_once()
        self.assertIn('User-Agent: ' + mirror.USER_AGENT, rest.call_args.args[0])

    def test_gh_headers_are_opt_in_for_rest_and_graphql(self):
        for switch in (None, '0', '1'):
            with self.subTest(switch=switch), patch.dict(os.environ):
                os.environ.pop('OMA_PUBLISHER_MIRROR', None)
                if switch is not None:
                    os.environ['OMA_PUBLISHER_MIRROR'] = switch
                failure = mirror.GitFailure(128, ['git', 'ls-remote'], stderr=b'HTTP 503')
                replies = [subprocess.CompletedProcess(['gh'], 0, json.dumps(
                    dict(ref=ref, object=dict(type='commit', sha='a' * 40))).encode(), b'') for ref in mirror.REFS]
                with patch.object(mirror, 'git', side_effect=[failure] * 3 + ['https://github.com/fixture/repo']), \
                        patch.object(mirror.time, 'sleep'), \
                        patch.object(mirror.subprocess, 'run', side_effect=replies) as rest:
                    mirror.publication_refs(self.repo)
                for call in rest.call_args_list:
                    self.assertEqual('User-Agent: ' + mirror.USER_AGENT in call.args[0], switch == '1')
                with patch.object(writer_paths.subprocess, 'run', return_value=Mock(stdout='{}')) as graphql:
                    writer_paths.github_files('fixture/repo', [])
                command = graphql.call_args.args[0][2]
                self.assertEqual('User-Agent: ' + mirror.USER_AGENT in command, switch == '1')
                if switch != '1':
                    self.assertEqual(command, 'gh api graphql --input -')

    def unlanded(self, chain):
        before = chain[1]
        with patch.dict(os.environ, GIT_AUTHOR_NAME='Fixture', GIT_AUTHOR_EMAIL='fixture@example.test',
                        GIT_COMMITTER_NAME='Fixture', GIT_COMMITTER_EMAIL='fixture@example.test'):
            after = self.git('commit-tree', before + '^{tree}', '-p', before, '-m', 'unlanded')
        return dict(main_before=before, main_after=after, journal_before=before, journal_after=after,
                    owner_before='d' * 40, owner_after='e' * 40, members=[])

    def test_unlanded_2051_commit_history_fences_releases_and_drains(self):
        chain = self.history(2051)
        plan = self.unlanded(chain)
        tips = {writer.MAIN: chain[0], writer.JOURNAL: chain[0], writer.OWNER: plan['owner_before']}
        self.assertFalse(writer.landed(self.root, plan, tips, True))
        publisher = self.publisher()
        publisher.repo = self.root
        publisher.drained = False
        publisher.auth_ready = True
        publisher.main_lock = self.root / 'main.lock'
        staged, events = [plan], []

        def fence(repo, observed):
            events.append('fence')
            tips[writer.OWNER] = 'f' * 40
            return tips[writer.OWNER]

        def store(query):
            if 'release_fenced' in query:
                events.append('release')
                staged[0] = None
                return 't'
            return ''

        with patch.object(writer, 'publisher_control', return_value=None), \
                patch.object(writer, 'current_plan', side_effect=lambda: staged[0]), \
                patch.object(publisher.mirror, 'refresh'), patch.object(publisher, 'warm_mirror'), \
                patch.object(publisher.mirror, 'sync', side_effect=lambda *a, **k: dict(tips)), \
                patch.object(writer, 'remote_tips', side_effect=lambda *a: dict(tips)), \
                patch.object(writer, 'fence', side_effect=fence), patch.object(writer, 'store', side_effect=store), \
                patch.object(writer, 'store_members', side_effect=AssertionError('confirmed unlanded attempt')), \
                patch.object(writer, 'fetch_refs', side_effect=AssertionError('unexpected fetch')), \
                patch.object(writer, 'waiting', return_value=[]), patch.object(writer, 'return_lane'), \
                patch.object(writer, 'return_to_review', side_effect=lambda *a: events.append('drain')):
            publisher.step()
            self.assertIsNone(publisher.inflight)
            publisher.step()
        self.assertEqual(events, ['fence', 'release', 'drain'])
        self.assertTrue(publisher.drained)
        self.assertFalse((self.root / 'writer-block-main').exists())
        self.assertFalse((self.root / writer.HANDOFF_DEADLINE).exists())

    def test_before_proves_absence_for_each_ref_even_at_shallow_boundary(self):
        chain = self.history(2051)
        plan = self.unlanded(chain)
        for switch in (None, '0'):
            with self.subTest(switch=switch), patch.dict(os.environ), patch.object(writer, 'fetch_refs') as fetch:
                os.environ.pop('OMA_PUBLISHER_MIRROR', None)
                if switch is not None:
                    os.environ['OMA_PUBLISHER_MIRROR'] = switch
                self.assertFalse(writer.landed(self.root, plan, {writer.MAIN: chain[0], writer.JOURNAL: chain[0]}, True))
                self.assertEqual([call.kwargs['depth'] for call in fetch.call_args_list], [512, 2048])
        for shallow in (False, True):
            if shallow:
                (self.root / '.git/shallow').write_text(chain[1] + '\n')
            for ref in (writer.MAIN, writer.JOURNAL):
                with self.subTest(ref=ref, shallow=shallow):
                    tips = {writer.MAIN: plan['main_after'], writer.JOURNAL: plan['journal_after']}
                    tips[ref] = chain[0]
                    self.assertFalse(writer.landed(self.root, plan, tips, True))

    def test_deep_landing_is_found_but_unknown_capped_history_holds(self):
        chain = self.history(2051)
        for ref in (writer.MAIN, writer.JOURNAL):
            with self.subTest(ref=ref):
                plan = dict(main_before=chain[701], main_after=chain[700],
                            journal_before=chain[701], journal_after=chain[700])
                tips = {writer.MAIN: chain[700], writer.JOURNAL: chain[700]}
                tips[ref] = chain[0]
                self.assertTrue(writer.landed(self.root, plan, tips, True))
                plan.update(main_before=chain[-1], journal_before=chain[-1])
                plan['main_after' if ref == writer.MAIN else 'journal_after'] = 'f' * 40
                with self.assertRaisesRegex(mirror.Hold, 'scan incomplete'):
                    writer.landed(self.root, plan, tips, True)


if __name__ == '__main__':
    unittest.main()
