"""Offline regressions for rate classification before parsing and fallback."""
import ast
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

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / 'tests'), str(ROOT / 'tools')]
import publication_guard as guard
import test_writer_publish_r11 as fixture
import writer_mirror as mirror
import writer_paths
import writer_publish as writer

NOW = fixture.NOW
REPLIES = (
    (1, '<html>429 Too Many Requests</html>', ''),
    (1, '{"message":"You have exceeded a secondary rate limit."}', ''),
    (1, '', 'secondary-limit exceeded'),
    (1, '<html>403 Forbidden: rate limit exceeded</html>', ''),
    (1, '', 'Retry-After: 300'),
    (0, '{"errors":[{"type":"RATE_LIMITED","message":"unavailable"}]}', ''),
    (0, '<html>429 Too Many Requests</html>', ''),
)


class PublisherR12Test(unittest.TestCase):
    setUp = fixture.PublisherR11Test.setUp
    publisher = fixture.PublisherR11Test.publisher

    def restart_passes(self, reply, *, graphql=False):
        (self.repo / '.git').mkdir(parents=True)
        events = []
        # Only the publisher's loop sleep advances the clock, not subprocess waits
        # or the short retries between the three failed Git attempts.
        clock = SimpleNamespace(time=lambda: now[0], monotonic=writer.time.monotonic,
                                sleep=lambda delay: now.__setitem__(0, now[0] + delay))
        now = [NOW]

        def request(command, **kwargs):
            if command[0] == 'git' and 'config' in command:
                return subprocess.CompletedProcess(command, 0, b'https://github.com/fixture/repo\n', b'')
            if command[0] == 'git':
                self.assertIn('ls-remote', command)
                events.append((now[0], 'git'))
                return subprocess.CompletedProcess(command, 128, b'', b'HTTP 503')
            events.append((now[0], 'graphql' if graphql else 'rest'))
            code, stdout, stderr = reply
            return subprocess.CompletedProcess(command, code, stdout if graphql else stdout.encode(),
                                               stderr if graphql else stderr.encode())

        with patch.object(writer, 'time', clock), patch.object(writer.random, 'uniform', return_value=0), \
                patch.object(mirror.time, 'sleep'), patch.object(mirror.subprocess, 'run', side_effect=request), \
                patch.object(writer, 'published_by_guard', return_value=None), \
                patch.object(writer, 'stale_checkout_lock', return_value=None), \
                patch.object(writer, 'publisher_control', return_value=(60, NOW + 7200)), \
                patch.object(writer, 'current_plan', return_value=None):
            for elapsed in (0, 30, 60, 90, 299, 300, 330, 899, 900):
                now[0] = NOW + elapsed
                publisher = self.publisher()
                publisher.deadline = now[0] + 1
                publisher.auth_ready = True
                publisher.drained = False
                publisher.read = None
                for name in ('hold_offline', 'retire_packs', 'expire_fetch_waits', 'expire_lane_waits',
                             'shutdown_barrier'):
                    setattr(publisher, name, Mock())
                publisher.mirror.refresh = Mock()
                publisher.mirror.tips = Mock(return_value={})
                if graphql:
                    tips = dict(zip(writer.REFS, (c * 40 for c in 'abc')))
                    publisher.tips, publisher.owner = tips, tips[writer.OWNER]
                    publisher.clock = Mock(due=Mock(return_value=0))
                    publisher.spacing = Mock(return_value=(60, 1))
                    publisher.turn = lambda *args: publisher.live_prs(
                        tips[writer.MAIN], [writer.Revision(n, 'd' * 40) for n in range(1, 66)], set())
                before = len(events)
                publisher._run()
                sent = events[before:]
                if elapsed in (0, 300, 900):
                    expected = ['graphql'] if graphql else ['git'] * 3 + ['rest']
                    self.assertEqual(sent, [(NOW + elapsed, kind) for kind in expected])
                    saved = json.loads((self.root / writer.FETCH_WAITS).read_text())
                    backoff = 300 if elapsed == 0 else 600
                    self.assertEqual((saved['backoff_kind'], saved['backoff'], saved['not_before']),
                                     ('rate', backoff, NOW + elapsed + backoff))
                else:
                    self.assertEqual(sent, [])
                    publisher.mirror.refresh.assert_not_called()

    def test_three_git_503_then_rest_html_429_persists_across_restarts(self):
        self.restart_passes(REPLIES[0])

    def test_three_git_503_then_rest_json_secondary_limit_persists_across_restarts(self):
        self.restart_passes(REPLIES[1])

    def test_three_git_503_then_rest_stderr_secondary_limit_persists_across_restarts(self):
        self.restart_passes(REPLIES[2])

    def test_graphql_html_403_rate_limit_persists_across_restarts(self):
        self.restart_passes(REPLIES[3], graphql=True)

    def test_graphql_html_403_rate_limit_stops_real_turn_before_rebuild(self):
        fixture.PublisherR11Test.graphql_pass(self, REPLIES[3][1], '')

    def test_every_subprocess_reader_classifies_before_parsing(self):
        readers = (
            lambda: mirror.git(self.repo, 'fetch', 'origin'),
            lambda: writer.git(self.repo, 'fetch', 'origin'),
            lambda: mirror.advertised_heads(self.repo, [7]),
            lambda: guard.github_state('fixture/repo', [writer.Revision(7, 'd' * 40)], allow_missing=True),
            lambda: writer_paths.github_files('fixture/repo', []),
        )
        for reader in readers:
            for code, stdout, stderr in REPLIES:
                with self.subTest(reader=readers.index(reader), reply=(code, stdout, stderr)), \
                        patch.object(mirror.subprocess, 'run', return_value=subprocess.CompletedProcess(
                            ['fixture'], code, stdout.encode(), stderr.encode())):
                    with self.assertRaises(subprocess.CalledProcessError) as caught:
                        reader()
                    self.assertEqual(writer.fetch_error(caught.exception), 'rate')
                    self.assertEqual(str(caught.exception), 'publisher Git command failed')

    def test_git_rate_stops_fallback_even_with_timeout_or_named_refusal(self):
        ref = 'refs/pull/7/head'
        for failure in (
                mirror.GitFailure(128, ['git', 'ls-remote'], REPLIES[1][1].encode(), b'HTTP 503'),
                subprocess.TimeoutExpired(['git', 'ls-remote'], 8, output=b'', stderr=b'Retry-After: 300'),
                mirror.GitFailure(128, ['git', 'fetch'], b'secondary-limit exceeded',
                                  f"fatal: couldn't find remote ref {ref}".encode())):
            with self.subTest(failure=type(failure).__name__), \
                    patch.object(mirror, 'git', side_effect=failure) as git:
                self.assertEqual(writer.fetch_error(failure, [ref]), 'rate')
                self.assertEqual(writer.refused_refs(failure, [ref]), set())
                with self.assertRaises(type(failure)) as caught:
                    mirror.publication_refs(self.repo)
                self.assertIs(caught.exception, failure)
                git.assert_called_once()

    def test_rest_timeout_rate_wins_over_previous_git_transport_error(self):
        failure = mirror.GitFailure(128, ['git', 'ls-remote'], stderr=b'HTTP 503')
        with patch.object(mirror, 'git', side_effect=[failure] * 3 + ['https://github.com/fixture/repo']), \
                patch.object(mirror.time, 'sleep'), patch.object(mirror.subprocess, 'run', side_effect=
                    subprocess.TimeoutExpired(['gh'], 8, output=b'secondary-limit exceeded')) as rest:
            with self.assertRaises(mirror.DownloadFailure) as caught:
                mirror.publication_refs(self.repo)
            self.assertEqual(caught.exception.kind, 'rate')
            rest.assert_called_once()

    def test_optional_rest_ref_rate_stops_the_fallback_chain(self):
        failure = mirror.GitFailure(128, ['git', 'ls-remote'], stderr=b'HTTP 503')
        main = dict(ref=mirror.REFS[0], object=dict(type='commit', sha='a' * 40))
        replies = [subprocess.CompletedProcess(['gh'], 0, json.dumps(main).encode(), b''),
                   subprocess.CompletedProcess(['gh'], 1, REPLIES[0][1].encode(), b'')]
        with patch.object(mirror, 'git', side_effect=[failure] * 3 + ['https://github.com/fixture/repo']), \
                patch.object(mirror.time, 'sleep'), patch.object(mirror.subprocess, 'run', side_effect=replies) as rest:
            with self.assertRaises(mirror.DownloadFailure) as caught:
                mirror.publication_refs(self.repo)
            self.assertEqual(caught.exception.kind, 'rate')
            self.assertEqual(rest.call_count, 2)

    def test_http_downloads_classify_headers_and_body_before_replacing_error(self):
        for status, body, headers in ((429, b'', {}), (403, b'<html>403 Forbidden: rate limit</html>', {}),
                                      (503, b'{"message":"secondary-limit exceeded"}', {}),
                                      (503, b'', {'Retry-After': '300'})):
            for site in (False, True):
                with self.subTest(status=status, site=site):
                    error = HTTPError('https://fixture.example/input', status, 'fixture', headers, io.BytesIO(body))
                    with patch.object(mirror.urllib.request, 'build_opener',
                                      return_value=Mock(open=Mock(side_effect=error))):
                        with self.assertRaises(mirror.DownloadFailure) as caught:
                            if site:
                                writer.site_blob_read(error.url, '', writer.time.monotonic() + 10)
                            else:
                                mirror.download(error.url, self.root / 'input', 1000)
                    self.assertEqual(caught.exception.kind, 'rate')
                    self.assertTrue(error.closed)

    def test_successful_content_and_not_found_numbers_are_not_rate_diagnostics(self):
        for code, stdout, stderr in ((0, 'rate limit secondary-limit Retry-After', ''),
                                     (0, '{"title":"rate limit","rateLimit":{"remaining":429}}', ''),
                                     (1, '{"errors":[{"type":"NOT_FOUND","message":"PR 403 or 429"}]}', ''),
                                     (1, '<html>503 Unavailable</html>', 'HTTP 503')):
            self.assertFalse(mirror.rate_limited(code, stdout, stderr))

    def test_injected_graphql_error_stops_remaining_chunks_and_persists(self):
        with patch.object(writer.time, 'time', return_value=NOW), \
                patch.object(writer.random, 'uniform', return_value=0):
            publisher = self.publisher()
            publisher.read = Mock(return_value={'errors': [{'message': 'secondary-limit exceeded'}]})
            members = [writer.Revision(n, 'a' * 40) for n in range(1, 66)]
            self.assertIsNone(publisher.live_prs('b' * 40, members, set()))
            publisher.read.assert_called_once()
            self.assertEqual(self.publisher().fetch_not_before, NOW + 300)
            self.assertIsNone(publisher.live_prs('b' * 40, members, set()))
            publisher.read.assert_called_once()

    def test_path_read_rate_is_not_swallowed_and_reaches_persisted_backoff(self):
        failure = mirror.GitFailure(1, ['gh'], b'{"message":"secondary-limit exceeded"}', b'')
        turn = Mock(number=0, head='a' * 40, path=None, problem=None)
        with patch.object(writer_paths, 'different_problem', return_value=False), \
                patch.object(writer.time, 'time', return_value=NOW), \
                patch.object(writer.random, 'uniform', return_value=0):
            with self.assertRaises(mirror.GitFailure) as caught:
                writer_paths.refresh('fixture/repo', [turn], [dict(pr=7, path='fixture')], {},
                                     read=Mock(side_effect=failure))
            self.publisher().remote_failed(caught.exception)
            self.assertEqual(self.publisher().fetch_not_before, NOW + 300)

    def test_unset_and_zero_reader_behavior_matches_5cb9ea8(self):
        def baseline(module, name):
            result = subprocess.run(['git', '--no-lazy-fetch', '-C', str(ROOT), 'show',
                                     '5cb9ea8:tools/' + module.__name__ + '.py'], capture_output=True, text=True)
            if result.returncode:
                self.skipTest('5cb9ea8 baseline objects unavailable offline')
            node = next(node for node in ast.parse(result.stdout).body if isinstance(node, ast.FunctionDef) and node.name == name)
            scope = dict(vars(module))
            exec(compile(ast.Module(body=[node], type_ignores=[]), '<baseline>', 'exec'), scope)
            return scope[name]

        readers = ((mirror, 'git', (self.repo, 'fetch', 'origin'), {}),
                   (writer, 'git', (self.repo, 'fetch', 'origin'), {}),
                   (guard, 'github_state', ('fixture/repo', []), {'allow_missing': True}),
                   (writer_paths, 'github_files', ('fixture/repo', []), {}))
        originals = {(module, name): baseline(module, name) for module, name, _, _ in readers}
        old_fetch_error = baseline(writer, 'fetch_error')
        for switch in (None, '0'):
            with self.subTest(switch=switch), patch.dict(os.environ):
                os.environ.pop('OMA_PUBLISHER_MIRROR', None)
                if switch is not None:
                    os.environ['OMA_PUBLISHER_MIRROR'] = switch
                for code, stdout, stderr in (*REPLIES, (0, '{}', '')):
                    self.assertFalse(mirror.rate_limited(code, stdout, stderr))
                    error = mirror.GitFailure(code, ['git', 'fetch'], stdout, stderr)
                    self.assertEqual(writer.fetch_error(error), old_fetch_error(error))
                    for module, name, args, kwargs in readers:
                        outcomes = []
                        for function in (originals[module, name], getattr(module, name)):
                            result = subprocess.CompletedProcess(['fixture'], code,
                                stdout.encode() if name == 'git' else stdout,
                                stderr.encode() if name == 'git' else stderr)
                            def run(*args, **kwargs):
                                if kwargs.get('check'):
                                    result.check_returncode()
                                return result
                            with patch.object(subprocess, 'run', side_effect=run) as request, \
                                    patch.object(sys, 'stderr', new_callable=io.StringIO) as diagnostic:
                                try:
                                    outcome = function(*args, **kwargs)
                                except Exception as failure:
                                    outcome = (type(failure), str(failure), getattr(failure, 'stdout', None),
                                               getattr(failure, 'stderr', None))
                                outcomes.append((outcome, request.call_args, diagnostic.getvalue()))
                        self.assertEqual(*outcomes)


if __name__ == '__main__':
    unittest.main()
