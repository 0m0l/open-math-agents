"""Offline regressions for optional head-index permissions versus throttling."""
import io
import json
import os
from pathlib import Path
import sys
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch
from urllib.error import HTTPError

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / 'tests'), str(ROOT / 'tools')]
import test_writer_publish_r9 as fixture
import writer_mirror as mirror
import writer_publish as writer

PERMISSION_BODIES = (b'{"message":"Resource not accessible by integration"}',
                     b'<html><h1>403 Forbidden</h1></html>')
RATE_EVIDENCE = (
    (b'', {'X-RateLimit-Remaining': '0'}),
    (b'', {'rEtRy-AfTeR': '300'}),
    (b'{"message":"API rate limit exceeded"}', {}),
    (b'<html>403 Forbidden: secondary rate limit</html>', {}),
    (b'{"message":"Abuse detection mechanism triggered"}', {}),
)


class PublisherR13bTest(unittest.TestCase):
    setUp = fixture.PublisherR9Test.setUp
    publisher = fixture.PublisherR9Test.publisher

    def test_plain_403_is_not_a_rate_diagnostic(self):
        for body in (*PERMISSION_BODIES, b'403 Forbidden', b''):
            for diagnostic in (b'', b'HTTP/1.1 403 Forbidden', b'returned error: 403'):
                with self.subTest(body=body, diagnostic=diagnostic):
                    self.assertFalse(mirror.rate_limited(1, body, diagnostic, status=403))
                    self.assertFalse(mirror.rate_limited(1, body, diagnostic))
        for remaining in ('1', '10', '01', '0.5'):
            self.assertFalse(mirror.rate_limited(1, stderr=f'HTTP 403\nx-ratelimit-remaining: {remaining}'))

    def test_403_rate_evidence_is_classified_before_parsing(self):
        for body, headers in RATE_EVIDENCE:
            diagnostic = 'HTTP 403\n' + '\n'.join(f'{name}: {value}' for name, value in headers.items())
            for code in (0, 1):
                with self.subTest(body=body, headers=headers, code=code):
                    self.assertTrue(mirror.rate_limited(code, body, diagnostic, status=403))
                    self.assertTrue(mirror.rate_limited(code, body, diagnostic))

    def test_http_permission_errors_keep_non_rate_download_and_site_fallback(self):
        for body in PERMISSION_BODIES:
            for site in (False, True):
                with self.subTest(body=body, site=site):
                    error = HTTPError('https://fixture.example/input', 403, 'Forbidden',
                                      {'x-ratelimit-remaining': '42'}, io.BytesIO(body))
                    with patch.object(mirror.urllib.request, 'build_opener',
                                      return_value=Mock(open=Mock(side_effect=error))):
                        if site:
                            self.assertIsNone(writer.site_blob_read(error.url, '', writer.time.monotonic() + 10))
                        else:
                            with self.assertRaises(mirror.DownloadFailure) as caught:
                                mirror.download(error.url, self.root / 'input', 1000)
                            self.assertEqual(caught.exception.kind, 'error')
                    self.assertTrue(error.closed)

    def test_http_403_rate_headers_or_body_preserve_backoff_classification(self):
        for body, headers in RATE_EVIDENCE:
            for site in (False, True):
                with self.subTest(body=body, headers=headers, site=site):
                    error = HTTPError('https://fixture.example/input', 403, 'Forbidden', headers, io.BytesIO(body))
                    with patch.object(mirror.urllib.request, 'build_opener',
                                      return_value=Mock(open=Mock(side_effect=error))):
                        with self.assertRaises(mirror.DownloadFailure) as caught:
                            if site:
                                writer.site_blob_read(error.url, '', writer.time.monotonic() + 10)
                            else:
                                mirror.download(error.url, self.root / 'input', 1000)
                    self.assertEqual(caught.exception.kind, 'rate')
                    self.assertTrue(error.closed)

    def restart_passes(self, body, headers=None, *, status=403, rate=False):
        (self.repo / '.git').mkdir(parents=True, exist_ok=True)
        (self.root / writer.FETCH_WAITS).unlink(missing_ok=True)
        now = [fixture.NOW]
        clock = SimpleNamespace(time=lambda: now[0], monotonic=writer.time.monotonic,
                                sleep=lambda delay: now.__setitem__(0, now[0] + delay))
        tips = dict(zip(writer.REFS, (c * 40 for c in 'abc')))
        site = dict(id=1, lane='site', landing=dict(checker='stock'))
        plan = dict(members=[], main_after=tips[writer.MAIN], journal_after=tips[writer.JOURNAL],
                    owner_after=tips[writer.OWNER])
        requests, pushes = [], []

        def refused(request, **kwargs):
            self.assertEqual(request.full_url, 'https://heads.example/index.json')
            requests.append(now[0])
            raise HTTPError(request.full_url, status, 'Forbidden', headers or {}, io.BytesIO(body))

        def publish(repo, plan, root, transport, gap, kill, clock, gate, main_lock, final, dispatch_lock):
            self.assertTrue(gate())
            self.assertTrue(final())  # Real final_check re-reads the optional index too.
            transport()
            return True

        with patch.dict(os.environ, OMA_HEAD_INDEX_URL='https://heads.example/index.json'), \
                patch.object(writer, 'time', clock), patch.object(writer.random, 'uniform', return_value=0), \
                patch.object(mirror.urllib.request, 'build_opener', return_value=Mock(open=refused)), \
                patch.object(writer, 'published_by_guard', return_value=None), \
                patch.object(writer, 'stale_checkout_lock', return_value=None), \
                patch.object(writer, 'publisher_control', return_value=(60, fixture.NOW + 7200)), \
                patch.object(writer, 'current_plan', return_value=None), \
                patch.object(writer.publication_guard, 'hold_list', return_value=set()), \
                patch.object(writer, 'path_reserve_on', return_value=False), \
                patch.object(writer, 'publish_chain', side_effect=publish):
            # Fresh publisher instances reload persisted waits across an hour of failures.
            for elapsed in range(0, 3601, 30):
                now[0] = fixture.NOW + elapsed
                publisher = self.publisher()
                publisher.deadline = now[0] + 1
                publisher.auth_ready = True
                publisher.drained = False
                publisher.tips, publisher.owner = tips, tips[writer.OWNER]
                publisher.clock = Mock(due=Mock(return_value=0))
                publisher.spacing = Mock(return_value=(60, 1))
                for name in ('hold_offline', 'retire_packs', 'drain_unknown_filing', 'finalize_confirmed',
                             'shutdown_barrier', 'status', 'settled'):
                    setattr(publisher, name, Mock())
                publisher.mirror.refresh = Mock()
                publisher.mirror.tips = Mock(return_value=tips)
                publisher.mirror.sync = Mock(return_value=tips)
                publisher.mirror.check_fresh = Mock()
                publisher.prepare = Mock(return_value=[])
                publisher.land_audit_rows = Mock(side_effect=lambda main, rows: rows)
                publisher.lanes = [site]
                publisher.checkout_main = Mock(return_value=True)
                publisher.lane_candidates = Mock(return_value=([], [site]))
                publisher.lane_rows = Mock(return_value=([], [site]))
                publisher.cap_bytes = Mock(side_effect=lambda rows, batch, site: (rows, batch, site, False))
                publisher.build = Mock(return_value=(plan, [site]))
                publisher.ordinary_order_clear = Mock(return_value=True)
                publisher.transport = Mock(side_effect=lambda: pushes.append(now[0]))
                publisher._run()  # Real step/turn/final_check and exception/backoff handling.
                if rate:
                    publisher.mirror.sync.assert_not_called()
                    publisher.prepare.assert_not_called()
                    publisher.transport.assert_not_called()
                    saved = json.loads((self.root / writer.FETCH_WAITS).read_text())
                    last = requests[-1]
                    length = 300 if last == fixture.NOW else 600
                    self.assertEqual((saved['backoff_kind'], saved['backoff'], saved['not_before']),
                                     ('rate', length, last + length))
                else:
                    publisher.mirror.sync.assert_called_once()
                    publisher.prepare.assert_called_once()
                    publisher.build.assert_called_once()
                    publisher.transport.assert_called_once()
                    self.assertEqual(publisher.lane_merges, 1)
                    self.assertIsNone(publisher.head_index)
                    # Persist/reload even the zero state, proving a restart cannot restore a cooldown.
                    publisher.save_fetch_waits()
                    restarted = self.publisher()
                    self.assertEqual((restarted.fetch_backoff, restarted.fetch_backoff_kind,
                                      restarted.fetch_not_before), (0, None, 0))
            if rate:
                self.assertEqual(requests, [fixture.NOW + n for n in (0, 300, 900, 1500, 2100, 2700, 3300)])
                self.assertEqual(pushes, [])
            else:
                self.assertEqual(len(requests), 242)  # Turn start and final check on every restart.
                self.assertEqual(pushes, [fixture.NOW + n for n in range(0, 3601, 30)])

    def test_permission_json_head_index_allows_site_publication_across_restarts(self):
        self.restart_passes(PERMISSION_BODIES[0])

    def test_permission_html_head_index_allows_site_publication_across_restarts(self):
        self.restart_passes(PERMISSION_BODIES[1])

    def test_permission_fallback_matches_not_found_across_restarts(self):
        self.restart_passes(b'Not Found', status=404)

    def test_head_index_403_with_each_rate_signal_persists_backoff_across_restarts(self):
        for body, headers in RATE_EVIDENCE:
            with self.subTest(body=body, headers=headers):
                self.restart_passes(body, headers, rate=True)

    def test_switch_unset_or_zero_preserves_legacy_http_handling(self):
        for switch in (None, '0'):
            with self.subTest(switch=switch), patch.dict(os.environ):
                os.environ.pop('OMA_PUBLISHER_MIRROR', None)
                if switch is not None:
                    os.environ['OMA_PUBLISHER_MIRROR'] = switch
                for body, headers in [(b, {}) for b in PERMISSION_BODIES] + list(RATE_EVIDENCE):
                    self.assertFalse(mirror.rate_limited(1, body, 'HTTP 403', status=403))
                    for site in (False, True):
                        error = HTTPError('https://fixture.example/input', 403, 'Forbidden', headers, io.BytesIO(body))
                        with patch.object(mirror.urllib.request, 'build_opener',
                                          return_value=Mock(open=Mock(side_effect=error))):
                            if site:
                                self.assertIsNone(writer.site_blob_read(error.url, '', writer.time.monotonic() + 10))
                            else:
                                with self.assertRaises(mirror.Hold) as caught:
                                    mirror.download(error.url, self.root / 'input', 1000)
                                self.assertNotIsInstance(caught.exception, mirror.DownloadFailure)
                        error.close()


if __name__ == '__main__':
    unittest.main()
