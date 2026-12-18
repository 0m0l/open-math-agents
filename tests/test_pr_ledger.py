"""Offline PR ledger (listing only) and sender regressions: GitHub GraphQL, the site and the store are mocked.

No network, git or database; the SQL side (039 + the catch-up and ledger queries, end to end with the sender) is
tests/test_pr_ledger_store.py.
"""
from datetime import datetime, timedelta, timezone
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import pr_ingest as ingest   # noqa: E402
import pr_ledger as ledger   # noqa: E402

T0 = datetime(2026, 12, 18, 12, 0, tzinfo=timezone.utc)


def z(t):
    return t.strftime('%Y-%m-%dT%H:%M:%SZ')


class FakeGitHub:
    """pullRequests(states:OPEN, baseRefName:main) with keyset cursors over (key, number), and the overflow file
    query. prs: number -> dict(created, updated, head, files[(path, changeType)], open, draft)."""
    def __init__(self, prs=None, fail=None):
        self.prs, self.calls, self.fail = prs or {}, [], fail or (lambda variables: None)

    def add(self, number, created, files, updated=None, **extra):
        self.prs[number] = dict(dict(created=created, updated=updated or created, head=f'{number:040x}',
                                     files=list(files), open=True, draft=False), **extra)

    def node(self, number):
        p = self.prs[number]
        files = [dict(path=f, changeType=c) for f, c in p['files']]
        return dict(number=number, headRefOid=p['head'], createdAt=z(p['created']), updatedAt=z(p['updated']),
                    isDraft=p['draft'], files=dict(totalCount=len(files), nodes=files[:100],
                                                   pageInfo=dict(hasNextPage=len(files) > 100,
                                                                 endCursor='f100' if len(files) > 100 else None)))

    def __call__(self, repo, query, variables, root, budget):
        budget.request()
        self.calls.append(dict(variables))
        failure = self.fail(variables)
        if failure:
            raise failure
        if 'number' in variables:
            p, number = self.prs[variables['number']], variables['number']
            start = int(variables['cursor'][1:])
            part = p['files'][start:start + 100]
            more = start + 100 < len(p['files'])
            return dict(pullRequest=dict(number=number, headRefOid=p['head'], state='OPEN' if p['open'] else 'CLOSED',
                                         files=dict(totalCount=len(p['files']),
                                                    nodes=[dict(path=f, changeType=c) for f, c in part],
                                                    pageInfo=dict(hasNextPage=more,
                                                                  endCursor=f'f{start + 100}' if more else None))))
        assert query == ledger.LIST_QUERY
        key = 'created' if variables['field'] == 'CREATED_AT' else 'updated'
        desc = variables['dir'] == 'DESC'
        order = sorted((n for n, p in self.prs.items() if p['open']),
                       key=lambda n: (self.prs[n][key].replace(microsecond=0), n), reverse=desc)
        if variables['cursor']:
            k, after = variables['cursor'].split('|')
            k, after = datetime.fromisoformat(k), int(after)
            order = [n for n in order if ((self.prs[n][key].replace(microsecond=0), n) < (k, after) if desc
                                          else (self.prs[n][key].replace(microsecond=0), n) > (k, after))]
        page = order[:variables['n']]
        cur = lambda n: f"{self.prs[n][key].replace(microsecond=0).isoformat()}|{n}"   # noqa: E731
        return dict(pullRequests=dict(edges=[dict(cursor=cur(n), node=self.node(n)) for n in page],
                                      pageInfo=dict(hasNextPage=len(order) > len(page),
                                                    endCursor=cur(page[-1]) if page else None)))


class FakeStore:
    """039's client protocol only (state, begin, page, fail) and the catch-up statement, recorded."""
    def __init__(self, **state):
        self.state = dict(generation=1, sweep=1, complete_sweep=0, cursor=None, scan_started=None,
                          last_created=None, through_at=None, failures=0, **state)
        self.pages, self.catchups, self.fails = [], [], []

    @staticmethod
    def payload(query):
        return json.loads(bytes.fromhex(re.search(r"decode\('([0-9a-f]+)'", query)[1]).decode())

    def __call__(self, query, **kwargs):
        if 'row_to_json(s) FROM merger_handoff.pr_ingest_state' in query:
            return json.dumps(self.state)
        if 'pr_ingest_begin' in query:
            self.state.update(generation=self.state['generation'] + 1, scan_started=z(T0))
            return json.dumps(self.state)
        if 'pr_ingest_fail' in query:
            self.fails.append(self.state['generation'])
            return json.dumps(self.state)
        if 'pr_ingest_page' in query:
            page = self.payload(query)
            assert page['generation'] == self.state['generation'] and page['cursor'] == self.state['cursor']
            self.pages.append(page)
            self.state.update(cursor=page['next_cursor'], generation=self.state['generation'] + 1)
            if page['complete']:
                self.state.update(scan_started=None, complete_sweep=self.state['sweep'], through_at=z(T0))
            return 'complete' if page['complete'] else 'page'
        if '$ledger$' in query:
            page = self.payload(query)
            self.catchups.append(page)
            self.state['through_at'] = max(self.state['through_at'], page['through_at'])
            return ''
        if 'extract(epoch' in query:
            return '10'
        raise AssertionError(query[:80])


class FakeSite:
    """lib/acceptshadow.ts parsePrLedgerPut + prLedgerPut + prLedgerRead, in memory."""
    def __init__(self, clock):
        self.clock, self.rows, self.through, self.posts = clock, {}, None, []
        self.after_post = None

    def __call__(self, body):
        now = self.clock()
        at = ingest.timestamp(body['through_at'])
        assert at <= now + timedelta(minutes=5), 'through_at more than 5 min ahead'
        assert len(body['rows']) <= 2000 and len({r['path'] for r in body['rows']}) == len(body['rows'])
        assert len(json.dumps(body)) < 512_000
        applied = 0
        for r in body['rows']:
            assert re.fullmatch(r"(proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean", r['path'])
            assert r['filing_at'] is None or type(r['pr']) is int and r['pr'] > 0
            old = self.rows.get(r['path'])
            if old is None or at > old['through_at']:
                self.rows[r['path']] = dict(filing_at=r['filing_at'], pr=r['pr'], through_at=at)
                applied += 1
        self.through = at if self.through is None else max(self.through, at)
        self.posts.append(body)
        if self.after_post:
            self.after_post(self)
        return dict(ok=True, applied=applied, throughAt=ledger.iso_ms(self.through))

    def read(self, paths, now=None):
        """prLedgerRead: None (unknown) while through is unset or > 60 min behind now; else path -> filing|None."""
        now = now or self.clock()
        if self.through is None or (now - self.through).total_seconds() * 1000 > 60 * 60_000:
            return None
        return {p: (self.rows[p]['filing_at'] if p in self.rows else None) for p in paths}


def row(path, filed=None, pr=None):
    return dict(path=path, filing_at=filed, pr=pr if filed else None)


class ListingModeTest(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.gh = FakeGitHub()
        self.store = FakeStore()
        self.pager = ledger.Pager()
        # listing only: no git at all (no fetch, no ls-tree, no rev-parse)
        for name in ('run_git', 'git', 'fetch_heads', 'prepare_file', 'ingest_repo'):
            p = patch.object(ingest, name, side_effect=AssertionError(f'listing mode ran {name}'))
            p.start()
            self.addCleanup(p.stop)
        real_run = subprocess.run

        def no_git(cmd, *a, **k):
            assert 'git' not in (cmd[0] if isinstance(cmd, list) else cmd), cmd
            return real_run(cmd, *a, **k)
        p = patch.object(subprocess, 'run', side_effect=no_git)
        p.start()
        self.addCleanup(p.stop)

    def page(self, budget=None):
        return ledger.sweep_page(self.root, 'o/r', budget or ledger.LedgerBudget(), self.gh, self.store, self.pager,
                                 'f' * 40)

    def test_listing_page_records_paths_filing_and_pr_without_git(self):
        self.gh.add(5, T0 - timedelta(hours=3), [('proofs/a.lean', 'ADDED'), ('README.md', 'MODIFIED'),
                                                  ('statements/b.lean', 'DELETED')])
        self.gh.add(6, T0 - timedelta(hours=2), [('proofs/a.lean', 'MODIFIED')], draft=True)
        self.assertEqual(self.page(), ('complete', [5, 6]))
        page = self.store.pages[0]
        self.assertEqual((page['complete'], page['main'], page['cursor']), (True, 'f' * 40, None))
        self.assertEqual([p['pr'] for p in page['prs']], [5, 6])
        self.assertEqual(page['prs'][0]['files'], [dict(path='proofs/a.lean', reason='listing-only'),
                                                   dict(path='statements/b.lean', reason='listing-only')])
        self.assertEqual(page['prs'][0]['created_at'], z(T0 - timedelta(hours=3)))
        self.assertTrue(page['prs'][1]['draft'])   # a draft is an open PR: its paths count
        self.assertEqual(self.gh.calls[0]['field'], 'CREATED_AT')
        self.assertEqual(self.gh.calls[0]['dir'], 'ASC')
        self.assertIn('files(first:100)', ledger.LIST_QUERY)
        self.assertIn('rateLimit', ledger.LIST_QUERY)

    def test_page_size_is_adaptive_and_resumes_by_cursor(self):
        for n in range(1, 61):
            self.gh.add(n, T0 - timedelta(hours=10) + timedelta(minutes=n), [(f'proofs/p{n}.lean', 'ADDED')])
        fails = iter([RuntimeError('timeout'), subprocess.TimeoutExpired('gh', 30)])
        self.gh.fail = lambda v: next(fails, None) if 'n' in v else None
        self.assertEqual(self.page()[0], 'page')
        self.assertEqual([c['n'] for c in self.gh.calls], [25, 12, 6])   # halved twice, then read
        self.assertEqual(self.pager.n, 11)                                 # +5 after a good read
        self.assertEqual(len(self.store.pages[0]['prs']), 6)
        while self.page()[0] != 'complete':
            pass
        listed = [p['pr'] for page in self.store.pages for p in page['prs']]
        self.assertEqual(listed, list(range(1, 61)))
        self.assertLessEqual(max(c['n'] for c in self.gh.calls if 'n' in c), ledger.PAGE_MAX)

    def test_a_read_failing_three_times_is_a_failed_page(self):
        self.gh.add(1, T0 - timedelta(hours=1), [('proofs/a.lean', 'ADDED')])
        self.gh.fail = lambda v: RuntimeError('502')
        with self.assertRaises(RuntimeError):
            self.page()
        self.assertEqual(self.store.fails, [2])   # 039 counts it (lenient from 3, restart from 6)
        self.assertEqual(self.store.pages, [])

    def test_overflow_files_are_read_up_to_githubs_cap(self):
        self.gh.add(1, T0 - timedelta(hours=1), [(f'proofs/x{i}.lean', 'ADDED') for i in range(250)])
        self.page()
        self.assertEqual(len(self.store.pages[0]['prs'][0]['files']), 250)
        self.gh.prs[1]['files'] = [(f'proofs/x{i}.lean', 'ADDED') for i in range(3001)]
        self.store = FakeStore()
        self.page()
        self.assertEqual(self.store.pages[0]['prs'][0]['reason'], 'too-many-files')   # hidden: the sender refuses

    def test_unreadable_files_fail_the_page_until_lenient(self):
        self.gh.add(1, T0 - timedelta(hours=1), [(f'proofs/x{i}.lean', 'ADDED') for i in range(150)])
        self.gh.fail = lambda v: RuntimeError('boom') if 'number' in v else None
        with self.assertRaises(RuntimeError):
            self.page()
        self.store.state['failures'] = ingest.LENIENT_AFTER
        self.page()
        self.assertEqual(self.store.pages[0]['prs'][0]['reason'], 'files-unreadable')

    def test_catch_up_settles_on_a_single_request_and_raises_the_watermark(self):
        floor = T0 - timedelta(minutes=30)
        self.store.state.update(complete_sweep=1, through_at=z(floor))
        self.gh.add(1, T0 - timedelta(hours=5), [('proofs/old.lean', 'ADDED')])                    # untouched
        self.gh.add(2, T0 - timedelta(hours=5), [('proofs/re.lean', 'ADDED')], updated=T0 - timedelta(minutes=9))
        self.gh.add(3, T0 - timedelta(minutes=10), [('proofs/new.lean', 'ADDED')])
        now = T0 + timedelta(minutes=1)
        got = ledger.catch_up(self.root, 'o/r', ledger.LedgerBudget(), self.gh, self.store, self.pager, 'f' * 40,
                              clock=lambda: now)
        self.assertEqual(sorted(got[1]), [2, 3])
        self.assertEqual(got[0], now - timedelta(seconds=ledger.MARGIN))
        self.assertEqual(self.store.catchups[-1]['through_at'], ledger.iso_ms(got[0]))
        self.assertEqual({c['dir'] for c in self.gh.calls}, {'DESC'})
        self.assertEqual({c['field'] for c in self.gh.calls}, {'UPDATED_AT'})

    def test_catch_up_repeats_passes_for_prs_that_moved_up(self):
        floor = T0 - timedelta(minutes=30)
        self.store.state.update(complete_sweep=1, through_at=z(floor))
        for n in range(1, 31):
            self.gh.add(n, T0 - timedelta(hours=2), [(f'proofs/p{n}.lean', 'ADDED')],
                        updated=T0 - timedelta(minutes=20) + timedelta(seconds=n))
        clock = [T0]
        moved = []

        def fail(v):   # during the first (paginated) pass, PR 1 (not read yet) is updated: it jumps above the cursor
            if v.get('cursor') and not moved:
                moved.append(1)
                clock[0] = T0 + timedelta(seconds=30)
                self.gh.prs[1]['updated'] = clock[0]
        self.gh.fail = fail
        self.pager.n = 10
        got = ledger.catch_up(self.root, 'o/r', ledger.LedgerBudget(), self.gh, self.store, self.pager, 'f' * 40,
                              clock=lambda: clock[0])
        self.assertIn(1, got[1])
        self.assertEqual(sorted(got[1]), list(range(1, 31)))

    def test_catch_up_proves_nothing_without_a_complete_sweep_or_settling(self):
        self.assertIsNone(ledger.catch_up(self.root, 'o/r', ledger.LedgerBudget(), self.gh, self.store, self.pager,
                                          'f' * 40))
        self.store.state.update(complete_sweep=1, through_at=z(T0 - timedelta(hours=1)))
        for n in range(1, 40):
            self.gh.add(n, T0 - timedelta(hours=2), [], updated=T0 - timedelta(minutes=5))
        got = ledger.catch_up(self.root, 'o/r', ledger.LedgerBudget(), self.gh, self.store, self.pager, 'f' * 40,
                              requests=1)
        self.assertIsNone(got)
        self.assertEqual(self.store.catchups, [])


class ThrottleTest(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        (self.root / 'base/.github').mkdir(parents=True)

    def gh_answer(self, stdout='', stderr='', code=1):
        return patch.object(subprocess, 'run', return_value=subprocess.CompletedProcess([], code, stdout, stderr))

    def test_429_and_secondary_limits_stop_with_a_mark(self):
        for err in ('gh: HTTP 429', 'You have exceeded a secondary rate limit', 'gitmon refuses to schedule us'):
            with self.gh_answer(stderr=err), self.assertRaises(ingest.Throttled):
                ingest.graphql('o/r', ledger.LIST_QUERY, {}, self.root, ledger.LedgerBudget())
        self.assertTrue((self.root / 'pr-ingest-429').exists())
        with self.assertRaises(ingest.Throttled):   # the mark pauses the next read too, before any request
            ingest.paused(self.root)

    def test_rate_limited_graphql_error_stops(self):
        out = json.dumps(dict(errors=[dict(type='RATE_LIMITED', message='x')]))
        with self.gh_answer(stdout=out), self.assertRaises(ingest.Throttled):
            ingest.graphql('o/r', ledger.LIST_QUERY, {}, self.root, ledger.LedgerBudget())

    def test_points_reserve_stops_listing(self):
        out = json.dumps(dict(data=dict(rateLimit=dict(remaining=12, cost=1, resetAt='x'),
                                        repository=dict(nameWithOwner='o/r'))))
        budget = ledger.LedgerBudget()
        with self.gh_answer(stdout=out, code=0):
            ingest.graphql('o/r', ledger.LIST_QUERY, {}, self.root, budget)
        self.assertEqual(budget.points, 12)
        with self.assertRaises(ingest.OverBudget):
            budget.request()

    def test_run_stops_on_429_and_makes_no_further_read(self):
        gh = FakeGitHub()
        gh.add(1, T0 - timedelta(hours=1), [('proofs/a.lean', 'ADDED')])
        gh.fail = lambda v: ingest.note_github(self.root, 'HTTP 429')
        store = FakeStore()
        answers = ledger.run(self.root, 'o/r', 5, 'f' * 40, read=gh, db=store, sleep=lambda s: None)
        self.assertEqual(answers, ['catch-up-none', 'throttled'])
        self.assertEqual(len(gh.calls), 1)
        self.assertEqual(store.fails, [])   # a throttle is not a failure of the cursor


class SenderTest(unittest.TestCase):
    def setUp(self):
        self.now = T0
        self.site = FakeSite(lambda: self.now)
        self.view = (T0 - timedelta(minutes=5), 1, [])
        self.rows = []
        self.asked = []
        p1 = patch.object(ledger, 'store_view', side_effect=lambda db: self.view)
        p2 = patch.object(ledger, 'ledger_rows', side_effect=lambda db, prs=None: (self.asked.append(prs),
                                                                                    list(self.rows))[1])
        for p in (p1, p2):
            p.start()
            self.addCleanup(p.stop)
        self.sender = ledger.Sender(self.site, clock=lambda: self.now)

    def test_no_put_before_a_complete_sweep_or_with_hidden_files(self):
        self.view = (None, 0, [])
        self.assertEqual(self.sender.send(None), 'no-complete-sweep')
        self.view = (T0, 0, [])
        self.assertEqual(self.sender.send(None), 'no-complete-sweep')
        self.view = (T0, 1, [dict(pr=9, reason='too-many-files')])
        self.assertEqual(self.sender.send(None), 'hidden')
        self.assertEqual(self.site.posts, [])
        self.assertIsNone(self.site.read(['proofs/a.lean']))   # unknown: never credited

    def test_first_put_is_complete_later_ones_only_dirty_and_through_never_decreases(self):
        self.rows = [row('proofs/a.lean', T0 - timedelta(hours=1), 5), row('proofs/b.lean')]
        self.assertEqual(self.sender.send(None), 'put')
        self.assertEqual(self.asked, [None])                  # every path
        self.assertEqual(self.site.posts[0]['rows'], [])      # the probe
        self.assertEqual(self.site.read(['proofs/a.lean', 'proofs/b.lean', 'proofs/c.lean']),
                         {'proofs/a.lean': '2026-12-18T11:00:00.000Z', 'proofs/b.lean': None, 'proofs/c.lean': None})
        self.sender.dirty.add(7)
        self.assertEqual(self.sender.send(None), 'not-newer')   # the store proves nothing newer: nothing put
        self.view = (T0 - timedelta(minutes=1), 1, [])
        self.assertEqual(self.sender.send(None), 'put')
        self.assertEqual(self.asked[-1], {7})
        self.assertEqual(self.sender.dirty, set())
        throughs = [ingest.timestamp(p['through_at']) for p in self.site.posts[1:]]
        self.assertEqual(throughs, sorted(throughs))
        self.assertTrue(all(t <= self.now + timedelta(minutes=5) for t in throughs))
        self.assertEqual(self.sender.send(None, full=True), 'not-newer')
        self.view = (T0, 1, [])
        self.sender.send(None, full=True)
        self.assertEqual(self.asked[-1], None)                # after a complete sweep: every path again

    def test_staleness_rule(self):
        self.rows = [row('proofs/a.lean', T0 - timedelta(hours=3), 5)]
        self.view = (T0 - timedelta(minutes=59), 1, [])
        self.sender.send(None)
        self.assertIsNotNone(self.site.read(['proofs/a.lean']))
        self.assertIsNone(self.site.read(['proofs/a.lean'], now=T0 + timedelta(minutes=2)))   # > 60 min: unknown
        self.now = T0 + timedelta(minutes=10)
        self.view = (T0 - timedelta(minutes=90), 1, [])
        self.assertEqual(self.sender.send(None), 'not-newer')   # never a smaller through_at
        stale = FakeSite(lambda: self.now)
        s2 = ledger.Sender(stale, clock=lambda: self.now)
        s2.send(None)                                            # a stale watermark is put but reads unknown
        self.assertIsNone(stale.read(['proofs/a.lean']))
        self.view = (T0 + timedelta(minutes=30), 1, [])          # a watermark ahead of now is capped at now + 5 min
        s2.send(None)
        self.assertLessEqual(stale.through, self.now + timedelta(minutes=5))

    def test_chunked_put_never_claims_no_open_pr_for_an_earlier_one(self):
        # 5,000 old paths and 2,500 filed after the site's claim; between every request the site's answer must
        # have a row (filed no later) for every path whose PR was filed at or before the claim it holds.
        old_claim = T0 - timedelta(minutes=20)
        truth = {}
        for i in range(5000):
            truth[f'proofs/o{i}.lean'] = T0 - timedelta(days=1, seconds=i)
        for i in range(2500):
            truth[f'proofs/n{i}.lean'] = old_claim + timedelta(milliseconds=i % 3, seconds=i // 3)
        self.rows = [row(p, f, 1) for p, f in truth.items()] + [row(f'proofs/c{i}.lean') for i in range(100)]
        checks = []

        def invariant(site):
            if site.through is None or not site.posts[-1]['rows'] and len(site.posts) == 1:
                return
            got = site.read(list(truth))
            if got is None:
                checks.append('unknown')   # the bootstrap's chunks: the site still reads unknown (never credits)
                return
            for p, f in truth.items():
                if f <= site.through:
                    self.assertIsNotNone(got[p], f'{p} filed {f} read as no open PR at {site.through}')
                    self.assertLessEqual(ingest.timestamp(got[p]), f)
            checks.append(site.through)
        self.site.after_post = invariant
        # bootstrap: the site knows nothing; then a fresh claim held, a refresh with new filings
        self.view = (old_claim, 1, [])
        self.rows_first = [r for r in self.rows if r['filing_at'] is None or r['filing_at'] <= old_claim]
        rows_all, self.rows = self.rows, self.rows_first
        self.assertEqual(self.sender.send(None), 'put')
        self.assertGreater(len(self.site.posts), 3)
        self.assertEqual(checks[:-1], ['unknown'] * (len(checks) - 1))   # known only once the last chunk lands
        self.now = T0 + timedelta(minutes=5)
        self.view = (T0 + timedelta(minutes=2), 1, [])
        self.rows = rows_all
        self.assertEqual(self.sender.send(None, full=True), 'put')
        self.assertEqual(len(checks), len(self.site.posts) - 1)   # checked after every put but the probe
        for p, f in truth.items():
            self.assertEqual(self.site.read([p])[p], ledger.iso_ms(f))

    def test_plan_refuses_an_order_that_would_overclaim(self):
        claim = T0
        site = T0 - timedelta(minutes=10)
        # 2,001 rows filed in the very millisecond after the site's claim cannot be split honestly
        rows = [row(f'proofs/m{i}.lean', site + timedelta(milliseconds=1), 1) for i in range(2001)]
        self.assertIsNone(ledger.chunks(rows, site, claim))
        rows = [row(f'proofs/m{i}.lean', site + timedelta(seconds=1 + i), 1) for i in range(4001)]
        plan = ledger.chunks(rows, site, claim)
        self.assertEqual([len(p) for _, p in plan], [2000, 2000, 1])
        self.assertEqual([t for t, _ in plan], [site + timedelta(milliseconds=1), site + timedelta(milliseconds=2),
                                                claim])

    def test_site_answers(self):
        self.rows = [row('proofs/a.lean', T0 - timedelta(hours=1), 5)]

        def answer(error):
            def post(body):
                raise error
            return post
        for error, expect, stops in ((ledger.SiteOff('404'), 'site-off', True),
                                     (ledger.SiteRefused('401'), 'refused', True),
                                     (ledger.SiteBusy('503'), 'busy', False)):
            s = ledger.Sender(answer(error), clock=lambda: self.now)
            self.assertEqual(s.send(None), expect)
            self.assertEqual(bool(s.stopped), stops)

    def test_site_post_contract(self):
        sent = {}

        class Answer:
            def __init__(self, body):
                self.body = body

            def __enter__(self):
                return self

            def __exit__(self, *a):
                return False

            def read(self, *a):
                return json.dumps(dict(ok=True, applied=1, throughAt='2026-12-18T12:00:00.000Z')).encode()

        def urlopen(req, timeout):
            sent.update(url=req.full_url, body=json.loads(req.data), method=req.get_method())
            return Answer(req.data)
        with patch.object(ledger.urllib.request, 'urlopen', side_effect=urlopen):
            got = ledger.site_post(dict(through_at='2026-12-18T12:00:00.000Z', rows=[]), site='https://site.test',
                                   token=lambda: 'jwt')
        self.assertEqual(got['applied'], 1)
        self.assertEqual(sent['url'], 'https://site.test/api/queue')
        self.assertEqual(sent['method'], 'POST')
        self.assertEqual(sent['body'], dict(through_at='2026-12-18T12:00:00.000Z', rows=[], action='pr_ledger_put',
                                            oidc='jwt'))
        with patch.dict(os.environ, ACTIONS_ID_TOKEN_REQUEST_URL='https://tok.test/x?a=1',
                        ACTIONS_ID_TOKEN_REQUEST_TOKEN='b'), \
                patch.object(ledger.urllib.request, 'urlopen') as uo:
            uo.return_value.__enter__.return_value = __import__('io').BytesIO(b'{"value": "jwt"}')
            self.assertEqual(ledger.oidc_token(), 'jwt')
            self.assertTrue(uo.call_args[0][0].full_url.endswith('&audience=lefttosolve.com'))
        for code, error in ((404, ledger.SiteOff), (401, ledger.SiteRefused), (400, ledger.SiteRefused),
                            (429, ledger.SiteBusy), (503, ledger.SiteBusy)):
            boom = ledger.urllib.error.HTTPError('u', code, 'x', {}, None)
            with patch.object(ledger.urllib.request, 'urlopen', side_effect=boom), self.assertRaises(error):
                ledger.site_post(dict(through_at='x', rows=[]), site='https://s', token=lambda: 'jwt')


class SwitchTest(unittest.TestCase):
    def test_only_shadow_runs(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / 'base/.github').mkdir(parents=True)
            for raw, code in ((b'off\n', 0), (b'blobs\n', 0), (b'use\n', 2), (b'shadow extra\n', 0), (b'', 0)):
                (root / 'base/.github/pr-ingest').write_bytes(raw)
                with patch.object(ledger, 'run') as run, patch.object(sys, 'argv', ['x', str(root), 'o/r']):
                    self.assertEqual(ledger.main(), code, raw)
                run.assert_not_called()
            (root / 'base/.github/pr-ingest').write_text('shadow\n')
            with patch.object(ledger, 'run', return_value=['put']) as run, \
                    patch.object(sys, 'argv', ['x', str(root), 'o/r', '--main', 'a' * 40]):
                self.assertEqual(ledger.main(), 0)
            run.assert_called_once()

    def test_blob_mode_no_longer_runs_on_shadow(self):
        # one switch value per writer of the 039 store: the merger's blob mode ('blobs') and this ledger ('shadow')
        self.assertIn('[[ $mode == blobs ]] || return 0', (ROOT / 'tools/merger_intake.sh').read_text())


if __name__ == '__main__':
    unittest.main()
