"""Offline PR ledger (listing only) and sender regressions: GitHub GraphQL, the site and the store are mocked.

No network, git or database; the SQL side (039 + 040, the catch-up, holds and ledger queries, end to end with the
sender) is tests/test_pr_ledger_store.py. FakeSite implements the r8 pr_ledger_put contract (docs/pr-ledger-put.md).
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


def no_sleep(seconds):
    pass


class FakeGitHub:
    """pullRequests(states:OPEN, baseRefName:main) with keyset cursors over (key, number), the r8 catch-up's light
    listing (OPEN and MERGED by UPDATED_AT), node reads by number, the overflow file query and the vanished-PR state
    query. prs: number -> dict(created, updated, head, base, base_oid, files[(path, changeType)], open, draft, merged,
    merged_at, merge_oid). on_file_read(number, cursor) runs before an overflow / by-number file page is answered."""
    def __init__(self, prs=None, fail=None):
        self.prs, self.calls, self.fail = prs or {}, [], fail or (lambda variables: None)
        self.file_base = None   # an overflow page's baseRefName override (a retarget between pages)
        self.on_file_read = None
        self.stale_state = {}   # number -> state answered by the state query (a lagging read)

    def add(self, number, created, files, updated=None, **extra):
        self.prs[number] = dict(dict(created=created, updated=updated or created, head=f'{number:040x}', base='main',
                                     base_oid='b' * 40, files=list(files), open=True, draft=False, merged=False),
                                **extra)

    def merge(self, number, at, oid):
        self.prs[number].update(open=False, merged=True, merged_at=at, merge_oid=oid, updated=at)

    def listed(self, number, states=('OPEN',)):
        p = self.prs[number]
        state = 'MERGED' if p['merged'] else 'OPEN' if p['open'] else 'CLOSED'
        return state in states and p['base'] == 'main'

    def node(self, number):
        p = self.prs[number]
        files = [dict(path=f, changeType=c) for f, c in p['files']]
        state = 'MERGED' if p['merged'] else 'OPEN' if p['open'] else 'CLOSED'
        return dict(number=number, headRefOid=p['head'], baseRefName=p['base'], baseRefOid=p['base_oid'],
                    state=state, merged=p['merged'], mergedAt=z(p['merged_at']) if p['merged'] else None,
                    mergeCommit=dict(oid=p['merge_oid']) if p['merged'] else None,
                    createdAt=z(p['created']), updatedAt=z(p['updated']), isDraft=p['draft'],
                    files=dict(totalCount=len(files), nodes=files[:100],
                               pageInfo=dict(hasNextPage=len(files) > 100,
                                             endCursor='f100' if len(files) > 100 else None)))

    def state(self, number):
        if number not in self.prs:
            raise RuntimeError('NOT_FOUND')
        p = self.prs[number]
        state = 'MERGED' if p['merged'] else 'OPEN' if p['open'] else 'CLOSED'
        state = self.stale_state.get(number, state)
        return dict(number=number, state=state, merged=p['merged'], baseRefName=p['base'],
                    mergedAt=z(p['merged_at']) if p['merged'] else None,
                    mergeCommit=dict(oid=p['merge_oid']) if p['merged'] else None)

    def __call__(self, repo, query, variables, root, budget):
        budget.request()
        self.calls.append(dict(variables))
        failure = self.fail(variables)
        if failure:
            raise failure
        if 'n0' in variables:
            return {f'p{i}': self.state(variables[f'n{i}']) for i in range(len(variables))}
        if 'm0' in variables:   # r8 node reads by number
            return {f'p{i}': self.node(variables[f'm{i}']) if variables[f'm{i}'] in self.prs else None
                    for i in range(len(variables))}
        if 'number' in variables:
            p, number = self.prs[variables['number']], variables['number']
            if self.on_file_read:
                self.on_file_read(number, variables['cursor'])
            start = int(variables['cursor'][1:]) if variables['cursor'] else 0
            part = p['files'][start:start + 100]
            more = start + 100 < len(p['files'])
            state = 'MERGED' if p['merged'] else 'OPEN' if p['open'] else 'CLOSED'
            return dict(pullRequest=dict(number=number, headRefOid=p['head'], baseRefName=self.file_base or p['base'],
                                         baseRefOid=p['base_oid'], state=state,
                                         files=dict(totalCount=len(p['files']),
                                                    nodes=[dict(path=f, changeType=c) for f, c in part],
                                                    pageInfo=dict(hasNextPage=more,
                                                                  endCursor=f'f{start + 100}' if more else None))))
        light = query == getattr(ledger, 'CATCHUP_QUERY', None)
        assert light or query == ledger.LIST_QUERY
        key = 'updated' if light or variables['field'] == 'UPDATED_AT' else 'created'
        desc = light or variables['dir'] == 'DESC'
        states = ('OPEN', 'MERGED') if light else ('OPEN',)
        order = sorted((n for n in self.prs if self.listed(n, states)),
                       key=lambda n: (self.prs[n][key].replace(microsecond=0), n), reverse=desc)
        if variables['cursor']:
            k, after = variables['cursor'].split('|')
            k, after = datetime.fromisoformat(k), int(after)
            order = [n for n in order if ((self.prs[n][key].replace(microsecond=0), n) < (k, after) if desc
                                          else (self.prs[n][key].replace(microsecond=0), n) > (k, after))]
        page = order[:variables['n']]
        cur = lambda n: f"{self.prs[n][key].replace(microsecond=0).isoformat()}|{n}"   # noqa: E731

        def shown(n):
            node = self.node(n)
            return {k: node[k] for k in ('number', 'updatedAt', 'state', 'baseRefName')} if light else node
        return dict(pullRequests=dict(edges=[dict(cursor=cur(n), node=shown(n)) for n in page],
                                      pageInfo=dict(hasNextPage=len(order) > len(page),
                                                    endCursor=cur(page[-1]) if page else None)))


class FakeStore:
    """039's client protocol only (state, begin, page, fail), 040's presence and from_sweep, the catch-up statement,
    recorded. events: the order of store writes (and, when given to FakeSite, of site posts)."""
    def __init__(self, events=None, **state):
        self.state = dict(generation=1, sweep=1, complete_sweep=0, cursor=None, scan_started=None,
                          last_created=None, through_at=None, failures=0, **state)
        self.pages, self.catchups, self.fails = [], [], []
        self.events = events if events is not None else []

    @staticmethod
    def payload(query):
        return json.loads(bytes.fromhex(re.search(r"decode\('([0-9a-f]+)'", query)[1]).decode())

    def __call__(self, query, **kwargs):
        if query == ledger.NEEDS_040:
            return 't'
        if 'l.from_sweep FROM' in query:   # r8 LEDGER_STATE
            return json.dumps(dict(self.state, from_sweep=1))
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
            self.events.append('complete' if page['complete'] else 'page')
            self.state.update(cursor=page['next_cursor'], generation=self.state['generation'] + 1)
            if page['complete']:
                self.state.update(scan_started=None, complete_sweep=self.state['sweep'], through_at=z(T0))
            return 'complete' if page['complete'] else 'page'
        if '$ledger$' in query:
            page = self.payload(query)
            self.catchups.append(page)
            self.events.append('catch-up')
            self.state['through_at'] = max(ingest.timestamp(self.state['through_at']),
                                           ingest.timestamp(page['through_at'])).isoformat()
            return ''
        if 'RETURNING g.pr' in query:   # r8 CLOSED_SQL
            return ''
        if 'pr_ingest_gone' in query and 'json_agg' in query:
            return '[]'
        if 'extract(epoch' in query:
            return '10'
        raise AssertionError(query[:80])


class FakeSite:
    """The site side of the r8 pr_ledger_put contract (docs/pr-ledger-put.md), in memory, with its reader.
    Raises what tools/pr_ledger.site_post raises for the site's 409 / 400."""
    def __init__(self, clock):
        self.clock, self.rows, self.through, self.posts = clock, {}, None, []
        self.seeded, self.gen, self.done_gen, self.next_part, self.gen_seed = False, 0, 0, 0, False
        self.gen_parts, self.gen_base, self.main_sha = 0, None, None
        self.after_post = None
        self.events = None
        self.legacy = False   # tests/test_pr_ledger_store.py, run against r7's sender: read r7's wire shape

    def answer(self, applied=0):
        return dict(ok=True, applied=applied, throughAt=ledger.iso_ms(self.through) if self.through else None,
                    seeded=self.seeded, gen=self.gen, doneGen=self.done_gen, mainSha=self.main_sha)

    def __call__(self, body):
        if self.legacy:   # r7: a probe without gen, no base_gen, the site's claim echoed on non-final chunks
            body = dict(probe=True) if 'gen' not in body else dict(
                body, base_gen=None if body['seed'] else self.done_gen,
                through_at=body['through_at'] if body['final'] else None)
        if self.events is not None:
            self.events.append('probe' if body.get('probe') else 'seed' if body.get('seed') else 'delta')
        if body.get('probe') is True:   # the probe: changes nothing
            if set(body) != {'probe'}:
                raise ledger.SiteRefused('400 probe with other fields')
            self.posts.append(body)
            return self.answer()
        if set(body) != {'gen', 'part', 'parts', 'seed', 'base_gen', 'final', 'through_at', 'rows'}:
            raise ledger.SiteRefused(f'400 fields {sorted(body)}')
        now = self.clock()
        gen, part, parts, seed, final = body['gen'], body['part'], body['parts'], body['seed'], body['final']
        base = body['base_gen']
        if not (type(gen) is int and 0 < gen < 2**53 and type(part) is int and type(parts) is int
                and type(seed) is bool and type(final) is bool and 0 <= part < parts
                and final == (part == parts - 1)
                and (base is None if seed else type(base) is int and base >= 0)):
            raise ledger.SiteRefused('400 bad chunk')
        if final:
            at = ingest.timestamp(body['through_at'])
            if at > now + timedelta(minutes=5):
                raise ledger.SiteRefused('400 through_at in the future')
        elif body['through_at'] is not None:
            raise ledger.SiteRefused('400 through_at on a non-final chunk')
        assert len(body['rows']) <= 2000 and len({r['path'] for r in body['rows']}) == len(body['rows'])
        assert len(json.dumps(body)) < 512_000
        for r in body['rows']:
            assert re.fullmatch(r"(proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean", r['path'])
            assert (r['filing_at'] is None) == (r['pr'] is None)
            assert r['filing_at'] is None or type(r['pr']) is int and r['pr'] > 0
        if part == 0:
            if gen <= self.gen:
                raise ledger.SiteConflict('409 stale_gen')
        elif (gen != self.gen or part != self.next_part or seed != self.gen_seed or parts != self.gen_parts
              or base != self.gen_base):
            raise ledger.SiteConflict('409 out_of_order')
        if not seed and not self.seeded:
            raise ledger.SiteConflict('409 seed_required')
        if not seed and base != self.done_gen:
            raise ledger.SiteConflict('409 base_gen')
        # one transaction: nothing above failed, apply
        if part == 0:
            self.gen, self.gen_seed, self.gen_parts, self.gen_base = gen, seed, parts, base
        self.next_part = part + 1
        for r in body['rows']:
            self.rows[r['path']] = dict(filing_at=r['filing_at'], pr=r['pr'], gen=gen)
        if final:
            if seed:
                self.seeded = True
            self.through = at if self.through is None else max(self.through, at)
            self.done_gen = gen
        self.posts.append(body)
        if self.after_post:
            self.after_post(self)
        return self.answer(len(body['rows']))

    def read(self, paths, received_at=None, now=None):
        """The accept reader: None (unknown) unless seeded, no generation in flight (gen == doneGen), through set,
        <= 60 min behind now and received_at <= through; else path -> filing | None."""
        now = now or self.clock()
        if (not self.seeded or self.gen != self.done_gen or self.through is None
                or (now - self.through).total_seconds() * 1000 > 60 * 60_000
                or received_at is not None and received_at > self.through):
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
        self.slept = []
        self.pager = ledger.Pager(sleep=self.slept.append)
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

    def catch_up(self, clock=None, **kw):
        return ledger.catch_up(self.root, 'o/r', ledger.LedgerBudget(), self.gh, self.store, self.pager, 'f' * 40,
                               clock=clock or (lambda: T0 + timedelta(minutes=1)), **kw)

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
        for field in ('files(first:100)', 'rateLimit', 'baseRefName'):
            self.assertIn(field, ledger.LIST_QUERY)

    def test_page_size_is_adaptive_resumes_by_cursor_and_retries_sleep_15_to_30_s(self):
        for n in range(1, 61):
            self.gh.add(n, T0 - timedelta(hours=10) + timedelta(minutes=n), [(f'proofs/p{n}.lean', 'ADDED')])
        fails = iter([RuntimeError('timeout'), subprocess.TimeoutExpired('gh', 30)])
        self.gh.fail = lambda v: next(fails, None) if 'n' in v else None
        self.assertEqual(self.page()[0], 'page')
        self.assertEqual([c['n'] for c in self.gh.calls], [25, 12, 6])   # halved twice, then read
        self.assertEqual(self.pager.n, 11)                                 # +5 after a good read
        self.assertEqual(len(self.slept), 2)                               # finding 7: a pause before each retry
        self.assertTrue(all(15 <= s <= 30 for s in self.slept), self.slept)
        self.assertEqual(len(self.store.pages[0]['prs']), 6)
        while self.page()[0] != 'complete':
            pass
        listed = [p['pr'] for page in self.store.pages for p in page['prs']]
        self.assertEqual(listed, list(range(1, 61)))
        self.assertLessEqual(max(c['n'] for c in self.gh.calls if 'n' in c), ledger.PAGE_MAX)

    def test_a_read_failing_three_times_is_not_counted_and_never_moves_the_cursor(self):
        # finding 7: no pr_ingest_fail (039 would go lenient at 3 and reset the sweep's cursor at 6)
        self.gh.add(1, T0 - timedelta(hours=1), [('proofs/a.lean', 'ADDED')])
        self.gh.fail = lambda v: RuntimeError('502')
        self.store.state.update(cursor='c', scan_started=z(T0))
        for _ in range(8):
            with self.assertRaises(RuntimeError):
                self.page()
        self.assertEqual(self.store.fails, [])
        self.assertEqual(self.store.pages, [])
        self.assertEqual(self.store.state['cursor'], 'c')

    def test_overflow_files_are_read_up_to_githubs_cap(self):
        self.gh.add(1, T0 - timedelta(hours=1), [(f'proofs/x{i}.lean', 'ADDED') for i in range(250)])
        self.page()
        self.assertEqual(len(self.store.pages[0]['prs'][0]['files']), 250)
        self.gh.prs[1]['files'] = [(f'proofs/x{i}.lean', 'ADDED') for i in range(3001)]
        self.store = FakeStore()
        self.page()
        self.assertEqual(self.store.pages[0]['prs'][0]['reason'], 'too-many-files')   # hidden: the sender refuses

    def test_unreadable_files_never_go_lenient(self):
        # finding 7: even with 039's failure count at its lenient level, an unreadable PR fails the page (retried);
        # it is never recorded with a reason from a read error, and never as a PR without those paths
        self.gh.add(1, T0 - timedelta(hours=1), [(f'proofs/x{i}.lean', 'ADDED') for i in range(150)])
        self.gh.fail = lambda v: RuntimeError('boom') if 'number' in v else None
        self.store.state['failures'] = 10
        with self.assertRaises(RuntimeError):
            self.page()
        self.assertEqual((self.store.pages, self.store.fails), ([], []))

    def test_base_change_between_file_pages_is_never_recorded(self):
        # finding 6: the overflow page belongs to a PR retargeted after the listing: not one list
        self.gh.add(1, T0 - timedelta(hours=1), [(f'proofs/x{i}.lean', 'ADDED') for i in range(150)])
        self.gh.file_base = 'release'
        with self.assertRaises(RuntimeError):
            self.page()
        self.assertEqual(self.store.pages, [])
        self.store.state.update(complete_sweep=1, through_at=z(T0 - timedelta(minutes=30)), scan_started=None)
        self.gh.prs[1]['updated'] = T0 - timedelta(minutes=1)
        with self.assertRaises(RuntimeError):   # the catch-up writes nothing either: watermark kept
            self.catch_up()
        self.assertEqual(self.store.catchups, [])
        with self.assertRaises(ingest.Excluded) as caught:   # the file reader itself, head kept, base moved
            ingest.all_files('o/r', self.gh.node(1), self.root, ledger.LedgerBudget(), self.gh)
        self.assertEqual(caught.exception.reason, 'changed-while-read')
        self.gh.file_base = None
        self.assertEqual(len(ingest.all_files('o/r', self.gh.node(1), self.root, ledger.LedgerBudget(), self.gh)), 150)

    def test_listing_answer_for_another_base_is_refused(self):
        self.gh.add(1, T0 - timedelta(hours=1), [('proofs/a.lean', 'ADDED')])
        node = self.gh.node(1)
        node['baseRefName'] = 'dev'
        with self.assertRaises(ValueError):
            ledger.checked_node(dict(cursor='x', node=node))

    def test_catch_up_settles_on_a_single_request_and_raises_the_watermark(self):
        floor = T0 - timedelta(minutes=30)
        self.store.state.update(complete_sweep=1, through_at=z(floor))
        self.gh.add(1, T0 - timedelta(hours=5), [('proofs/old.lean', 'ADDED')])                    # untouched
        self.gh.add(2, T0 - timedelta(hours=5), [('proofs/re.lean', 'ADDED')], updated=T0 - timedelta(minutes=9))
        self.gh.add(3, T0 - timedelta(minutes=10), [('proofs/new.lean', 'ADDED')])
        now = T0 + timedelta(minutes=1)
        got = self.catch_up(clock=lambda: now)
        self.assertEqual(sorted(got[1]), [2, 3])
        self.assertEqual(got[0], now - timedelta(seconds=ledger.MARGIN))
        self.assertEqual(self.store.catchups[-1]['through_at'], ledger.iso_ms(got[0]))
        listings = [c for c in self.gh.calls if 'cursor' in c and 'number' not in c]
        self.assertTrue(listings and all('field' not in c for c in listings))   # CATCHUP_QUERY: UPDATED_AT DESC
        self.assertIn('orderBy:{field:UPDATED_AT,direction:DESC}', ledger.CATCHUP_QUERY)
        self.assertIn('states:[OPEN,MERGED]', ledger.CATCHUP_QUERY)

    def test_catch_up_keeps_prs_updated_in_the_watermarks_own_second_and_within_the_margin(self):
        # finding 5: updatedAt is whole seconds. The watermark is 12:00:00.700; a push at 12:00:00.900 reads
        # updatedAt 12:00:00 (<= the watermark): r6 skipped it. A PR updated 119 s before it is kept too (margin);
        # one 121 s before it is not needed (the store had it).
        floor = T0 + timedelta(milliseconds=700)
        self.store.state.update(complete_sweep=1, through_at=floor.isoformat())
        self.gh.add(1, T0 - timedelta(hours=5), [('proofs/same.lean', 'ADDED')],
                    updated=T0 + timedelta(milliseconds=900))
        self.gh.add(2, T0 - timedelta(hours=5), [('proofs/m.lean', 'ADDED')], updated=floor - timedelta(seconds=119))
        self.gh.add(3, T0 - timedelta(hours=5), [('proofs/o.lean', 'ADDED')], updated=floor - timedelta(seconds=122))
        self.assertGreaterEqual(ledger.MARGIN, 120)
        got = self.catch_up(clock=lambda: T0 + timedelta(minutes=4))
        self.assertEqual(sorted(got[1]), [1, 2])

    def test_catch_up_repeats_passes_for_prs_that_moved_up_and_reads_each_once(self):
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
        got = self.catch_up(clock=lambda: clock[0])
        self.assertIn(1, got[1])
        self.assertEqual(got[1], list(range(1, 31)))   # deduplicated: each PR once
        written = [p['pr'] for c in self.store.catchups for p in c['prs']]
        self.assertEqual(written, list(range(1, 31)))

    def test_catch_up_proves_nothing_without_a_complete_sweep_or_settling(self):
        self.assertIsNone(self.catch_up())
        self.store.state.update(complete_sweep=1, through_at=z(T0 - timedelta(hours=1)))
        for n in range(1, 40):
            self.gh.add(n, T0 - timedelta(hours=2), [], updated=T0 - timedelta(minutes=5))
        self.assertIsNone(self.catch_up(requests=1))
        self.assertEqual(self.store.catchups, [])

    def test_sweep_margin_matches_the_catch_up(self):
        # finding 5: 040's sweep tail is the catch-up's MARGIN (039 used 5 s)
        sql = (ROOT / 'supabase/pending-review/040_pr_ledger_holds.sql').read_text()
        self.assertIn(f"date_trunc('second', s.scan_started) - interval '{ledger.MARGIN} seconds'", sql)
        self.assertNotIn("interval '5 seconds'", sql)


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

    def test_points_reserve_stops_listing_and_keeps_the_reset_time(self):
        out = json.dumps(dict(data=dict(rateLimit=dict(remaining=12, cost=1, resetAt='2026-12-18T13:00:00Z'),
                                        repository=dict(nameWithOwner='o/r'))))
        budget = ledger.LedgerBudget()
        with self.gh_answer(stdout=out, code=0):
            ingest.graphql('o/r', ledger.LIST_QUERY, {}, self.root, budget)
        self.assertEqual((budget.points, budget.reset_at), (12, '2026-12-18T13:00:00Z'))
        with self.assertRaises(ingest.OverBudget):
            budget.request()

    def test_run_stops_on_429_and_makes_no_further_read(self):
        gh = FakeGitHub()
        gh.add(1, T0 - timedelta(hours=1), [('proofs/a.lean', 'ADDED')])
        gh.fail = lambda v: ingest.note_github(self.root, 'HTTP 429')
        store = FakeStore()
        answers = ledger.run(self.root, 'o/r', 5, 'f' * 40, read=gh, db=store, sleep=no_sleep)
        self.assertEqual(answers, ['catch-up-none', 'throttled'])
        self.assertEqual(len(gh.calls), 1)
        self.assertEqual(store.fails, [])   # a throttle is not a failure of the cursor
        self.assertEqual(ledger.exit_code(answers), 3)

    def test_over_budget_exits_4_with_the_reset_time_for_the_workflow(self):
        # finding 7: r6 exited 0 here, and the workflow re-dispatched at once (a tight loop)
        gh = FakeGitHub()
        gh.add(1, T0 - timedelta(hours=1), [('proofs/a.lean', 'ADDED')])
        budget = ledger.LedgerBudget()
        budget.points, budget.reset_at = 10, '2026-12-18T13:00:00Z'
        answers = ledger.run(self.root, 'o/r', 5, 'f' * 40, read=gh, db=FakeStore(), sleep=no_sleep, budget=budget)
        self.assertIn('budget', answers)
        self.assertEqual(ledger.exit_code(answers), 4)
        self.assertEqual((self.root / ledger.RESET_FILE).read_text().strip(), '2026-12-18T13:00:00Z')
        self.assertEqual(gh.calls, [])

    def test_five_failed_cycles_exit_5_after_15_to_30_s_pauses_and_count_nothing(self):
        gh = FakeGitHub(fail=lambda v: RuntimeError('502'))
        gh.add(1, T0 - timedelta(hours=1), [('proofs/a.lean', 'ADDED')])
        store, slept = FakeStore(), []
        answers = ledger.run(self.root, 'o/r', 50, 'f' * 40, read=gh, db=store, sleep=slept.append)
        self.assertEqual(answers.count('failed'), 5)
        self.assertEqual(answers[-1], 'read-errors')
        self.assertEqual(ledger.exit_code(answers), 5)
        self.assertTrue(slept and all(15 <= s <= 30 for s in slept), slept)
        self.assertEqual(store.fails, [])

    def test_exit_codes_of_main(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / 'base/.github').mkdir(parents=True)
            (root / 'base/.github/pr-ingest').write_text('shadow\n')
            for answers, code in ((['put'], 0), (['failed', 'put'], 0), (['throttled'], 3), (['budget', 'put'], 4),
                                  (['read-errors'], 5), (['no-040'], 6)):
                with patch.object(ledger, 'run', return_value=answers), \
                        patch.object(sys, 'argv', ['x', str(root), 'o/r', '--main', 'a' * 40]):
                    self.assertEqual(ledger.main(), code, answers)

    def test_run_refuses_without_040(self):
        store = FakeStore()
        db = lambda q, **k: 'f' if q == ledger.NEEDS_040 else store(q, **k)   # noqa: E731
        self.assertEqual(ledger.run(self.root, 'o/r', 5, 'f' * 40, read=FakeGitHub(), db=db, sleep=no_sleep),
                         ['no-040'])


class SenderTest(unittest.TestCase):
    def setUp(self):
        self.now = T0
        self.site = FakeSite(lambda: self.now)
        self.view = (T0 - timedelta(minutes=5), 1, [])
        self.rows = []
        self.asked = []
        p1 = patch.object(ledger, 'store_view', side_effect=lambda db, now=None: self.view)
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

    def test_first_put_is_a_seed_later_ones_only_dirty_and_through_never_decreases(self):
        self.rows = [row('proofs/a.lean', T0 - timedelta(hours=1), 5), row('proofs/b.lean')]
        self.assertEqual(self.sender.send(None), 'put')
        self.assertEqual(self.asked, [None])                  # every path
        self.assertEqual(self.site.posts[0], dict(probe=True))   # the probe (r8: explicit, nothing else)
        self.assertTrue(self.site.posts[1]['seed'] and self.site.posts[1]['final'])
        self.assertEqual(self.site.read(['proofs/a.lean', 'proofs/b.lean', 'proofs/c.lean']),
                         {'proofs/a.lean': '2026-12-18T11:00:00.000Z', 'proofs/b.lean': None, 'proofs/c.lean': None})
        self.assertEqual(self.sender.send(None), 'not-newer')   # nothing dirty, nothing newer: nothing put
        self.sender.dirty.add(7)
        self.assertEqual(self.sender.send(None), 'put')        # dirty rows go out even under the same claim
        self.assertEqual(self.asked[-1], {7})
        self.assertFalse(self.site.posts[-1]['seed'])
        self.view = (T0 - timedelta(minutes=1), 1, [])
        self.assertEqual(self.sender.send(None), 'put')
        self.assertEqual(self.sender.dirty, set())
        throughs = [ingest.timestamp(p['through_at']) for p in self.site.posts[1:]]
        self.assertEqual(throughs, sorted(throughs))
        self.assertTrue(all(t <= self.now + timedelta(minutes=5) for t in throughs))
        gens = [p['gen'] for p in self.site.posts[1:]]
        self.assertEqual(gens, sorted(set(gens)))              # one strictly increasing gen per put
        self.view = (T0, 1, [])
        self.sender.send(None, full=True)
        self.assertEqual(self.asked[-1], None)                # after a complete sweep: every path again
        self.assertTrue(self.site.posts[-1]['seed'])

    def test_staleness_rule_and_a_store_behind_the_site(self):
        self.rows = [row('proofs/a.lean', T0 - timedelta(hours=3), 5)]
        self.view = (T0 - timedelta(minutes=59), 1, [])
        self.sender.send(None)
        self.assertIsNotNone(self.site.read(['proofs/a.lean']))
        self.assertIsNone(self.site.read(['proofs/a.lean'], now=T0 + timedelta(minutes=2)))   # > 60 min: unknown
        self.now = T0 + timedelta(minutes=10)
        self.view = (T0 - timedelta(minutes=90), 1, [])
        posts = len(self.site.posts)
        self.sender.dirty.add(5)
        self.assertEqual(self.sender.send(None, full=True), 'behind-site')   # rows of an older store: never sent
        self.assertEqual(len(self.site.posts), posts)
        stale = FakeSite(lambda: self.now)
        s2 = ledger.Sender(stale, clock=lambda: self.now)
        s2.send(None)                                            # a stale watermark is put but reads unknown
        self.assertIsNone(stale.read(['proofs/a.lean']))
        self.view = (T0 + timedelta(minutes=30), 1, [])          # r8: one ahead of now is capped at now - MARGIN
        s2.send(None)
        self.assertLessEqual(stale.through, self.now - timedelta(seconds=ledger.MARGIN))

    def test_receipt_after_the_claim_reads_unknown(self):
        self.rows = [row('proofs/a.lean')]
        self.sender.send(None)
        claim = self.site.through
        self.assertEqual(self.site.read(['proofs/a.lean'], received_at=claim), {'proofs/a.lean': None})
        self.assertIsNone(self.site.read(['proofs/a.lean'], received_at=claim + timedelta(milliseconds=1)))

    def test_refresh_over_2000_rows_moves_through_only_on_its_final_chunk(self):
        # finding 1. The site holds a stale claim (61 min: unknown). A refresh brings 4,500 paths, among them 2,500
        # pushed to old PRs after that claim (filed at the PR's creation, long before it). r6 sent chunk 0 at the
        # site's claim + 1 ms and later chunks after it: here, after every request the site must either read unknown
        # or hold a row (filed no later) for every path that existed at or before its through_at.
        old_claim = T0 - timedelta(minutes=61)
        truth = {}   # path -> (filing = PR createdAt, when the path joined the PR)
        for i in range(2000):
            truth[f'proofs/o{i}.lean'] = (T0 - timedelta(days=1, seconds=i), T0 - timedelta(days=1, seconds=i))
        for i in range(2500):
            truth[f'proofs/n{i}.lean'] = (T0 - timedelta(days=2), old_claim + timedelta(seconds=1 + i % 50))
        checks = []

        def invariant(site):
            for received in (site.through, old_claim, old_claim + timedelta(minutes=30)):
                got = site.read(list(truth), received_at=received)
                if got is None:
                    checks.append('unknown')
                    continue
                for p, (filed, joined) in truth.items():
                    if joined <= site.through:
                        self.assertIsNotNone(got[p], f'{p} read as no open PR at {site.through}')
                        self.assertLessEqual(ingest.timestamp(got[p]), filed)
                checks.append(site.through)
        self.view = (old_claim, 1, [])
        self.rows = [row(p, f, 1) for p, (f, j) in truth.items() if j <= old_claim]
        self.now = old_claim + timedelta(minutes=1)
        self.assertEqual(self.sender.send(None), 'put')          # the seed at the old claim
        self.site.after_post = invariant
        self.now = T0
        self.view = (T0 - timedelta(minutes=2), 1, [])
        self.rows = [row(p, f, 1) for p, (f, j) in truth.items()] + [row(f'proofs/c{i}.lean') for i in range(100)]
        before = len(self.site.posts)
        self.assertEqual(self.sender.send(None, full=True), 'put')
        refresh = self.site.posts[before:]
        self.assertEqual(len(refresh), 3)
        self.assertEqual([p['final'] for p in refresh], [False, False, True])
        self.assertEqual({p['through_at'] for p in refresh[:-1]}, {None})   # r8: a non-final chunk claims nothing
        self.assertEqual(checks[:6], ['unknown'] * 6)   # still stale (unknown) until the final chunk lands
        self.assertEqual(self.site.through, T0 - timedelta(minutes=2))
        for p, (f, _) in truth.items():
            self.assertEqual(self.site.read([p])[p], ledger.iso_ms(f))

    def test_a_fresh_site_reads_unknown_until_the_seeds_final_chunk(self):
        self.rows = [row(f'proofs/s{i}.lean', T0 - timedelta(hours=1), 3) for i in range(4500)]
        seen = []
        self.site.after_post = lambda site: seen.append(site.read(['proofs/s0.lean']))
        self.assertEqual(self.sender.send(None), 'put')
        self.assertEqual(seen[:-1], [None, None])
        self.assertIsNotNone(seen[-1])

    def test_lost_answers_force_a_seed_and_old_chunks_cannot_land_late(self):
        # finding 2 (site side): a chunk whose answer is lost may have landed; the next put is a new seed
        self.rows = [row(f'proofs/s{i}.lean', T0 - timedelta(hours=1), 3) for i in range(4500)]
        self.sender.send(None)
        self.assertTrue(self.sender.full_sent)
        real, calls, late = self.site.__call__, [], []

        def lossy(body):
            calls.append(body)
            got = real(body)
            if len(calls) == 2:
                late.append(body)
                raise ledger.SiteBusy('timeout after the site applied it')
            return got
        self.sender.post = lossy
        self.sender.dirty.add(3)
        self.view = (T0 - timedelta(minutes=1), 1, [])
        self.assertEqual(self.sender.send(None), 'busy')
        self.assertFalse(self.sender.full_sent)
        self.sender.post = real
        self.assertEqual(self.sender.send(None), 'put')
        self.assertIsNone(self.asked[-1])                       # a seed, not the dirty set
        with self.assertRaises(ledger.SiteConflict):            # the old generation can no longer land
            real(dict(late[0], part=0))
        self.sender.dirty.add(3)

    def test_conflict_reprobes_and_reseeds(self):
        self.rows = [row('proofs/a.lean', T0 - timedelta(hours=1), 5)]
        self.sender.send(None)
        self.site.seeded = False                                 # the site lost its seed (a reset)
        self.sender.dirty.add(5)
        self.view = (T0 - timedelta(minutes=1), 1, [])
        self.assertEqual(self.sender.send(None), 'conflict')     # its delta is refused: 409 seed_required
        self.assertEqual(self.sender.send(None), 'put')
        self.assertTrue(self.site.posts[-1]['seed'] and self.site.seeded)

    def test_old_site_without_seeded_answer_never_gets_a_delta(self):
        self.rows = [row('proofs/a.lean', T0 - timedelta(hours=1), 5)]
        posts = []
        self.sender.post = lambda body: (posts.append(body), dict(ok=True, applied=len(body.get('rows', [])),
                                                                   throughAt=body.get('through_at')))[1]
        self.assertEqual(self.sender.send(None), 'not-seeded')
        self.sender.dirty.add(5)
        self.view = (T0 - timedelta(minutes=1), 1, [])
        self.sender.send(None)
        self.assertTrue(posts[-1]['seed'])

    def test_parts_respect_the_row_and_byte_caps(self):
        rows = [row(f'proofs/m{i}.lean', T0, 1) for i in range(4001)]
        self.assertEqual([len(p) for p in ledger.parts_of(rows)], [2000, 2000, 1])
        self.assertEqual(ledger.parts_of([]), [[]])
        long = [row('proofs/' + 'x' * 180 + f'{i}.lean', T0, 1) for i in range(2000)]
        self.assertTrue(all(len(json.dumps([ledger.wire(r) for r in p])) <= ledger.BODY_MAX
                            for p in ledger.parts_of(long)))

    def test_site_answers(self):
        self.rows = [row('proofs/a.lean', T0 - timedelta(hours=1), 5)]

        def answer(error):
            def post(body):
                raise error
            return post
        for error, expect, stops in ((ledger.SiteOff('404'), 'site-off', True),
                                     (ledger.SiteRefused('401'), 'refused', True),
                                     (ledger.SiteConflict('409'), 'conflict', False),
                                     (ledger.SiteBusy('503'), 'busy', False)):
            s = ledger.Sender(answer(error), clock=lambda: self.now)
            self.assertEqual(s.send(None), expect)
            self.assertEqual(bool(s.stopped), stops)
            self.assertFalse(s.full_sent)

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
                return json.dumps(dict(ok=True, applied=1, throughAt=None, seeded=False, gen=0)).encode()

        def urlopen(req, timeout):
            sent.update(url=req.full_url, body=json.loads(req.data), method=req.get_method())
            return Answer(req.data)
        body = dict(gen=5, part=0, parts=1, seed=True, final=True, through_at='2026-12-18T12:00:00.000Z', rows=[])
        with patch.object(ledger.urllib.request, 'urlopen', side_effect=urlopen):
            got = ledger.site_post(body, site='https://site.test', token=lambda: 'jwt')
        self.assertEqual(got['applied'], 1)
        self.assertEqual(sent['url'], 'https://site.test/api/queue')
        self.assertEqual(sent['method'], 'POST')
        self.assertEqual(sent['body'], dict(body, action='pr_ledger_put', oidc='jwt'))
        with patch.dict(os.environ, ACTIONS_ID_TOKEN_REQUEST_URL='https://tok.test/x?a=1',
                        ACTIONS_ID_TOKEN_REQUEST_TOKEN='b'), \
                patch.object(ledger.urllib.request, 'urlopen') as uo:
            uo.return_value.__enter__.return_value = __import__('io').BytesIO(b'{"value": "jwt"}')
            self.assertEqual(ledger.oidc_token(), 'jwt')
            self.assertTrue(uo.call_args[0][0].full_url.endswith('&audience=lefttosolve.com'))
        for code, error in ((404, ledger.SiteOff), (401, ledger.SiteRefused), (400, ledger.SiteRefused),
                            (409, ledger.SiteConflict), (429, ledger.SiteBusy), (503, ledger.SiteBusy)):
            boom = ledger.urllib.error.HTTPError('u', code, 'x', {}, None)
            with patch.object(ledger.urllib.request, 'urlopen', side_effect=boom), self.assertRaises(error):
                ledger.site_post(dict(through_at='x', rows=[]), site='https://s', token=lambda: 'jwt')


class UncertainWriteTest(unittest.TestCase):
    """finding 2: a store write whose answer is lost (committed, then the call raised) forces the next put to be a
    seed; r6 put the new watermark with an empty dirty set."""
    def test_catch_up_that_raises_after_its_commit_forces_a_seed(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            site = FakeSite(lambda: T0)
            view = [(T0 - timedelta(minutes=10), 1, [])]
            asked = []
            sender = ledger.Sender(site, clock=lambda: T0)
            steps = iter([('ok', T0 - timedelta(minutes=8), [1]), ('ok', T0 - timedelta(minutes=6), [2]),
                          ('lost', T0 - timedelta(minutes=4), [3]), ('throttled', None, None)])

            def catch_up(*a, **k):
                kind, through, prs = next(steps)
                if kind == 'throttled':
                    raise ingest.Throttled('stop')
                view[0] = (through, 1, [])   # the write committed: rows and watermark are in the store
                if kind == 'lost':
                    raise RuntimeError('server closed the connection after COMMIT')
                return through, prs
            ticks = iter(range(0, 10**6, 10))
            with patch.object(ledger, 'catch_up', side_effect=catch_up), \
                    patch.object(ledger, 'confirm_gone', return_value=[]), \
                    patch.object(ledger, 'CATCHUP_EVERY', 0), \
                    patch.object(ledger, 'store_view', side_effect=lambda db, now=None: view[0]), \
                    patch.object(ledger, 'ledger_rows', side_effect=lambda db, prs=None: (
                        asked.append(prs), [row('proofs/a.lean', T0 - timedelta(hours=1), 1)])[1]):
                answers = ledger.run(root, 'o/r', 50, 'f' * 40, read=FakeGitHub(), db=FakeStore(), sender=sender,
                                     monotonic=lambda: next(ticks), sleep=no_sleep)
            self.assertEqual(answers, ['catch-up', 'put', 'catch-up', 'put', 'failed', 'put', 'throttled', 'put'])
            # the put after the lost answer is a seed (r6: a delta of nothing under the new watermark); so is the
            # one after the throttle (any exception out of a store-writing step counts as uncertain)
            self.assertEqual(asked, [None, {2}, None, None])
            self.assertEqual(site.through, T0 - timedelta(minutes=4))

    def test_guarded_marks_uncertain_on_any_exception(self):
        sender = ledger.Sender(lambda b: None)
        sender.full_sent = True
        for error in (RuntimeError('x'), ingest.OverBudget('x'), ingest.Throttled('x'), KeyboardInterrupt()):
            sender.full_sent = True
            with self.assertRaises(type(error)):
                ledger.guarded(sender, 'test', lambda: (_ for _ in ()).throw(error))
            self.assertFalse(sender.full_sent)


class LooseSite:
    """Takes any put, r7's shape or r8's, and answers a consistent state: the sender-side P1 tests use it so that
    they fail on r7 for the reason they test, not for r7's older wire shape."""
    def __init__(self):
        self.posts, self.through, self.gen, self.done, self.main_sha, self.events = [], None, 0, 0, None, None

    def __call__(self, body):
        self.posts.append(body)
        if self.events is not None:
            self.events.append('seed' if body.get('seed') else 'delta' if 'gen' in body else 'probe')
        if 'gen' in body:
            self.gen = max(self.gen, body['gen'])
            if body.get('final'):
                at = ingest.timestamp(body['through_at'])
                self.through, self.done = at if self.through is None else max(self.through, at), body['gen']
        return dict(ok=True, applied=len(body.get('rows', [])), seeded=self.through is not None, gen=self.gen,
                    throughAt=ledger.iso_ms(self.through) if self.through else None, doneGen=self.done,
                    mainSha=self.main_sha)


class R7ReviewTest(unittest.TestCase):
    """pr-ingest r8: the reconciled review of r7 (PR-INGEST-R7-REVIEW.md). The P1 tests here fail on r7's
    tools/pr_ledger.py and pass on r8's (the store-side P1s are in tests/test_pr_ledger_store.py)."""
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        (self.root / 'base/.github').mkdir(parents=True)
        self.gh = FakeGitHub()
        self.store = FakeStore()
        self.pager = ledger.Pager(sleep=no_sleep)

    def catch_up(self, clock, pager=None):
        return ledger.catch_up(self.root, 'o/r', ledger.LedgerBudget(), self.gh, self.store, pager or self.pager,
                               'f' * 40, clock=clock)

    def test_p1_2_catch_up_bound_is_floored_to_the_whole_second(self):
        # The watermark is 12:00:00.700, so bound - MARGIN is 11:58:00.700. A push at 11:58:00.900 (after that
        # bound) reads updatedAt 11:58:00 (whole second, truncated): r7 compared it with the unfloored bound and
        # dropped it.
        floor = T0 + timedelta(milliseconds=700)
        self.store.state.update(complete_sweep=1, through_at=floor.isoformat())
        pushed = floor - timedelta(seconds=ledger.MARGIN) + timedelta(milliseconds=200)
        self.gh.add(1, T0 - timedelta(hours=5), [('proofs/x.lean', 'ADDED')], updated=pushed)
        self.assertEqual(z(pushed), z(floor - timedelta(seconds=ledger.MARGIN, milliseconds=700)))
        got = self.catch_up(lambda: T0 + timedelta(minutes=4))
        self.assertIn(1, got[1])

    def test_p1_5_a_base_commit_moving_between_file_pages_rereads_the_list(self):
        # 150 files; between the listing (page 1) and the overflow page, main moves: a000 lands on main, so the
        # PR's list (and its cursors) shift by one. r7 pinned head and base NAME only: it took page 2 of the moved
        # list (a101...) after page 1 of the old one (...a099) and never recorded a100.
        files = [(f'proofs/a{i:03d}.lean', 'ADDED') for i in range(150)]
        moved = files[1:] + [('proofs/zzz.lean', 'ADDED')]   # same count: no totalCount mismatch to catch it
        self.gh.add(1, T0 - timedelta(hours=1), files)

        def move(number, cursor):
            if cursor == 'f100' and self.gh.prs[1]['base_oid'] == 'b' * 40:
                self.gh.prs[1].update(base_oid='c' * 40, files=moved)
        self.gh.on_file_read = move
        self.assertEqual(ledger.sweep_page(self.root, 'o/r', ledger.LedgerBudget(), self.gh, self.store, self.pager,
                                           'f' * 40)[0], 'complete')
        recorded = {f['path'] for f in self.store.pages[0]['prs'][0]['files']}
        self.assertIn('proofs/a100.lean', recorded)
        self.assertEqual(recorded, {p for p, _ in moved})
        self.assertIn('baseRefOid', ledger.LIST_QUERY)
        self.assertIn('baseRefOid', ingest.FILE_QUERY)

    def test_p1_7_the_seed_after_a_complete_sweep_waits_for_a_catch_up(self):
        # r7 put the seed at once after the sweep's last page; what moved during the sweep waited for the next
        # catch-up. r8: catch-up (and the vanished-PR readings), then the seed.
        events = []
        self.gh.add(1, T0 - timedelta(hours=1), [('proofs/a.lean', 'ADDED')])
        store = FakeStore(events)
        now = T0 + timedelta(minutes=5)
        site = LooseSite()
        site.events = events
        sender = ledger.Sender(site, clock=lambda: now)
        ticks = iter(range(0, 10**6, 7))
        view = lambda db, now=None: (ingest.timestamp(store.state['through_at']) if store.state['through_at']   # noqa
                                     else None, store.state['complete_sweep'], [])
        with patch.object(ledger, 'store_view', side_effect=view), \
                patch.object(ledger, 'ledger_rows', side_effect=lambda db, prs=None: [
                    row('proofs/a.lean', T0 - timedelta(hours=1), 1)]):
            ledger.run(self.root, 'o/r', 1, 'f' * 40, read=self.gh, db=store, sender=sender, clock=lambda: now,
                       monotonic=lambda: next(ticks), sleep=no_sleep)
        first = events.index('complete')
        self.assertIn('seed', events[first:])
        self.assertIn('catch-up', events[first:events.index('seed', first)], events)

    def test_p1_8_the_claim_is_capped_at_now_minus_margin(self):
        # the sweep's tail comes from PostgreSQL's clock (scan_started): 3 min ahead of the runner's here
        site = LooseSite()
        sender = ledger.Sender(site, clock=lambda: T0)
        with patch.object(ledger, 'store_view', side_effect=lambda db, now=None: (T0 + timedelta(minutes=3), 1, [])), \
                patch.object(ledger, 'ledger_rows', side_effect=lambda db, prs=None: [row('proofs/a.lean')]):
            self.assertEqual(sender.send(None), 'put')
        self.assertLessEqual(site.through, T0 - timedelta(seconds=ledger.MARGIN))

    def test_p1_4_an_answer_without_mainsha_clears_the_old_one(self):
        site = LooseSite()
        sender = ledger.Sender(site, clock=lambda: T0)
        view = [(T0 - timedelta(minutes=5), 1, [])]
        with patch.object(ledger, 'store_view', side_effect=lambda db, now=None: view[0]), \
                patch.object(ledger, 'ledger_rows', side_effect=lambda db, prs=None: [row('proofs/a.lean')]):
            site.main_sha = 'd' * 40
            sender.send(None)
            self.assertEqual(sender.site_main, 'd' * 40)
            site.main_sha = None   # e.g. the site's main_state was reset or restored
            view[0] = (T0 - timedelta(minutes=4), 1, [])
            self.assertEqual(sender.send(None), 'put')
            self.assertIsNone(sender.site_main)

    # --- contract gaps ---------------------------------------------------------------------------------------------
    def sender_with(self, rows, view):
        site = FakeSite(lambda: T0)
        sender = ledger.Sender(site, clock=lambda: T0)
        for p in (patch.object(ledger, 'store_view', side_effect=lambda db, now=None: view[0]),
                  patch.object(ledger, 'ledger_rows', side_effect=lambda db, prs=None: list(rows[0]))):
            p.start()
            self.addCleanup(p.stop)
        return site, sender

    def test_contract_delta_is_bound_to_a_completed_base_gen(self):
        rows, view = [[row('proofs/a.lean', T0 - timedelta(hours=1), 5)]], [(T0 - timedelta(minutes=5), 1, [])]
        site, sender = self.sender_with(rows, view)
        self.assertEqual(sender.send(None), 'put')
        seed = site.posts[-1]
        self.assertEqual((seed['seed'], seed['base_gen']), (True, None))
        sender.dirty.add(5)
        self.assertEqual(sender.send(None), 'put')
        self.assertEqual((site.posts[-1]['seed'], site.posts[-1]['base_gen']), (False, seed['gen']))
        site.gen += 1        # the site completed a generation the sender did not see: the delta's base is stale
        site.done_gen = site.gen
        sender.dirty.add(5)
        self.assertEqual(sender.send(None), 'conflict')   # 409 base_gen
        self.assertEqual(sender.send(None), 'put')
        self.assertTrue(site.posts[-1]['seed'])

    def test_contract_an_unfinished_generation_reads_unknown_and_parts_are_immutable(self):
        rows = [[row('proofs/a.lean', T0 - timedelta(hours=1), 5)]]
        view = [(T0 - timedelta(minutes=5), 1, [])]
        site, sender = self.sender_with(rows, view)
        sender.send(None)
        self.assertIsNotNone(site.read(['proofs/a.lean']))
        rows[0] = [row(f'proofs/s{i}.lean', T0 - timedelta(hours=1), 3) for i in range(4500)]
        view[0] = (T0 - timedelta(minutes=4), 1, [])
        seen = []
        site.after_post = lambda s: seen.append(s.read(['proofs/a.lean']))
        self.assertEqual(sender.send(None, full=True), 'put')
        self.assertEqual(seen[:2], [None, None])   # seeded and fresh, but a generation is in flight: unknown
        self.assertIsNotNone(seen[-1])
        gen = [p for p in site.posts if p.get('gen') == site.gen]
        self.assertEqual({p['parts'] for p in gen}, {3})
        self.assertEqual([p['through_at'] is None for p in gen], [True, True, False])
        with self.assertRaises(ledger.SiteConflict):   # a later chunk may not change parts
            site(dict(gen[0], gen=site.gen + 1, part=0, parts=2, final=False))
            site(dict(gen[1], gen=site.gen, part=1, parts=3, final=False))

    def test_contract_probe_shape_and_answers_off_the_contract(self):
        rows, view = [[row('proofs/a.lean')]], [(T0 - timedelta(minutes=5), 1, [])]
        site, sender = self.sender_with(rows, view)
        sender.send(None)
        self.assertEqual(site.posts[0], dict(probe=True))
        for bad in (dict(seeded='yes'), dict(gen=-1), dict(doneGen=5, gen=2), dict(throughAt='yesterday'),
                    dict(applied='1')):
            s = ledger.Sender(lambda body, bad=bad: dict(site.answer(), **bad), clock=lambda: T0)
            self.assertEqual(s.send(None), 'busy', bad)
        old = ledger.Sender(lambda body: dict(ok=True, applied=len(body.get('rows', [])), throughAt=None),
                            clock=lambda: T0)
        self.assertEqual(old.send(None), 'not-seeded')   # an older receiver: seeds only, ALERT

    # --- smaller items ---------------------------------------------------------------------------------------------
    def test_file_query_reads_the_rate_limit_and_limits_match_any_case(self):
        self.assertIn('rateLimit', ingest.FILE_QUERY)
        for err in ('You have exceeded a Secondary Rate Limit', 'api rate limit exceeded for installation'):
            with self.assertRaises(ingest.Throttled):
                ingest.note_github(self.root, err)

    def test_a_node_without_createdat_is_a_read_error_not_a_keyerror(self):
        self.gh.add(1, T0 - timedelta(hours=1), [('proofs/a.lean', 'ADDED')])
        node = self.gh.node(1)
        del node['createdAt']
        with self.assertRaises(ledger.READ_ERRORS):
            ledger.pr_row('o/r', node, self.root, ledger.LedgerBudget(), self.gh, T0)

    def test_catch_up_settles_with_more_than_50_prs_updated_in_its_window(self):
        # r7's catch-up listed PRs with files, at most 50 a request: more than 50 PRs updated within one pass's
        # window never fit one request, and the catch-up never settled (watermark stuck, the site goes unknown)
        self.store.state.update(complete_sweep=1, through_at=z(T0 - timedelta(minutes=2)))
        for n in range(1, 81):
            self.gh.add(n, T0 - timedelta(hours=2), [(f'proofs/p{n}.lean', 'ADDED')],
                        updated=T0 - timedelta(seconds=90) + timedelta(seconds=n))
        ticks = iter(range(0, 10**6, 1))
        answers = ledger.run(self.root, 'o/r', 1, 'f' * 40, read=self.gh, db=self.store, clock=lambda: T0,
                             monotonic=lambda: next(ticks), sleep=no_sleep)
        self.assertEqual(answers[0], 'catch-up')
        self.assertEqual(sorted(p['pr'] for p in self.store.catchups[0]['prs']), list(range(1, 81)))

    def test_vanished_state_fallback_pauses_and_stops_after_three_failures(self):
        self.gh.fail = lambda v: RuntimeError('502') if any(k.startswith('n') for k in v) else None
        slept = []
        with patch.object(ledger.time, 'sleep', side_effect=slept.append):
            states = ledger.read_states('o/r', list(range(1, 21)), self.root, ledger.LedgerBudget(), self.gh)
        self.assertEqual(set(states.values()), {('UNKNOWN', None, None)})
        self.assertEqual(len(self.gh.calls), 1 + ledger.FALLBACK_FAILS)   # r7: 1 + 20, back to back
        self.assertTrue(slept and all(15 <= s <= 30 for s in slept), slept)

    def test_fallback_token_can_read_pull_requests(self):
        text = (ROOT / '.github/workflows/pr-ingest.yml').read_text()
        ledger_job = text.split('\n  ledger:')[1].split('\n  next:')[0]
        perms = ledger_job.split('\n    permissions:\n')[1].split('\n    outputs:')[0]
        self.assertIn('pull-requests: read', perms)   # GH_TOKEN falls back to github.token without the App
        self.assertIn('contents: read', perms)
        self.assertEqual([w.split(':')[0].strip() for w in perms.splitlines() if ': write' in w], ['id-token'])


class WorkflowTest(unittest.TestCase):
    """finding 8: the workflow's token, timeouts, next-run condition and shell options."""
    def setUp(self):
        self.text = (ROOT / '.github/workflows/pr-ingest.yml').read_text()

    def test_app_token_is_read_only(self):
        self.assertIn('permission-contents: read', self.text)
        self.assertIn('permission-pull-requests: read', self.text)
        self.assertNotRegex(self.text, r'permission-[a-z-]+: write')

    def test_job_ends_before_the_app_token_expires(self):
        ledger_job = self.text.split('\n  next:')[0]
        minutes = int(re.search(r'\n    timeout-minutes: (\d+)', ledger_job)[1])
        self.assertLess(minutes, 55)
        run_minutes = int(re.search(r'--minutes (\d+)', ledger_job)[1])
        self.assertLessEqual(run_minutes + 5, minutes)
        self.assertNotIn('sleep', ledger_job)   # the wait for the next run is in its own job (github.token)

    def test_next_run_is_not_always_and_waits_on_limits(self):
        self.assertIn('!cancelled()', self.text)
        self.assertNotIn('always()', self.text)
        nxt = self.text.split('\n  next:')[1]
        self.assertIn('RESET_AT', nxt)
        self.assertIn('wait=300', nxt)
        self.assertIn('3|4)', nxt)

    def test_every_script_is_strict(self):
        scripts = re.findall(r'run: \|\n((?:          .*\n|\n)+)', self.text)
        self.assertEqual(len(scripts), 3)
        for script in scripts:
            self.assertEqual(script.strip().splitlines()[0], 'set -euo pipefail')

    def test_oidc_note_kept(self):
        self.assertIn('pr-ingest.yml@refs/heads/main', self.text)
        self.assertIn('id-token: write', self.text)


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
