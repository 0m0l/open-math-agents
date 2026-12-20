"""Offline PR ledger (listing only) and sender regressions: GitHub GraphQL, the site and the store are mocked.

No network, git or database; the SQL side (039 + 040, the catch-up, holds and ledger queries, end to end with the
sender) is tests/test_pr_ledger_store.py. FakeSite implements the site's side of the r9 pr_ledger_put contract
(docs/pr-ledger-put.md) strictly: it is the reference a receiver is checked against.
"""
from contextlib import redirect_stdout
from datetime import datetime, timedelta, timezone
import hashlib
import io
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
_SHIMS = []


def setUpModule():
    """Tests that call Sender.send(None) (store_view and ledger_rows patched): r10's database reads of the clock and
    the main binding read nothing there (the runner's clock; no verified main, no merged PR)."""
    real_now = getattr(ledger, 'certified_now', None)
    real_state, real_bind = getattr(ledger, 'main_state', None), getattr(ledger, 'bind_store', None)
    for name, fake in (
            ('certified_now', lambda db, clock=ledger.utc_now: clock() if db is None else real_now(db, clock)),
            ('main_state', lambda db: dict(verified=None, merged=[]) if db is None else real_state(db)),
            ('bind_store', lambda db, *a: None if db is None else real_bind(db, *a))):
        p = patch.object(ledger, name, side_effect=fake, create=True)
        p.start()
        _SHIMS.append(p)


def tearDownModule():
    while _SHIMS:
        _SHIMS.pop().stop()
OID40 = re.compile(r'[0-9a-f]{40}')


def z(t):
    return t.strftime('%Y-%m-%dT%H:%M:%SZ')


def no_sleep(seconds):
    pass


def blob_of(number, path):
    """The fake git blob id of `path` at PR `number`'s merge commit."""
    return hashlib.sha1(f'{number}:{path}'.encode()).hexdigest()


class FakeGitHub:
    """pullRequests(states:OPEN, baseRefName:main) with keyset cursors over (key, number), the catch-up's light
    listing (every state by UPDATED_AT), node reads by number, the overflow file query and merge-commit blob reads.
    prs: number -> dict(created, updated, head, base, base_oid, files[(path, changeType)], open, draft, merged,
    merged_at, merge_oid). on_file_read(number, cursor) runs before an overflow / by-number file page is answered.
    invisible: PRs the light listing does not show yet (a visibility lag); unreadable: PRs a node read answers null.
    r10: REST reads (ledger.REST_FILES: previous_filename of renames, prs[n]['renamed'] = {new: old}; ledger.REST_COMPARE:
    ancestry, ancestors[commit] = the commits it contains)."""
    def __init__(self, prs=None, fail=None):
        self.prs, self.calls, self.fail = prs or {}, [], fail or (lambda variables: None)
        self.file_base = None   # an overflow page's baseRefName override (a retarget between pages)
        self.on_file_read = None
        self.invisible, self.unreadable = set(), set()
        self.ancestors = {}     # commit -> set of commits it contains (besides itself)

    def contains(self, ancestor, descendant):
        return ancestor == descendant or ancestor in self.ancestors.get(descendant, set())

    def push_main(self, commit, *parents):
        """A new main commit containing parents (and everything they contain)."""
        self.ancestors[commit] = set(parents).union(*(self.ancestors.get(c, set()) for c in parents))

    def add(self, number, created, files, updated=None, **extra):
        self.prs[number] = dict(dict(created=created, updated=updated or created, head=f'{number:040x}', base='main',
                                     base_oid='b' * 40, files=list(files), open=True, draft=False, merged=False),
                                **extra)

    def merge(self, number, at, oid):
        self.prs[number].update(open=False, merged=True, merged_at=at, merge_oid=oid, updated=at)

    def state_of(self, number):
        p = self.prs[number]
        return 'MERGED' if p['merged'] else 'OPEN' if p['open'] else 'CLOSED'

    def listed(self, number, states=('OPEN',)):
        return (self.state_of(number) in states and self.prs[number]['base'] == 'main'
                and (states == ('OPEN',) or number not in self.invisible))

    def blob(self, number, path):
        """The blob of path at PR number's merge commit (None: the PR deleted it)."""
        changes = dict(self.prs[number]['files'])
        return None if changes.get(path) == 'DELETED' else blob_of(number, path)

    def node(self, number):
        p = self.prs[number]
        files = [dict(path=f, changeType=c) for f, c in p['files']]
        return dict(number=number, headRefOid=p['head'], baseRefName=p['base'], baseRefOid=p['base_oid'],
                    state=self.state_of(number), merged=p['merged'],
                    mergedAt=z(p['merged_at']) if p['merged'] else None,
                    mergeCommit=dict(oid=p['merge_oid']) if p['merged'] else None,
                    createdAt=z(p['created']), updatedAt=z(p['updated']), isDraft=p['draft'],
                    files=dict(totalCount=len(files), nodes=files[:100],
                               pageInfo=dict(hasNextPage=len(files) > 100,
                                             endCursor='f100' if len(files) > 100 else None)))

    def __call__(self, repo, query, variables, root, budget):
        budget.request()
        self.calls.append(dict(variables))
        failure = self.fail(variables)
        if failure:
            raise failure
        if query == getattr(ledger, 'REST_COMPARE', None):
            return dict(status='ahead' if self.contains(variables['base'], variables['head']) else 'diverged')
        if query == getattr(ledger, 'REST_HEAD', None):   # r11: the head (r12: and base) the REST pages belong to
            p = self.prs[variables['number']]
            return dict(sha=p['head'], base=p['base_oid'])
        if query == getattr(ledger, 'REST_FILES', None):
            p = self.prs[variables['number']]
            renamed = p.get('renamed', {})
            files = [dict(filename=f, status='renamed' if c == 'RENAMED' else c.lower(),
                          **(dict(previous_filename=renamed[f]) if c == 'RENAMED' else {})) for f, c in p['files']]
            return files[(variables['page'] - 1) * 100:variables['page'] * 100]
        if 'c' in variables:   # merge-commit blob ids
            owners = {p.get('merge_oid'): n for n, p in self.prs.items() if p['merged']}
            n = owners.get(variables['c'])
            out = dict(c=dict(oid=variables['c']) if n is not None else None)
            for k, v in variables.items():
                if k.startswith('e'):
                    oid, path = v.split(':', 1)
                    assert oid == variables['c']
                    b = self.blob(n, path) if n is not None and path in dict(self.prs[n]['files']) else None
                    out['b' + k[1:]] = dict(oid=b) if b else None
            return out
        if 'm0' in variables or 'n0' in variables:   # node reads by number (n0: r8's state reads, for the r8 proofs)
            m = 'm' if 'm0' in variables else 'n'
            return {f'p{i}': self.node(variables[f'{m}{i}'])
                    if variables[f'{m}{i}'] in self.prs and variables[f'{m}{i}'] not in self.unreadable else None
                    for i in range(len(variables))}
        if 'number' in variables:
            p, number = self.prs[variables['number']], variables['number']
            if self.on_file_read:
                self.on_file_read(number, variables['cursor'])
            start = int(variables['cursor'][1:]) if variables['cursor'] else 0
            part = p['files'][start:start + 100]
            more = start + 100 < len(p['files'])
            return dict(pullRequest=dict(number=number, headRefOid=p['head'], baseRefName=self.file_base or p['base'],
                                         baseRefOid=p['base_oid'], state=self.state_of(number),
                                         files=dict(totalCount=len(p['files']),
                                                    nodes=[dict(path=f, changeType=c) for f, c in part],
                                                    pageInfo=dict(hasNextPage=more,
                                                                  endCursor=f'f{start + 100}' if more else None))))
        light = query == ledger.CATCHUP_QUERY
        assert light or query == ledger.LIST_QUERY
        key = 'updated' if light or variables['field'] == 'UPDATED_AT' else 'created'
        desc = light or variables['dir'] == 'DESC'
        asked = query.split('pullRequests(states:', 1)[1].split(',baseRefName', 1)[0]   # the states the query names
        states = tuple(s for s in ('OPEN', 'CLOSED', 'MERGED') if s in asked) if light else ('OPEN',)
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
    """039's client protocol only (state, begin, page, fail), 040's presence, from_sweep and caught_up_sweep, the
    record statement, recorded. events: the order of store writes (and, when given to FakeSite, of site posts)."""
    def __init__(self, events=None, **state):
        self.state = dict(generation=1, sweep=1, complete_sweep=0, cursor=None, scan_started=None,
                          last_created=None, through_at=None, failures=0, caught_up_sweep=0, **state)
        self.pages, self.catchups, self.fails = [], [], []
        self.events = events if events is not None else []
        self.pace = None   # sweep speed: the hourly pace's answer (None: nothing spent this hour)

    @staticmethod
    def payload(query):
        return json.loads(bytes.fromhex(re.search(r"decode\('([0-9a-f]+)'", query)[1]).decode())

    def __call__(self, query, **kwargs):
        if query in (ledger.NEEDS_040, ledger.REVISION_040):
            return 't'
        if 'pace_github' in query:   # sweep speed: PACE_SQL
            return json.dumps(self.pace(query) if self.pace else dict(github=0, site=0, hour=z(T0), at=z(T0)))
        if query == getattr(ledger, 'PG_NOW', None):   # r10: the database's clock (far ahead: the runner's wins)
            return json.dumps('2100-01-01T00:00:00Z')
        if query == getattr(ledger, 'MAIN_STATE_SQL', None):
            return json.dumps(dict(verified=self.state.get('verified_main'), merged=[]))
        if '$bind$' in query:
            self.state['verified_main'] = self.payload(query)['main']
            return ''
        if 'l.caught_up_sweep' in query and '$ledger$' not in query:   # LEDGER_STATE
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
        if '$ledger$' in query:   # RECORD_SQL
            page = self.payload(query)
            self.catchups.append(page)
            self.events.append('catch-up' if page['through_at'] else 'record')
            if page['through_at']:
                self.state['through_at'] = max(ingest.timestamp(self.state['through_at']),
                                               ingest.timestamp(page['through_at'])).isoformat()
            if page['sweep'] is not None:
                self.state['caught_up_sweep'] = max(self.state['caught_up_sweep'], page['sweep'])
            return ''
        if 'json_object_agg' in query:   # KNOWN_SQL
            return '{}'
        if 'LIMIT' in query and 'pr_ingest_gone' in query:   # VANISHED_SQL
            return '[]'
        if 'extract(epoch' in query:
            return '10'
        raise AssertionError(query[:80])


class FakeSite:
    """The site side of the r10 pr_ledger_put contract (docs/pr-ledger-put.md, contract 10), in memory, with its reader.
    Strict: an unknown field, a malformed value or an order violation is refused exactly as the contract says. Raises
    what tools/pr_ledger.site_post raises for the site's 400 (SiteRefused) and 409 (SiteConflict).
    The site's main: main_sha, main_blobs (path -> blob id) and main_observed_at (when the site last confirmed it
    equal to GitHub's main; 'now': it keeps confirming it; None: never, a missing record). It is usable while observed
    within MAIN_USABLE and not after now (a missing or future main_observed_at is never usable: r10, P1-8).
    Contract 10: every answer carries the invalidation epoch (+1 per invalidate); every chunk must send the epoch it
    read, else 400 (missing) or 409 stale_epoch (any part, checked first); a seed's final chunk REPLACES the rows
    (paths it did not carry are deleted). legacy9: the r9 contract (to show r9's sender failing r10's scenarios).
    Contract 11 (r12): every chunk carries from_at (a contract-10 chunk, without it, is a 400); a seed names the
    doneGen it replaces (base_gen, 409 base_gen otherwise: a delayed seed of another sender never lands); a seed's
    final chunk sets the coverage start (from_at), and a receipt before it reads unknown. legacy10: the r10/r11
    contract (to show r11's sender failing r12's scenarios)."""
    MAIN_USABLE = timedelta(minutes=30)
    REASON = re.compile(r'[a-z][a-z0-9-]{0,39}')
    ROW_KEYS = {'path', 'filing_at', 'pr', 'merged', 'blob'}
    CHUNK_KEYS = {'gen', 'part', 'parts', 'seed', 'base_gen', 'final', 'through_at', 'rows', 'epoch', 'from_at'}

    def __init__(self, clock):
        self.clock, self.rows, self.through, self.posts = clock, {}, None, []
        self.seeded, self.gen, self.done_gen, self.next_part = False, 0, 0, None
        self.gen_seed, self.gen_parts, self.gen_base, self.gen_paths = False, 0, None, set()
        self.epoch = 0
        self.main_sha, self.main_blobs, self.main_observed_at = 'e' * 40, {}, 'now'
        self.after_post = None
        self.events = None
        self.refused = []
        self.legacy = False   # tests/test_pr_ledger_store.py run against r8's sender: rows without merged / blob
        self.legacy9 = getattr(ledger, 'CONTRACT', 9) < 10   # r9's sender: contract 9, no epoch
        self.legacy10 = getattr(ledger, 'CONTRACT', 9) < 11  # r10/r11's sender: contract 10 (no from_at, no seed base)
        self.since = None    # contract 11: the coverage start of the last complete seed

    def usable_main(self, now=None):
        now = now or self.clock()
        at = now if self.main_observed_at == 'now' else self.main_observed_at
        return (self.main_sha is not None and at is not None and at <= now
                and now - at <= self.MAIN_USABLE)

    def answer(self, applied=0):
        got = dict(ok=True, contract=9 if self.legacy9 else 10 if self.legacy10 else 11, applied=applied,
                   throughAt=ledger.iso_ms(self.through) if self.through else None, seeded=self.seeded,
                   gen=self.gen, doneGen=self.done_gen, mainSha=self.main_sha if self.usable_main() else None)
        if not self.legacy9:
            got['epoch'] = self.epoch
        return got

    def bad(self, why):
        self.refused.append(why)
        raise ledger.SiteRefused(f'400 {why}')

    def conflict(self, code):
        self.refused.append(code)
        raise ledger.SiteConflict(f'409 {code}')

    def __call__(self, body):
        if self.events is not None:
            self.events.append('probe' if 'probe' in body else 'invalidate' if 'invalidate' in body
                               else 'seed' if body.get('seed') else 'delta')
        if 'probe' in body:   # the probe: changes nothing
            if set(body) != {'probe'} or body['probe'] is not True:
                self.bad('probe')
            self.posts.append(body)
            return self.answer()
        if 'invalidate' in body:   # the ledger reads unknown until a later seed's final chunk; a new epoch
            if (set(body) != {'invalidate', 'reason'} or body['invalidate'] is not True
                    or not isinstance(body['reason'], str) or not self.REASON.fullmatch(body['reason'])):
                self.bad('invalidate')
            self.seeded, self.next_part = False, None
            self.epoch += 1
            self.posts.append(body)
            if self.after_post:
                self.after_post(self)
            return self.answer()
        if self.legacy and isinstance(body.get('rows'), list):
            body = dict(body, rows=[dict(dict(merged=False, blob=None), **r) for r in body['rows']])
        if self.legacy9 and 'epoch' not in body:
            body = dict(body, epoch=self.epoch)
        if self.legacy10 and 'from_at' not in body:
            body = dict(body, from_at=None)
        if set(body) != self.CHUNK_KEYS:
            self.bad(f'fields {sorted(body)}')
        now = self.clock()
        gen, part, parts, seed, final = body['gen'], body['part'], body['parts'], body['seed'], body['final']
        base, rows, epoch = body['base_gen'], body['rows'], body['epoch']
        if not (type(gen) is int and 0 < gen < 2**53 and type(part) is int and type(parts) is int
                and type(seed) is bool and type(final) is bool and 0 <= part < parts
                and final == (part == parts - 1) and type(epoch) is int and epoch >= 0
                and (base is None if seed and self.legacy10 else type(base) is int and base >= 0)
                and isinstance(rows, list) and len(rows) <= 2000):
            self.bad('chunk')
        since = None
        if final and seed and not self.legacy10:   # contract 11: the seed's coverage start
            try:
                since = ingest.timestamp(body['from_at'])
            except (ValueError, TypeError):
                self.bad('from_at')
        elif body['from_at'] is not None:
            self.bad('from_at on a delta or a non-final chunk')
        if final:
            try:
                at = ingest.timestamp(body['through_at'])
            except ValueError:
                self.bad('through_at')
            if at > now + timedelta(minutes=5):
                self.bad('through_at in the future')
        elif body['through_at'] is not None:
            self.bad('through_at on a non-final chunk')
        if len(json.dumps(body)) >= 512_000:
            self.bad('body too large')
        paths = set()
        for r in rows:
            if (not isinstance(r, dict) or set(r) != self.ROW_KEYS or not isinstance(r['path'], str)
                    or not re.fullmatch(r"(proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean", r['path'])
                    or r['path'] in paths or type(r['merged']) is not bool):
                self.bad('row')
            paths.add(r['path'])
            held = r['filing_at'] is not None
            if held:
                try:
                    ingest.timestamp(r['filing_at'])
                except (ValueError, TypeError):
                    self.bad('row filing_at')
            if (held != (r['pr'] is not None) or held and not (type(r['pr']) is int and r['pr'] > 0)
                    or r['merged'] and not held
                    or (r['blob'] is not None and not (r['merged'] and isinstance(r['blob'], str)
                                                       and OID40.fullmatch(r['blob'])))):
                self.bad('row hold')
        if epoch != self.epoch:
            self.conflict('stale_epoch')   # r10: prepared before an invalidate: never applied, any part
        if part == 0:
            if gen <= self.gen:
                self.conflict('stale_gen')
            if not seed:
                if not self.seeded:
                    self.conflict('seed_required')
                if self.gen != self.done_gen:
                    self.conflict('gen_in_flight')   # r9 (P1-1): a delta never takes over an incomplete generation
            if (not seed or not self.legacy10) and base != self.done_gen:
                self.conflict('base_gen')   # contract 11: a seed too (another sender's seed completed since)
        elif (self.next_part is None or gen != self.gen or part != self.next_part or seed != self.gen_seed
              or parts != self.gen_parts or base != self.gen_base):
            self.conflict('out_of_order')
        # one transaction: nothing above failed, apply
        if part == 0:
            self.gen, self.gen_seed, self.gen_parts, self.gen_base, self.gen_paths = gen, seed, parts, base, set()
        self.next_part = part + 1
        for r in rows:
            self.rows[r['path']] = dict(r, gen=gen)
            self.gen_paths.add(r['path'])
        if final:
            if seed:
                # contract 10: a complete seed replaces the rows (a path it does not carry holds nothing)
                self.rows = {k: v for k, v in self.rows.items() if k in self.gen_paths}
                self.seeded, self.through = True, at   # a complete seed: its own claim, even if older
                self.since = since
            else:
                self.through = max(self.through, at)
            self.done_gen, self.next_part = gen, None
        self.posts.append(body)
        if self.after_post:
            self.after_post(self)
        return self.answer(len(rows))

    def read(self, paths, received_at=None, now=None):
        """The accept reader: None (unknown) unless seeded, no generation in flight (gen == doneGen), through set,
        <= 60 min behind now, received_at <= through (contract 11: and >= the seed's from_at) and the site's main
        usable; else path -> filing | None. A row held only by merged PRs reads free once the usable main has the
        path at its blob (or lacks it: blob null); otherwise it holds whatever its filing time (contract 11)."""
        now = now or self.clock()
        if (not self.seeded or self.gen != self.done_gen or self.through is None
                or (now - self.through).total_seconds() * 1000 > 60 * 60_000
                or received_at is not None and received_at > self.through or not self.usable_main(now)
                or received_at is not None and self.since is not None and received_at < self.since):
            return None
        out = {}
        for p in paths:
            r = self.rows.get(p)
            if r is None or r['filing_at'] is None or r['merged'] and self.main_blobs.get(p) == r['blob']:
                out[p] = None
            else:
                out[p] = r['filing_at']
        return out


def row(path, filed=None, pr=None, merged=False, blob=None):
    return dict(path=path, filing_at=filed, pr=pr if filed else None, merged=merged and bool(filed),
                blob=blob if merged and filed else None)


def view(through, complete=1, hidden=(), caught_up=True, since=T0 - timedelta(days=1)):
    """What tools/pr_ledger.store_view returns (r12: since, the coverage start)."""
    return dict(through=through, complete_sweep=complete, caught_up=caught_up and complete > 0, hidden=list(hidden),
                since=since)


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
        self.assertIn('states:[OPEN,CLOSED,MERGED]', ledger.CATCHUP_QUERY)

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
        self.view = view(T0 - timedelta(minutes=5))
        self.rows = []
        self.asked = []
        p1 = patch.object(ledger, 'store_view', side_effect=lambda db: self.view)
        p2 = patch.object(ledger, 'ledger_rows', side_effect=lambda db, prs=None: (self.asked.append(prs),
                                                                                    list(self.rows))[1])
        for p in (p1, p2):
            p.start()
            self.addCleanup(p.stop)
        self.sender = ledger.Sender(self.site, clock=lambda: self.now)

    def test_no_put_before_a_complete_sweep_a_catch_up_after_it_or_with_hidden_files(self):
        self.view = view(None, 0)
        self.assertEqual(self.sender.send(None), 'no-complete-sweep')
        self.view = view(T0, 0)
        self.assertEqual(self.sender.send(None), 'no-complete-sweep')
        self.view = view(T0, 1, caught_up=False)
        self.assertEqual(self.sender.send(None), 'not-caught-up')
        self.view = view(T0, 1, [dict(pr=9, reason='too-many-files')])
        self.assertEqual(self.sender.send(None), 'hidden')
        # one invalidate (acknowledged, nothing put since): the site reads unknown, nothing else was posted
        self.assertEqual([p for p in self.site.posts if 'probe' not in p],   # (r10: each cycle probes first)
                         [dict(invalidate=True, reason='no-complete-sweep')])
        self.assertIsNone(self.site.read(['proofs/a.lean']))   # unknown: never credited

    def test_first_put_is_a_seed_later_ones_only_dirty_and_through_never_decreases(self):
        self.rows = [row('proofs/a.lean', T0 - timedelta(hours=1), 5), row('proofs/b.lean')]
        self.assertEqual(self.sender.send(None), 'put')
        self.assertEqual(self.asked, [None])                  # every path
        self.assertEqual(self.site.posts[0], dict(probe=True))   # the probe: explicit, nothing else
        self.assertTrue(self.site.posts[1]['seed'] and self.site.posts[1]['final'])
        self.assertEqual(self.site.posts[1]['rows'][0], dict(path='proofs/a.lean', filing_at='2026-12-18T11:00:00.000Z',
                                                             pr=5, merged=False, blob=None))
        self.assertEqual(self.site.read(['proofs/a.lean', 'proofs/b.lean', 'proofs/c.lean']),
                         {'proofs/a.lean': '2026-12-18T11:00:00.000Z', 'proofs/b.lean': None, 'proofs/c.lean': None})
        self.assertEqual(self.sender.send(None), 'not-newer')   # nothing dirty, nothing newer: nothing put
        self.sender.dirty.add(7)
        self.assertEqual(self.sender.send(None), 'put')        # dirty rows go out even under the same claim
        self.assertEqual(self.asked[-1], {7})
        self.assertFalse(self.site.posts[-1]['seed'])
        self.view = view(T0 - timedelta(minutes=1))
        self.assertEqual(self.sender.send(None), 'put')
        self.assertEqual(self.sender.dirty, set())
        chunks = [p for p in self.site.posts if 'gen' in p]   # (r10: every send probes first)
        throughs = [ingest.timestamp(p['through_at']) for p in chunks]
        self.assertEqual(throughs, sorted(throughs))
        self.assertTrue(all(t <= self.now + timedelta(minutes=5) for t in throughs))
        gens = [p['gen'] for p in chunks]
        self.assertEqual(gens, sorted(set(gens)))              # one strictly increasing gen per put
        self.view = view(T0)
        self.sender.send(None, full=True)
        self.assertEqual(self.asked[-1], None)                # after a complete sweep: every path again
        self.assertTrue(self.site.posts[-1]['seed'])

    def test_staleness_rule_and_a_store_behind_the_site(self):
        self.rows = [row('proofs/a.lean', T0 - timedelta(hours=3), 5)]
        self.view = view(T0 - timedelta(minutes=59))
        self.sender.send(None)
        self.assertIsNotNone(self.site.read(['proofs/a.lean']))
        self.assertIsNone(self.site.read(['proofs/a.lean'], now=T0 + timedelta(minutes=2)))   # > 60 min: unknown
        # r9: a store behind the site (restored, or 040 reset it) is put as a SEED, which sets the site's claim to the
        # store's own (r8 put nothing and left the site's newer claim readable over rows it could not vouch for)
        self.now = T0 + timedelta(minutes=10)
        self.view = view(T0 - timedelta(minutes=90))
        self.sender.dirty.add(5)
        self.assertEqual(self.sender.send(None), 'put')
        self.assertTrue(self.site.posts[-1]['seed'])
        self.assertEqual(self.site.through, T0 - timedelta(minutes=90))
        self.assertIsNone(self.site.read(['proofs/a.lean']))    # that old claim reads unknown (> 60 min)
        self.view = view(T0 + timedelta(minutes=30))           # one ahead of now is capped at now - MARGIN
        self.sender.send(None)
        self.assertLessEqual(self.site.through, self.now - timedelta(seconds=ledger.MARGIN))

    def test_receipt_after_the_claim_reads_unknown(self):
        self.rows = [row('proofs/a.lean')]
        self.sender.send(None)
        claim = self.site.through
        self.assertEqual(self.site.read(['proofs/a.lean'], received_at=claim), {'proofs/a.lean': None})
        self.assertIsNone(self.site.read(['proofs/a.lean'], received_at=claim + timedelta(milliseconds=1)))

    def test_refresh_over_2000_rows_moves_through_only_on_its_final_chunk(self):
        # finding 1. The site holds a stale claim (61 min: unknown). A refresh brings 4,500 paths, among them 2,500
        # pushed to old PRs after that claim (filed at the PR's creation, long before it). After every request the
        # site must either read unknown or hold a row (filed no later) for every path that existed at or before its
        # through_at.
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
        self.view = view(old_claim)
        self.rows = [row(p, f, 1) for p, (f, j) in truth.items() if j <= old_claim]
        self.now = old_claim + timedelta(minutes=1)
        self.assertEqual(self.sender.send(None), 'put')          # the seed at the old claim
        self.site.after_post = invariant
        self.now = T0
        self.view = view(T0 - timedelta(minutes=2))
        self.rows = [row(p, f, 1) for p, (f, j) in truth.items()] + [row(f'proofs/c{i}.lean') for i in range(100)]
        before = len(self.site.posts)
        self.assertEqual(self.sender.send(None, full=True), 'put')
        refresh = [p for p in self.site.posts[before:] if 'gen' in p]
        self.assertEqual(len(refresh), 3)
        self.assertEqual([p['final'] for p in refresh], [False, False, True])
        self.assertEqual({p['through_at'] for p in refresh[:-1]}, {None})   # a non-final chunk claims nothing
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
        self.view = view(T0 - timedelta(minutes=1))
        self.assertEqual(self.sender.send(None), 'busy')
        self.assertFalse(self.sender.full_sent)
        self.sender.post = real
        self.assertEqual(self.sender.send(None), 'put')
        self.assertIsNone(self.asked[-1])                       # a seed, not the dirty set
        with self.assertRaises(ledger.SiteConflict):            # the old generation can no longer land
            real(dict(late[0], part=0))

    def test_conflict_reprobes_and_reseeds(self):
        self.rows = [row('proofs/a.lean', T0 - timedelta(hours=1), 5)]
        self.sender.send(None)
        self.site.seeded = False                                 # the site lost its seed (a reset)
        self.sender.dirty.add(5)
        self.view = view(T0 - timedelta(minutes=1))
        self.assertEqual(self.sender.send(None), 'put')          # r10: the cycle's probe shows it: a seed
        self.assertTrue(self.site.posts[-1]['seed'] and self.site.seeded)
        # the site's state moves between the probe and the put (another invalidate): 409 stale_epoch, then a seed
        real = self.site

        def racing(body):
            got = real(body)
            if 'probe' in body:
                real.epoch += 1
            return got
        self.sender.post = racing
        self.sender.dirty.add(5)
        self.assertEqual(self.sender.send(None), 'conflict')
        self.assertEqual(self.site.refused[-1], 'stale_epoch')
        self.sender.post = real
        self.assertEqual(self.sender.send(None), 'put')
        self.assertTrue(self.site.posts[-1]['seed'] and self.site.seeded)

    def test_a_receiver_off_the_r9_contract_gets_no_put(self):
        # r9: an older receiver (no contract 9) cannot be invalidated, so it gets nothing at all (ALERT)
        self.rows = [row('proofs/a.lean', T0 - timedelta(hours=1), 5)]
        posts = []
        self.sender.post = lambda body: (posts.append(body), dict(ok=True, applied=len(body.get('rows', [])),
                                                                   throughAt=None, seeded=False, gen=0, doneGen=0,
                                                                   mainSha=None))[1]
        self.assertEqual(self.sender.send(None), 'refused')
        self.assertEqual(posts, [dict(probe=True)])
        self.assertEqual(self.sender.send(None), 'refused')
        self.assertEqual(len(posts), 1)

    def test_parts_respect_the_row_and_byte_caps(self):
        rows = [row(f'proofs/m{i}.lean', T0, 1) for i in range(4001)]
        self.assertEqual([len(p) for p in ledger.parts_of(rows)], [2000, 2000, 1])
        self.assertEqual(ledger.parts_of([]), [[]])
        long = [row('proofs/' + 'x' * 180 + f'{i}.lean', T0, 1, merged=True, blob='a' * 40) for i in range(2000)]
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
        for code, error in ((404, ledger.SiteOff), (401, ledger.SiteRefused), (400, ledger.SiteRefused),
                            (409, ledger.SiteConflict), (429, ledger.SiteBusy), (503, ledger.SiteBusy)):
            boom = ledger.urllib.error.HTTPError('u', code, 'x', {}, None)
            with patch.object(ledger.urllib.request, 'urlopen', side_effect=boom), self.assertRaises(error):
                ledger.site_post(dict(through_at='x', rows=[]), site='https://s', token=lambda: 'jwt')


class UncertainWriteTest(unittest.TestCase):
    """finding 2: a store write whose answer is lost (committed, then the call raised). r9: the cycle's step failed,
    so the site is invalidated; the next put (after a catch-up that works) is a seed."""
    def test_catch_up_that_raises_after_its_commit_invalidates_and_reseeds(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            site = FakeSite(lambda: T0)
            current = [view(T0 - timedelta(minutes=10))]
            asked = []
            sender = ledger.Sender(site, clock=lambda: T0)
            steps = iter([('ok', T0 - timedelta(minutes=8), [1]), ('ok', T0 - timedelta(minutes=6), [2]),
                          ('lost', T0 - timedelta(minutes=4), [3]), ('ok', T0 - timedelta(minutes=3), [4]),
                          ('throttled', None, None)])

            def catch_up(*a, **k):
                kind, through, prs = next(steps)
                if kind == 'throttled':
                    raise ingest.Throttled('stop')
                before = current[0]['through']
                current[0] = view(through)   # the write committed: rows and watermark are in the store
                if kind == 'lost':
                    raise RuntimeError('server closed the connection after COMMIT')
                if k.get('owner'):   # r13 (P1-2): the claim this sender's own catch-up moved
                    k['owner'].caught_up(ledger.iso_ms(before), through)
                return through, prs
            ticks = iter(range(0, 10**6, 10))
            reads = []
            site.after_post = lambda s: reads.append(s.read(['proofs/a.lean']))
            with patch.object(ledger, 'catch_up', side_effect=catch_up), \
                    patch.object(ledger, 'read_vanished', return_value=[]), \
                    patch.object(ledger, 'CATCHUP_EVERY', 0), \
                    patch.object(ledger, 'store_view', side_effect=lambda db: current[0]), \
                    patch.object(ledger, 'ledger_rows', side_effect=lambda db, prs=None: (
                        asked.append(prs), [row('proofs/a.lean', T0 - timedelta(hours=1), 1)])[1]):
                answers = ledger.run(root, 'o/r', 50, 'f' * 40, read=FakeGitHub(), db=FakeStore(), sender=sender,
                                     monotonic=lambda: next(ticks), sleep=no_sleep)
            self.assertEqual(answers, ['catch-up', 'put', 'catch-up', 'put', 'failed', 'step-failed', 'catch-up',
                                       'put', 'throttled', 'throttled'])
            # the failed cycle invalidated the site (it read unknown); the put after it is a seed
            self.assertEqual(asked, [None, {2}, None])
            invalidated = [p for p in site.posts if 'invalidate' in p]
            self.assertEqual([p['reason'] for p in invalidated], ['step-failed', 'throttled'])
            self.assertIn(None, reads)
            self.assertIsNone(site.read(['proofs/a.lean']))     # the run ended throttled: unknown

    def test_guarded_marks_uncertain_on_any_exception(self):
        sender = ledger.Sender(lambda b: None)
        sender.full_sent = True
        for error in (RuntimeError('x'), ingest.OverBudget('x'), ingest.Throttled('x'), KeyboardInterrupt()):
            sender.full_sent = True
            with self.assertRaises(type(error)):
                ledger.guarded(sender, 'test', lambda: (_ for _ in ()).throw(error))
            self.assertFalse(sender.full_sent)


class R7ReviewTest(unittest.TestCase):
    """pr-ingest r8: the reconciled review of r7 (PR-INGEST-R7-REVIEW.md), kept on r9."""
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

    def run_with_view(self, store, site, now, **kw):
        """run() over FakeStore, with store_view read from the fake store's state (caught_up_sweep included)."""
        sender = ledger.Sender(site, clock=lambda: now)
        ticks = iter(range(0, 10**6, 7))

        def current(db):
            s = store.state
            return view(ingest.timestamp(s['through_at']) if s['through_at'] else None, s['complete_sweep'],
                        caught_up=s['caught_up_sweep'] >= s['complete_sweep'])
        with patch.object(ledger, 'store_view', side_effect=current), \
                patch.object(ledger, 'ledger_rows', side_effect=lambda db, prs=None: [
                    row('proofs/a.lean', T0 - timedelta(hours=1), 1)]):
            return ledger.run(self.root, 'o/r', 1, 'f' * 40, read=self.gh, db=store, sender=sender,
                              clock=lambda: now, monotonic=lambda: next(ticks), sleep=no_sleep, **kw)

    def test_p1_7_the_seed_after_a_complete_sweep_waits_for_a_catch_up(self):
        events = []
        self.gh.add(1, T0 - timedelta(hours=1), [('proofs/a.lean', 'ADDED')])
        store = FakeStore(events)
        site = FakeSite(lambda: T0 + timedelta(minutes=5))
        site.events = events
        self.run_with_view(store, site, T0 + timedelta(minutes=5))
        first = events.index('complete')
        self.assertIn('seed', events[first:])
        self.assertIn('catch-up', events[first:events.index('seed', first)], events)

    def test_p1_8_the_claim_is_capped_at_now_minus_margin(self):
        # the sweep's tail comes from PostgreSQL's clock (scan_started): 3 min ahead of the runner's here
        site = FakeSite(lambda: T0)
        sender = ledger.Sender(site, clock=lambda: T0)
        with patch.object(ledger, 'store_view', side_effect=lambda db: view(T0 + timedelta(minutes=3))), \
                patch.object(ledger, 'ledger_rows', side_effect=lambda db, prs=None: [row('proofs/a.lean')]):
            self.assertEqual(sender.send(None), 'put')
        self.assertLessEqual(site.through, T0 - timedelta(seconds=ledger.MARGIN))

    # --- contract ----------------------------------------------------------------------------------------------------
    def sender_with(self, rows, current):
        site = FakeSite(lambda: T0)
        sender = ledger.Sender(site, clock=lambda: T0)
        for p in (patch.object(ledger, 'store_view', side_effect=lambda db: current[0]),
                  patch.object(ledger, 'ledger_rows', side_effect=lambda db, prs=None: list(rows[0]))):
            p.start()
            self.addCleanup(p.stop)
        return site, sender

    def test_contract_delta_is_bound_to_a_completed_base_gen(self):
        rows, current = [[row('proofs/a.lean', T0 - timedelta(hours=1), 5)]], [view(T0 - timedelta(minutes=5))]
        site, sender = self.sender_with(rows, current)
        self.assertEqual(sender.send(None), 'put')
        seed = site.posts[-1]
        self.assertEqual((seed['seed'], seed['base_gen']), (True, None if ledger.CONTRACT < 11 else 0))   # r12: named
        sender.dirty.add(5)
        self.assertEqual(sender.send(None), 'put')
        self.assertEqual((site.posts[-1]['seed'], site.posts[-1]['base_gen']), (False, seed['gen']))
        site.gen += 1        # the site completed a generation the sender did not see: the delta's base is stale
        site.done_gen = site.gen
        sender.dirty.add(5)
        base = site.done_gen
        # r10: the cycle's probe reads the new doneGen first: the put names it. r13 (P1-2): a generation this sender
        # did not complete is not what its dirty set builds on: a seed (r12: a delta on it)
        self.assertEqual(sender.send(None), 'put')
        self.assertEqual((site.posts[-1]['seed'], site.posts[-1]['base_gen']), (True, base))
        # a delta on a base the site no longer has is refused (409 base_gen), straight on the site
        with self.assertRaises(ledger.SiteConflict):
            site(dict(site.posts[-1], gen=site.gen + 1, base_gen=site.done_gen - 1, part=0, parts=1, final=True))
        self.assertEqual(site.refused[-1], 'base_gen')

    def test_contract_an_unfinished_generation_reads_unknown_and_parts_are_immutable(self):
        rows = [[row('proofs/a.lean', T0 - timedelta(hours=1), 5)]]
        current = [view(T0 - timedelta(minutes=5))]
        site, sender = self.sender_with(rows, current)
        sender.send(None)
        self.assertIsNotNone(site.read(['proofs/a.lean']))
        rows[0] = [row(f'proofs/s{i}.lean', T0 - timedelta(hours=1), 3) for i in range(4500)]
        current[0] = view(T0 - timedelta(minutes=4))
        seen = []
        site.after_post = lambda s: seen.append(s.read(['proofs/a.lean']))
        self.assertEqual(sender.send(None, full=True), 'put')
        self.assertEqual(seen[:2], [None, None])   # seeded and fresh, but a generation is in flight: unknown
        self.assertIsNotNone(seen[-1])
        gen = [p for p in site.posts if p.get('gen') == site.gen]
        self.assertEqual({p['parts'] for p in gen}, {3})
        self.assertEqual([p['through_at'] is None for p in gen], [True, True, False])
        site(dict(gen[0], gen=site.gen + 1, part=0, parts=2, final=False,
                  base_gen=None if gen[0]['base_gen'] is None else site.done_gen))   # (r12: the doneGen it replaces)
        with self.assertRaises(ledger.SiteConflict):   # a later chunk may not change parts
            site(dict(gen[1], gen=site.gen, part=1, parts=3, final=False))

    def test_contract_probe_shape_and_answers_off_the_contract(self):
        rows, current = [[row('proofs/a.lean')]], [view(T0 - timedelta(minutes=5))]
        site, sender = self.sender_with(rows, current)
        sender.send(None)
        self.assertEqual(site.posts[0], dict(probe=True))
        for bad in (dict(seeded='yes'), dict(gen=-1), dict(doneGen=5, gen=2), dict(throughAt='yesterday'),
                    dict(applied='1'), dict(mainSha='main'), dict(mainSha=5)):
            s = ledger.Sender(lambda body, bad=bad: dict(site.answer(), **bad), clock=lambda: T0)
            self.assertEqual(s.send(None), 'busy', bad)
        for missing in ('seeded', 'gen', 'doneGen', 'mainSha', 'throughAt', 'applied'):
            answer = site.answer()
            del answer[missing]
            s = ledger.Sender(lambda body, answer=answer: dict(answer), clock=lambda: T0)
            self.assertEqual(s.send(None), 'busy', missing)   # r9: mainSha must be explicit (null when unusable)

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
        self.store.state.update(complete_sweep=1, through_at=z(T0 - timedelta(minutes=2)))
        for n in range(1, 81):
            self.gh.add(n, T0 - timedelta(hours=2), [(f'proofs/p{n}.lean', 'ADDED')],
                        updated=T0 - timedelta(seconds=90) + timedelta(seconds=n))
        ticks = iter(range(0, 10**6, 1))
        answers = ledger.run(self.root, 'o/r', 1, 'f' * 40, read=self.gh, db=self.store, clock=lambda: T0,
                             monotonic=lambda: next(ticks), sleep=no_sleep)
        self.assertEqual(answers[0], 'catch-up')
        self.assertEqual(sorted(p['pr'] for p in self.store.catchups[0]['prs']), list(range(1, 81)))

    def test_fallback_token_can_read_pull_requests(self):
        text = (ROOT / '.github/workflows/pr-ingest.yml').read_text()
        ledger_job = text.split('\n  ledger:')[1].split('\n  next:')[0]
        perms = ledger_job.split('\n    permissions:\n')[1].split('\n    outputs:')[0]
        self.assertIn('pull-requests: read', perms)   # GH_TOKEN falls back to github.token without the App
        self.assertIn('contents: read', perms)
        self.assertEqual([w.split(':')[0].strip() for w in perms.splitlines() if ': write' in w], ['id-token'])


class R8ReviewTest(unittest.TestCase):
    """pr-ingest r9: PR-INGEST-R8-REVIEW.md. The offline P1/P2 tests (the store-side P1s are in
    tests/test_pr_ledger_store.py). Each fails on r8's tools (or r8's FakeSite, for the contract) and passes on r9."""
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        (self.root / 'base/.github').mkdir(parents=True)
        self.gh = FakeGitHub()
        self.store = FakeStore()
        self.pager = ledger.Pager(sleep=no_sleep)

    @staticmethod
    def chunk(gen, rows, seed=True, base=None, part=0, parts=1, through=None, epoch=0,
              since='2026-12-18T00:00:00.000Z'):
        """r12 (contract 11): a seed names the doneGen it replaces (base) and its final chunk the coverage start."""
        final = part == parts - 1
        body = dict(gen=gen, part=part, parts=parts, seed=seed,
                    base_gen=None if seed and ledger.CONTRACT < 11 else base,
                    final=final, through_at=through if final else None, rows=rows, epoch=epoch)
        if ledger.CONTRACT >= 11:
            body['from_at'] = since if final and seed else None
        return body

    def test_p1_1_a_delta_never_takes_over_an_incomplete_generation(self):
        # the reviewers' scenario: gen 1 done (11:40); gen 10 part 0 of 2 lands (a sender that died mid-seed; its part
        # 0 frees the path); gen 11, an empty final delta on base_gen 1, was accepted by r8's contract: done_gen = 11,
        # gen == done_gen, and the path read free. r9: delta part 0 needs gen == done_gen (409 gen_in_flight).
        site = FakeSite(lambda: T0)
        held = dict(path='proofs/a.lean', filing_at='2026-12-18T10:00:00.000Z', pr=5, merged=False, blob=None)
        site(self.chunk(1, [held], base=0, through='2026-12-18T11:40:00.000Z'))
        self.assertEqual(site.read(['proofs/a.lean']), {'proofs/a.lean': held['filing_at']})
        site(self.chunk(10, [dict(held, filing_at=None, pr=None)], base=1, parts=2))
        self.assertIsNone(site.read(['proofs/a.lean']))            # a generation in flight: unknown
        with self.assertRaises(ledger.SiteConflict):
            site(self.chunk(11, [], seed=False, base=1, through='2026-12-18T11:41:00.000Z'))
        self.assertEqual(site.refused[-1], 'gen_in_flight')
        self.assertIsNone(site.read(['proofs/a.lean']))            # still unknown, never free
        site(self.chunk(12, [held], base=1, through='2026-12-18T11:42:00.000Z'))   # only a complete seed takes over
        self.assertEqual(site.read(['proofs/a.lean']), {'proofs/a.lean': held['filing_at']})
        doc = (ROOT / 'docs/pr-ledger-put.md').read_text()
        self.assertTrue('gen_in_flight' in doc, 'the contract names the 409 gen_in_flight')

    def test_p1_1_the_sender_seeds_over_a_generation_in_flight(self):
        site = FakeSite(lambda: T0)
        sender = ledger.Sender(site, clock=lambda: T0)
        with patch.object(ledger, 'store_view', side_effect=lambda db: view(T0 - timedelta(minutes=5))), \
                patch.object(ledger, 'ledger_rows', side_effect=lambda db, prs=None: [
                    row('proofs/a.lean', T0 - timedelta(hours=1), 5)]):
            self.assertEqual(sender.send(None), 'put')
            site(self.chunk(site.gen + 10**6, [], base=site.done_gen, parts=2, epoch=site.epoch))   # never finished
            sender.dirty.add(5)
            # r10: every send probes first; the answer shows gen != doneGen, so a seed (no 409 needed)
            self.assertEqual(sender.send(None), 'put')
            self.assertTrue(site.posts[-1]['seed'])
        self.assertIsNotNone(site.read(['proofs/a.lean']))

    def run_with_view(self, store, site, now, **patches):
        sender = ledger.Sender(site, clock=lambda: now)
        ticks = iter(range(0, 10**6, 7))

        def current(db):
            s = store.state
            return view(ingest.timestamp(s['through_at']) if s['through_at'] else None, s['complete_sweep'],
                        caught_up=s['caught_up_sweep'] >= s['complete_sweep'])
        extra = [patch.object(ledger, k, v) for k, v in patches.items()]
        with patch.object(ledger, 'store_view', side_effect=current), \
                patch.object(ledger, 'ledger_rows', side_effect=lambda db, prs=None: [
                    row('proofs/a.lean', T0 - timedelta(hours=1), 1)]):
            for p in extra:
                p.start()
            try:
                return ledger.run(self.root, 'o/r', 1, 'f' * 40, read=self.gh, db=store, sender=sender,
                                  clock=lambda: now, monotonic=lambda: next(ticks), sleep=no_sleep)
            finally:
                for p in extra:
                    p.stop()

    def test_p1_2_a_post_sweep_catch_up_that_proves_nothing_blocks_the_seed(self):
        # r8 put the seed after a complete sweep whatever the catch-up answered (None, throttled, an error)
        events = []
        self.gh.add(1, T0 - timedelta(hours=1), [('proofs/a.lean', 'ADDED')])
        store = FakeStore(events)
        site = FakeSite(lambda: T0 + timedelta(minutes=5))
        site.events = events
        answers = self.run_with_view(store, site, T0 + timedelta(minutes=5), catch_up=lambda *a, **k: None)
        self.assertIn('complete', events)
        self.assertNotIn('seed', events)
        self.assertIn('catch-up-unproven', answers)
        self.assertEqual(store.state['caught_up_sweep'], 0)
        self.assertIsNone(site.read(['proofs/a.lean']))

    def test_p1_4_a_store_that_cannot_be_published_invalidates_the_site(self):
        # r8: 'hidden' (or no-complete-sweep, or a failed step) put nothing, and the site went on reading the old
        # seed as known. r9: {"invalidate": true}; unknown until a later seed completes.
        site = FakeSite(lambda: T0)
        sender = ledger.Sender(site, clock=lambda: T0)
        current = [view(T0 - timedelta(minutes=5))]
        with patch.object(ledger, 'store_view', side_effect=lambda db: current[0]), \
                patch.object(ledger, 'ledger_rows', side_effect=lambda db, prs=None: [
                    row('proofs/a.lean', T0 - timedelta(hours=1), 5)]):
            self.assertEqual(sender.send(None), 'put')
            self.assertIsNotNone(site.read(['proofs/a.lean']))
            current[0] = view(T0 - timedelta(minutes=4), hidden=[dict(pr=7, reason='too-many-files')])
            self.assertEqual(sender.send(None), 'hidden')
            self.assertEqual(site.posts[-1], dict(invalidate=True, reason='hidden'))
            self.assertIsNone(site.read(['proofs/a.lean']))
            self.assertEqual(sender.send(None), 'hidden')     # acknowledged once: not posted again
            self.assertEqual(sum('invalidate' in p for p in site.posts), 1)
            with self.assertRaises(ledger.SiteConflict):     # a delta cannot clear it
                site(self.chunk(site.gen + 1, [], seed=False, base=site.done_gen, through=ledger.iso_ms(T0),
                                epoch=site.epoch))
            self.assertEqual(site.refused[-1], 'seed_required')
            current[0] = view(T0 - timedelta(minutes=3))
            sender.dirty.add(5)
            self.assertEqual(sender.send(None), 'put')
            self.assertTrue(site.posts[-1]['seed'])
            self.assertIsNotNone(site.read(['proofs/a.lean']))
            self.assertEqual(sender.send(None, doubt='step-failed'), 'step-failed')   # a failed step of the cycle
            self.assertIsNone(site.read(['proofs/a.lean']))

    def test_p1_6_merged_paths_are_freed_by_the_sites_usable_main_only(self):
        # r8 released a merged PR in the SENDER on a compare against a mainSha up to 10 min old (MAIN_FRESH), not
        # bound to the site's usable main. r9: no sender release at all; the site frees a merged row only while its
        # own main is usable (confirmed within MAIN_USABLE) and has the PR's final blob at that path.
        for gone in ('compare_contains', 'MAIN_FRESH', 'MERGE_HOLD', 'CLOSED_SQL'):
            self.assertFalse(hasattr(ledger, gone), gone)
        now = [T0]
        site = FakeSite(lambda: now[0])
        sender = ledger.Sender(site, clock=lambda: now[0])
        merged = row('proofs/m.lean', T0 - timedelta(hours=1), 9, merged=True, blob='c' * 40)
        gone = row('proofs/d.lean', T0 - timedelta(hours=1), 9, merged=True, blob=None)   # the PR deleted it
        with patch.object(ledger, 'store_view', side_effect=lambda db: view(now[0] - timedelta(minutes=5))), \
                patch.object(ledger, 'ledger_rows', side_effect=lambda db, prs=None: [merged, gone]):
            site.main_blobs = {'proofs/d.lean': 'd' * 40}
            self.assertEqual(sender.send(None), 'put')
        self.assertEqual(site.posts[-1]['rows'], [ledger.wire(merged), ledger.wire(gone)])
        paths = ['proofs/m.lean', 'proofs/d.lean']
        self.assertEqual(site.read(paths), {p: ledger.iso_ms(T0 - timedelta(hours=1)) for p in paths})
        site.main_blobs = {'proofs/m.lean': 'c' * 40}          # the site's main now has the merge's final blobs
        self.assertEqual(site.read(paths), {'proofs/m.lean': None, 'proofs/d.lean': None})
        site.main_observed_at = T0 - timedelta(minutes=31)    # not confirmed for 31 min: not usable, unknown
        self.assertIsNone(site.read(paths))
        self.assertIsNone(site.answer()['mainSha'])           # explicit null
        site.main_observed_at, site.main_blobs = T0, {'proofs/m.lean': 'f' * 40}   # main changed the path since
        self.assertEqual(site.read(paths)['proofs/m.lean'], ledger.iso_ms(T0 - timedelta(hours=1)))

    def test_p1_8_a_pr_the_by_number_read_cannot_return_fails_the_catch_up(self):
        # r8 skipped a PR whose node came back null (`continue`) and still raised the watermark over its new path
        self.store.state.update(complete_sweep=1, through_at=z(T0 - timedelta(minutes=5)))
        self.gh.add(1, T0 - timedelta(hours=1), [('proofs/a.lean', 'ADDED')], updated=T0 - timedelta(minutes=1))
        self.gh.add(2, T0 - timedelta(hours=1), [('proofs/b.lean', 'ADDED')], updated=T0 - timedelta(minutes=1))
        self.gh.unreadable.add(2)
        with self.assertRaises(RuntimeError):
            ledger.catch_up(self.root, 'o/r', ledger.LedgerBudget(), self.gh, self.store, self.pager, 'f' * 40,
                            clock=lambda: T0)
        self.assertEqual(self.store.catchups, [])
        self.assertEqual(self.store.state['through_at'], z(T0 - timedelta(minutes=5)))

    def test_p1_3_a_merged_pr_is_recorded_with_its_final_list_and_blobs(self):
        # read after the merge: the files of the merged PR (a push just before the merge included) and the blob of
        # each at the merge commit; recorded at the merge commit (head = merge oid)
        self.store.state.update(complete_sweep=1, through_at=z(T0 - timedelta(minutes=5)))
        self.gh.add(9, T0 - timedelta(hours=1), [('proofs/a.lean', 'ADDED'), ('proofs/late.lean', 'ADDED'),
                                                 ('proofs/old.lean', 'DELETED')])
        self.gh.merge(9, T0 - timedelta(minutes=1), 'c' * 40)
        got = ledger.catch_up(self.root, 'o/r', ledger.LedgerBudget(), self.gh, self.store, self.pager, 'f' * 40,
                              clock=lambda: T0)
        self.assertEqual(got[1], [9])
        pr = self.store.catchups[0]['prs'][0]
        self.assertEqual(pr['gone'], dict(state='MERGED', merged_at=ledger.iso_ms(T0 - timedelta(minutes=1)),
                                          merge_oid='c' * 40))
        self.assertEqual(pr['head'], 'c' * 40)
        self.assertEqual(pr['files'], [
            dict(path='proofs/a.lean', blob=blob_of(9, 'proofs/a.lean'), reason='merged-present'),
            dict(path='proofs/late.lean', blob=blob_of(9, 'proofs/late.lean'), reason='merged-present'),
            dict(path='proofs/old.lean', blob=None, reason='merged-absent')])
        self.assertIn('states:[OPEN,CLOSED,MERGED]', ledger.CATCHUP_QUERY)

    def test_p1_3_bootstrap_lookback_covers_every_merge_a_usable_site_main_may_lack(self):
        self.assertGreaterEqual(ledger.MERGE_LOOKBACK, ledger.MAIN_USABLE + 2 * ledger.MARGIN)
        self.assertEqual(FakeSite.MAIN_USABLE, timedelta(seconds=ledger.MAIN_USABLE))
        doc = (ROOT / 'docs/pr-ledger-put.md').read_text()
        self.assertTrue(f'{ledger.MAIN_USABLE // 60} min' in doc, 'the contract names MAIN_USABLE')

    # --- P2 ----------------------------------------------------------------------------------------------------------
    def test_p2_abuse_detection_is_a_throttle(self):
        with self.assertRaises(ingest.Throttled):
            ingest.note_github(self.root, 'gh: You have triggered an abuse detection mechanism. Please wait.')

    def test_p2_a_burst_of_more_than_100_updates_settles(self):
        # r8: more than 100 PRs updated within one pass's window never fit one request; every pass of the catch-up
        # (back to back) saw the same burst, and the watermark stalled. r9: a pass of several requests waits
        # PASS_PAUSE before the next, so the window moves past the burst.
        self.store.state.update(complete_sweep=1, through_at=z(T0 - timedelta(minutes=2)))
        for n in range(1, 102):
            self.gh.add(n, T0 - timedelta(hours=2), [(f'proofs/p{n}.lean', 'ADDED')],
                        updated=T0 - timedelta(seconds=60) + timedelta(milliseconds=500 * n))
        clock = [T0]

        def sleep(seconds):
            clock[0] += timedelta(seconds=seconds)
        got = ledger.catch_up(self.root, 'o/r', ledger.LedgerBudget(), self.gh, self.store,
                              ledger.Pager(ledger.LIGHT_START, no_sleep, ledger.LIGHT_MIN, ledger.LIGHT_MAX),
                              'f' * 40, clock=lambda: clock[0], sleep=sleep)
        self.assertIsNotNone(got)
        self.assertEqual(sorted(got[1]), list(range(1, 102)))

    def test_p2_oidc_audience_once_and_https_site_only(self):
        self.assertEqual(ledger.audience_url('https://tok.test/x?a=1'), 'https://tok.test/x?a=1&audience=lefttosolve.com')
        self.assertEqual(ledger.audience_url('https://tok.test/x'), 'https://tok.test/x?audience=lefttosolve.com')
        self.assertEqual(ledger.audience_url('https://tok.test/x?audience=other&b=2'),
                         'https://tok.test/x?b=2&audience=lefttosolve.com')
        for bad in ('http://lefttosolve.com', 'https://lefttosolve.com/', 'https://a.test/x', 'ftp://a', 'https://'):
            with self.assertRaises(ledger.SiteRefused, msg=bad):
                ledger.site_url(bad)
            with patch.dict(os.environ, OMA_SITE=bad), self.assertRaises(ledger.SiteRefused):
                ledger.site_post(dict(probe=True), token=lambda: 'jwt')
        self.assertEqual(ledger.site_url('https://site.test:8443'), 'https://site.test:8443/api/queue')
        with patch.dict(os.environ, ACTIONS_ID_TOKEN_REQUEST_URL='https://tok.test/x?a=1',
                        ACTIONS_ID_TOKEN_REQUEST_TOKEN='b'), \
                patch.object(ledger.urllib.request, 'urlopen') as uo:
            uo.return_value.__enter__.return_value = __import__('io').BytesIO(b'{"value": "jwt"}')
            self.assertEqual(ledger.oidc_token(), 'jwt')
            self.assertEqual(uo.call_args[0][0].full_url, 'https://tok.test/x?a=1&audience=lefttosolve.com')

    def test_p2_needs_040_checks_the_revision_and_the_grants(self):
        for needed in ("has_table_privilege('merger_handoff.pr_ingest_gone'", "'caught_up_sweep'", "'absent_at'"):
            self.assertIn(needed, ledger.NEEDS_040)
        self.assertIn('revision >= 7', ledger.REVISION_040)
        self.assertEqual(ledger.exit_code(['no-040']), 6)


class ContractVectorTest(unittest.TestCase):
    """docs/pr-ledger-put.md section 11, verbatim (r10, review P1-10): every vector line against FakeSite, the
    reference receiver. r9's vectors 5 (a null filing with pr 5: a 400, not a 200) and 7 (a final part 1/2 whose
    through_at is valid: not a 400) were wrong; they are fixed and run here."""
    def vectors(self):
        doc = (ROOT / 'docs/pr-ledger-put.md').read_text()
        block = doc.split('<!-- contract-11-vectors -->', 1)[1].split('```jsonl\n', 1)[1].split('```', 1)[0]
        return [json.loads(line) for line in block.splitlines() if line.strip()]

    def test_every_vector_of_the_contract(self):
        vectors = self.vectors()
        self.assertEqual([v['n'] for v in vectors], list(range(1, len(vectors) + 1)))
        self.assertGreaterEqual(len(vectors), 24)
        now = [None]
        site = FakeSite(lambda: now[0])
        for v in vectors:
            with self.subTest(n=v['n']):
                if 'now' in v:
                    now[0] = ingest.timestamp(v['now'])
                main = v.get('main', {})
                if 'blobs' in main:
                    site.main_blobs = dict(main['blobs'])
                if 'observed' in main:
                    site.main_observed_at = (None if main['observed'] is None
                                             else now[0] - timedelta(minutes=main['observed']))
                if 'request' in v:
                    status, got = 200, None
                    try:
                        got = site(json.loads(json.dumps(v['request'])))
                    except ledger.SiteRefused:
                        status = 400
                    except ledger.SiteConflict:
                        status = 409
                    self.assertEqual(status, v['status'])
                    if status == 409:
                        self.assertEqual(site.refused[-1], v['error'])
                    for key, want in v.get('answer', {}).items():
                        self.assertEqual(got[key], want, key)
                if 'read' in v:
                    paths = sorted(v['read']) if isinstance(v['read'], dict) else ['proofs/a.lean']
                    at = ingest.timestamp(v['read_at']) if 'read_at' in v else site.through   # contract 11
                    got = site.read(paths, received_at=at)
                    if v['read'] == 'unknown':
                        self.assertIsNone(got)
                    else:
                        self.assertEqual(got, v['read'])


class R9ReviewTest(unittest.TestCase):
    """pr-ingest r9 review (Codex + Neon): each P1 the offline tests can show; the store ones are in
    tests/test_pr_ledger_store.py (R9ReviewStoreTest)."""
    def setUp(self):
        self.now = T0
        self.site = FakeSite(lambda: self.now)
        self.current = view(T0 - timedelta(minutes=5))
        self.rows = [row('proofs/a.lean', T0 - timedelta(hours=1), 5)]
        for p in (patch.object(ledger, 'store_view', side_effect=lambda db: self.current),
                  patch.object(ledger, 'ledger_rows', side_effect=lambda db, prs=None: list(self.rows))):
            p.start()
            self.addCleanup(p.stop)
        self.sender = ledger.Sender(self.site, clock=lambda: self.now)
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        (self.root / 'base/.github').mkdir(parents=True)

    def test_p1_1_a_lost_seed_answer_never_suppresses_the_next_invalidate(self):
        # r9: forget() kept invalid = True, so after a seed whose final answer was lost (the seed landed: the site
        # reads known) the next doubt made 0 requests and the site stayed readable
        self.assertEqual(self.sender.send(None), 'put')
        self.assertEqual(self.sender.send(None, doubt='step-failed'), 'step-failed')   # invalidated: unknown
        self.assertIsNone(self.site.read(['proofs/a.lean']))
        real = self.site

        def lose_final(body):
            got = real(body)
            if body.get('final'):
                raise ledger.SiteBusy('timed out')   # the seed landed, its answer did not
            return got
        self.sender.post = lose_final
        self.assertEqual(self.sender.send(None), 'busy')
        self.assertIsNotNone(self.site.read(['proofs/a.lean']))   # the seed landed: known
        self.sender.post = real
        before = len(self.site.posts)
        self.assertEqual(self.sender.send(None, doubt='catch-up-unproven'), 'catch-up-unproven')
        self.assertIn(dict(invalidate=True, reason='catch-up-unproven'), self.site.posts[before:])
        self.assertIsNone(self.site.read(['proofs/a.lean']))       # r9: still known (0 requests)

    def test_p1_1_a_chunk_prepared_before_an_invalidate_never_lands_after_it(self):
        # a seed prepared under one epoch, delayed (its request still in flight), arrives after an invalidate: the
        # site refuses it (409 stale_epoch) and keeps reading unknown. r9 had no epoch: the late seed made it known
        delayed = []

        def hold_back(body):
            if 'gen' in body:
                delayed.append(body)
                raise ledger.SiteBusy('timed out')   # sent, not delivered yet
            return self.site(body)
        self.sender.post = hold_back
        self.assertEqual(self.sender.send(None), 'busy')
        self.sender.post = self.site
        self.assertEqual(self.sender.send(None, doubt='step-failed'), 'step-failed')
        self.assertIsNone(self.site.read(['proofs/a.lean']))
        try:
            self.site(delayed[0])   # the network delivers it now
        except ledger.SiteConflict:
            pass
        self.assertIsNone(self.site.read(['proofs/a.lean']))       # r9: known again on a voided seed
        if ledger.CONTRACT >= 10:
            self.assertEqual(self.site.refused[-1], 'stale_epoch')
            self.assertIn('epoch', delayed[0])

    def test_p1_2_a_doubt_invalidates_before_any_database_read(self):
        # r9: send(doubt) read the store first (store_view), outside READ_ERRORS: a database outage made 0
        # invalidates and the run died with the site readable
        self.assertEqual(self.sender.send(None), 'put')
        with patch.object(ledger, 'store_view', side_effect=RuntimeError('psql: connection refused')):
            try:
                got = self.sender.send(None, doubt='step-failed')
            except RuntimeError:
                got = 'raised'
            self.assertEqual(got, 'step-failed')
            self.assertIsNone(self.site.read(['proofs/a.lean']))
            if ledger.CONTRACT >= 10:   # the store unreadable without any doubt: an invalidate too
                before = len(self.site.posts)
                self.assertEqual(self.sender.send(None), 'store-unreadable')
                self.assertNotIn('invalidate', str(self.site.posts[before:]))   # (acknowledged, nothing since)
                self.sender.forget()
                self.assertEqual(self.sender.send(None), 'store-unreadable')
                self.assertEqual(self.site.posts[-1], dict(invalidate=True, reason='store-unreadable'))

    def run_once(self, db, sender, sleep=no_sleep):
        ticks = iter(range(0, 10**6, 7))
        return ledger.run(self.root, 'o/r', 1, 'f' * 40, read=FakeGitHub(), db=db, sender=sender,
                          clock=lambda: self.now, monotonic=lambda: next(ticks), sleep=sleep)

    def test_p1_2_a_run_without_040_or_that_aborts_invalidates_the_site(self):
        # r9: exit 6 (040 missing or not granted) returned before any post, and an error or a signal ended the run
        # without one: the site went on reading the last seed
        store = FakeStore()
        self.assertEqual(self.sender.send(None), 'put')
        self.assertIsNotNone(self.site.read(['proofs/a.lean']))
        db = lambda q, **k: 'f' if q == ledger.NEEDS_040 else store(q, **k)   # noqa: E731
        self.assertIn('no-040', self.run_once(db, self.sender))
        self.assertIsNone(self.site.read(['proofs/a.lean']))
        self.assertEqual(self.sender.send(None), 'put')
        self.assertIsNotNone(self.site.read(['proofs/a.lean']))

        def killed(seconds):
            raise SystemExit(143)   # SIGTERM (main() turns it into SystemExit)
        with self.assertRaises(SystemExit):
            self.run_once(store, self.sender, sleep=killed)
        self.assertIsNone(self.site.read(['proofs/a.lean']))

    def test_p2_rate_limited_keeps_points_and_reset_time(self):
        out = json.dumps(dict(errors=[dict(type='RATE_LIMITED', message='x')],
                              data=dict(rateLimit=dict(remaining=0, cost=1, resetAt='2026-12-18T13:00:00Z'))))
        budget = ledger.LedgerBudget()
        with patch.object(subprocess, 'run', return_value=subprocess.CompletedProcess([], 0, out, '')), \
                self.assertRaises(ingest.Throttled):
            ingest.graphql('o/r', ledger.LIST_QUERY, {}, self.root, budget)
        self.assertEqual((budget.points, budget.reset_at), (0, '2026-12-18T13:00:00Z'))   # r9: (None, None)

    def test_p2_the_merge_lookback_is_read_once_after_a_reset_not_every_catch_up(self):
        gh, store = FakeGitHub(), FakeStore()
        store.state.update(complete_sweep=1, through_at=z(T0))
        for i in range(150):   # merged 30-60 min before the watermark: inside the 64 min lookback
            gh.add(100 + i, T0 - timedelta(hours=3), [(f'proofs/m{i}.lean', 'ADDED')])
            gh.merge(100 + i, T0 - timedelta(minutes=30 + i % 30), f'{100 + i:040x}')
        sleeps = []
        pager = ledger.Pager(ledger.LIGHT_START, lambda s: None, ledger.LIGHT_MIN, ledger.LIGHT_MAX)
        got = ledger.catch_up(self.root, 'o/r', ledger.LedgerBudget(), gh, store, pager, 'f' * 40,
                              clock=lambda: T0 + timedelta(minutes=1), sleep=sleeps.append)
        self.assertIsNotNone(got)                       # the first (bootstrap) catch-up reads them
        self.assertIn(ledger.PASS_PAUSE, sleeps)
        sleeps.clear()
        self.assertGreaterEqual(store.state['caught_up_sweep'], 1)
        got = ledger.catch_up(self.root, 'o/r', ledger.LedgerBudget(), gh, store, pager, 'f' * 40,
                              clock=lambda: T0 + timedelta(minutes=2), sleep=sleeps.append)
        self.assertIsNotNone(got)
        self.assertEqual(sleeps, [])                    # r9: 64 min of merges every time: a pass pause each

    def test_p2_every_sweep_page_is_followed_by_the_put(self):
        # r9 ran sweep pages until the next catch-up (up to 5 min) before putting anything
        gh, events = FakeGitHub(), []
        for i in range(60):   # three listing pages (25 a page)
            gh.add(i + 1, T0 - timedelta(hours=3, minutes=-i), [(f'proofs/p{i}.lean', 'ADDED')])
        store = FakeStore(events)
        site = FakeSite(lambda: T0 + timedelta(minutes=5))
        site.events = events
        sender = ledger.Sender(site, clock=lambda: T0 + timedelta(minutes=5))
        send = sender.send
        sender.send = lambda *a, **k: (events.append('send'), send(*a, **k))[1]

        def current(db):
            s = store.state
            return view(ingest.timestamp(s['through_at']) if s['through_at'] else None, s['complete_sweep'],
                        caught_up=s['caught_up_sweep'] >= s['complete_sweep'])
        ticks = iter(range(0, 10**6, 1))
        with patch.object(ledger, 'store_view', side_effect=current):
            ledger.run(self.root, 'o/r', 1, 'f' * 40, read=gh, db=store, sender=sender,
                       clock=lambda: T0 + timedelta(minutes=5), monotonic=lambda: next(ticks), sleep=no_sleep)
        pages = [i for i, e in enumerate(events) if e == 'page']
        self.assertGreaterEqual(len(pages), 2)
        for a, b in zip(pages, pages[1:]):
            self.assertIn('send', events[a:b], events)   # r9: page, page, complete, then the put


class R10ReviewTest(unittest.TestCase):
    """pr-ingest r10 review (Codex + Neon), fixed in r11: the sender-side items the offline tests can show; the store
    ones are in tests/test_pr_ledger_store.py and tests/test_pr_ingest_store.py (test_r11_* / test_040_r11_*)."""
    def setUp(self):
        self.now = T0
        self.site = FakeSite(lambda: self.now)
        self.current = view(T0 - timedelta(minutes=5))
        self.rows = [row('proofs/a.lean', T0 - timedelta(hours=1), 5)]
        for p in (patch.object(ledger, 'store_view', side_effect=lambda db: self.current),
                  patch.object(ledger, 'ledger_rows', side_effect=lambda db, prs=None: list(self.rows))):
            p.start()
            self.addCleanup(p.stop)
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        (self.root / 'base/.github').mkdir(parents=True)

    def sender(self, post=None):
        return ledger.Sender(post or self.site, clock=lambda: self.now)

    def test_p1_b_two_senders_racing_never_leave_a_doubt_unposted(self):
        # r10: absorb() kept invalid = True when a probe saw another sender's seed (seeded: true), so A's next doubt
        # made no request and the site went on reading B's seed
        a, b = self.sender(), self.sender()
        self.assertEqual(a.send(None), 'put')
        self.assertEqual(a.send(None, doubt='step-failed'), 'step-failed')      # A: acknowledged
        self.assertEqual(b.send(None, full=True), 'put')                         # B seeds: the site reads known
        self.assertIsNotNone(self.site.read(['proofs/a.lean']))
        self.current = view(T0 - timedelta(minutes=4), hidden=[dict(pr=7, reason='too-many-files')])
        self.assertEqual(a.send(None), 'hidden')                                 # A's probe sees seeded: true
        self.assertEqual(self.site.posts[-1], dict(invalidate=True, reason='hidden'))
        self.assertIsNone(self.site.read(['proofs/a.lean']))
        self.current = view(T0 - timedelta(minutes=3))
        self.assertEqual(b.send(None, full=True), 'put')                         # B seeds again
        self.assertEqual(a.send(None, doubt='catch-up-unproven'), 'catch-up-unproven')   # a doubt: no probe in r10
        self.assertEqual(self.site.posts[-1], dict(invalidate=True, reason='catch-up-unproven'))
        self.assertIsNone(self.site.read(['proofs/a.lean']))
        before = len(self.site.posts)
        self.assertEqual(a.send(None, doubt='catch-up-unproven'), 'catch-up-unproven')   # still acknowledged
        self.assertEqual(self.site.posts[before:], [dict(probe=True)])

    def test_p1_e_an_invalidate_counts_only_with_a_greater_epoch_even_before_any_probe(self):
        # r10: a sender that had not probed yet (a doubt or no-040 at the start of a run, or a shutdown) took any
        # seeded: false answer as acknowledged, whatever its epoch
        def same_epoch(body):
            got = self.site(body)
            if 'invalidate' in body:
                got['epoch'] -= 1   # an answer that did not come from a new invalidate
            return got
        self.assertEqual(self.sender().send(None), 'put')
        sender = self.sender(same_epoch)
        self.assertEqual(sender.send(None, doubt='step-failed'), 'busy')
        self.assertEqual(sender.owed, 'step-failed')
        self.assertEqual(self.sender().send(None, doubt='step-failed'), 'step-failed')

    def test_p1_e_a_run_ending_without_an_acknowledged_invalidate_exits_7(self):
        # r10: every invalidate of the run failed (no answer), and the run still ended 0 (done) while the site might
        # read the last seed
        self.assertEqual(self.sender().send(None), 'put')

        def lost(body):
            if 'invalidate' in body:
                raise ledger.SiteBusy('timed out')
            return self.site(body)
        self.current = view(None, 0)                    # nothing publishable all run: every cycle owes an invalidate
        ticks = iter(range(0, 10**6, 7))
        answers = ledger.run(self.root, 'o/r', 1, 'f' * 40, read=FakeGitHub(), db=FakeStore(), sender=self.sender(lost),
                             clock=lambda: self.now, monotonic=lambda: next(ticks), sleep=no_sleep)
        self.assertIn('busy', answers)
        self.assertEqual(ledger.exit_code(answers), 7)
        self.assertIsNotNone(self.site.read(['proofs/a.lean']))   # (what exit 7 warns about)

    def test_p1_e_a_stopped_ledger_leaves_the_site_reading_unknown_or_fails(self):
        # r10: any mode but shadow (the step before a 040 reset) ran nothing: the site went on reading the last seed
        self.assertEqual(self.sender().send(None), 'put')
        (self.root / 'base/.github/pr-ingest').write_text('off\n')
        real = ledger.Sender
        with patch.object(ledger, 'Sender', lambda: real(self.site, clock=lambda: self.now)), \
                patch.object(sys, 'argv', ['x', str(self.root), 'o/r']):
            self.assertEqual(ledger.main(), 0)
            self.assertIsNone(self.site.read(['proofs/a.lean']))
            invalidates = sum('invalidate' in p for p in self.site.posts)
            self.assertEqual(ledger.main(), 0)                       # r12 (P1-8): an invalidate every time
            self.assertEqual(sum('invalidate' in p for p in self.site.posts), invalidates + 1)
        self.assertEqual(self.sender().send(None, full=True), 'put')

        def busy(body):
            raise ledger.SiteBusy('HTTP 503')
        with patch.object(ledger, 'Sender', lambda: real(busy, clock=lambda: self.now)), \
                patch.object(sys, 'argv', ['x', str(self.root), 'o/r']):
            self.assertEqual(ledger.main(), 7)

    def test_p2_a_throttled_main_binding_is_the_runs_throttle_not_an_unverified_main(self):
        # r10: Throttled / OverBudget in bind_main became 'main-unverified' (and the run went on reading GitHub)
        store = FakeStore()
        store.state['verified_main'] = 'd' * 40
        for error, why in ((ingest.Throttled('429'), 'throttled'), (ingest.OverBudget('points'), 'budget')):
            def contains(a, d):
                raise error
            sender = ledger.Sender(self.site, clock=lambda: self.now, contains=contains)
            self.assertEqual(sender.send(store), why)
            self.assertEqual(self.site.posts[-1], dict(invalidate=True, reason=why))
            self.assertEqual(ledger.exit_code([why]), ledger.EXIT[why])

    def test_p2_the_rest_rename_source_is_pinned_to_the_graphql_head(self):
        # r10: REST pulls/{n}/files is the PR's CURRENT head; a push between the GraphQL and the REST reads gave
        # another head's previous_filename (same file count, same renamed paths): proofs/old.lean was never held
        gh = FakeGitHub()
        gh.add(1, T0 - timedelta(hours=1), [('proofs/new.lean', 'RENAMED')],
               renamed={'proofs/new.lean': 'proofs/old.lean'})
        node = gh.node(1)

        def push(variables):
            if 'page' in variables and gh.prs[1]['head'] == node['headRefOid']:
                gh.prs[1].update(head='e' * 40, renamed={'proofs/new.lean': 'proofs/other.lean'})
        gh.fail = push
        with self.assertRaises(RuntimeError):
            ledger.pr_row('o/r', node, self.root, ledger.LedgerBudget(), gh, T0, no_sleep)
        gh.fail = lambda variables: None
        got = ledger.pr_row('o/r', gh.node(1), self.root, ledger.LedgerBudget(), gh, T0, no_sleep)
        self.assertEqual(sorted(f['path'] for f in got['files']), ['proofs/new.lean', 'proofs/other.lean'])


class R11ReviewTest(unittest.TestCase):
    """pr-ingest r11 review (Codex + Neon, pair r11 + c11), fixed in r12: the sender-side items the offline tests can
    show; the store ones are tests/test_pr_ledger_store.py test_r12_*."""
    def setUp(self):
        self.now = T0
        self.site = FakeSite(lambda: self.now)
        self.current = view(T0 - timedelta(minutes=5))
        self.rows = [row('proofs/a.lean', T0 - timedelta(hours=1), 5)]
        for p in (patch.object(ledger, 'store_view', side_effect=lambda db: self.current),
                  patch.object(ledger, 'ledger_rows', side_effect=lambda db, prs=None: list(self.rows))):
            p.start()
            self.addCleanup(p.stop)
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        (self.root / 'base/.github').mkdir(parents=True)

    def sender(self, post=None, clock=None):
        return ledger.Sender(post or self.site, clock=clock or (lambda: self.now))

    def test_p1_2_a_delayed_seed_of_another_sender_never_replaces_a_later_seed(self):
        # A prepares a seed (its gen from a later clock), delayed on the wire; B seeds b.lean meanwhile. r11's seeds
        # named no base: A's seed then landed (higher gen, same epoch) and deleted B's hold of b.lean
        delayed = []

        def hold_back(body):
            if 'gen' in body:
                delayed.append(body)
                raise ledger.SiteBusy('timed out')   # sent, not delivered yet
            return self.site(body)
        a = self.sender(hold_back, clock=lambda: self.now + timedelta(seconds=1))
        self.assertEqual(a.send(None), 'busy')
        self.rows = [row('proofs/a.lean', T0 - timedelta(hours=1), 5), row('proofs/b.lean', T0 - timedelta(hours=1), 6)]
        self.assertEqual(self.sender().send(None), 'put')                           # B
        self.assertIsNotNone(self.site.read(['proofs/b.lean'])['proofs/b.lean'])
        self.assertGreater(delayed[0]['gen'], self.site.done_gen)
        with self.assertRaises(ledger.SiteConflict):
            self.site(delayed[0])                                                    # the network delivers A's
        self.assertEqual(self.site.refused[-1], 'base_gen')
        self.assertIsNotNone(self.site.read(['proofs/b.lean'])['proofs/b.lean'])     # r11: None (deleted)

    def test_p1_6_neither_side_takes_a_contract_10_peer(self):
        # r11 and c11 both said contract 10: an r10/r11 sender and a c10 receiver passed each other's checks
        self.assertEqual(ledger.CONTRACT, 11)
        old = self.sender(lambda body: dict(self.site(body), contract=10))
        self.assertEqual(old.send(None), 'refused')                                  # a contract-10 site: no put
        self.assertEqual([p for p in self.site.posts if 'gen' in p], [])
        self.assertEqual(self.sender().send(None), 'put')
        seed = [p for p in self.site.posts if 'gen' in p][-1]
        self.assertIsNotNone(seed['from_at'])
        old_chunk = {k: v for k, v in seed.items() if k != 'from_at'}                # a contract-10 sender's chunk
        with self.assertRaises(ledger.SiteRefused):
            self.site(dict(old_chunk, gen=self.site.gen + 1, base_gen=None))
        with self.assertRaises(ledger.SiteRefused):
            self.site(dict(old_chunk, gen=self.site.gen + 1, base_gen=self.site.done_gen))

    def test_p1_7_an_unacknowledged_invalidate_exits_7_before_any_other_code(self):
        # r11: exit_code ranked 3/4/5/6 first (a throttled run whose invalidate failed exited 3: no job failure)
        self.assertEqual(ledger.exit_code(['throttled', 'budget', 'read-errors', 'no-040', 'unacked']), 7)
        self.assertEqual(self.sender().send(None), 'put')

        def lost(body):
            if 'invalidate' in body:
                raise ledger.SiteBusy('timed out')
            return self.site(body)
        store = FakeStore()
        db = lambda q, **k: 'f' if q == ledger.NEEDS_040 else store(q, **k)   # noqa: E731
        ticks = iter(range(0, 10**6, 7))
        answers = ledger.run(self.root, 'o/r', 1, 'f' * 40, read=FakeGitHub(), db=db, sender=self.sender(lost),
                             clock=lambda: self.now, monotonic=lambda: next(ticks), sleep=no_sleep)
        self.assertIn('no-040', answers)
        self.assertEqual(ledger.exit_code(answers), 7)                              # r11: 6

    def test_p1_7_a_doubt_after_a_refusal_stays_owed(self):
        # r11: once puts stopped ('refused', e.g. a 400 on a chunk), invalidate() returned at once and dropped the
        # doubt: the run ended 0 while the site went on reading the last seed
        self.assertEqual(self.sender().send(None), 'put')

        def refuse_chunks(body):
            if 'gen' in body:
                raise ledger.SiteRefused('400 row')
            return self.site(body)
        sender = self.sender(refuse_chunks)
        self.rows = [row('proofs/a.lean', T0 - timedelta(hours=1), 5), row('proofs/b.lean', T0, 6)]
        self.assertEqual(sender.send(None, full=True), 'refused')
        self.assertEqual(sender.send(None, doubt='step-failed'), 'refused')
        self.assertEqual(sender.owed, 'refused')   # r13 (P2): owed from the refusal on (r12: from the doubt)
        self.assertEqual(ledger.unacked(sender), ['unacked'])

    def test_p1_7_the_invalidated_alert_only_after_the_acknowledgement(self):
        self.assertEqual(self.sender().send(None), 'put')

        def lost(body):
            if 'invalidate' in body:
                raise ledger.SiteBusy('timed out')
            return self.site(body)
        out = io.StringIO()
        with redirect_stdout(out):
            self.assertEqual(self.sender(lost).send(None, doubt='step-failed'), 'busy')
        self.assertNotIn('the site is invalidated', out.getvalue())                 # r11: printed before posting
        self.assertIn('not acknowledged', out.getvalue())
        out = io.StringIO()
        with redirect_stdout(out):
            self.assertEqual(self.sender().send(None, doubt='step-failed'), 'step-failed')
        self.assertIn('the site is invalidated', out.getvalue())

    def test_p1_8_the_shutdown_voids_a_first_seed_half_done(self):
        # a first seed's part 0 of 2 has landed (the site is unseeded, a generation in flight); its final chunk is
        # still on the wire. r11's shutdown saw seeded: false after a probe and returned true: the final chunk then
        # landed at the same epoch and the stopped ledger's seed was readable
        self.rows = [row(f'proofs/s{i}.lean', T0 - timedelta(hours=1), 3) for i in range(2500)]
        delayed = []

        def lose_final(body):
            if body.get('final'):
                delayed.append(body)
                raise ledger.SiteBusy('timed out')
            return self.site(body)
        self.assertEqual(self.sender(lose_final).send(None), 'busy')
        self.assertFalse(self.site.seeded)
        self.assertTrue(self.sender().shutdown('ledger-off'))
        try:
            self.site(delayed[0])
        except ledger.SiteConflict:
            pass
        self.assertIsNone(self.site.read(['proofs/s1.lean']))                        # r11: known (the late seed)
        self.assertEqual(self.site.refused[-1], 'stale_epoch')

    def test_p2_a_throttled_main_binding_stops_the_run_even_when_the_invalidate_fails(self):
        # r11: send() returned the failed invalidate's outcome ('busy'), so run_cycles did not stop on the throttle
        store = FakeStore()
        store.state['verified_main'] = 'd' * 40

        def contains(a, d):
            raise ingest.Throttled('429')

        def lost(body):
            if 'invalidate' in body:
                raise ledger.SiteBusy('timed out')
            return self.site(body)
        sender = ledger.Sender(lost, clock=lambda: self.now, contains=contains)
        self.assertEqual(sender.send(store), 'throttled')
        self.assertEqual(sender.owed, 'throttled')
        self.assertEqual(ledger.exit_code(['throttled'] + ledger.unacked(sender)), 7)

    def test_p2_the_rest_rename_source_is_pinned_to_the_graphql_base_too(self):
        # r11 pinned the REST pages to the GraphQL head only: a base that moved between the two reads gave another
        # diff's previous_filename (same count, same renamed paths): proofs/old.lean was never held
        gh = FakeGitHub()
        gh.add(1, T0 - timedelta(hours=1), [('proofs/new.lean', 'RENAMED')],
               renamed={'proofs/new.lean': 'proofs/old.lean'})
        node = gh.node(1)

        def rebase(variables):
            if 'page' in variables and gh.prs[1]['base_oid'] == node['baseRefOid']:
                gh.prs[1].update(base_oid='c' * 40, renamed={'proofs/new.lean': 'proofs/other.lean'})
        gh.fail = rebase
        with self.assertRaises(RuntimeError):
            ledger.pr_row('o/r', node, self.root, ledger.LedgerBudget(), gh, T0, no_sleep)
        gh.fail = lambda variables: None
        got = ledger.pr_row('o/r', gh.node(1), self.root, ledger.LedgerBudget(), gh, T0, no_sleep)
        self.assertEqual(sorted(f['path'] for f in got['files']), ['proofs/new.lean', 'proofs/other.lean'])


class R12ReviewTest(unittest.TestCase):
    """pr-ingest r12 review (Codex + Neon, against c11 and a receiver built to section 10), fixed in r13: the
    sender-side items the offline tests can show; the store ones are tests/test_pr_ledger_store.py test_r13_*."""
    def setUp(self):
        self.now = T0
        self.site = FakeSite(lambda: self.now)
        self.current = view(T0 - timedelta(minutes=5))
        self.rows = [row('proofs/a.lean', T0 - timedelta(hours=1), 5)]
        for p in (patch.object(ledger, 'store_view', side_effect=lambda db: self.current),
                  patch.object(ledger, 'ledger_rows', side_effect=lambda db, prs=None: list(self.rows))):
            p.start()
            self.addCleanup(p.stop)
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        (self.root / 'base/.github').mkdir(parents=True)

    def sender(self, post=None):
        return ledger.Sender(post or self.site, clock=lambda: self.now)

    def test_p1_2_a_delta_never_builds_on_another_senders_generation(self):
        # Codex: A seeds with coverage from 11:00 (a merged hold beside an open one filed at 11:00, r12 P1-5); B seeds
        # with coverage from 09:00 (its rows filed at 09:00); A, still full_sent, sent a delta on B's generation:
        # the site kept from 09:00 with A's 11:00 filing, and a 10:30 receipt read free
        at = lambda hour, minute=0: T0.replace(hour=hour, minute=minute)   # noqa: E731
        a, b = self.sender(), self.sender()
        self.current = view(T0 - timedelta(minutes=5), since=at(11))
        self.rows = [row('proofs/a.lean', at(11), 1)]
        self.assertEqual(a.send(None), 'put')
        self.current = view(T0 - timedelta(minutes=5), since=at(9))
        self.rows = [row('proofs/a.lean', at(9), 1)]
        self.assertEqual(b.send(None, full=True), 'put')                              # B replaces A's seed
        self.current = view(T0 - timedelta(minutes=5), since=at(11))
        self.rows = [row('proofs/a.lean', at(11), 1)]
        a.dirty.add(1)
        self.assertEqual(a.send(None), 'put')
        self.assertTrue(self.site.posts[-1]['seed'])                                   # r12: a delta on B's gen
        got = self.site.read(['proofs/a.lean'], received_at=at(10, 30))
        self.assertTrue(got is None or ingest.timestamp(got['proofs/a.lean']) <= at(10, 30), got)

    def test_p1_2_a_delta_never_carries_another_senders_store_claim(self):
        # Neon: B's catch-up recorded PR 9 (b.lean) in the shared store and moved its claim, then B's put failed;
        # A (no dirty PR) sent a 0-row delta under B's claim: b.lean read free at that claim
        a = self.sender()
        self.assertEqual(a.send(None), 'put')
        self.current = view(T0 - timedelta(minutes=2))                                 # B's claim
        self.rows = [row('proofs/a.lean', T0 - timedelta(hours=1), 5), row('proofs/b.lean', T0 - timedelta(minutes=3), 9)]
        self.assertEqual(self.sender(lambda body: (_ for _ in ()).throw(ledger.SiteBusy('503'))).send(None), 'busy')
        self.assertEqual(a.send(None), 'put')
        self.assertTrue(self.site.posts[-1]['seed'])                                   # r12: a 0-row delta
        self.assertIsNotNone(self.site.read(['proofs/b.lean'])['proofs/b.lean'])

    def test_p1_2_a_catch_up_after_another_senders_claim_is_not_ours(self):
        # the chain of claims: A's own catch-up moves the claim on from B's (PRs only B recorded are not in A's dirty
        # set): A's next put is a seed; once a seed was put, A's own catch-ups give deltas again
        a = self.sender()
        self.assertEqual(a.send(None), 'put')
        a.caught_up(ledger.iso_ms(T0 - timedelta(minutes=5)), T0 - timedelta(minutes=4))
        self.current = view(T0 - timedelta(minutes=4))
        a.dirty.add(5)
        self.assertEqual(a.send(None), 'put')
        self.assertFalse(self.site.posts[-1]['seed'])                                  # our own claim: a delta
        a.caught_up(ledger.iso_ms(T0 - timedelta(minutes=3)), T0 - timedelta(minutes=2))   # from B's 11:57 claim
        self.current = view(T0 - timedelta(minutes=2))
        a.dirty.add(5)
        self.assertEqual(a.send(None), 'put')
        self.assertTrue(self.site.posts[-1]['seed'])

    def test_p1_3_every_shutdown_posts_its_own_invalidate(self):
        # Codex: A shut down (epoch 1); B staged part 0 of a seed at epoch 1; A's second shutdown() saw its cached
        # acknowledgement (unseeded, same epoch) and returned true without posting: B's final chunk then landed and
        # the stopped ledger was readable
        a = self.sender()
        self.assertTrue(a.shutdown('ledger-off'))
        self.rows = [row(f'proofs/s{i}.lean', T0 - timedelta(hours=1), 3) for i in range(2500)]
        delayed = []

        def lose_final(body):
            if body.get('final'):
                delayed.append(body)
                raise ledger.SiteBusy('timed out')
            return self.site(body)
        self.assertEqual(self.sender(lose_final).send(None), 'busy')                   # B: part 0 of 2 staged
        epoch = self.site.epoch
        self.assertTrue(a.shutdown('ledger-off'))
        self.assertEqual(self.site.epoch, epoch + 1)                                    # r12: no post
        self.assertEqual(self.site.posts[-1], dict(invalidate=True, reason='ledger-off'))
        with self.assertRaises(ledger.SiteConflict):
            self.site(delayed[0])
        self.assertIsNone(self.site.read(['proofs/s1.lean']))

    def test_p2_a_refusal_at_the_probe_fails_the_run(self):
        # r12: a site answering contract 10 (or a 401) at the probe stopped the puts with an ALERT and the run exited
        # 0 while the site could go on reading an older seed
        self.assertEqual(self.sender().send(None), 'put')
        old = self.sender(lambda body: dict(self.site(body), contract=10))
        answers = [old.send(None), old.send(None)]   # every later cycle publishable: no doubt to owe
        self.assertEqual(answers, ['refused', 'refused'])
        self.assertEqual(ledger.exit_code(answers + ledger.unacked(old)), 7)      # r12: 0

    def test_p2_a_store_doubt_after_a_refusal_is_owed(self):
        # Neon: after a refused chunk, a store the sender cannot publish (hidden) set nothing owed: exit 0
        self.assertEqual(self.sender().send(None), 'put')

        def refuse_chunks(body):
            if 'gen' in body:
                raise ledger.SiteRefused('400 row')
            return self.site(body)
        sender = self.sender(refuse_chunks)
        sender.full_sent = False
        self.assertEqual(sender.send(None), 'refused')
        self.current = view(T0 - timedelta(minutes=4), hidden=[dict(pr=7, reason='too-many-files')])
        self.assertEqual(sender.send(None), 'refused')
        self.assertIsNotNone(sender.owed)
        self.assertEqual(ledger.unacked(sender), ['unacked'])

    def test_p1_1_no_sweep_page_before_the_bootstrap_catch_up(self):
        # Neon: the bootstrap catch-up failed once; the next cycles ran pages of a new sweep, which raised the store's
        # watermark, that catch-up's floor and the coverage start, past PRs closed in between (no page lists them)
        gh, store = FakeGitHub(), FakeStore()
        for i in range(150):   # updated now, every pass: more than one listing request, the catch-up never settles
            gh.add(i + 1, T0 - timedelta(hours=3, minutes=-i), [(f'proofs/p{i}.lean', 'ADDED')], updated=T0)
        store.state.update(complete_sweep=1, through_at=z(T0 - timedelta(minutes=30)))   # caught_up_sweep 0
        ticks = iter(range(0, 10**6, 1))
        answers = ledger.run(self.root, 'o/r', 10, 'f' * 40, read=gh, db=store, sender=self.sender(),
                             clock=lambda: self.now, monotonic=lambda: next(ticks), sleep=no_sleep)
        self.assertIn('catch-up-none', answers)
        self.assertEqual(store.pages, [], answers)                                     # r12: a new sweep's pages
        self.assertIn('bootstrap-wait', answers)


class SweepSpeedTest(unittest.TestCase):
    """The first sweep's pace: a bootstrap catch-up (no complete sweep yet) is not a failed step (no skipped page, no
    15-30 s pause), and each cycle's store reads go through one psql session, closed before any pause."""
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        (self.root / 'base/.github').mkdir(parents=True)
        self.gh, self.events = FakeGitHub(), []
        for i in range(60):   # three listing pages (25 a page)
            self.gh.add(i + 1, T0 - timedelta(hours=3, minutes=-i), [(f'proofs/p{i}.lean', 'ADDED')])
        self.store = FakeStore(self.events)
        self.site = FakeSite(lambda: T0 + timedelta(minutes=5))
        self.site.events = self.events

    def current(self, db):
        s = self.store.state
        return view(ingest.timestamp(s['through_at']) if s['through_at'] else None, s['complete_sweep'],
                    caught_up=s['caught_up_sweep'] >= s['complete_sweep'])

    def run_ledger(self, db=None, sleep=no_sleep, minutes=1, step=1):
        sender = ledger.Sender(self.site, clock=lambda: T0 + timedelta(minutes=5))
        ticks = iter(range(0, 10**6, step))
        with patch.object(ledger, 'store_view', side_effect=self.current), \
                patch.object(ledger, 'ledger_rows', side_effect=lambda db, prs=None: [
                    row('proofs/p0.lean', T0 - timedelta(hours=3), 1)]):
            return ledger.run(self.root, 'o/r', minutes, 'f' * 40, read=self.gh, db=db or self.store, sender=sender,
                              clock=lambda: T0 + timedelta(minutes=5), monotonic=lambda: next(ticks), sleep=sleep)

    def test_a_bootstrap_catch_up_neither_skips_the_page_nor_pauses(self):
        # r10 skipped the cycle's page and slept 15-30 s after every bootstrap catch-up (every CATCHUP_RETRY): about a
        # third of the first sweep's time. The site still reads unknown: the store has no complete sweep.
        with patch.object(ledger, 'retry_delay', return_value=0.0) as pause:
            answers = self.run_ledger()
        # (review fix 1: the bootstrap invalidates at once, before the page)
        self.assertEqual(answers[:4], ['catch-up-none', 'no-complete-sweep', 'page', 'no-complete-sweep'])
        self.assertNotIn('catch-up-unproven', answers)
        pause.assert_not_called()
        self.assertIn('complete', self.events)
        self.assertIn('seed', self.events)   # then the catch-up after the complete sweep, then the seed
        self.assertLess(self.events.index('complete'), self.events.index('catch-up'))
        self.assertLess(self.events.index('catch-up'), self.events.index('seed'))
        self.assertIsNotNone(self.site.read(['proofs/p0.lean']))

    def test_a_bootstrap_catch_up_still_invalidates_the_site(self):
        answers = self.run_ledger()
        first = self.events.index('page')
        self.assertIn('invalidate', self.events[:first + 3])
        self.assertIn(dict(invalidate=True, reason='no-complete-sweep'), self.site.posts)
        self.assertNotIn('catch-up-unproven', answers)

    def test_a_catch_up_that_fails_after_a_complete_sweep_is_still_a_doubt(self):
        self.store.state.update(complete_sweep=1, through_at=z(T0 - timedelta(minutes=10)))
        slept = []
        with patch.object(ledger, 'catch_up', return_value=None):
            answers = self.run_ledger(sleep=slept.append)
        self.assertIn('catch-up-unproven', answers)
        self.assertTrue(slept and 15 <= slept[0] <= 30, slept)
        self.assertNotIn('seed', self.events)

    def test_page_reads_failing_in_a_bootstrap_still_stop_after_5(self):
        # r10: each bootstrap catch-up (a cycle without an error) reset the count: failing pages looped all run
        self.gh.fail = lambda v: RuntimeError('502')
        answers = self.run_ledger(minutes=50, step=7)
        self.assertEqual(answers.count('failed'), 5)
        self.assertIn('read-errors', answers)

    def test_one_psql_session_a_cycle_closed_before_any_pause(self):
        import writer_admission
        inside, paused = [], []

        def sleep(seconds):
            paused.append(writer_admission._persistent)
        writes = []

        def db(query, **kwargs):   # the second page's write fails once: a failed step, then a pause
            inside.append((writer_admission._persistent, query.rstrip().endswith(';')))
            if 'pr_ingest_page' in query:
                writes.append(1)
                if len(writes) == 2:
                    raise RuntimeError('durable acknowledgement could not be confirmed')
            return self.store(query, **kwargs)
        self.run_ledger(db=db, sleep=sleep)
        in_cycles = inside[2:-2]   # the 040 checks before the cycles, the pace flush and coverage alert after them
        self.assertTrue(in_cycles and all(level >= 1 for level, _ in in_cycles), inside)
        self.assertTrue(all(ends for _, ends in in_cycles), 'a persistent store() refuses a query without its ;')
        self.assertTrue(paused, 'a failed cycle pauses')
        self.assertEqual(set(paused), {0})
        self.assertEqual(writer_admission._persistent, 0)

    # --- review of sweep-speed (Codex + Neon): the four fixes --------------------------------------------------------
    def seed_site(self):
        """An existing receiver seed (an earlier run's), readable before this run starts."""
        earlier = ledger.Sender(self.site, clock=lambda: T0 + timedelta(minutes=5))
        with patch.object(ledger, 'store_view', return_value=view(T0 - timedelta(minutes=10))), \
                patch.object(ledger, 'ledger_rows', return_value=[row('proofs/p0.lean', T0 - timedelta(hours=3), 1)]):
            self.assertEqual(earlier.send(None), 'put')
        self.assertIsNotNone(self.site.read(['proofs/p0.lean']))

    def test_fix1_an_existing_seed_is_invalidated_before_the_bootstrap_page(self):
        # review 1: the bootstrap catch-up returned None without a doubt, so its vanished reads and the cycle's page
        # ran while the site still read the earlier seed; send() invalidated only after them
        self.seed_site()
        readable = []

        def listed(variables):   # every GitHub request of the bootstrap: may the site still read the old seed?
            if 'complete' not in self.events:
                readable.append(self.site.read(['proofs/p0.lean']) is not None)
        self.gh.fail = listed
        self.run_ledger()
        self.assertTrue(readable)
        self.assertFalse(any(readable), 'the site read the old seed while the bootstrap listed')
        self.assertLess(self.events.index('invalidate'), self.events.index('page'))

    def test_fix2_no_probe_while_nothing_can_be_published(self):
        # review 2: during the bootstrap every cycle probed the site (~1,800 POSTs an hour) for nothing to publish
        for i in range(60, 400):
            self.gh.add(i + 1, T0 - timedelta(hours=2, minutes=-i % 50), [(f'proofs/p{i}.lean', 'ADDED')])
        self.run_ledger()
        before = self.events[:self.events.index('complete')]
        self.assertGreater(before.count('page'), 8)
        self.assertLessEqual(before.count('probe'), 1, before)       # the first invalidate's probe only
        self.assertEqual(before.count('invalidate'), 1, before)

    def test_fix2_the_hourly_pace_is_kept_in_the_store_across_runs(self):
        # review 2: the 1,500 requests were a per-run budget: a faster run, re-dispatched at once, had no hourly cap
        spent = dict(github=0, site=0)

        def pace(query):   # PACE_SQL on the store: this run's deltas added to the hour's (the hour started 60 s ago)
            github, site = map(int, re.findall(r'END \+ (\d+)', query))
            spent.update(github=spent['github'] + github, site=spent['site'] + site)
            return dict(spent, hour=z(T0), at=z(T0 + timedelta(seconds=60)))
        self.store.pace = pace
        first = self.run_ledger()
        self.assertNotIn('paced', first[:3])
        self.assertEqual(spent['github'], len(self.gh.calls))        # every request of the run is in the store
        self.assertGreater(spent['site'], 0)
        spent['github'] += 400   # other runs this hour: the next run (a restart) is ahead of the pace
        slept, calls = [], len(self.gh.calls)
        second = self.run_ledger(sleep=slept.append)
        self.assertEqual(second[0], 'paced')
        self.assertEqual(len(self.gh.calls), calls, 'a paced run requests nothing while it waits')
        want = (spent['github'] / ledger.HOURLY_GITHUB - ledger.PACE_SLACK) * 3600 - 60
        self.assertAlmostEqual(slept[0], min(want, 59.0), delta=1)   # bounded by the run's own end (1 min)

    def test_fix2_the_hourly_github_cap_stops_the_listing_until_the_next_hour(self):
        self.store.pace = lambda query: dict(github=ledger.HOURLY_GITHUB, site=0, hour=z(T0), at=z(T0))
        answers = self.run_ledger()
        self.assertIn('budget', answers)
        self.assertEqual(ledger.exit_code(answers), 4)
        self.assertEqual(self.gh.calls, [])
        self.assertEqual((self.root / ledger.RESET_FILE).read_text().strip(), '2026-12-18T13:00:00.000Z')

    def test_fix3_an_invalidate_the_store_needs_is_owed_even_when_the_probe_fails(self):
        # review 3: a store that cannot be published went through send()'s probe; a failed probe returned 'busy'
        # and owed nothing, so the run ended green (exit 5 or 0) while the site kept reading the old seed
        self.seed_site()

        def down(body):
            raise ledger.SiteBusy('503')
        sender = ledger.Sender(down, clock=lambda: T0 + timedelta(minutes=5))
        with patch.object(ledger, 'store_view', return_value=view(T0 - timedelta(minutes=10), caught_up=False)):
            self.assertEqual(sender.send(None), 'busy')
        self.assertEqual(sender.owed, 'not-caught-up')
        self.assertEqual(ledger.exit_code(['read-errors'] + ledger.unacked(sender)), 7)

    def test_fix3_read_errors_with_an_owed_invalidate_exit_7_not_5(self):
        self.seed_site()
        self.gh.fail = lambda v: RuntimeError('502')
        self.site.after_post = None

        def down(body):
            raise ledger.SiteBusy('503')
        ticks = iter(range(0, 10**6, 7))
        with patch.object(ledger, 'store_view', side_effect=self.current):
            answers = ledger.run(self.root, 'o/r', 50, 'f' * 40, read=self.gh, db=self.store,
                                 sender=ledger.Sender(down, clock=lambda: T0 + timedelta(minutes=5)),
                                 clock=lambda: T0 + timedelta(minutes=5), monotonic=lambda: next(ticks),
                                 sleep=no_sleep)
        self.assertIn('read-errors', answers)
        self.assertEqual(answers[-1], 'unacked')
        self.assertEqual(ledger.exit_code(answers), 7)

    def test_fix4_no_psql_session_is_held_through_a_wait_inside_a_cycle(self):
        # review 4: the session stayed open through the catch-up's pass pauses and the pager's 15-30 s retries
        import writer_admission
        opened, during = [], []

        class Session:   # the persistent psql session, answering from the fake store
            def __init__(self):
                self.used, self.process, self.closed = 0.0, self, False
                opened.append(self)

            def poll(self):
                return 0 if self.closed else None

            def run(inner, query, timeout=8):
                return self.store(query)

            def close(self):
                self.closed = True
        failed = []

        def fail(variables):   # the first listing request fails once: the pager waits 15-30 s, then retries
            if not failed:
                failed.append(1)
                return RuntimeError('502')
        self.gh.fail = fail
        def db(query, **kwargs):   # the cycles' store() goes through the (fake) persistent session
            return (writer_admission.store if writer_admission._persistent else self.store)(query, **kwargs)
        with patch.object(writer_admission, 'Session', Session), \
                patch.object(writer_admission, '_session', None):
            self.run_ledger(db=db, sleep=lambda s: during.append(writer_admission._session))
        self.assertTrue(during, 'the pager waited')
        self.assertEqual(during, [None] * len(during), 'a wait held a psql session')
        self.assertGreater(len(opened), 1)
        self.assertTrue(all(s.closed for s in opened))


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
        self.assertEqual(len(scripts), 4)
        for script in scripts:
            self.assertEqual(script.strip().splitlines()[0], 'set -euo pipefail')

    def test_oidc_note_kept(self):
        self.assertIn('pr-ingest.yml@refs/heads/main', self.text)
        self.assertIn('id-token: write', self.text)


class SwitchTest(unittest.TestCase):
    def test_only_shadow_runs(self):
        site, real = FakeSite(lambda: T0), ledger.Sender   # (r11: a mode but shadow shuts the sender down first)
        with TemporaryDirectory() as tmp, patch.object(ledger, 'Sender', lambda: real(site, clock=lambda: T0)):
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
