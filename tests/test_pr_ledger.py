"""Offline PR ledger (listing only) and sender regressions: GitHub GraphQL, the site and the store are mocked.

No network, git or database; the SQL side (039 + 040, the catch-up, holds and ledger queries, end to end with the
sender) is tests/test_pr_ledger_store.py. FakeSite implements the site's side of the r9 pr_ledger_put contract
(docs/pr-ledger-put.md) strictly: it is the reference a receiver is checked against.
"""
import base64
from contextlib import redirect_stdout
import copy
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
            ('bind_store', lambda db, *a, **k: None if db is None else real_bind(db, *a, **k)),
            # r15: one snapshot of the view and the rows (real: one REPEATABLE READ transaction, test_pr_ledger_store);
            # here the two (patched) reads it answers
            ('snapshot', lambda db, prs=None: (ledger.store_view(db), ledger.ledger_rows(db, prs)))):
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
        self.main = None        # r18c: GitHub's live main head (ledger.REST_MAIN); None: the read fails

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
                    files=None if p.get('no_list') else dict(
                        totalCount=len(files), nodes=files[:100],
                        pageInfo=dict(hasNextPage=len(files) > 100, endCursor='f100' if len(files) > 100 else None)))

    def __call__(self, repo, query, variables, root, budget):
        budget.request()
        self.calls.append(dict(variables))
        failure = self.fail(variables)
        if failure:
            raise failure
        if query == getattr(ledger, 'REST_MAIN', None):   # r18c: the live main head
            if self.main is None:
                raise RuntimeError('GitHub REST read failed')
            return dict(sha=self.main)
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
                          last_created=None, through_at=None, failures=0, caught_up_sweep=0, store_gen=0, **state)
        self.pages, self.catchups, self.fails = [], [], []
        self.events = events if events is not None else []
        self.pace = dict(github=0, site=0)   # sweep speed: this hour's reservations (RESERVE_SQL), every run together
        self.reserved = []   # each reservation made: ('github' | 'site', events so far), in order
        self.slot_events = False   # sweep speed r15: log each page-slot write (PAGE_SQL) in events
        self.claims = False        # r18: PAGE_SQL's slot claim is exclusive (see __call__)
        self.db_clock = lambda: T0 + timedelta(minutes=5)   # r18d: clock_timestamp() of PAGE_SQL's claim

    @staticmethod
    def payload(query):
        return json.loads(bytes.fromhex(re.search(r"decode\('([0-9a-f]+)'", query)[1]).decode())

    def gens(self):
        """r14 (P1-2): the store generation around one write (tools/pr_ledger.write's last line)."""
        before = self.state['store_gen']
        self.state['store_gen'] = before + 1
        if not hasattr(ledger, 'GEN_BEFORE'):   # r13's tools (to show r14's tests failing there): no such line
            return ''
        return '\n' + json.dumps(dict(store_gen_before=before, store_gen=before + 1))

    def __call__(self, query, **kwargs):
        if query in (ledger.NEEDS_040, ledger.REVISION_040):
            return 't'
        if 'pace_github' in query:   # sweep speed: RESERVE_SQL (the hour: T0's)
            want = dict(zip(('github', 'site'), map(int, re.findall(r"END \+ (\d+),", query))))
            caps = [int(c) for c in re.findall(r"<= (\d+)", query)]
            if 'OR CASE' in query:   # r18 (review P2): each cap checked only for what is asked (RESERVE_SQL)
                ok = ((not want['github'] or self.pace['github'] + want['github'] <= caps[0])
                      and (not want['site'] or self.pace['site'] + want['site'] <= caps[1]))
            else:
                ok = (self.pace['github'] + want['github'] <= caps[0] and self.pace['site'] + want['site'] <= caps[1])
            if ok:
                for k in ('github', 'site'):
                    self.pace[k] += want[k]
                    if want[k]:
                        self.reserved.append((k, len(self.events)))
            return json.dumps(dict(ok=ok, hour=z(T0), github=self.pace['github'] if ok else None,
                                   site=self.pace['site'] if ok else None))
        if 'SET pace_page_at' in query and 'clock_timestamp()' in query:   # r18d: PAGE_SQL on the database's clock
            now, slot = self.db_clock(), self.state.get('pace_page_at')
            every = timedelta(seconds=ledger.PAGE_EVERY)
            if self.claims and slot and not (ingest.timestamp(slot) <= now
                                             or ingest.timestamp(slot) > now + 2 * every):
                self.events.append('slot-taken') if self.slot_events else None
                return ''
            self.state['pace_page_at'] = (now + every).isoformat()
            self.events.append('slot') if self.slot_events else None
            return 't'
        if 'SET pace_page_at' in query:   # sweep speed r15: PAGE_SQL, the next page's slot
            stamps = re.findall(r"'([0-9T:.\-]+Z)'", query)
            at, slot = stamps[0], self.state.get('pace_page_at')
            # r18 (review P2): claimed only when free at now (or far ahead); claims: model it (the run_ledger tests run
            # on a frozen clock, on which a claimed slot never comes free; the real SQL: test_pr_ledger_store)
            if self.claims and len(stamps) == 3 and slot:
                now, far = map(ingest.timestamp, stamps[1:])
                if now < ingest.timestamp(slot) <= far:
                    self.events.append('slot-taken') if self.slot_events else None
                    return ''
            if not slot or ingest.timestamp(slot) < ingest.timestamp(at):
                self.state['pace_page_at'] = at
            self.events.append('slot') if self.slot_events else None
            return 't'
        if query == getattr(ledger, 'PG_NOW', None):   # r10: the database's clock (far ahead: the runner's wins)
            return json.dumps('2100-01-01T00:00:00Z')
        if query == getattr(ledger, 'MAIN_TIP_SQL', None):   # r15: the last main tip a run verified
            return json.dumps(dict(tip=self.state.get('main_tip'), hold=self.state.get('rewind_hold', False)))
        if 'SET rewind_hold = true' in query:   # r16: the rewind hold (a diverged main)
            self.state['rewind_hold'] = True
            return 't'
        if 'SET main_tip' in query:
            self.state['main_tip'] = bytes.fromhex(re.search(r"decode\('([0-9a-f]+)'", query)[1]).decode()
            return 't'
        if query == getattr(ledger, 'MAIN_STATE_SQL', None):
            return json.dumps(dict(verified=self.state.get('verified_main'), merged=[]))
        if '$bind$' in query:
            self.state['verified_main'] = self.payload(query)['main']
            return self.gens()
        if 'l.caught_up_sweep' in query and '$ledger$' not in query:   # LEDGER_STATE
            return json.dumps(dict(self.state, from_sweep=1))
        if 'row_to_json(s) FROM merger_handoff.pr_ingest_state' in query:
            return json.dumps(self.state)
        if 'pr_ingest_begin' in query:
            self.state.update(generation=self.state['generation'] + 1, scan_started=z(T0), sweep_first=True)
            if '$gen$' in query:   # r15: through write() (the state row's own write moves the store generation)
                return json.dumps({k: v for k, v in self.state.items() if k != 'store_gen'}) + self.gens()
            return json.dumps(self.state)
        if 'pr_ingest_fail' in query:
            self.fails.append(self.state['generation'])
            return json.dumps(self.state)
        if 'pr_ingest_page' in query:
            page = self.payload(query)
            assert page['generation'] == self.state['generation'] and page['cursor'] == self.state['cursor']
            self.pages.append(page)
            self.events.append('complete' if page['complete'] else 'page')
            if self.state.pop('sweep_first', False) and page.get('listed_at'):   # 040: the sweep's first page
                self.state.update(sweep_of=self.state['sweep'], sweep_listed_at=page['listed_at'])
            self.state.update(cursor=page['next_cursor'], generation=self.state['generation'] + 1)
            if page['complete']:
                self.state.update(scan_started=None, complete_sweep=self.state['sweep'], through_at=z(T0))
            return ('complete' if page['complete'] else 'page') + self.gens()
        if '$ledger$' in query:   # RECORD_SQL
            page = self.payload(query)
            self.catchups.append(page)
            self.events.append('catch-up' if page['through_at'] else 'record')
            if page['through_at']:
                self.state['through_at'] = max(ingest.timestamp(self.state['through_at']),
                                               ingest.timestamp(page['through_at'])).isoformat()
            if page['sweep'] is not None:
                self.state['caught_up_sweep'] = max(self.state['caught_up_sweep'], page['sweep'])
            return self.gens()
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
    contract (to show r11's sender failing r12's scenarios).
    Contract 12 (r14): every chunk and every invalidate carries contract: 12 (missing, or any other value: 400); a
    seeded head without a coverage start (since None: a head written before from_at existed) reads unknown, also after
    a delta. legacy11: the r12/r13 contract (to show r13's sender failing r14's scenarios).
    r15 (the receiver asks of docs section 10, items 19-24; the wire is unchanged): the coverage is bound to the
    contract-12 writer, c12_gen: a contract-12 seed's final chunk sets c12_gen = its gen (= doneGen), a contract-12
    delta's final chunk only when c12_gen was the doneGen it built on; the reader requires c12_gen = doneGen, so a
    generation completed by older code (legacy11 for one request: vectors' "old") reads unknown until a contract-12
    seed. A body with a duplicate key (raw(): any object, any depth) is a 400; a seed whose from_at is after its
    through_at is a 400.
    r18b (receiver claude/c12-epoch-r2, docs item 25): every epoch move (an invalidate) is max(epoch + 1, now_ms),
    now_ms from epoch_ms() (injectable; default: the site's clock in ms; lambda: 0 gives r15-r18's epoch + 1).
    shadow (default True): with shadow off the receiver still applies a valid invalidate and answers a probe (200,
    the 9 keys); every chunk and any malformed body is a 404 (SiteOff: {"error":"accept_shadow_disabled"}), the
    ledger untouched."""
    MAIN_USABLE = timedelta(minutes=30)
    REASON = re.compile(r'[a-z][a-z0-9-]{0,39}')
    ROW_KEYS = {'path', 'filing_at', 'pr', 'merged', 'blob'}
    CHUNK_KEYS = {'gen', 'part', 'parts', 'seed', 'base_gen', 'final', 'through_at', 'rows', 'epoch', 'from_at',
                  'contract'}
    CONTRACT = 12

    def __init__(self, clock, epoch_ms=None):
        self.clock, self.rows, self.through, self.posts = clock, {}, None, []
        self.epoch_ms = epoch_ms or (lambda: int(self.clock().timestamp() * 1000))
        self.shadow = True   # r18b: False: the receiver's shadow-off branch (invalidate and probe only)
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
        self.legacy11 = getattr(ledger, 'CONTRACT', 9) < 12  # r12/r13's sender: contract 11 (no contract field)
        self.c12_gen = 0     # r15 (receiver item 19): the doneGen the last contract-12 final chunk completed

    def bump_epoch(self):
        """r18b (receiver item 25): every epoch move is max(epoch + 1, now_ms)."""
        self.epoch = max(self.epoch + 1, self.epoch_ms())
        return self.epoch

    def off(self):
        """r18b: the receiver's shadow-off answer to anything but a valid probe or invalidate (ledger untouched)."""
        self.refused.append('accept_shadow_disabled')
        raise ledger.SiteOff('HTTP 404 accept_shadow_disabled')

    def usable_main(self, now=None):
        now = now or self.clock()
        at = now if self.main_observed_at == 'now' else self.main_observed_at
        return (self.main_sha is not None and at is not None and at <= now
                and now - at <= self.MAIN_USABLE)

    def answer(self, applied=0):
        got = dict(ok=True, contract=9 if self.legacy9 else 10 if self.legacy10 else 11 if self.legacy11 else 12,
                   applied=applied,
                   throughAt=ledger.iso_ms(self.through) if self.through else None, seeded=self.seeded,
                   gen=self.gen, doneGen=self.done_gen, mainSha=self.main_sha if self.usable_main() else None)
        if not self.legacy9:
            got['epoch'] = self.epoch
        return got

    def bad(self, why):
        if not self.shadow:
            self.off()   # r18b: shadow off: a malformed body is the receiver's 404 too, never a 400
        self.refused.append(why)
        raise ledger.SiteRefused(f'400 {why}')

    def conflict(self, code):
        self.refused.append(code)
        raise ledger.SiteConflict(f'409 {code}', code)   # r16: the code, as site_post reads it from the answer

    def raw(self, text):
        """r15 (receiver item 21): a request body as sent (JSON text): a duplicate key anywhere is a 400 (a decoder
        that keeps the last value took {"contract": 11, "contract": 12}); else the decoded body."""
        def unique(pairs):
            keys = [k for k, _ in pairs]
            if len(keys) != len(set(keys)):
                self.bad('duplicate key')
            return dict(pairs)
        try:
            body = json.loads(text, object_pairs_hook=unique)
        except ValueError:
            self.bad('json')
        if not isinstance(body, dict):
            self.bad('body')
        return self(body)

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
            if (set(body) != {'invalidate', 'reason'} | (set() if self.legacy11 else {'contract'})
                    or body['invalidate'] is not True
                    or not self.legacy11 and (type(body['contract']) is not int or body['contract'] != self.CONTRACT)
                    or not isinstance(body['reason'], str) or not self.REASON.fullmatch(body['reason'])):
                self.bad('invalidate')
            self.seeded, self.next_part = False, None
            self.bump_epoch()   # r18b: max(epoch + 1, now_ms), shadow on or off
            self.posts.append(body)
            if self.after_post:
                self.after_post(self)
            return self.answer()
        if not self.shadow:
            self.off()   # r18b: a chunk (or anything else) while shadow is off: 404, nothing applied
        if self.legacy and isinstance(body.get('rows'), list):
            body = dict(body, rows=[dict(dict(merged=False, blob=None), **r) for r in body['rows']])
        if self.legacy9 and 'epoch' not in body:
            body = dict(body, epoch=self.epoch)
        if self.legacy10 and 'from_at' not in body:
            body = dict(body, from_at=None)
        if set(body) != self.CHUNK_KEYS - ({'contract'} if self.legacy11 else set()):
            self.bad(f'fields {sorted(body)}')
        if not self.legacy11 and (type(body['contract']) is not int or body['contract'] != self.CONTRACT):
            self.bad('contract')   # r14: a contract-11 (or any other) sender's chunk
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
            if since is not None and since > at:
                self.bad('from_at after through_at')   # r15: the receiver's own 400 (a runner's clock behind)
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
            if not self.legacy11 and (seed or self.c12_gen == self.done_gen):
                self.c12_gen = gen   # r15 (item 19): coverage written by contract-12 code, generation by generation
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
                or received_at is not None and self.since is not None and received_at < self.since
                or not self.legacy10 and self.since is None   # r14: a head without a coverage start
                or not self.legacy11 and self.c12_gen != self.done_gen):   # r15: completed by older code
            return None
        out = {}
        for p in paths:
            r = self.rows.get(p)
            if r is None or r['filing_at'] is None or r['merged'] and self.main_blobs.get(p) == r['blob']:
                out[p] = None
            else:
                out[p] = r['filing_at']
        return out


    def holds(self, paths, received_at):
        """r14: the reader's verdict for a receipt received at received_at: None (unknown), else path -> whether
        the path holds it: a filing at or before it (ties are earlier), or an unlanded merged row whatever its filing
        time (the c11 rule); a free path or a later plain filing does not."""
        got = self.read(paths, received_at=received_at)
        if got is None:
            return None
        out = {}
        for p in paths:
            r = self.rows.get(p)
            out[p] = got[p] is not None and (r['merged'] or ingest.timestamp(got[p]) <= received_at)
        return out


def invalidated(reason):
    """An invalidate as the sender posts it (r14, contract 12: with contract: 12)."""
    return dict(invalidate=True, reason=reason, **({'contract': ledger.CONTRACT} if ledger.CONTRACT >= 12 else {}))


def row(path, filed=None, pr=None, merged=False, blob=None):
    return dict(path=path, filing_at=filed, pr=pr if filed else None, merged=merged and bool(filed),
                blob=blob if merged and filed else None)


def view(through, complete=1, hidden=(), caught_up=True, since=T0 - timedelta(days=1), store_gen=0):
    """What tools/pr_ledger.store_view returns (r12: since, the coverage start; r14: store_gen)."""
    return dict(through=through, complete_sweep=complete, caught_up=caught_up and complete > 0, hidden=list(hidden),
                since=since, store_gen=store_gen)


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

    def test_a_pr_without_a_file_list_at_the_cap_does_not_stop_the_sweep(self):
        # 22 Dec, #166766: GraphQL answers files: null for a PR that renames the whole repository
        self.gh.add(1, T0 - timedelta(hours=2), [('proofs/a.lean', 'ADDED')])
        self.gh.add(2, T0 - timedelta(hours=1), [(f'x{i}', 'MODIFIED') for i in range(3000)], no_list=True)
        self.gh.add(3, T0 - timedelta(minutes=30), [('proofs/b.lean', 'ADDED')])
        self.page()
        rows = {p['pr']: p for p in self.store.pages[0]['prs']}
        self.assertEqual(sorted(rows), [1, 2, 3])
        self.assertEqual((rows[2]['reason'], rows[2]['files']), ('too-many-files', []))   # open: still hidden
        self.assertEqual([rows[n].get('reason') for n in (1, 3)], [None, None])
        # closed, it is recorded as closed (which holds nothing), not as a read error
        self.gh.prs[2].update(open=False, updated=T0)
        row = ledger.by_number('o/r', 2, self.gh.node(2), self.root, ledger.LedgerBudget(), self.gh, T0, no_sleep)
        self.assertEqual((row['reason'], row['gone']['state']), ('too-many-files', 'CLOSED'))

    def test_a_pr_without_a_file_list_below_the_cap_stays_a_read_error(self):
        self.gh.add(1, T0 - timedelta(hours=1), [(f'x{i}', 'MODIFIED') for i in range(2999)], no_list=True)
        out = io.StringIO()
        with self.assertRaises(RuntimeError), redirect_stdout(out):
            self.page()
        self.assertIn('PR ledger: #1: files not read (files-unreadable)', out.getvalue())
        self.gh.prs[1]['files'].append(('x', 'MODIFIED'))
        self.gh.fail = lambda v: RuntimeError('502') if v.get('page') else None   # at the cap, but REST fails
        with self.assertRaises(RuntimeError):
            self.page()
        self.assertEqual(self.store.pages, [])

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
        # (r15 review P2-c: the other waits are the GitHub spacing, its back-off after each failed read growing)
        self.assertGreaterEqual(sum(1 for s in slept if 15 <= s <= 30), 5, slept)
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
        # r14 (P1-3): every doubt posts its own invalidate (r10-r13 posted one, then reused its acknowledgement): the
        # site reads unknown, nothing else was posted. r15 (review P2): the same persistent doubt again probes, and
        # posts only when the probe shows the site could have been seeded since (here nothing moved: no second post)
        self.assertEqual([p for p in self.site.posts if 'probe' not in p],   # (r10: each cycle probes first)
                         [invalidated(w) for w in ('no-complete-sweep', 'not-caught-up', 'hidden')])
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
                real.bump_epoch()   # r18b: max(epoch + 1, now_ms)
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
        for error, expect, stops in ((ledger.SiteOff('404'), 'busy', False),   # r18 (review P1-1): never "off"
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
        # r17 (review P1): a 404 without the receiver's exact accept_shadow_disabled body is no answer (busy)
        for code, error in ((404, ledger.SiteBusy), (401, ledger.SiteRefused), (400, ledger.SiteRefused),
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
                before = current[0]['store_gen']
                current[0] = view(through, store_gen=before + 1)   # the write committed: rows and watermark are in
                if kind == 'lost':
                    raise RuntimeError('server closed the connection after COMMIT')
                if k.get('owner'):   # r14 (P1-2): the store generation this sender's own write moved
                    k['owner'].wrote(before, before + 1)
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
        if ledger.CONTRACT >= 12:   # r14
            body['contract'] = ledger.CONTRACT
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
            self.assertEqual(site.posts[-1], invalidated('hidden'))
            self.assertIsNone(site.read(['proofs/a.lean']))
            self.assertEqual(sender.send(None), 'hidden')     # r14 (P1-3): posted again (r9-r13: not posted again);
            # r15 (P2): its probe shows nothing could have been seeded since (unseeded, same epoch, gen and doneGen):
            # not posted again (a seed or another epoch posts again: R14ReviewTest)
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
        self.assertIn('revision >= 10', ledger.REVISION_040)   # r16 (r15: 9)
        self.assertIn("'rewind_hold'", ledger.NEEDS_040)
        self.assertEqual(ledger.exit_code(['no-040']), 6)


class ContractVectorTest(unittest.TestCase):
    """docs/pr-ledger-put.md section 11, verbatim (r10, review P1-10): every vector line against FakeSite, the
    reference receiver. r9's vectors 5 (a null filing with pr 5: a 400, not a 200) and 7 (a final part 1/2 whose
    through_at is valid: not a 400) were wrong; they are fixed and run here."""
    def vectors(self):
        doc = (ROOT / 'docs/pr-ledger-put.md').read_text()
        block = doc.split('<!-- contract-12-vectors -->', 1)[1].split('```jsonl\n', 1)[1].split('```', 1)[0]
        return [json.loads(line) for line in block.splitlines() if line.strip()]

    def test_every_vector_of_the_contract(self):
        vectors = self.vectors()
        self.assertEqual([v['n'] for v in vectors], list(range(1, len(vectors) + 1)))
        self.assertGreaterEqual(len(vectors), 78)   # r14: 42-66 appended (contract 12); r15: 67-77; r18b: 78
        now = [None]
        site = FakeSite(lambda: now[0])
        for v in vectors:
            with self.subTest(n=v['n']):
                if 'now' in v:
                    now[0] = ingest.timestamp(v['now'])
                if v.get('fresh'):   # r14: a new, empty site (the start state)
                    site = FakeSite(lambda: now[0])
                if 'head' in v and 'from_at' in v['head']:   # r14: the head row's from_at set in place (NULL)
                    site.since = None if v['head']['from_at'] is None else ingest.timestamp(v['head']['from_at'])
                main = v.get('main', {})
                if 'blobs' in main:
                    site.main_blobs = dict(main['blobs'])
                if 'observed' in main:
                    site.main_observed_at = (None if main['observed'] is None
                                             else now[0] - timedelta(minutes=main['observed']))
                if 'request' in v or 'raw' in v:
                    status, got = 200, None
                    legacy, site.legacy11 = site.legacy11, site.legacy11 or bool(v.get('old'))   # r15: "old": the
                    # request as older (contract-11) code applies it
                    try:
                        got = (site.raw(v['raw']) if 'raw' in v   # r15: the body as sent (duplicate keys)
                               else site(json.loads(json.dumps(v['request']))))
                    except ledger.SiteRefused:
                        status = 400
                    except ledger.SiteConflict:
                        status = 409
                    finally:
                        site.legacy11 = legacy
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
                if 'hold' in v:   # r14: whether each path holds a receipt received at read_at
                    self.assertEqual(site.holds(sorted(v['hold']), ingest.timestamp(v['read_at'])), v['hold'])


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
        # the seed landed, unacknowledged: r18d-r18e left it known unless nothing could be vouched for; r18f: always
        # 'publish-failed', invalidated at once (no vouching)
        self.assertEqual(self.site.posts[-1], invalidated('publish-failed'))
        self.assertIsNone(self.site.read(['proofs/a.lean']))
        self.sender.post = real
        before = len(self.site.posts)
        self.assertEqual(self.sender.send(None, doubt='catch-up-unproven'), 'catch-up-unproven')
        self.assertIn(invalidated('catch-up-unproven'), self.site.posts[before:])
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
                self.assertEqual(self.site.posts[before:][-1], invalidated('store-unreadable'))   # r14: every doubt
                self.sender.forget()
                self.assertEqual(self.sender.send(None), 'store-unreadable')
                self.assertEqual(self.site.posts[-1], invalidated('store-unreadable'))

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
            # r9: page, page, complete, then the put. Sweep speed (review P1-4): in the bootstrap, the cycle's
            # invalidate comes first (before its page), and is that cycle's only post. r15 (P2): after the first, a
            # probe (the same persistent doubt posts again only when the site could have been seeded since)
            self.assertTrue({'send', 'invalidate', 'probe'} & set(events[a:b]), events)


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
        self.assertEqual(self.site.posts[-1], invalidated('hidden'))
        self.assertIsNone(self.site.read(['proofs/a.lean']))
        self.current = view(T0 - timedelta(minutes=3))
        self.assertEqual(b.send(None, full=True), 'put')                         # B seeds again
        self.assertEqual(a.send(None, doubt='catch-up-unproven'), 'catch-up-unproven')   # a doubt: no probe in r10
        self.assertEqual(self.site.posts[-1], invalidated('catch-up-unproven'))
        self.assertIsNone(self.site.read(['proofs/a.lean']))
        before = len(self.site.posts)
        self.assertEqual(a.send(None, doubt='catch-up-unproven'), 'catch-up-unproven')   # r14: posted again
        self.assertEqual(self.site.posts[before:], [invalidated('catch-up-unproven')])

    def test_p1_e_an_invalidate_counts_only_with_a_greater_epoch_even_before_any_probe(self):
        # r10: a sender that had not probed yet (a doubt or no-040 at the start of a run, or a shutdown) took any
        # seeded: false answer as acknowledged, whatever its epoch
        def same_epoch(body):
            prior = self.site.epoch
            got = self.site(body)
            if 'invalidate' in body:
                got['epoch'] = prior   # an answer that did not come from a new invalidate (r18b: not epoch - 1)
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
            self.assertEqual(self.site.posts[-1], invalidated(why))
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
            if 'invalidate' in body:   # r18d: A's publish-failed invalidate is lost too (else its new epoch fences
                raise ledger.SiteBusy('timed out')   # the delayed seed first: stale_epoch, not the base_gen shown here)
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
        self.assertGreaterEqual(ledger.CONTRACT, 11)   # r14: 12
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
        # r18e: the acknowledged epoch is printed (the D1 restore check, docs section 8)
        self.assertRegex(out.getvalue(), r'invalidated at epoch \d+')
        self.assertRegex(out.getvalue(), r'PR ledger: site epoch \d+')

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
        self.current = view(T0 - timedelta(minutes=2), store_gen=1)                    # B's claim (r14: B's write)
        self.rows = [row('proofs/a.lean', T0 - timedelta(hours=1), 5), row('proofs/b.lean', T0 - timedelta(minutes=3), 9)]
        self.assertEqual(self.sender(lambda body: (_ for _ in ()).throw(ledger.SiteBusy('503'))).send(None), 'busy')
        self.assertEqual(a.send(None), 'put')
        self.assertTrue(self.site.posts[-1]['seed'])                                   # r12: a 0-row delta
        self.assertIsNotNone(self.site.read(['proofs/b.lean'])['proofs/b.lean'])

    def test_p1_2_a_catch_up_after_another_senders_claim_is_not_ours(self):
        # the chain of store writes (r14: the store generation; r13: the claim): A's own write moves the store on from
        # B's (PRs only B recorded are not in A's dirty set): A's next put is a seed; once a seed was put, A's own
        # writes give deltas again
        a = self.sender()
        self.assertEqual(a.send(None), 'put')
        a.wrote(0, 1)                                                                  # A's catch-up
        self.current = view(T0 - timedelta(minutes=4), store_gen=1)
        a.dirty.add(5)
        self.assertEqual(a.send(None), 'put')
        self.assertFalse(self.site.posts[-1]['seed'])                                  # our own write: a delta
        a.wrote(2, 3)                                                                  # B wrote 1 -> 2 before it
        self.current = view(T0 - timedelta(minutes=2), store_gen=3)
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
        self.assertGreater(self.site.epoch, epoch)                                      # r12: no post
        self.assertEqual(self.site.posts[-1], invalidated('ledger-off'))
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



class R13ReviewTest(unittest.TestCase):
    """pr-ingest r13 review (Codex + Neon, against r13 + receiver c11b), fixed in r14: the sender-side items the
    offline tests can show; the store ones are tests/test_pr_ledger_store.py test_r14_* and tests/test_pr_ingest_store.py
    test_040_r14_*. Each fails on r13's tools and passes on r14's."""
    def setUp(self):
        self.now = T0
        self.site = FakeSite(lambda: self.now)
        self.current = view(T0 - timedelta(minutes=5))
        self.rows = [row('proofs/a.lean', T0 - timedelta(hours=1), 5)]
        for p in (patch.object(ledger, 'store_view', side_effect=lambda db: self.current),
                  patch.object(ledger, 'ledger_rows', side_effect=lambda db, prs=None: list(self.rows))):
            p.start()
            self.addCleanup(p.stop)

    def sender(self, post=None):
        return ledger.Sender(post or self.site, clock=lambda: self.now)

    def test_p1_2_a_delta_never_misses_another_senders_record_that_left_the_claim(self):
        # Neon: B recorded #99 MERGED (an overlapping catch-up chunk, or read_vanished) without moving the claim; A,
        # its claim and the site's doneGen/epoch unchanged and nothing dirty, put nothing ('not-newer') or a 0-row
        # delta: m99 read free. r14: B's write moved the store generation: A seeds
        a = self.sender()
        self.assertEqual(a.send(None), 'put')
        self.rows = [row('proofs/a.lean', T0 - timedelta(hours=1), 5),
                     row('proofs/m99.lean', T0 - timedelta(minutes=8), 99, merged=True, blob='9' * 40)]
        self.current = view(T0 - timedelta(minutes=5), store_gen=1)                    # B's record, same claim
        self.now += timedelta(minutes=1)
        self.assertEqual(a.send(None), 'put')                                          # r13: 'not-newer'
        self.assertTrue(self.site.posts[-1]['seed'])
        self.assertIsNotNone(self.site.read(['proofs/m99.lean'])['proofs/m99.lean'])

    def test_p1_2_only_this_senders_own_writes_continue_its_chain(self):
        # Codex: B committed 100 of 101 catch-up chunks (store generation 0 -> 100) and crashed; A's own catch-up
        # (100 -> 101) moved the claim on and A sent a 1-row delta: the 100 merged paths only B recorded read free
        a = self.sender()
        self.assertEqual(a.send(None), 'put')
        a.wrote(100, 101)
        self.current = view(T0 - timedelta(minutes=4), store_gen=101)
        a.dirty.add(5)
        self.assertEqual(a.send(None), 'put')
        self.assertTrue(self.site.posts[-1]['seed'])
        a.wrote(101, 102)                                                              # A's own: the chain goes on
        self.current = view(T0 - timedelta(minutes=3), store_gen=102)
        a.dirty.add(5)
        self.assertEqual(a.send(None), 'put')
        self.assertFalse(self.site.posts[-1]['seed'])
        a.uncertain('a write that raised')                                             # may have committed: unknown
        self.current = view(T0 - timedelta(minutes=2), store_gen=103)
        a.full_sent = True
        a.dirty.add(5)
        self.assertEqual(a.send(None), 'put')
        self.assertTrue(self.site.posts[-1]['seed'])

    def test_p1_3_every_doubt_posts_its_own_invalidate(self):
        # Codex: A invalidated for 'hidden' (epoch 1); B staged part 0 of a 2-part seed at epoch 1; A's next 'hidden'
        # doubt reused its acknowledgement (unseeded, same epoch) and posted nothing; B's final chunk landed and the
        # omitted path read free. r14: every doubt posts and needs an epoch greater than any A has seen
        a = self.sender()
        self.assertEqual(a.send(None), 'put')
        self.current = view(T0 - timedelta(minutes=4), hidden=[dict(pr=7, reason='too-many-files')])
        self.assertEqual(a.send(None), 'hidden')
        epoch = self.site.epoch
        self.rows = [row(f'proofs/s{i}.lean', T0 - timedelta(hours=1), 3) for i in range(2500)]
        delayed = []

        def lose_final(body):
            if body.get('final'):
                delayed.append(body)
                raise ledger.SiteBusy('timed out')
            if 'invalidate' in body:   # r18d: B's publish-failed invalidate is lost too (A's doubt fences)
                raise ledger.SiteBusy('timed out')
            return self.site(body)
        b = self.sender(lose_final)
        b.full_sent = True
        self.current = view(T0 - timedelta(minutes=4))
        self.assertEqual(b.send(None, full=True), 'busy')                              # B: part 0 of 2 staged
        self.assertEqual((self.site.epoch, self.site.seeded), (epoch, False))
        self.current = view(T0 - timedelta(minutes=3), hidden=[dict(pr=7, reason='too-many-files')])
        before = len(self.site.posts)
        self.assertEqual(a.send(None), 'hidden')
        self.assertEqual(self.site.posts[-1], invalidated('hidden'))                    # r13: no post
        self.assertGreater(self.site.epoch, epoch)
        with self.assertRaises(ledger.SiteConflict):
            self.site(delayed[0])
        self.assertEqual(self.site.refused[-1], 'stale_epoch')
        self.assertIsNone(self.site.read(['proofs/s1.lean']))
        self.assertIn(invalidated('hidden'), self.site.posts[before:])

    def test_p1_4_contract_12_on_both_sides(self):
        # Codex: r12 and r13 both spoke contract 11, so a contract-11 receiver took an r12 sender's chunks (its
        # empty-delta hole included), and an r13 sender took a c11 receiver. r14: contract 12, carried by every chunk
        # and invalidate; anything else is refused by either side
        self.assertEqual(ledger.CONTRACT, 12)
        old = self.sender(lambda body: dict(self.site(body), contract=11))
        self.assertEqual(old.send(None), 'refused')                                    # a contract-11 site: no put
        self.assertEqual([p for p in self.site.posts if 'gen' in p], [])
        self.assertEqual(ledger.unacked(old), ['unacked'])
        a = self.sender()
        self.assertEqual(a.send(None), 'put')
        self.assertEqual(a.send(None, doubt='step-failed'), 'step-failed')
        sent = [p for p in self.site.posts if 'probe' not in p]
        self.assertTrue(sent and all(p.get('contract') == 12 for p in sent), sent)
        seed = [p for p in sent if 'gen' in p][-1]
        for body in ({k: v for k, v in seed.items() if k != 'contract'}, dict(seed, contract=11),
                     dict(invalidate=True, reason='hidden'), dict(invalidate=True, reason='hidden', contract=11)):
            with self.subTest(body=sorted(body)):
                with self.assertRaises(ledger.SiteRefused):
                    self.site(dict(body, gen=self.site.gen + 1) if 'gen' in body else body)

    def test_p1_4_and_p1_5_the_rollout_and_the_main_rewind_are_documented(self):
        doc = (ROOT / 'docs/pr-ledger-put.md').read_text()
        rollout = ' '.join(doc.split('## Rollout of contract 12', 1)[1].split('\n## ', 1)[0].split())
        for step in ('`.github/pr-ingest` to `off`', 'answer `contract: 12` for 10 min', 'revision 10',
                     'dispatch'):
            self.assertIn(step, rollout)
        self.assertIn('Incident: a rewind of main', doc)
        self.assertIn('`contract: 12`', doc.split('## 10.', 1)[1])
        # r15 (review P1-3): coverage stays off until the rewind's holds are imported; the exact commands are there
        incident = doc.split('**Incident: a rewind of main', 1)[1].split('\n## ', 1)[0]
        for text in ('git diff --name-only --no-renames "$POST" "$PRE"', 'git log --format= --name-only',
                     'INSERT INTO merger_handoff.pr_ingest_gone', 'Coverage stays off until step 3', 'main_tip'):
            self.assertIn(text, incident)
        receiver = doc.split('**Receiver must (r15', 1)[1].split('\n## ', 1)[0]
        for text in ('c12_gen = done_gen', 'backup restore', 'duplicate JSON keys', 'guards its stage DELETE',
                     'upserts on an empty head'):
            self.assertIn(text, receiver)
class FakeTime:
    """One clock for a whole simulated run: monotonic() advances `latency` a call (the run's own work), sleep() by what
    it is asked; clock() is T0 plus the elapsed time (the runner's, the site's and so the store's certified now)."""
    def __init__(self, latency=0.05):
        self.t, self.latency, self.slept = 0.0, latency, []

    def monotonic(self):
        self.t += self.latency
        return self.t

    def sleep(self, seconds):
        self.slept.append(seconds)
        self.t += seconds

    def clock(self):
        return T0 + timedelta(seconds=self.t)


class SweepSpeedBase(unittest.TestCase):
    """A store (FakeStore), GitHub with 60 open PRs, and a site."""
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

    def run_ledger(self, db=None, sleep=no_sleep, minutes=1, step=1, sender=None):
        sender = sender or ledger.Sender(self.site, clock=lambda: T0 + timedelta(minutes=5))
        ticks = iter(range(0, 10**6, step))
        with patch.object(ledger, 'store_view', side_effect=self.current), \
                patch.object(ledger, 'ledger_rows', side_effect=lambda db, prs=None: [
                    row('proofs/p0.lean', T0 - timedelta(hours=3), 1)]):
            return ledger.run(self.root, 'o/r', minutes, 'f' * 40, read=self.gh, db=db or self.store, sender=sender,
                              clock=lambda: T0 + timedelta(minutes=5), monotonic=lambda: next(ticks), sleep=sleep)

    def seed_site(self, site=None):
        """An existing receiver seed (an earlier run's), readable before this run starts."""
        site = site or self.site
        earlier = ledger.Sender(site, clock=lambda: T0 + timedelta(minutes=5))
        with patch.object(ledger, 'store_view', return_value=view(T0 - timedelta(minutes=10))), \
                patch.object(ledger, 'ledger_rows', return_value=[row('proofs/p0.lean', T0 - timedelta(hours=3), 1)]):
            self.assertEqual(earlier.send(None), 'put')
        self.assertIsNotNone(site.read(['proofs/p0.lean']))

    def simulate(self, prs, minutes, post=None, **kw):
        """A whole run on one simulated clock (FakeTime): its GitHub requests (time, the first sweep complete yet)
        and site posts (time), with GitHub holding `prs` open PRs. self.page_times: each sweep page's request time
        (r15 review). post: the site (default self.site)."""
        time_ = self.time = FakeTime(**kw)
        for i in range(len(self.gh.prs), prs):
            self.gh.add(i + 1, T0 - timedelta(days=5, seconds=-i), [(f'proofs/p{i}.lean', 'ADDED')])
        calls, posts, self.page_times = [], [], []

        def requested(v):
            calls.append((time_.t, 'complete' in self.events))
            if v.get('field') == 'CREATED_AT':
                self.page_times.append(time_.t)
        self.gh.fail = requested
        self.site.clock = time_.clock
        self.store.db_clock = time_.clock   # r18d: the page slot is claimed on the database's clock
        site = post or self.site

        def post(body):
            posts.append(time_.t)
            return site(body)
        sender = ledger.Sender(post, clock=time_.clock)
        with patch.object(ledger, 'store_view', side_effect=self.current), \
                patch.object(ledger, 'ledger_rows', side_effect=lambda db, prs=None: [
                    row('proofs/p0.lean', T0 - timedelta(days=2), 1)]):
            answers = ledger.run(self.root, 'o/r', minutes, 'f' * 40, read=self.gh, db=self.store, sender=sender,
                                 clock=time_.clock, monotonic=time_.monotonic, sleep=time_.sleep)
        return answers, calls, posts


class SweepSpeedTest(SweepSpeedBase):
    """The first sweep's pace: a bootstrap catch-up (no complete sweep yet) is not a failed step (no skipped page, no
    15-30 s pause), and each cycle's store reads go through one psql session, closed before any pause."""
    def test_a_bootstrap_catch_up_neither_skips_the_page_nor_pauses(self):
        # r10 skipped the cycle's page and slept 15-30 s after every bootstrap catch-up (every CATCHUP_RETRY): about a
        # third of the first sweep's time. The site still reads unknown: the store has no complete sweep.
        with patch.object(ledger, 'retry_delay', return_value=0.0) as pause:
            answers = self.run_ledger()
        # (r14 review P1-4: the bootstrap's invalidate comes first, before the cycle reads anything)
        self.assertEqual(answers[:4], ['no-complete-sweep', 'catch-up-none', 'page', 'no-complete-sweep'])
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
        self.assertIn('invalidate', self.events[:first])
        self.assertIn(invalidated('no-complete-sweep'), self.site.posts)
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
            if seconds == 17.25:   # the pause after the failed step (retry_delay, patched)
                paused.append(writer_admission._persistent)
        writes = []

        def db(query, **kwargs):   # the second page's write fails once: a failed step, then a pause
            inside.append((writer_admission._persistent, query.rstrip().endswith(';')))
            if 'pr_ingest_page' in query:
                writes.append(1)
                if len(writes) == 2:
                    raise RuntimeError('durable acknowledgement could not be confirmed')
            return self.store(query, **kwargs)
        with patch.object(ledger, 'retry_delay', return_value=17.25):
            self.run_ledger(db=db, sleep=sleep)
        # (r15 review: waits inside a cycle, the page slot and the GitHub spacing, go through paused_sleep, which
        # closes the session first: test_no_psql_session_is_held_through_a_wait_inside_a_cycle)
        in_cycles = inside[4:-1]   # the 040 checks and (r15) the main tip's read and record before the cycles,
        # the coverage alert after them
        self.assertTrue(in_cycles and all(level >= 1 for level, _ in in_cycles), inside)
        self.assertTrue(all(ends for _, ends in in_cycles), 'a persistent store() refuses a query without its ;')
        self.assertTrue(paused, 'a failed cycle pauses')
        self.assertEqual(set(paused), {0})
        self.assertEqual(writer_admission._persistent, 0)

    def test_an_existing_seed_is_invalidated_before_the_bootstrap_page(self):
        # sweep-speed review 1 (r13): the bootstrap's vanished reads and the cycle's page ran while the site still read
        # the earlier seed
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

    def test_one_post_a_bootstrap_cycle_its_own_invalidate_and_no_probe(self):
        # sweep-speed review 2 (r13): every bootstrap cycle probed the site for nothing to publish. r14 review P1-2:
        # and no acknowledgement is reused: one invalidate per cycle, each with a new epoch
        for i in range(60, 400):
            self.gh.add(i + 1, T0 - timedelta(hours=2, minutes=-i % 50), [(f'proofs/p{i}.lean', 'ADDED')])
        self.run_ledger(minutes=3)   # (r15 review: the GitHub spacing reads the clock once more a request)
        before = self.events[:self.events.index('complete')]
        self.assertGreater(before.count('page'), 8)
        # r15 (review P2): one site exchange a cycle still, but after the first acknowledged invalidate the same
        # persistent doubt is a probe (nothing could have been seeded since: no new post); r14 posted one each cycle
        self.assertEqual(before.count('invalidate'), 1, before)
        self.assertEqual(before.count('probe') + before.count('invalidate'), before.count('page') + 2, before)

    def test_an_invalidate_the_store_needs_is_owed_even_when_the_probe_fails(self):
        # sweep-speed review 3 (r13): a failed probe returned 'busy' and owed nothing (exit 5 or 0, old seed readable)
        self.seed_site()

        def down(body):
            raise ledger.SiteBusy('503')
        sender = ledger.Sender(down, clock=lambda: T0 + timedelta(minutes=5))
        with patch.object(ledger, 'store_view', return_value=view(T0 - timedelta(minutes=10), caught_up=False)):
            self.assertEqual(sender.send(None), 'busy')
        self.assertEqual(sender.owed, 'not-caught-up')
        self.assertEqual(ledger.exit_code(['read-errors'] + ledger.unacked(sender)), 7)

    def test_no_psql_session_is_held_through_a_wait_inside_a_cycle(self):
        # sweep-speed review 4 (r13): the session stayed open through the catch-up's pass pauses and the pager's
        # 15-30 s retries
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


class SweepSpeedR14ReviewTest(SweepSpeedBase):
    """Review of sweep-speed-r13 0fca513 (Codex + Neon), fixed on r14: each test fails with its fix reverted."""
    def test_p1_1_send_reads_the_store_again_after_the_probe(self):
        # Codex: send() read STORE_VIEW before the probe and again only if that view had hidden PRs; #7 turned
        # too-many-files while the probe was on the wire and the seed published its path as free. (Neon: a 040 reset
        # during the probe published a 0-row seed the same way.)
        views = [view(T0 - timedelta(minutes=5)),
                 view(T0 - timedelta(minutes=5), hidden=[dict(pr=7, reason='too-many-files')])]
        sender = ledger.Sender(self.site, clock=lambda: T0 + timedelta(minutes=5))
        with patch.object(ledger, 'store_view', side_effect=lambda db: views.pop(0) if len(views) > 1 else views[0]), \
                patch.object(ledger, 'ledger_rows', return_value=[]):
            self.assertEqual(sender.send(None), 'hidden')
        self.assertEqual([p for p in self.site.posts if 'gen' in p], [])
        self.assertEqual(self.site.posts[-1], invalidated('hidden'))

    def test_p1_2_no_acknowledgement_is_trusted_for_a_minute(self):
        # Neon: A invalidated (the store not publishable); B seeded 1 s later; A, trusting its acknowledgement for
        # IDLE_RECHECK (60 s), sent nothing, and B's seed stayed readable. r14: every doubt posts its own invalidate
        now = [T0 + timedelta(minutes=5)]
        self.site.clock = lambda: now[0]
        a = ledger.Sender(self.site, clock=lambda: now[0])
        with patch.object(ledger, 'store_view', return_value=view(None, complete=0)):
            self.assertEqual(a.send(None), 'no-complete-sweep')
        self.seed_site()                                        # B: a seed of its own, 1 s later
        now[0] += timedelta(seconds=1)
        posts = len(self.site.posts)
        with patch.object(ledger, 'store_view', return_value=view(None, complete=0)):
            self.assertEqual(a.send(None), 'no-complete-sweep')
        # r15 (P2): the same doubt probes first; the probe shows B's seed, so it posts its own invalidate
        self.assertEqual([p for p in self.site.posts[posts:] if 'probe' not in p], [invalidated('no-complete-sweep')])
        self.assertIsNone(self.site.read(['proofs/p0.lean']))

    def test_p1_2_no_hidden_invalidate_in_the_catch_up_step(self):
        # the r13 fix merged an invalidate into catch_up_and_read (idle: trusted); r14: gate() posts the cycle's
        # invalidate first, and nothing in the catch-up step posts one. r16: the store view it was read from goes
        # with it (the quiet rule), nothing else
        with patch.object(ledger.Sender, 'invalidate', autospec=True,
                          side_effect=lambda s, why, **kw: self.assertLessEqual(set(kw), {'view'}) or why):
            self.run_ledger()

    def test_p1_3_an_ahead_pace_never_skips_the_bootstrap_invalidate(self):
        # Codex: an empty ledger, an existing seed and 800 requests used this hour: ['paced'], no site request, exit
        # 0, the seed readable (a sleep of up to 45 min). r14: the invalidate first, before any pace or wait
        self.seed_site()
        self.store.pace['github'] = 800
        mark = len(self.events)
        readable = []
        self.gh.fail = lambda v: readable.append(self.site.read(['proofs/p0.lean']) is not None
                                                 and 'seed' not in self.events[mark:])
        answers = self.run_ledger(sleep=lambda s: self.events.append('sleep'))
        self.assertNotIn('paced', answers)
        self.assertEqual(self.events[mark:mark + 2], ['probe', 'invalidate'], self.events[mark:])
        self.assertTrue(readable)
        self.assertFalse(any(readable), 'a GitHub request while the old seed was readable')
        self.assertNotEqual(ledger.exit_code(answers), 7)

    def test_p1_3_an_owed_invalidate_is_retried_before_anything_else(self):
        # Codex: an invalidate owed (its post failed) was not retried while the run was paced
        self.seed_site()
        self.store.pace['github'] = 800
        failed = []

        def flaky(body):
            if 'invalidate' in body and not failed:
                failed.append(1)
                raise ledger.SiteBusy('503')
            return self.site(body)
        calls, mark = [], len(self.events)
        self.gh.fail = lambda v: calls.append(self.site.read(['proofs/p0.lean']) is not None
                                              and 'seed' not in self.events[mark:])
        answers = self.run_ledger(sender=ledger.Sender(flaky, clock=lambda: T0 + timedelta(minutes=5)))
        # r17 (review P2): the retry waits out the invalidates' back-off (URGENT_BACKOFF: 'busy', no request), then
        # posts before anything else
        first = next(i for i, a in enumerate(answers) if a != 'busy')
        self.assertGreaterEqual(first, 1)
        self.assertEqual(answers[first], 'no-complete-sweep', answers)
        self.assertTrue(calls)
        self.assertFalse(any(calls), 'a GitHub request while the old seed was readable')
        self.assertNotIn('unacked', answers)

    def test_p1_4_a_resumed_bootstrap_catch_up_runs_after_the_invalidate(self):
        # Neon: resuming at complete_sweep 1, caught_up_sweep 0 ran the whole first catch-up (up to 400 requests and
        # 5 x 60 s) before send() invalidated
        self.seed_site()
        self.store.state.update(complete_sweep=1, through_at=z(T0 - timedelta(minutes=30)))
        readable, mark = [], len(self.events)
        self.gh.fail = lambda v: readable.append(self.site.read(['proofs/p0.lean']) is not None
                                                 and 'seed' not in self.events[mark:])   # (not this run's own)
        answers = self.run_ledger()
        self.assertEqual(answers[0], 'not-caught-up')
        self.assertTrue(readable)
        self.assertFalse(any(readable), 'the bootstrap catch-up listed while the site read the old seed')

    def test_p1_4_an_unacknowledged_bootstrap_invalidate_stops_the_cycle(self):
        # Neon: a 503 on the first bootstrap invalidate, and the run went on to sweep pages while the seed was
        # readable; r10 (801094f) paused 15-30 s and tried again
        self.seed_site()
        down = [3]

        def flaky(body):
            if 'invalidate' in body and down[0]:
                down[0] -= 1
                raise ledger.SiteBusy('503')
            return self.site(body)
        readable, slept, mark = [], [], len(self.events)
        self.gh.fail = lambda v: readable.append(self.site.read(['proofs/p0.lean']) is not None
                                                 and 'seed' not in self.events[mark:])
        answers = self.run_ledger(sleep=slept.append, minutes=10,
                                  sender=ledger.Sender(flaky, clock=lambda: T0 + timedelta(minutes=5)))
        # r17 (review P2): 3 unanswered invalidates, each followed by its back-off (more 'busy' cycles, no request)
        first = next(i for i, a in enumerate(answers) if a != 'busy')
        self.assertGreaterEqual(first, 3)
        self.assertEqual(answers[first], 'no-complete-sweep', answers)
        self.assertEqual(down, [0])
        self.assertTrue(len(slept) >= 3 and all(15 <= s <= 30 for s in slept[:3]), slept)
        self.assertTrue(readable)
        self.assertFalse(any(readable), 'a sweep page while the old seed was readable')

    def test_p1_4_a_hidden_store_whose_probe_fails_owes_its_invalidate(self):
        # Neon: a hidden view and a 503 probe dropped the owed invalidate (exit 0 or 5, not 7)
        self.seed_site()

        def down(body):
            raise ledger.SiteBusy('503')
        sender = ledger.Sender(down, clock=lambda: T0 + timedelta(minutes=5))
        with patch.object(ledger, 'store_view',
                          return_value=view(T0 - timedelta(minutes=10), hidden=[dict(pr=7, reason='too-many-files')])):
            self.assertEqual(sender.send(None), 'busy')
        self.assertEqual(sender.owed, 'hidden')
        self.assertEqual(ledger.exit_code(['read-errors'] + ledger.unacked(sender)), 7)

    def test_p1_4_a_site_down_all_run_reads_nothing_and_exits_7(self):
        self.seed_site()

        def down(body):
            raise ledger.SiteBusy('503')
        answers = self.run_ledger(minutes=5, step=7,
                                  sender=ledger.Sender(down, clock=lambda: T0 + timedelta(minutes=5)))
        self.assertEqual(self.gh.calls, [])
        self.assertEqual(answers[-1], 'unacked')
        self.assertEqual(ledger.exit_code(answers), 7)

    # --- the request rate: reserved before each request, hard caps, cadence anchored to the sweep's start ----------
    def test_rate_every_github_request_is_reserved_before_it_is_made(self):
        # Codex: the caps were counted after the fact (1,499 + a 21-request cycle = 1,520; two runners 1,699; a crash
        # before the flush counted 0)
        self.store.pace['github'] = ledger.HOURLY_GITHUB - 3
        answers = self.run_ledger()
        self.assertEqual(len(self.gh.calls), 3)
        self.assertEqual(self.store.pace['github'], ledger.HOURLY_GITHUB)
        self.assertIn('budget', answers)
        self.assertEqual(ledger.exit_code(answers), 4)
        self.assertEqual((self.root / ledger.RESET_FILE).read_text().strip(), '2026-12-18T13:00:00.000Z')
        second = self.run_ledger()                            # a second runner, the same hour: not one more
        self.assertEqual(len(self.gh.calls), 3)
        self.assertIn('budget', second)

    def test_rate_a_crash_right_after_a_request_still_counts_it(self):
        def crash(variables):
            raise KeyboardInterrupt
        self.gh.fail = crash
        with self.assertRaises(KeyboardInterrupt):
            self.run_ledger()
        self.assertEqual(self.store.pace['github'], 1)

    def test_rate_the_site_cap_is_a_hard_stop(self):
        # Codex: the site had no hard stop. r15 review (P2-a): for puts; an invalidate is counted, never refused
        self.store.pace['site'] = ledger.HOURLY_SITE - 2
        self.seed_site()
        sender = ledger.Sender(self.site, clock=lambda: T0 + timedelta(minutes=5),
                               reserve=ledger.Pace(self.store).site)
        posts = len(self.site.posts)
        with patch.object(ledger, 'store_view', return_value=view(T0 - timedelta(minutes=10))), \
                patch.object(ledger, 'ledger_rows', return_value=[row('proofs/p0.lean', T0 - timedelta(hours=3), 1)]):
            self.assertEqual(sender.send(self.store), 'put')      # a probe and one chunk: the cap reached
            self.assertEqual(sender.send(self.store), 'site-cap')
        # r18f: the capped put is a failed publication: its invalidate (urgent, counted past the cap) goes out
        self.assertEqual(len(self.site.posts), posts + 3)
        self.assertEqual(self.site.posts[-1], invalidated('publish-failed'))
        self.assertIsNone(sender.owed)
        self.assertEqual(self.store.pace['site'], ledger.HOURLY_SITE + 1)   # the invalidate: counted past the cap

    def test_rate_the_bootstrap_stays_within_r10s_own_rate(self):
        # Neon (4 h simulation): r10 (801094f) bootstrapped at 628-1,284 GitHub requests an hour; sweep-speed at the
        # 1,500 cap (the cap became a target)
        answers, calls, posts = self.simulate(3000, 30)
        self.assertIn('complete', self.events)
        bootstrap = [t for t, swept in calls if not swept]
        span = max(bootstrap) - min(bootstrap)
        self.assertGreater(len(bootstrap), 20)
        self.assertLessEqual(len(bootstrap) - 1, span / ledger.BOOTSTRAP_PAGE_EVERY + 1e-6)
        self.assertLessEqual((len(bootstrap) - 1) / span * 3600, 628)

    def test_rate_sweeps_are_anchored_to_their_start(self):
        # Neon: steady state, 5,000 PRs: 491 / 951 GitHub / site requests an hour (r10) became 748 / 1,464: the next
        # sweep began 5 min after the last one ENDED, so a faster sweep meant more sweeps
        answers, calls, posts = self.simulate(5000, 180)
        starts = [p['listed_at'] for p in self.store.pages if p['cursor'] is None]
        self.assertGreaterEqual(len(starts), 2)
        gaps = [(ingest.timestamp(b) - ingest.timestamp(a)).total_seconds() for a, b in zip(starts, starts[1:])]
        self.assertTrue(all(g >= ledger.SWEEP_EVERY for g in gaps), gaps)
        hours = 3
        steady = [t for t, _ in calls if t >= 3600]
        self.assertLessEqual(len(steady) / (hours - 1), 491)
        self.assertLessEqual(len([t for t in posts if t >= 3600]) / (hours - 1), 951)
        self.assertLessEqual(max(sum(1 for t, _ in calls if h * 3600 <= t < (h + 1) * 3600) for h in range(hours)),
                             ledger.HOURLY_GITHUB)

    def test_p2_one_clock_value_per_reservation(self):
        self.assertEqual(ledger.RESERVE_SQL.count('clock_timestamp()'), 1)
        self.assertFalse(hasattr(ledger, 'PACE_SQL'))


class SweepSpeedR15ReviewTest(SweepSpeedBase):
    """Codex + Neon on sweep-speed r14 (e182f82), on r15: every page spaced, every site exchange counted, the hour read
    under the lock, rates bounded by start times (and backing off), the page slot kept across runs, a refusal told
    from a 404, and a catch-up's budget the run's."""

    def steady(self):
        """A store past its bootstrap: a complete sweep (begun 2 h ago), caught up."""
        self.store.state.update(complete_sweep=1, caught_up_sweep=1, through_at=z(T0 - timedelta(minutes=10)),
                                sweep_of=1, sweep_listed_at=z(T0 - timedelta(hours=2)))

    def test_p1_every_page_is_spaced_in_the_steady_state(self):
        # Neon: PAGE_EVERY applied to the bootstrap only; at 59k PRs the steady state made 1,196 GitHub / 2,369 site
        # requests an hour (801094f: 730 / 1,436) and a run reached the 1,500 cap (invalidate, exit 4)
        self.steady()
        answers, calls, posts = self.simulate(3000, 60)
        self.assertGreater(len(self.page_times), 50)
        gaps = [b - a for a, b in zip(self.page_times, self.page_times[1:])]
        self.assertGreaterEqual(min(gaps), ledger.PAGE_EVERY - 1e-6)
        self.assertLessEqual(len(calls), 730)
        self.assertLessEqual(len(posts), 1436)
        self.assertNotIn('budget', answers)

    @unittest.skipUnless(os.environ.get('OMA_TEST_SIM') == '1', 'set OMA_TEST_SIM=1 for the 59k-PR simulation (~45 s)')
    def test_p1_the_steady_state_at_59k_prs_stays_within_r10s_rate(self):
        self.steady()
        answers, calls, posts = self.simulate(59000, 120)
        for h in range(2):
            self.assertLessEqual(sum(1 for t, _ in calls if h * 3600 <= t < (h + 1) * 3600), 730)
            self.assertLessEqual(sum(1 for t in posts if h * 3600 <= t < (h + 1) * 3600), 1436)
        self.assertNotIn('budget', answers)

    def test_p2a_the_site_cap_never_stops_an_invalidate_and_counts_it(self):
        # Codex: urgent exchanges did not reserve (store unreadable) or were refused at the cap (r14: a doubt then
        # stayed owed, exit 7, while the site may read a seed). r15: an invalidate is safety-critical: it goes out
        # and is counted
        self.seed_site()
        self.store.pace['site'] = ledger.HOURLY_SITE
        sender = ledger.Sender(self.site, clock=lambda: T0 + timedelta(minutes=5), reserve=ledger.Pace(self.store).site)
        posts = len(self.site.posts)
        self.assertEqual(sender.invalidate('step-failed'), 'step-failed')
        self.assertEqual(len(self.site.posts), posts + 2)        # its probe (no epoch seen yet) and the invalidate
        self.assertEqual(self.store.pace['site'], ledger.HOURLY_SITE + 2)
        self.assertIsNone(sender.owed)
        self.assertIsNone(self.site.read(['proofs/p0.lean']))

    def test_p2a_the_no_040_invalidate_is_reserved(self):
        def db(query, **kwargs):   # 040 not usable (an old revision): the pace columns are there
            return 'f' if query == ledger.NEEDS_040 else self.store(query, **kwargs)
        answers = self.run_ledger(db=db)
        self.assertEqual(ledger.exit_code(answers), 6)
        self.assertGreater(len(self.site.posts), 0)
        self.assertEqual(self.store.pace['site'], len(self.site.posts))

    def test_p2a_the_off_mode_shutdown_is_reserved(self):
        sender = ledger.Sender(self.site, clock=lambda: T0 + timedelta(minutes=5))
        self.assertTrue(ledger.shutdown_off(self.store, sender))
        self.assertEqual(self.store.pace['site'], 2)              # its probe and its invalidate
        self.assertEqual(len(self.site.posts), 2)

    def test_p2b_the_reservation_reads_the_hour_under_the_lock(self):
        # Neon: the hour came from the statement's start, before the row lock: a reservation that waited across the
        # boundary reset the new hour's count (1,502 sent, 1,500 recorded). (A real lock wait: test_pr_ledger_store)
        sql = ledger.RESERVE_SQL
        self.assertLess(sql.index('FOR UPDATE'), sql.index('clock_timestamp()'))
        self.assertIn('greatest(', sql.split('clock_timestamp()')[0][-40:])
        self.assertEqual(sql.count('clock_timestamp()'), 1)

    def test_p2c_failed_github_reads_back_off(self):
        # Codex: rates rose under 429s and slow answers (every retry at once or 15-30 s later, whatever came back).
        # r15: request starts are paced by the wall clock, and each failure doubles the spacing
        time_ = FakeTime()
        starts = []

        def limited(variables):
            starts.append(time_.t)
            return RuntimeError('HTTP 429: API rate limit exceeded')
        self.gh.fail = limited
        with patch.object(ledger, 'retry_delay', return_value=15.0):
            ledger.run(self.root, 'o/r', 60, 'f' * 40, read=self.gh, db=self.store, clock=time_.clock,
                       monotonic=time_.monotonic, sleep=time_.sleep)
        gaps = [b - a for a, b in zip(starts, starts[1:])]
        self.assertGreater(len(gaps), 4)
        self.assertGreaterEqual(max(gaps), 4 * ledger.GITHUB_EVERY * 2)
        self.assertEqual(gaps[-3:], sorted(gaps[-3:]))

    def test_p2c_github_starts_are_paced_by_the_wall_clock(self):
        # request STARTS, whatever the answers' speed: never more than GITHUB_BURST within GITHUB_EVERY (a token
        # bucket; r14 let a catch-up's reads, a page and its compares go out back to back)
        self.steady()
        for i in range(60, 120):   # 60 PRs updated since the last claim: the first catch-up reads them by number
            self.gh.add(i + 1, T0 - timedelta(days=3), [(f'proofs/q{i}.lean', 'ADDED')],
                        updated=T0 - timedelta(minutes=2))
        answers, calls, posts = self.simulate(3000, 60)
        self.assertIn('catch-up', answers)
        starts = [t for t, _ in calls]
        for i in range(len(starts) - ledger.GITHUB_BURST):
            window = starts[i + ledger.GITHUB_BURST] - starts[i]
            self.assertGreaterEqual(window, ledger.GITHUB_EVERY - 1e-6)

    def test_p2c_a_busy_site_is_not_retried_every_cycle(self):
        # Neon: each 429 to a chunk made the next cycle a whole seed again: the site's rate rose with its errors
        self.steady()

        chunks = []

        def busy(body):
            if 'probe' in body or 'invalidate' in body:
                return self.site(body)
            chunks.append(body)
            raise ledger.SiteBusy('HTTP 429')
        answers, calls, posts = self.simulate(3000, 30, post=busy)
        self.assertGreater(answers.count('busy'), 3)
        self.assertLessEqual(len(chunks), 30, answers[-40:])   # the put back-off holds: no seed every cycle
        # r18f (no vouching): every cycle whose put did not go through (busy, or backed off) invalidates, at most one
        # invalidate (and no probe) for each: the availability cost, bounded by the cycles' own pace
        invalidates = [p for p in self.site.posts if p.get('reason') == 'publish-failed']
        self.assertLessEqual(len(invalidates), answers.count('busy'))
        self.assertLessEqual(len(posts), 3 * answers.count('busy') + 30)

    def test_p2d_the_page_slot_is_kept_across_runs(self):
        # Codex: next_page lived in the run: a restart (or the next workflow run) listed at once
        self.steady()
        self.store.state['pace_page_at'] = z(T0 + timedelta(seconds=ledger.PAGE_EVERY))   # the last run's slot
        self.simulate(3000, 2)
        self.assertTrue(self.page_times)
        self.assertGreaterEqual(self.page_times[0], ledger.PAGE_EVERY - 0.5)
        self.assertGreater(ingest.timestamp(self.store.state['pace_page_at']), T0 + timedelta(seconds=6))

    def test_p2e_a_404_to_the_bootstrap_invalidate_does_not_pause(self):
        # Codex (r15): gate() treated a 404 like an unanswered invalidate. r18 (r16+r17 review P1-1) reverses it: a 404
        # (any body, the receiver's shadow-off one included) is unanswered: the gate holds (nothing read), owed, exit 7
        def off(body):
            raise ledger.SiteOff('HTTP 404 accept_shadow_disabled')
        answers = self.run_ledger(sender=ledger.Sender(off, clock=lambda: T0 + timedelta(minutes=5)))
        self.assertNotIn('page', self.events)
        self.assertEqual(self.gh.calls, [])
        self.assertEqual(ledger.exit_code(answers), 7)

    def test_p2e_a_refused_bootstrap_invalidate_stops_the_listing(self):
        # Codex: and a refusal like a 404: the cycle after it read GitHub with the site possibly still readable
        self.seed_site()

        def refusing(body):
            if 'invalidate' in body:
                raise ledger.SiteRefused('the site refused the put (HTTP 403)')
            return self.site(body)
        answers = self.run_ledger(sender=ledger.Sender(refusing, clock=lambda: T0 + timedelta(minutes=5)))
        self.assertEqual(self.gh.calls, [])
        self.assertEqual(ledger.exit_code(answers), 7)

    def test_p2f_a_catch_up_over_budget_stops_the_run(self):
        # Codex: catch_up returned None on OverBudget: the run went on and could end with exit 0, not 4
        self.store.state.update(complete_sweep=1, through_at=z(T0 - timedelta(minutes=5)))
        self.gh.add(100, T0 - timedelta(hours=1), [('proofs/a.lean', 'ADDED')], updated=T0 - timedelta(minutes=1))
        with self.assertRaises(ingest.OverBudget):
            ledger.catch_up(self.root, 'o/r', ledger.LedgerBudget(requests=1), self.gh, self.store,
                            ledger.Pager(sleep=no_sleep), 'f' * 40, clock=lambda: T0)
        self.assertEqual(self.store.catchups, [])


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
        # the wait for the next run is in its own job (github.token); only the tools read pauses here, before the App
        # token is minted, and its step has its own limit
        self.assertNotRegex(ledger_job, r'(?m)^\s*sleep\b')
        self.assertEqual(ledger_job.count('sleep('), 1)
        self.assertLess(ledger_job.index('sleep('), ledger_job.index('create-github-app-token'))
        self.assertIn('Tools at this commit (no git)\n        timeout-minutes: 6\n', ledger_job)

    def test_next_run_is_not_always_and_waits_on_limits(self):
        self.assertIn('!cancelled()', self.text)
        self.assertNotIn('always()', self.text)
        nxt = self.text.split('\n  next:')[1]
        self.assertIn('RESET_AT', nxt)
        self.assertIn('wait=300', nxt)
        self.assertIn('3|4)', nxt)

    def test_every_script_is_strict(self):
        scripts = re.findall(r'run: \|\n((?:          .*\n|\n)+)', self.text)
        self.assertEqual(len(scripts), 5)
        for script in scripts:
            self.assertEqual(script.strip().splitlines()[0], 'set -euo pipefail')

    def test_no_git_and_a_failed_start_still_runs_again(self):
        # 22 Dec 2026: two checkouts ended on HTTP 429; the switch was never read, so the next run was skipped
        self.assertNotIn('uses: actions/checkout', self.text)
        self.assertIn("needs.ledger.outputs.mode == ''", self.text)
        self.assertEqual(self.text.count('--main "$GITHUB_SHA"'), 2)   # no rev-parse fallback: there is no checkout

    def step(self, name):
        block = self.text.split(f'      - name: {name}\n', 1)[1]
        script = re.search(r'run: \|\n((?:          .*\n|\n)+)', block)[1]
        return ''.join(line[10:] if line.strip() else line for line in script.splitlines(True))

    def fake_gh(self, folder, body):
        gh = Path(folder) / 'gh'
        gh.write_text('#!/bin/bash\n' + body)
        gh.chmod(0o755)
        (Path(folder) / 'sleep').write_text('#!/bin/bash\n')
        (Path(folder) / 'sleep').chmod(0o755)
        return dict(os.environ, PATH=f"{folder}:{os.environ['PATH']}", GITHUB_REPOSITORY='o/r', GITHUB_SHA='a' * 40)

    def tools_step(self, text, oid, raw=''):
        with TemporaryDirectory() as tmp:
            blob = dict(oid=oid, text=text)
            reply = dict(data=dict(repository=dict(
                tools=dict(entries=[dict(name='x.py', type='blob', object=blob)]), switch=None)))
            (Path(tmp) / 'reply').write_text(json.dumps(reply))
            (Path(tmp) / 'raw').write_text(json.dumps(dict(content=raw)))
            env = self.fake_gh(tmp, f'if [[ "$2" == graphql ]]; then cat "{tmp}/reply"; else cat "{tmp}/raw"; fi\n')
            run = subprocess.run(['bash', '-c', self.step('Tools at this commit (no git)')], cwd=tmp, env=env,
                                 capture_output=True, text=True, timeout=60)
            path = Path(tmp) / 'tools/x.py'
            return run.returncode, path.read_bytes() if path.exists() else None

    def test_tools_are_written_only_when_they_match_their_blob_id(self):
        good = b'print(1)\r\n'
        oid = hashlib.sha1(b'blob %d\0' % len(good) + good).hexdigest()
        self.assertEqual(self.tools_step(good.decode(), oid), (0, good))
        raw = base64.b64encode(good).decode()
        self.assertEqual(self.tools_step('print(1)\n', oid, raw), (0, good))   # changed by GraphQL: the raw blob
        code, written = self.tools_step('print(2)\n', oid, base64.b64encode(b'print(3)').decode())
        self.assertNotEqual(code, 0)
        self.assertIsNone(written)

    def test_a_failed_dispatch_is_tried_again(self):
        # 21 Dec 2026 18:12Z: one HTTP 500 ended the chain
        for fails, tries, ok in ((2, 3, True), (9, 5, False)):
            with TemporaryDirectory() as tmp:
                env = self.fake_gh(tmp, f'echo x >> "{tmp}/n"; (( $(wc -l < "{tmp}/n") > {fails} ))\n')
                run = subprocess.run(['bash', '-c', self.step('Next run')], env=dict(env, RC='0', RESET_AT=''),
                                     capture_output=True, text=True, timeout=60)
                self.assertEqual((run.returncode == 0, len((Path(tmp) / 'n').read_text().split())), (ok, tries))

    def test_oidc_note_kept(self):
        self.assertIn('pr-ingest.yml@refs/heads/main', self.text)
        self.assertIn('id-token: write', self.text)


class R14ReviewTest(SweepSpeedBase):
    """pr-ingest r14 review (Codex + Neon, against r14 + receiver c12; the sweep-speed base e182f82), fixed in r15:
    the sender-side items the offline tests can show. The store ones (one snapshot, a bump for every write that changes
    a put, one bump per transaction) are tests/test_pr_ledger_store.py test_r15_* and tests/test_pr_ingest_store.py
    test_040_r15_*; the receiver's (c12_gen, duplicate keys) are vectors 67-77. Each fails on the base and passes on
    r15."""
    def sender(self, post=None, clock=None):
        return ledger.Sender(post or self.site, clock=clock or (lambda: T0 + timedelta(minutes=5)))

    def test_p2_a_persistent_doubt_posts_one_invalidate_and_again_only_when_the_site_could_be_seeded(self):
        # Neon: a hidden store posted probe + invalidate every cycle (every sweep page). r15: one acknowledged
        # invalidate; the same doubt again probes and posts only when the site could have been seeded since (a
        # seed, another epoch, a generation staged); a new doubt always posts
        rows = [row('proofs/p0.lean', T0 - timedelta(hours=3), 1)]
        current = [view(T0)]
        a = self.sender()
        with patch.object(ledger, 'store_view', side_effect=lambda db: current[0]), \
                patch.object(ledger, 'ledger_rows', side_effect=lambda db, prs=None: list(rows)):
            self.assertEqual(a.send(None), 'put')
            current[0] = view(T0, hidden=[dict(pr=7, reason='too-many-files')])
            for _ in range(5):
                self.assertEqual(a.send(None), 'hidden')
            invalidates = lambda: [p for p in self.site.posts if 'invalidate' in p]   # noqa: E731
            self.assertEqual(len(invalidates()), 1)                                   # r14: 5
            self.assertIsNone(self.site.read(['proofs/p0.lean']))
            b = self.sender()                                                          # B seeds (a view of its own)
            current[0] = view(T0)
            self.assertEqual(b.send(None), 'put')
            current[0] = view(T0, hidden=[dict(pr=7, reason='too-many-files')])
            self.assertEqual(a.send(None), 'hidden')                                  # the probe shows the seed
            self.assertEqual(len(invalidates()), 2)
            self.assertIsNone(self.site.read(['proofs/p0.lean']))
            self.assertEqual(b.invalidate('step-failed'), 'step-failed')               # another epoch
            self.assertEqual(a.send(None), 'hidden')
            self.assertEqual(len(invalidates()), 4)
            parts = [ledger.wire(r) for r in rows]
            self.site(dict(gen=10**13, part=0, parts=2, seed=True, base_gen=self.site.done_gen, final=False,
                           through_at=None, from_at=None, rows=parts, epoch=self.site.epoch, contract=12))
            self.assertEqual(a.send(None), 'hidden')                                  # a generation staged
            self.assertEqual(len(invalidates()), 5)
            self.assertEqual(a.send(None, doubt='step-failed'), 'step-failed')         # a new doubt: posted
            self.assertEqual(a.send(None), 'hidden')                                  # and the store's again
            self.assertEqual(len(invalidates()), 7)
            self.assertEqual(a.send(None), 'hidden')
            self.assertEqual(len(invalidates()), 7)
            self.assertIsNone(a.owed)

    def test_p2_a_persistent_doubt_pauses_the_run_between_cycles(self):
        # Neon: persistent doubts sent probe + invalidate on every sweep page with no sleep. r15: 15-30 s between
        # such cycles, and one invalidate
        self.store.state.update(complete_sweep=1, caught_up_sweep=1, through_at=z(T0 - timedelta(minutes=10)))
        slept = []
        hidden = view(T0 - timedelta(minutes=10), hidden=[dict(pr=7, reason='too-many-files')])
        with patch.object(ledger, 'store_view', return_value=hidden), \
                patch.object(ledger, 'ledger_rows', return_value=[]):
            answers = ledger.run(self.root, 'o/r', 1, 'f' * 40, read=self.gh, db=self.store, sender=self.sender(),
                                 clock=lambda: T0 + timedelta(minutes=5), monotonic=iter(range(0, 10**6, 3)).__next__,
                                 sleep=slept.append)
        self.assertGreaterEqual(answers.count('hidden'), 3, answers)
        self.assertEqual(self.events.count('invalidate'), 1, self.events)                # r14: one a cycle
        self.assertGreaterEqual(len([t for t in slept if 15 <= t <= 30]), answers.count('hidden') - 1, slept)

    def test_p2_a_404_to_the_invalidate_is_no_alert(self):
        # Neon (r14): r14 ALERTed on a 404 to the invalidate. r18 (r16+r17 review P1-1) reverses r15's answer: the
        # receiver's 404 leaves its ledger (and an old seed) untouched: it is an unacknowledged invalidate, ALERT, owed
        def post(body):
            if 'invalidate' in body:
                raise ledger.SiteOff('404')
            return self.site(body)
        a = self.sender(post)
        out = io.StringIO()
        with redirect_stdout(out):
            self.assertEqual(a.invalidate('hidden'), 'busy')
        self.assertIn('ALERT', out.getvalue())
        self.assertEqual(a.owed, 'hidden')

    def test_p2_a_claim_before_the_coverage_start_invalidates_instead_of_seeding(self):
        # Neon: a runner 1 s behind the one whose bootstrap set the coverage start: claim (now - 120 s on its clock)
        # before from_at: the site 400s the seed, the run exits 7. r15: an invalidate, nothing refused, nothing owed
        now = T0 + timedelta(minutes=5)
        a = self.sender(clock=lambda: now)
        since = now - timedelta(seconds=ledger.MARGIN) + timedelta(seconds=1)
        with patch.object(ledger, 'store_view', return_value=view(now - timedelta(seconds=30), since=since)), \
                patch.object(ledger, 'ledger_rows', return_value=[row('proofs/p0.lean', T0 - timedelta(hours=3), 1)]):
            self.assertEqual(a.send(None), 'claim-before-coverage')
        self.assertEqual([p for p in self.site.posts if 'gen' in p], [])
        self.assertEqual(self.site.refused, [])
        self.assertIsNone(a.owed)
        self.assertNotEqual(ledger.exit_code(ledger.unacked(a)), 7)
        self.assertIn(invalidated('claim-before-coverage'), self.site.posts)

    def test_main_tip_descent_fence(self):
        # agreed with the site owner: the store remembers the last main tip a run verified; a run whose main does not
        # descend from it (a rewind) invalidates and exits 6; a descendant is recorded and the run goes on
        def run(main):
            return ledger.run(self.root, 'o/r', 1, main, read=self.gh, db=self.store, sender=self.sender(),
                              clock=lambda: T0 + timedelta(minutes=5), monotonic=iter(range(0, 10**6)).__next__,
                              sleep=no_sleep)
        with patch.object(ledger, 'store_view', side_effect=self.current), \
                patch.object(ledger, 'ledger_rows', return_value=[row('proofs/p0.lean', T0 - timedelta(hours=3), 1)]):
            self.assertEqual(ledger.exit_code(run('a' * 40)), 0)
            self.assertEqual(self.store.state.get('main_tip'), 'a' * 40)
            self.gh.push_main('b' * 40, 'a' * 40)
            self.assertEqual(ledger.exit_code(run('b' * 40)), 0)                       # a descendant: recorded
            self.assertEqual(self.store.state.get('main_tip'), 'b' * 40)
            self.seed_site()
            pages, calls = self.events.count('page'), len(self.gh.calls)
            self.gh.main = 'c' * 40                                  # r18c: GitHub's live main is c too: rewound
            answers = run('c' * 40)                                                    # c does not contain b
            self.assertIn('main-rewound', answers)
            self.assertEqual(ledger.exit_code(answers), 6)                             # the base: 0
            self.assertEqual(self.site.posts[-1], invalidated('main-rewound'))
            self.assertIsNone(self.site.read(['proofs/p0.lean']))
            self.assertEqual(self.events.count('page'), pages)                         # nothing listed
            # r16: two compares (does c contain b? does b contain c? neither: diverged, the rewind hold is set); r18
            # (Neon P2): one (a main behind the tip sets the hold too); r18c: and the live main read (it is c)
            self.assertEqual(len(self.gh.calls), calls + 2)
            self.assertTrue(self.store.state.get('rewind_hold'))
            self.assertEqual(self.store.state.get('main_tip'), 'b' * 40)               # kept
        self.assertEqual(ledger.EXIT['main-rewound'], 6)
        self.assertEqual(ledger.exit_code(['put', 'main-rewound']), 6)


class R15ReviewTest(SweepSpeedBase):
    """pr-ingest r15 review (Codex + Neon, against r15 + receiver c12 9c9cae7; on the sweep-speed base 0326a57), fixed
    in r16: the sender-side items. Each fails on the base and passes on r16, except the bootstrap-rate guard
    (marked)."""
    def sender(self, post=None, clock=None):
        return ledger.Sender(post or self.site, clock=clock or (lambda: T0 + timedelta(minutes=5)))

    def test_p1_a_quiet_doubt_never_lets_a_seed_in_flight_land(self):
        # Codex: A invalidates on hidden (epoch 1); B probes epoch 1 and prepares a seed of a later, publishable store
        # (delayed on the wire); A sees hidden again with an unchanged probe and posted nothing (r15); B's seed then
        # landed and the path it omits read free. r16: the store moved since A's acknowledged invalidate (store_gen),
        # so A posts a fresh one, and B's chunk gets 409 stale_epoch
        held = [row('proofs/a.lean', T0 - timedelta(hours=3), 1), row('proofs/x.lean', T0 - timedelta(hours=2), 7)]
        current, rows = [view(T0, store_gen=1)], [list(held)]
        a = self.sender()
        with patch.object(ledger, 'store_view', side_effect=lambda db: current[0]), \
                patch.object(ledger, 'ledger_rows', side_effect=lambda db, prs=None: list(rows[0])):
            self.assertEqual(a.send(None), 'put')
            self.assertEqual(self.site.read(['proofs/x.lean'])['proofs/x.lean'], ledger.iso_ms(T0 - timedelta(hours=2)))
            current[0] = view(T0, hidden=[dict(pr=9, reason='too-many-files')], store_gen=2)
            self.assertEqual(a.send(None), 'hidden')                       # epoch 1, acknowledged
            epoch = self.site.epoch
            # B: probes epoch 1, then snapshots a publishable store (gen 3) whose seed omits x.lean; delayed
            late = []

            def delayed(body):
                if 'gen' in body:
                    late.append(body)
                    raise ledger.SiteBusy('timeout')                     # on the wire, not answered yet
                return self.site(body)
            b = self.sender(delayed)
            current[0], rows[0] = view(T0, store_gen=3), held[:1]
            self.assertEqual(b.send(None), 'busy')
            self.assertEqual(late[0]['epoch'], epoch)
            current[0], rows[0] = view(T0, hidden=[dict(pr=9, reason='too-many-files')], store_gen=4), list(held)
            self.assertEqual(a.send(None), 'hidden')                       # the probe alone shows nothing new
            self.assertGreater(self.site.epoch, epoch)                     # r15: no post, epoch 1 kept
            with self.assertRaises(ledger.SiteConflict):                   # r15: 200, and the seed completed
                self.site(late[0])
            self.assertEqual(self.site.refused[-1], 'stale_epoch')
            self.assertIsNone(self.site.read(['proofs/x.lean']))           # r15: x.lean read free
            # the store unmoved: the same doubt stays quiet (one probe, no post)
            posts = len(self.site.posts)
            self.assertEqual(a.send(None), 'hidden')
            self.assertEqual([p for p in self.site.posts[posts:] if 'invalidate' in p], [])

    def test_p2_the_site_main_doubts_are_persistent_while_the_store_is_unmoved(self):
        # r15 review P2: no-usable-main (and main-behind, main-unverified) posted an invalidate every cycle; r16 made
        # them quiet on an unmoved store. r18 (r16+r17 review P1-2, Neon) reverses that: they are not caused by the
        # store, so they post every cycle again, and the run pauses 15-30 s between such cycles (LASTING)
        current = [view(T0, store_gen=5)]
        a = self.sender()
        self.site.main_sha = None
        with patch.object(ledger, 'store_view', side_effect=lambda db: current[0]), \
                patch.object(ledger, 'ledger_rows', return_value=[row('proofs/p0.lean', T0 - timedelta(hours=3), 1)]):
            for _ in range(4):
                self.assertEqual(a.send(None), 'no-usable-main')
            self.assertEqual(sum('invalidate' in p for p in self.site.posts), 4)
        for why in ('no-usable-main', 'main-behind', 'main-unverified', 'claim-before-coverage'):
            self.assertIn(why, ledger.BOOTSTRAP | ledger.LASTING)   # r18c: r15-r18b's PERSISTENT (unused)
            self.assertIn(why, ledger.LASTING)
            self.assertNotIn(why, ledger.QUIET)

    def test_p1_the_bootstrap_stays_quiet_while_its_pages_move_the_store(self):
        # (a guard, passes on the base too: there the quiet rule ignored the store) r16's store rule must not turn the
        # bootstrap back into one invalidate a page: every page moves store_gen, but the phase (from_sweep,
        # caught_up_sweep, the claim, the coverage start) stays, and nothing can be published by anyone meanwhile
        for i in range(60, 400):
            self.gh.add(i + 1, T0 - timedelta(hours=2, minutes=-i % 50), [(f'proofs/p{i}.lean', 'ADDED')])
        gens, plain = [], self.current

        def current(db):
            s = self.store.state
            v = plain(db)
            gens.append(s['store_gen'])
            return dict(v, store_gen=s['store_gen'], phase=[1, s['caught_up_sweep'], None, None])
        with patch.object(self, 'current', side_effect=current):
            self.run_ledger(minutes=3)
        before = self.events[:self.events.index('complete')]
        self.assertGreater(before.count('page'), 8)
        self.assertGreater(len(set(gens)), 8)
        self.assertEqual(before.count('invalidate'), 1, before)

    def test_p2_a_refusal_keeps_the_gate_closed(self):
        # Codex: a 401 to a chunk stopped the puts, but gate() then opened on the stopped sender and the run went on
        # reading GitHub (7 reads) while the old seed could still be read; r16: nothing read after it, owed, exit 7
        self.seed_site()
        self.store.state.update(complete_sweep=1, caught_up_sweep=1, through_at=z(T0 - timedelta(minutes=10)))
        at = []

        def refusing(body):
            if 'gen' in body:
                at.append(len(self.gh.calls))
                raise ledger.SiteRefused('the site refused the put (HTTP 401)')
            return self.site(body)
        answers = self.run_ledger(minutes=5, sender=self.sender(refusing))
        self.assertEqual(len(at), 1, answers)
        self.assertEqual(len(self.gh.calls), at[0], answers)        # r15: GitHub reads after the refusal
        self.assertEqual(ledger.exit_code(answers), 7)

    def test_p2_seed_required_reseeds_in_the_same_send(self):
        # r15 review P2: a 409 seed_required (the site unseeded at the epoch the put read) ended the send with
        # 'conflict', nothing owed: a run ending there exited 0 and the site stayed unseeded. r16: probe, seed now
        rows = [row('proofs/a.lean', T0 - timedelta(hours=1), 5)]
        a = self.sender()
        with patch.object(ledger, 'store_view', return_value=view(T0 - timedelta(minutes=2))), \
                patch.object(ledger, 'ledger_rows', return_value=rows):
            self.assertEqual(a.send(None), 'put')
            raced = []

            def racing(body):
                got = self.site(body)
                if 'probe' in body and not raced:
                    raced.append(1)
                    self.site.seeded = False                     # unseeded at this epoch after the probe
                return got
            a.post = racing
            a.dirty.add(5)
            self.assertEqual(a.send(None), 'put')                # r15: 'conflict'
        self.assertIn('seed_required', self.site.refused)
        self.assertTrue(self.site.posts[-1]['seed'] and self.site.seeded)
        self.assertIsNotNone(self.site.read(['proofs/a.lean']))
        # the code comes from the receiver's 409 body (section 5: {"error": "seed_required"})
        boom = ledger.urllib.error.HTTPError('u', 409, 'x', {}, io.BytesIO(b'{"ok": false, "error": "seed_required"}'))
        with patch.object(ledger.urllib.request, 'urlopen', side_effect=boom), \
                self.assertRaises(ledger.SiteConflict) as raised:
            ledger.site_post(dict(through_at='x', rows=[]), site='https://s', token=lambda: 'jwt')
        self.assertEqual(getattr(raised.exception, 'code', None), 'seed_required')

    def test_the_rewind_import_is_a_precondition_the_sender_checks(self):
        # r15 review (docs): coverage must stay off until the rewind's holds are imported; r15 only said so. r16: a
        # diverged main sets pr_ingest_ledger.rewind_hold (kept by 040's reset, cleared only by the import's final
        # SQL); while it is set every run invalidates and exits 6 before any GitHub read
        def run(main):
            return ledger.run(self.root, 'o/r', 1, main, read=self.gh, db=self.store, sender=self.sender(),
                              clock=lambda: T0 + timedelta(minutes=5), monotonic=iter(range(0, 10**6)).__next__,
                              sleep=no_sleep)
        with patch.object(ledger, 'store_view', side_effect=self.current), \
                patch.object(ledger, 'ledger_rows', return_value=[row('proofs/p0.lean', T0 - timedelta(hours=3), 1)]):
            self.assertEqual(ledger.exit_code(run('a' * 40)), 0)
            self.gh.push_main('b' * 40, 'a' * 40)
            self.assertEqual(ledger.exit_code(run('b' * 40)), 0)
            self.assertEqual(ledger.exit_code(run('a' * 40)), 6)            # behind the tip
            # r18 (Neon P2): behind sets the hold too (a force-push to an ancestor looks the same); r16/r17: no hold
            self.assertTrue(self.store.state.get('rewind_hold'))
            self.store.state['rewind_hold'] = False                          # the operator: no rewind after all
            self.assertEqual(ledger.exit_code(run('c' * 40)), 6)            # diverged: a rewind, the hold is set
            self.assertTrue(self.store.state.get('rewind_hold'))
            self.store.state['main_tip'] = None                              # the incident's 040 reset (keeps it)
            self.seed_site()
            calls, pages = len(self.gh.calls), self.events.count('page')
            answers = run('c' * 40)
            self.assertIn('rewind-hold', answers)                            # r15: exit 0, a seed after a sweep
            self.assertEqual(ledger.exit_code(answers), 6)
            self.assertEqual(self.site.posts[-1], invalidated('rewind-hold'))
            self.assertIsNone(self.site.read(['proofs/p0.lean']))
            self.assertEqual((len(self.gh.calls), self.events.count('page')), (calls, pages))
            self.store.state['rewind_hold'] = False                          # the import's final SQL
            self.assertEqual(ledger.exit_code(run('c' * 40)), 0)

    def test_the_rollout_and_the_receiver_items_of_r16_are_documented(self):
        doc = (ROOT / 'docs/pr-ledger-put.md').read_text()
        rollout = ' '.join(doc.split('## Rollout of contract 12', 1)[1].split('\n## ', 1)[0].split())
        for text in ('REQUIRED before step 2', 'a c12 seed is readable', 'not `seeded: true` alone',
                     'The c12 migration itself is a no-op'):
            self.assertIn(text, rollout)
        self.assertNotIn('Its migration invalidates', rollout)
        incident = ' '.join(doc.split('**Incident: a rewind of main', 1)[1].split('\n## ', 1)[0].split())
        for text in ('SET rewind_hold = true', 'SET rewind_hold = false', 'exit 6'):
            self.assertIn(text, incident)
        receiver = ' '.join(doc.split('**Receiver must (r16', 1)[1].split('\n## ', 1)[0].split())
        for text in ('max(epoch + 1, now_ms)', 'invalidates first'):
            self.assertIn(text, receiver)


def http_404(body):
    """The HTTPError urlopen raises for a 404 with this body (bytes, or None: no body)."""
    return ledger.urllib.error.HTTPError('u', 404, 'Not Found', {}, None if body is None else io.BytesIO(body))


def posting_404(body):
    """A Sender post: tools/pr_ledger.site_post itself, every request answered 404 with this body."""
    def post(payload):
        with patch.object(ledger.urllib.request, 'urlopen', side_effect=http_404(body)):
            return ledger.site_post(payload, site='https://site.test', token=lambda: 'jwt')
    return post


class R16ReviewTest(SweepSpeedBase):
    """pr-ingest r16 review (on sweep-speed r15 0326a57, carried into r16), fixed in r17: a 404 counts as "site off"
    only with the receiver's exact body; invalidates back off under a persistent 5xx / 429 and stop at the deadline,
    owed; the off-mode shutdown is reserved (the workflow gives it the store); no GitHub back-off sleeps past the
    run's deadline."""
    OFF = b'{"error": "accept_shadow_disabled"}'

    def test_p1_only_the_receivers_exact_404_body_means_site_off(self):
        # r18 (r16+r17 review P1-1): NO 404 body means "off" any more: every one is busy (SiteOff is a SiteBusy)
        for body in (self.OFF, b'{"error":"accept_shadow_disabled"}', b' {"error" : "accept_shadow_disabled"}\n'):
            with patch.object(ledger.urllib.request, 'urlopen', side_effect=http_404(body)), \
                    self.assertRaises(ledger.SiteBusy, msg=body):
                ledger.site_post(dict(probe=True), site='https://s', token=lambda: 'jwt')
        for body in (None, b'', b'Not Found', b'<html>404</html>', b'{"error": "not_found"}', b'{}', b'null',
                     b'{"error": "ACCEPT_SHADOW_DISABLED"}', b'["accept_shadow_disabled"]',
                     b'{"error": "accept_shadow_disabled", "ok": false}',
                     b'{"error": "accept_shadow_disabled", "error": "accept_shadow_disabled"}',   # duplicate key
                     b'{"error": "accept_shadow_disabled"', b'\xff\xfe'):
            with patch.object(ledger.urllib.request, 'urlopen', side_effect=http_404(body)), \
                    self.assertRaises(ledger.SiteBusy, msg=body):
                ledger.site_post(dict(probe=True), site='https://s', token=lambda: 'jwt')

    def test_p1_another_404_keeps_the_invalidate_owed(self):
        # Codex: any 404 counted as acknowledged (site off): a wrong route, a proxy or a deploy gap made the run exit 0
        # with nothing owed while the old seed stayed readable
        self.seed_site()
        sender = ledger.Sender(posting_404(b'Not Found'), clock=lambda: T0 + timedelta(minutes=5))
        self.assertEqual(sender.invalidate('step-failed'), 'busy')
        self.assertEqual(sender.owed, 'step-failed')
        self.assertIsNone(sender.stopped)
        self.assertIsNotNone(self.site.read(['proofs/p0.lean']))   # (it may still be readable: owed)
        answers = self.run_ledger(sender=ledger.Sender(posting_404(b'{"error": "not_found"}'),
                                                       clock=lambda: T0 + timedelta(minutes=5)))
        self.assertEqual(ledger.exit_code(answers), 7)
        self.assertNotIn('site-off', answers)
        self.assertEqual(self.gh.calls, [])            # the gate stays held: nothing read
        # r18 (r16+r17 review P1-1): the receiver's own shadow-off 404 too: owed, nothing read, exit 7
        answers = self.run_ledger(sender=ledger.Sender(posting_404(self.OFF), clock=lambda: T0 + timedelta(minutes=5)))
        self.assertNotIn('site-off', answers)
        self.assertEqual(self.gh.calls, [])
        self.assertEqual(ledger.exit_code(answers), 7)

    def test_p1_the_off_mode_shutdown_is_green_only_on_the_receivers_404(self):
        # r18 (r16+r17 review P1-1): green only on an acknowledged invalidate; the receiver's 404 is not one
        for body, ok in ((self.OFF, False), (b'Not Found', False), (None, False), (b'{"error": "nope"}', False)):
            sender = ledger.Sender(posting_404(body), clock=lambda: T0, reserve=lambda urgent=False: None)
            self.assertEqual(ledger.shutdown_off(self.store, sender), ok, body)
        real = ledger.Sender
        for body, code in ((self.OFF, 7), (b'Not Found', 7), (b'{"error": "accept_shadow_disabled", "x": 1}', 7)):
            (self.root / 'base/.github/pr-ingest').write_bytes(b'off\n')
            with patch.object(ledger, 'Sender', lambda: real(posting_404(body), clock=lambda: T0,
                                                              reserve=lambda urgent=False: None)), \
                    patch.object(ledger, 'run') as run, patch.object(sys, 'argv', ['x', str(self.root), 'o/r']), \
                    redirect_stdout(io.StringIO()):
                self.assertEqual(ledger.main(), code, body)
            run.assert_not_called()

    def busy_site(self, status):
        """A site that answers every request (probe, invalidate, chunk) with `status`."""
        def post(body):
            raise ledger.SiteBusy(f'HTTP {status}')
        return post

    def test_p2_invalidates_back_off_under_a_persistent_5xx_or_429_and_stop_at_the_deadline(self):
        # Codex: an invalidate skipped the busy back-off and was reserved against 10**9: under a persistent 503 a run
        # posted one every 15-30 s for 45 min (~120), every run. r17: its own back-off (30 s doubling to 15 min)
        for status in (503, 429):
            self.setUp()
            self.seed_site()
            answers, calls, posts = self.simulate(60, 45, post=self.busy_site(status))
            self.assertLessEqual(len(posts), 10, (status, posts))
            self.assertGreaterEqual(len(posts), 3, (status, posts))
            gaps = [b - a for a, b in zip(posts, posts[1:])]
            self.assertGreaterEqual(min(gaps), ledger.URGENT_BACKOFF[0], gaps)
            self.assertLessEqual(posts[-1], 45 * 60)                     # none after the deadline
            self.assertLessEqual(self.time.t, 45 * 60 + 60)              # the run ends at its deadline
            self.assertEqual(ledger.exit_code(answers), 7)               # owed, not dropped
            self.assertEqual(calls, [])                                  # and nothing read meanwhile
            self.assertIsNotNone(self.site.read(['proofs/p0.lean']))

    def test_p2_an_answered_invalidate_ends_the_back_off_and_a_busy_chunk_never_delays_one(self):
        t = [0.0]
        down = [2]
        site = self.site

        def flaky(body):
            if down[0] and ('invalidate' in body or 'probe' in body):
                down[0] -= 1
                raise ledger.SiteBusy('HTTP 503')
            return site(body)
        sender = ledger.Sender(flaky, clock=lambda: T0 + timedelta(minutes=5), monotonic=lambda: t[0])
        self.assertEqual(sender.invalidate('step-failed'), 'busy')     # the probe: 503
        self.assertEqual(sender.invalidate('step-failed'), 'busy')     # within 30 s: no request
        self.assertEqual(down, [1])
        t[0] = 31.0
        self.assertEqual(sender.invalidate('step-failed'), 'busy')     # 503 again: 60 s now
        t[0] = 31.0 + 59
        self.assertEqual(sender.invalidate('step-failed'), 'busy')
        self.assertEqual(down, [0])
        t[0] = 31.0 + 61
        self.assertEqual(sender.invalidate('step-failed'), 'step-failed')
        self.assertEqual((sender.urgent_backoff, sender.urgent_until), (0.0, None))
        # a busy chunk sets the puts' back-off only: the next invalidate goes out at once
        down[0] = 0
        sender.backoff, sender.backoff_until = 30.0, t[0] + 30
        self.assertEqual(sender.invalidate('catch-up-unproven'), 'catch-up-unproven')

    def test_p2_the_urgent_cap_is_finite_and_a_refusal_stays_owed(self):
        self.assertLess(ledger.URGENT_SITE_CAP, 10 ** 6)
        self.assertGreater(ledger.URGENT_SITE_CAP, ledger.HOURLY_SITE)
        self.seed_site()
        self.store.pace['site'] = ledger.URGENT_SITE_CAP
        sender = ledger.Sender(self.site, clock=lambda: T0 + timedelta(minutes=5), reserve=ledger.Pace(self.store).site)
        posts = len(self.site.posts)
        self.assertEqual(sender.invalidate('step-failed'), 'site-cap')
        self.assertEqual(len(self.site.posts), posts)
        self.assertEqual(sender.owed, 'step-failed')
        self.assertEqual(ledger.unacked(sender), ['unacked'])

    def test_p3_the_off_mode_shutdown_step_has_the_store(self):
        # Codex: shutdown_off reserved through Pace(store), but the workflow's step had no store: never reserved
        text = (ROOT / '.github/workflows/pr-ingest.yml').read_text()
        step = text.split('- name: Shut down (not shadow)', 1)[1].split('\n      - name:', 1)[0]
        for name in ('OMA_WRITER_PG_URL: ${{ secrets.OMA_WRITER_PG_URL }}', 'OMA_WRITER_PG_CA_FILE', 'psql',
                     'unset OMA_WRITER_PG_CA_PEM'):
            self.assertIn(name, step)
        sender = ledger.Sender(self.site, clock=lambda: T0 + timedelta(minutes=5))
        self.assertTrue(ledger.shutdown_off(self.store, sender))
        self.assertEqual(self.store.pace['site'], len(self.site.posts))

    def test_p4_a_github_back_off_never_sleeps_past_the_deadline(self):
        time_ = FakeTime(latency=0.0)
        spacing = ledger.Spacing(time_.monotonic, time_.sleep, end=100.0)
        spacing.wait()
        for _ in range(5):
            spacing.failed()          # 10, 20, 40, 80, 160 s
        with self.assertRaises(ingest.Throttled):
            spacing.wait()
        self.assertEqual(time_.slept, [])
        unbounded = ledger.Spacing(time_.monotonic, time_.sleep)   # (no deadline: as before)
        unbounded.failed()
        unbounded.wait()
        self.assertEqual(time_.slept, [ledger.GITHUB_EVERY * 2])

    def test_p4_a_run_whose_github_reads_fail_ends_at_its_deadline(self):
        # Codex: Spacing slept up to GITHUB_BACKOFF (300 s) whatever the run's deadline (into the job's timeout)
        time_ = FakeTime()

        def limited(variables):
            return RuntimeError('HTTP 502')
        self.gh.fail = limited
        with patch.object(ledger, 'retry_delay', return_value=15.0):
            answers = ledger.run(self.root, 'o/r', 10, 'f' * 40, read=self.gh, db=self.store, clock=time_.clock,
                                 monotonic=time_.monotonic, sleep=time_.sleep)
        self.assertLessEqual(time_.t, 10 * 60 + 30, (time_.t, time_.slept[-5:]))
        self.assertIn('throttled', answers)
        self.assertEqual(ledger.exit_code(answers), 3)

    def test_r17_the_404_meaning_is_documented(self):
        doc = ' '.join((ROOT / 'docs/pr-ledger-put.md').read_text().split())
        for text in ('{"error":"accept_shadow_disabled"}', 'any other 404', 'URGENT_BACKOFF', 'URGENT_SITE_CAP'):
            self.assertIn(text, doc)
        status = doc.split('## 5. Other status codes', 1)[1].split('## 6.', 1)[0]
        self.assertIn('accept_shadow_disabled', status)
        self.assertIn('owed', status)


class R17ReviewTest(SweepSpeedBase):
    """pr-ingest r16 + r17 review (Codex + Neon, with receiver c12), fixed in r18: no 404 is an acknowledgement; the
    quiet path only for the bootstrap and the post-probe 'hidden' view; the rewind hold checked in every put's
    snapshot (and set on a main behind the tip, or a site main that does not descend); and the P2s. Each fails on r17
    (e7a2ade) and passes on r18."""
    OFF = b'{"error": "accept_shadow_disabled"}'
    HELD = [row('proofs/a.lean', T0 - timedelta(hours=3), 1), row('proofs/x.lean', T0 - timedelta(hours=2), 7)]

    def sender(self, post=None, clock=None, contains=None):
        return ledger.Sender(post or self.site, clock=clock or (lambda: T0 + timedelta(minutes=5)), contains=contains)

    # --- P1-1: a 404 is never an acknowledgement ------------------------------------------------------------------
    def test_p1_1_no_404_body_acknowledges_an_invalidate(self):
        # both reviewers: the receiver's shadow-off branch answers 404 {"error":"accept_shadow_disabled"} WITHOUT
        # touching its ledger; r17 recorded it as "site off", nothing owed, and the old seed read known/free again
        # once shadow was back on. Any body, any spacing, BOM or UTF-16, any Content-Type: busy, owed
        self.seed_site()
        bodies = (self.OFF, b'{"error":"accept_shadow_disabled"}', b' {"error" : "accept_shadow_disabled"}\n',
                  b'\xef\xbb\xbf{"error":"accept_shadow_disabled"}',
                  '{"error":"accept_shadow_disabled"}'.encode('utf-16'),
                  b'Not Found', None)
        for body in bodies:
            sender = self.sender(posting_404(body))
            self.assertEqual(sender.invalidate('step-failed'), 'busy', body)
            self.assertEqual(sender.owed, 'step-failed', body)
            self.assertEqual(ledger.unacked(sender), ['unacked'], body)
            self.assertFalse(ledger.shutdown_off(self.store, self.sender(posting_404(body))), body)
        self.assertIsNotNone(self.site.read(['proofs/p0.lean']))   # the receiver kept its seed: it must stay owed
        # a proxy that echoes the request back (200) is no acknowledgement either
        echo = self.sender(lambda body: dict(body))
        self.assertIn(echo.invalidate('step-failed'), ('busy', 'refused'))
        self.assertEqual(echo.owed, 'step-failed')
        # only the receiver's real answer clears the debt: 200, contract 12, seeded false, an epoch above any seen
        real = self.sender()
        self.assertEqual(real.invalidate('step-failed'), 'step-failed')
        self.assertIsNone(real.owed)
        self.assertIsNone(self.site.read(['proofs/p0.lean']))

    def test_p1_1_a_bootstrap_against_a_shadow_off_site_reads_nothing_and_exits_7(self):
        # Neon: the bootstrap made 7 GitHub reads and exited 0 against the receiver's 404. r18: the gate holds
        self.seed_site()
        answers = self.run_ledger(sender=self.sender(posting_404(self.OFF)))
        self.assertEqual(self.gh.calls, [])
        self.assertEqual(ledger.exit_code(answers), 7)
        real = ledger.Sender
        (self.root / 'base/.github/pr-ingest').write_bytes(b'off\n')   # the off mode's shutdown: exit 7 too
        with patch.object(ledger, 'Sender', lambda: real(posting_404(self.OFF), clock=lambda: T0,
                                                          reserve=lambda urgent=False: None)), \
                patch.object(ledger, 'run') as run, patch.object(sys, 'argv', ['x', str(self.root), 'o/r']), \
                redirect_stdout(io.StringIO()):
            self.assertEqual(ledger.main(), 7)
        run.assert_not_called()

    # --- P1-2: quiet only for the bootstrap and the post-probe 'hidden' view ---------------------------------------
    def race(self, a, b, before_a=None, before_b=None):
        """A doubts (posts), B (another sender) probes that epoch and prepares a seed that stays on the wire, A doubts
        again at the same store_gen, then B's chunk arrives. Returns what the site then reads for the held paths."""
        late = []

        def delayed(body):
            if 'gen' in body:
                late.append(body)
                raise ledger.SiteBusy('timeout')   # on the wire, not answered yet
            return self.site(body)
        b.post = delayed
        current = view(T0, store_gen=5)
        with patch.object(ledger, 'store_view', return_value=current), \
                patch.object(ledger, 'ledger_rows', side_effect=lambda db, prs=None: list(self.HELD)):
            (before_a or (lambda: None))()
            first = a.send(None)
            (before_b or (lambda: None))()
            self.assertEqual(b.send(None), 'busy')
            (before_a or (lambda: None))()
            again = a.send(None)
            self.assertEqual(first, again)
            (before_b or (lambda: None))()
        try:
            self.site(late[0])                  # r17: 200, the seed completes
        except ledger.SiteConflict:
            self.assertEqual(self.site.refused[-1], 'stale_epoch')
        return first, self.site.read([r['path'] for r in self.HELD])

    def test_p1_2_main_unverified_is_never_quiet(self):
        def unreadable(a, d):
            raise RuntimeError('compare: HTTP 502')
        with patch.object(ledger, 'main_state', return_value=dict(verified='a' * 40, merged=[], history=True)):
            why, read = self.race(self.sender(contains=unreadable), self.sender(contains=lambda a, d: True))
        self.assertEqual(why, 'main-unverified')
        self.assertIsNone(read)                 # r17: A stayed quiet, B's seed read known

    def test_p1_2_no_usable_main_is_never_quiet(self):
        main = self.site.main_sha

        def unusable():
            self.site.main_sha = None

        def usable():
            self.site.main_sha = main
        why, read = self.race(self.sender(), self.sender(), before_a=unusable, before_b=usable)
        self.assertEqual(why, 'no-usable-main')
        self.assertIsNone(read)

    def test_p1_2_claim_before_coverage_is_never_quiet(self):
        # A's clock is behind the coverage start (its claim, now - 120 s, before since); B's is not
        since = T0 - timedelta(seconds=60)
        late, a, b = [], self.sender(clock=lambda: T0), self.sender()
        current = dict(view(T0, store_gen=5), since=since)

        def delayed(body):
            if 'gen' in body:
                late.append(body)
                raise ledger.SiteBusy('timeout')
            return self.site(body)
        b.post = delayed
        with patch.object(ledger, 'store_view', return_value=current), \
                patch.object(ledger, 'ledger_rows', side_effect=lambda db, prs=None: list(self.HELD)):
            self.assertEqual(a.send(None), 'claim-before-coverage')
            self.assertEqual(b.send(None), 'busy')
            self.assertEqual(a.send(None), 'claim-before-coverage')
        with self.assertRaises(ledger.SiteConflict):   # r17: A stayed quiet and the seed landed
            self.site(late[0])
        self.assertIsNone(self.site.read(['proofs/x.lean']))

    def test_p1_2_a_store_gen_moved_after_the_probe_is_seen(self):
        # Neon: send_once passed the PRE-probe view to a main doubt: store_gen 10 before the probe, 11 after it,
        # and the quiet check compared 10. r18: a main doubt is never quiet, whatever the views
        # the store view read BEFORE each probe stays at store_gen 10; another sender's write lands just after the
        # probe (11, and back to the same rows): r17 compared the pre-probe 10 with the recorded 10 and stayed quiet
        def probed(body):
            got = self.site(body)
            if 'probe' in body:
                moved.append(11)
            return got
        moved = []
        a = self.sender(probed)
        self.site.main_sha = None
        with patch.object(ledger, 'store_view', side_effect=lambda db: view(T0, store_gen=10)), \
                patch.object(ledger, 'ledger_rows', return_value=list(self.HELD)):
            for _ in range(3):
                self.assertEqual(a.send(None), 'no-usable-main')
        self.assertEqual(sum('invalidate' in p for p in self.site.posts), 3)   # r17: 1
        self.assertEqual(len(moved), 3)                                         # a probe each cycle

    def test_p1_2_hidden_and_the_bootstrap_stay_quiet_on_an_unmoved_store(self):
        # (a guard, passes on r17 too) the two quiet doubts keep their rate
        a = self.sender()
        hidden = view(T0, hidden=[dict(pr=9, reason='too-many-files')], store_gen=3)
        with patch.object(ledger, 'store_view', return_value=hidden), \
                patch.object(ledger, 'ledger_rows', return_value=list(self.HELD)):
            for _ in range(3):
                self.assertEqual(a.send(None), 'hidden')
        self.assertEqual(sum('invalidate' in p for p in self.site.posts), 1)

    # --- P1-3: the rewind hold in every put's snapshot ------------------------------------------------------------
    def test_p1_3_a_hold_set_by_another_sender_stops_the_next_seed(self):
        # Codex: rewind_hold was checked at start-up only; a sender already past it published a seed after another
        # sender set the hold and invalidated: UNKNOWN -> known/free. r18: read in the put's snapshot
        hold = [False]
        a = self.sender()
        with patch.object(ledger, 'store_view', side_effect=lambda db: dict(view(T0, store_gen=1),
                                                                          rewind_hold=hold[0])), \
                patch.object(ledger, 'ledger_rows', return_value=list(self.HELD)):
            self.assertEqual(a.send(None), 'put')
            hold[0] = True                                         # B: a diverged main, the hold set ...
            self.assertEqual(self.sender().send(None, doubt='main-rewound'), 'main-rewound')   # ... and invalidated
            posts = len(self.site.posts)
            self.assertEqual(a.send(None, full=True), 'rewind-hold')
        self.assertEqual([p for p in self.site.posts[posts:] if 'gen' in p], [])
        self.assertIn(invalidated('rewind-hold'), self.site.posts[posts:])
        self.assertIsNone(self.site.read(['proofs/x.lean']))

    def test_p1_3_a_run_stops_on_a_hold_set_after_its_start(self):
        seen, plain = [], self.current

        def current(db):
            return dict(plain(db), rewind_hold=bool(self.store.state.get('rewind_hold')))

        def other_runner(site):
            if site.seeded and not seen:           # the first seed of this run landed: another run sets the hold
                seen.append(len(self.gh.calls))
                self.store.state['rewind_hold'] = True
                site.seeded = False
                site.bump_epoch()   # and invalidates (r18b: max(epoch + 1, now_ms))
        self.site.after_post = other_runner
        self.store.state.update(complete_sweep=1, caught_up_sweep=1, through_at=z(T0 - timedelta(minutes=10)))
        with patch.object(self, 'current', side_effect=current):
            answers = self.run_ledger(minutes=5)
        self.assertTrue(seen)
        self.assertEqual(self.events.count('seed'), 1, self.events)   # r17: seeds again after the hold
        self.assertIsNone(self.site.read(['proofs/p0.lean']))
        self.assertEqual(len(self.gh.calls), seen[0])                   # nothing more read
        self.assertEqual(ledger.exit_code(answers), 6)
        self.assertEqual(self.site.posts[-1], invalidated('rewind-hold'))

    def test_p2_neon_the_hold_is_set_on_a_main_behind_the_tip_and_a_site_main_not_descending(self):
        self.store.state['main_tip'] = 'b' * 40
        self.assertEqual(ledger.main_tip(self.store, 'a' * 40, lambda a, d: (a, d) == ('a' * 40, 'b' * 40)),
                         'main-rewound')                               # a force-push back to an ancestor
        self.assertTrue(self.store.state.get('rewind_hold'))          # r17: no hold (an old checkout, it assumed)
        self.store.state['rewind_hold'] = False
        a = self.sender(self.site, contains=lambda x, y: False)
        with patch.object(ledger, 'main_state', return_value=dict(verified='a' * 40, merged=[], history=True)), \
                patch.object(ledger, 'store_view', return_value=view(T0, store_gen=1)), \
                patch.object(ledger, 'ledger_rows', return_value=list(self.HELD)):
            self.assertEqual(a.send(self.store), 'main-rewound')
        self.assertTrue(self.store.state.get('rewind_hold'))          # r17: not set
        self.assertEqual(self.site.posts[-1], invalidated('main-not-descendant'))

    # --- P2 ---------------------------------------------------------------------------------------------------------
    def test_p2_a_failed_immediate_reseed_is_owed(self):
        # r17: a 409 seed_required, then the reseed's chunk unanswered: the send ended 'busy', nothing owed: exit 0
        # with the site unseeded. r18: owed (exit 7), and the next cycle invalidates first
        a = self.sender()
        with patch.object(ledger, 'store_view', return_value=view(T0 - timedelta(minutes=2))), \
                patch.object(ledger, 'ledger_rows', return_value=list(self.HELD)):
            self.assertEqual(a.send(None), 'put')
            state = dict(raced=False, chunks=0)

            def racing(body):
                if 'gen' in body:
                    state['chunks'] += 1
                    if state['chunks'] == 2:
                        raise ledger.SiteBusy('HTTP 503')   # the reseed
                got = self.site(body)
                if 'probe' in body and not state['raced']:
                    state['raced'] = True
                    self.site.seeded = False
                return got
            a.post = racing
            a.dirty.add(1)
            self.assertEqual(a.send(None), 'busy')
        self.assertIn('seed_required', self.site.refused)
        self.assertEqual(ledger.exit_code(['put'] + ledger.unacked(a)), 7)

    def test_p2_no_github_request_starts_past_the_deadline(self):
        # Codex: the deadline bounded the waits only: a request could start after it (into the job's timeout)
        time_ = FakeTime(latency=0.0)
        spacing = ledger.Spacing(time_.monotonic, time_.sleep, end=10.0)
        calls = []
        read = ledger.spaced(lambda *a: calls.append(a) or {}, spacing)
        read('o/r', 'q', {}, None, None)
        time_.t = 10.0
        with self.assertRaises(ingest.Throttled):
            read('o/r', 'q', {}, None, None)
        self.assertEqual((len(calls), time_.slept), (1, []))

    def test_p2_a_run_past_its_deadline_ends_without_exit_3(self):
        # slow GitHub answers (40 s each): r17 went on starting requests after the run's deadline (the cycle in
        # progress); r18: none starts at or after it, the cut step is a doubt (invalidated), and the exit is not 3
        time_ = FakeTime(latency=0.01)
        starts = []

        def slow(variables):
            starts.append(time_.t)
            time_.t += 40
        self.gh.fail = slow
        self.site.clock = time_.clock
        sender = ledger.Sender(self.site, clock=time_.clock)
        with patch.object(ledger, 'store_view', side_effect=self.current), \
                patch.object(ledger, 'ledger_rows', return_value=[row('proofs/p0.lean', T0 - timedelta(days=2), 1)]):
            answers = ledger.run(self.root, 'o/r', 2, 'f' * 40, read=self.gh, db=self.store, sender=sender,
                                 clock=time_.clock, monotonic=time_.monotonic, sleep=time_.sleep)
        self.assertTrue(starts)
        self.assertLess(max(starts), 2 * 60 + 0.1, (starts, answers))
        self.assertIn('deadline', answers)
        self.assertNotIn(ledger.exit_code(answers), (3, 7))

    def test_p2_page_slots_are_exclusive_between_runners(self):
        # Neon: two runners that waited for the same slot both wrote greatest(...) and both paged. r18d: the claim
        # is on the database's clock (FakeStore.db_clock; the real SQL: test_pr_ledger_store)
        self.store.claims = True
        now = [T0 + timedelta(minutes=5)]
        self.store.db_clock = lambda: now[0]
        self.assertEqual(self.store(ledger.page_sql()), 't')
        self.assertEqual(self.store(ledger.page_sql()), '')               # the other runner: no page
        now[0] += timedelta(seconds=ledger.PAGE_EVERY)
        self.assertEqual(self.store(ledger.page_sql()), 't')

    def test_r18_the_rules_are_documented(self):
        doc = ' '.join((ROOT / 'docs/pr-ledger-put.md').read_text().split())
        for text in ('Sender r18', 'never an acknowledgement', 'shadow is ON', 'rewind_hold', 'LASTING'):
            self.assertIn(text, doc)
        status = doc.split('## 5. Other status codes', 1)[1].split('## 6.', 1)[0]
        self.assertIn('never an acknowledgement', status)
        flow = (ROOT / '.github/workflows/pr-ingest.yml').read_text()
        self.assertIn('r18', flow)


class R18bTest(SweepSpeedBase):
    """r18b (receiver claude/c12-epoch-r2 b8e0429): every epoch move is max(epoch + 1, now_ms) (docs item 25); with
    shadow off the receiver applies a valid invalidate and answers a probe (200, 9 keys), a chunk or a bad body is
    still 404; a site restored from a backup (its epoch below one seen) is a doubt, owed."""
    OFF = b'{"error": "accept_shadow_disabled"}'

    def sender(self, post=None, clock=None):
        return ledger.Sender(post or self.site, clock=clock or (lambda: T0 + timedelta(minutes=5)))

    def put(self, sender, rows=None):
        with patch.object(ledger, 'store_view', return_value=view(T0 - timedelta(minutes=1))), \
                patch.object(ledger, 'ledger_rows',
                             return_value=rows or [row('proofs/p0.lean', T0 - timedelta(hours=3), 1)]):
            return sender.send(None)

    def test_the_epoch_is_max_of_old_plus_one_and_now_ms_and_the_sender_only_compares(self):
        now_ms = [int((T0 + timedelta(minutes=5)).timestamp() * 1000)]
        self.site.epoch_ms = lambda: now_ms[0]
        sender = self.sender()
        self.assertEqual(sender.invalidate('step-failed'), 'step-failed')
        self.assertEqual(self.site.epoch, now_ms[0])                    # 0 -> now_ms (about 1.8e12)
        self.assertGreater(self.site.epoch, 2 ** 40)
        self.assertEqual(sender.epoch_seen, now_ms[0])
        self.assertEqual(sender.invalidate('step-failed'), 'step-failed')
        self.assertEqual(self.site.epoch, now_ms[0] + 1)                # the same millisecond: + 1
        now_ms[0] -= 3_600_000                                          # the receiver's clock an hour behind
        self.assertEqual(sender.invalidate('step-failed'), 'step-failed')
        self.assertEqual(self.site.epoch, now_ms[0] + 3_600_000 + 2)    # still above every epoch: + 1
        now_ms[0] += 7_200_000
        self.assertEqual(sender.invalidate('step-failed'), 'step-failed')
        self.assertEqual(self.site.epoch, now_ms[0])                    # a jump, not + 1: acknowledged all the same
        self.assertIsNone(sender.owed)
        # seeds and deltas carry the large epoch as read (no width, no + 1)
        self.assertEqual(self.put(sender), 'put')
        self.assertEqual(self.site.posts[-1]['epoch'], now_ms[0])
        self.assertIsNotNone(self.site.read(['proofs/p0.lean']))
        self.assertEqual(json.loads(json.dumps(self.site.answer()))['epoch'], now_ms[0])   # exact through JSON
        self.assertEqual(ledger.answer_state(self.site.answer())['epoch'], now_ms[0])

    def test_a_shadow_off_site_acknowledges_an_invalidate_and_the_debt_clears(self):
        self.seed_site()
        before = self.site.epoch
        self.site.shadow = False
        # a probe is answered (200, the 9 keys), the ledger untouched
        probe = self.site(dict(probe=True))
        self.assertEqual(set(probe), set(ledger.ANSWER))
        self.assertEqual(len(probe), 9)
        # a chunk, or a malformed body, is still the receiver's 404 (nothing applied)
        for body in (dict(probe=True, x=1), dict(invalidate=True, reason='Bad Reason', contract=12),
                     dict(invalidate=True, reason='x', contract=11)):
            with self.assertRaises(ledger.SiteOff):
                self.site(dict(body))
        self.assertEqual(self.site.epoch, before)
        self.assertIsNotNone(self.site.read(['proofs/p0.lean']))
        # a sender owing a doubt: the invalidate is applied and answered 200: acknowledged, the debt cleared
        sender = self.sender()
        sender.owed = 'step-failed'
        self.assertEqual(sender.invalidate('step-failed'), 'step-failed')
        self.assertIsNone(sender.owed)
        self.assertEqual(ledger.unacked(sender), [])
        self.assertGreater(self.site.epoch, before)
        self.assertFalse(self.site.seeded)
        self.assertIsNone(self.site.read(['proofs/p0.lean']))
        # a put while shadow is off is a 404: busy, never applied
        self.assertEqual(self.put(sender), 'busy')
        self.assertEqual(self.site.refused[-1], 'accept_shadow_disabled')
        self.assertFalse(self.site.seeded)

    def test_the_off_mode_shutdown_is_green_with_shadow_off_and_fences_an_earlier_seed(self):
        self.seed_site()
        old = self.site.epoch
        late = dict(gen=int((T0 + timedelta(minutes=4)).timestamp() * 1000), part=0, parts=1, seed=True,
                    base_gen=self.site.done_gen, final=True, through_at=ledger.iso_ms(T0),
                    from_at=ledger.iso_ms(T0 - timedelta(hours=4)),
                    rows=[ledger.wire(row('proofs/p0.lean', T0 - timedelta(hours=3), 1))], epoch=old,
                    contract=ledger.CONTRACT)   # prepared (probed) before the shutdown
        self.site.shadow = False
        sender = ledger.Sender(self.site, clock=lambda: T0 + timedelta(minutes=5), reserve=lambda urgent=False: None)
        self.assertTrue(ledger.shutdown_off(self.store, sender))
        self.assertGreater(self.site.epoch, old)
        self.assertIsNone(self.site.read(['proofs/p0.lean']))
        real = ledger.Sender
        (self.root / 'base/.github/pr-ingest').write_bytes(b'off\n')
        with patch.object(ledger, 'Sender', lambda: real(self.site, clock=lambda: T0 + timedelta(minutes=5),
                                                          reserve=lambda urgent=False: None)), \
                patch.object(ledger, 'run') as run, patch.object(sys, 'argv', ['x', str(self.root), 'o/r']), \
                redirect_stdout(io.StringIO()):
            self.assertEqual(ledger.main(), 0)                          # not 7
        run.assert_not_called()
        self.site.shadow = True                                          # back on: the late seed is fenced
        with self.assertRaises(ledger.SiteConflict):
            self.site(late)
        self.assertEqual(self.site.refused[-1], 'stale_epoch')
        self.assertIsNone(self.site.read(['proofs/p0.lean']))
        # and a 404 (any body) is still never an acknowledgement
        for body in (self.OFF, b'Not Found', None):
            off = self.sender(posting_404(body))
            self.assertEqual(off.invalidate('ledger-off'), 'busy')
            self.assertEqual(ledger.unacked(off), ['unacked'])

    def test_a_restored_site_whose_epoch_went_back_is_a_doubt_owed(self):
        self.seed_site()
        backup = {k: copy.deepcopy(v) for k, v in vars(self.site).items() if k not in ('clock', 'epoch_ms', 'events')}
        sender = self.sender()
        self.assertEqual(sender.invalidate('step-failed'), 'step-failed')
        seen = sender.epoch_seen
        self.assertGreater(seen, 0)
        # D1 restored (no operator invalidate yet): the old seed reads again, at its older epoch
        vars(self.site).update(copy.deepcopy(backup))
        self.assertIsNotNone(self.site.read(['proofs/p0.lean']))
        self.assertLess(self.site.epoch, seen)
        posts = len(self.site.posts)
        self.assertEqual(self.put(sender), 'busy')                      # the probe's answer is no answer
        self.assertEqual(len(self.site.posts), posts + 1)               # the probe only: nothing put on it
        self.assertEqual(sender.owed, 'epoch-rewound')
        self.assertEqual(ledger.unacked(sender), ['unacked'])
        self.assertEqual(ledger.exit_code(ledger.unacked(sender)), 7)
        # a receiver still on epoch + 1: its invalidate answers below the epoch seen: not acknowledged, owed
        self.site.epoch_ms = lambda: 0
        self.assertEqual(sender.invalidate('epoch-rewound'), 'busy')
        self.assertLess(self.site.epoch, seen)
        self.assertEqual(sender.owed, 'epoch-rewound')
        self.assertEqual(sender.epoch_seen, seen)                       # never lowered
        # the same millisecond on a max-rule receiver is not enough either (now_ms <= the epoch seen)
        self.site.epoch_ms = lambda: seen
        self.assertEqual(sender.invalidate('epoch-rewound'), 'busy')
        self.assertEqual(sender.owed, 'epoch-rewound')
        # the operator's fresh invalidate, later (max(epoch + 1, now_ms) above every epoch seen): acknowledged
        self.site.epoch_ms = lambda: seen + 60_000
        self.assertEqual(sender.invalidate('epoch-rewound'), 'epoch-rewound')
        self.assertIsNone(sender.owed)
        self.assertIsNone(self.site.read(['proofs/p0.lean']))
        self.assertEqual(self.put(sender), 'put')                        # then a seed, as usual

    def test_r18b_is_documented(self):
        doc = ' '.join((ROOT / 'docs/pr-ledger-put.md').read_text().split())
        for text in ('Incident: a D1 restore (r18b)', 'a fresh invalidate', 'before anything reads the ledger',
                     'claude/c12-epoch-r2', 'epoch-rewound', 'green with shadow off'):
            self.assertIn(text, doc)
        incident = doc.split('**Incident: a D1 restore (r18b).**', 1)[1].split('**', 1)[0]
        self.assertIn('operator', incident)
        status = doc.split('## 5. Other status codes', 1)[1].split('## 6.', 1)[0]
        self.assertIn('9 keys', status)
        self.assertIn('never an acknowledgement', status)


class R18cTest(SweepSpeedBase):
    """r18c (the site owner's r18b review, P2s, availability): (a) a Deadline stop before any site write in its cycle
    ended the run without the 'deadline' invalidate; r18f removed that quiet deadline (two read-safety P1s: R18fTest),
    so the (a) tests below now expect r18b's invalidate. (b) a main behind the stored tip (a "Re-run failed jobs" keeps
    the old GITHUB_SHA) is checked against GitHub's live main before the rewind hold is set (kept)."""
    HELD = [row('proofs/a.lean', T0 - timedelta(hours=3), 1)]

    def sender(self, contains=None):
        return ledger.Sender(self.site, clock=lambda: T0 + timedelta(minutes=5), contains=contains)

    def invalidates(self):
        return [p for p in self.site.posts if 'invalidate' in p]

    # --- (a) the deadline -------------------------------------------------------------------------------------------
    def test_a_deadline_before_any_site_write_in_the_cycle_invalidates(self):
        # a store that can publish, the site seeded by an earlier run; this run puts in its first cycle, and its next
        # cycle's sweep page meets the run's deadline (Spacing raises Deadline before the request). r18c-r18e: nothing
        # was written to the site in that cycle, so no invalidate (exit 0, the seed readable). r18f (as r18/r18b):
        # that cycle invalidates ('deadline'), acknowledged: exit 0, the site reads unknown
        self.seed_site()
        self.store.state.update(complete_sweep=1, caught_up_sweep=1, through_at=z(T0 - timedelta(minutes=10)))
        real, pages = ledger.sweep_page, []

        def page(*args, **kwargs):
            pages.append(len(self.site.posts))
            if len(pages) == 2:
                raise ledger.Deadline('the run\'s deadline has passed: no new GitHub request')
            return real(*args, **kwargs)
        sender = ledger.Sender(self.site, clock=lambda: T0 + timedelta(minutes=5))
        with patch.object(ledger, 'sweep_page', page):
            answers = self.run_ledger(minutes=5, sender=sender)
        self.assertEqual(answers[-1], 'deadline', answers)
        self.assertIn('put', answers)                               # the first cycle put
        self.assertEqual(self.site.posts[pages[-1]:], [invalidated('deadline')])   # one post after the deadline
        self.assertIsNone(self.site.read(['proofs/p0.lean']))      # unknown until the next acknowledged seed
        self.assertIsNone(sender.owed)                              # acknowledged: no debt
        self.assertEqual(ledger.exit_code(answers), 0)

    def test_a_deadline_before_the_first_cycle_invalidates(self):
        # the main tip's ancestry read meets the deadline (r18: Throttled's branch: an invalidate and exit 3; r18c-r18e:
        # no invalidate, exit 0, the old seed readable; r18f: the 'deadline' invalidate)
        self.seed_site()
        self.store.state['main_tip'] = 'b' * 40
        posts = len(self.site.posts)

        def late(*args, **kwargs):
            raise ledger.Deadline('late')
        with patch.object(ledger, 'contains', late):
            answers = self.run_ledger()
        self.assertEqual(answers, ['deadline', 'deadline'])
        self.assertEqual(self.site.posts[posts:], [dict(probe=True), invalidated('deadline')])   # (a fresh sender)
        self.assertIsNone(self.site.read(['proofs/p0.lean']))
        self.assertEqual(ledger.exit_code(answers), 0)

    def test_a_deadline_in_the_main_binding_invalidates(self):
        # the cycle's probe found a site main to verify, and the ancestry read hit the deadline: r18c-r18e posted
        # nothing (a probe writes nothing); r18f (as r18): 'deadline' invalidates
        def late(a, d):
            raise ledger.Deadline('the run\'s deadline has passed: no new GitHub request')
        a = self.sender(contains=late)
        with patch.object(ledger, 'store_view', return_value=view(T0 - timedelta(minutes=2))), \
                patch.object(ledger, 'ledger_rows', return_value=list(self.HELD)):
            self.assertEqual(a.send(None), 'put')                   # (no verified main yet: no ancestry read)
            with patch.object(ledger, 'main_state', return_value=dict(verified='a' * 40, merged=[], history=True)):
                self.assertEqual(a.send(None), 'deadline')
        self.assertEqual(self.invalidates(), [invalidated('deadline')])
        self.assertIsNone(self.site.read(['proofs/a.lean']))
        self.assertIsNone(a.owed)
        self.assertEqual(ledger.exit_code(['put', 'deadline'] + ledger.unacked(a)), 0)

    def test_a_deadline_after_a_site_write_in_the_same_cycle_still_invalidates(self):
        # (a guard: r18's behaviour, passes on r18b too) a chunk went out in this cycle (a put, then the cycle's next
        # exchange: a 409 seed_required's reseed reaches the main binding the same way), then the deadline: doubt
        def late(a, d):
            raise ledger.Deadline('the run\'s deadline has passed: no new GitHub request')
        a = self.sender(contains=late)
        with patch.object(ledger, 'store_view', return_value=view(T0 - timedelta(minutes=2))), \
                patch.object(ledger, 'ledger_rows', return_value=list(self.HELD)):
            self.assertEqual(a.send(None), 'put')
            with patch.object(ledger, 'main_state', return_value=dict(verified='a' * 40, merged=[], history=True)):
                self.assertEqual(a.send(None), 'deadline')
        self.assertEqual(self.site.posts[-1], invalidated('deadline'))
        self.assertIsNone(self.site.read(['proofs/a.lean']))

    def test_a_deadline_with_an_invalidate_owed_still_invalidates(self):
        # (a guard) a debt from an earlier cycle: the deadline's invalidate is still tried (it may pay it)
        def late(a, d):
            raise ledger.Deadline('the run\'s deadline has passed: no new GitHub request')
        a = self.sender(contains=late)
        with patch.object(ledger, 'store_view', return_value=view(T0 - timedelta(minutes=2))), \
                patch.object(ledger, 'ledger_rows', return_value=list(self.HELD)):
            self.assertEqual(a.send(None), 'put')
            a.owed = 'step-failed'
            with patch.object(ledger, 'main_state', return_value=dict(verified='a' * 40, merged=[], history=True)):
                self.assertEqual(a.send(None), 'deadline')
        self.assertEqual(self.site.posts[-1], invalidated('deadline'))

    def test_a_a_seed_is_never_half_readable(self):
        # (a guard) a generation in flight (a seed's first chunk landed, not its last) reads unknown: a run that ends
        # there (no later chunk, no invalidate) leaves nothing half published
        rows = [row(f'proofs/s{i}.lean', T0 - timedelta(hours=3), i + 1) for i in range(ledger.ROWS_MAX + 1)]
        state = dict(chunks=0)

        def cut(body):
            if 'gen' in body:
                state['chunks'] += 1
                if state['chunks'] == 2:
                    raise ledger.SiteBusy('no answer')
            return self.site(body)
        a = ledger.Sender(cut, clock=lambda: T0 + timedelta(minutes=5))
        with patch.object(ledger, 'store_view', return_value=view(T0 - timedelta(minutes=2))), \
                patch.object(ledger, 'ledger_rows', return_value=rows):
            self.assertEqual(a.send(None), 'busy')
        self.assertEqual(state['chunks'], 2)
        self.assertIsNone(self.site.read(['proofs/s0.lean']))

    # --- (b) a re-run's stale GITHUB_SHA ----------------------------------------------------------------------------
    def tip(self, live):
        """Store tip b; this run's GITHUB_SHA a, which b contains (a re-run of an older run); live: GitHub's main."""
        self.store.state['main_tip'] = 'b' * 40
        self.gh.push_main('b' * 40, 'a' * 40)
        self.gh.push_main('c' * 40, 'b' * 40)   # c descends from b
        self.gh.push_main('d' * 40, 'a' * 40)   # d does not (a rewind to a, then new work)
        followed = []
        got = ledger.main_tip(self.store, 'a' * 40, self.gh.contains, live=live, follow=followed.append)
        return got, followed

    def test_b_stale_github_sha_with_a_live_main_descending_from_the_tip_sets_no_hold(self):
        got, followed = self.tip(lambda: 'c' * 40)
        self.assertIsNone(got)                                          # r18: 'main-rewound'
        self.assertFalse(self.store.state.get('rewind_hold'))           # r18: a hold only an operator clears
        self.assertEqual(followed, ['c' * 40])                          # the run goes on from the live main
        self.assertEqual(self.store.state.get('main_tip'), 'c' * 40)    # recorded as the tip

    def test_b_stale_github_sha_with_the_live_main_at_the_tip_sets_no_hold(self):
        got, followed = self.tip(lambda: 'b' * 40)
        self.assertIsNone(got)
        self.assertFalse(self.store.state.get('rewind_hold'))
        self.assertEqual((followed, self.store.state.get('main_tip')), (['b' * 40], 'b' * 40))

    def test_b_a_live_main_truly_rewound_sets_the_hold(self):
        # (a guard: r18's hold) the live main is the run's main itself, or one off the tip: rewound
        for live in ('a' * 40, 'd' * 40):
            self.store.state['rewind_hold'] = False
            got, followed = self.tip(lambda: live)
            self.assertEqual(got, 'main-rewound', live)
            self.assertTrue(self.store.state.get('rewind_hold'), live)
            self.assertEqual((followed, self.store.state.get('main_tip')), ([], 'b' * 40))

    def test_b_a_live_main_that_cannot_be_read_sets_the_hold(self):
        # fail safe: no reader, a read error, a rate limit, the deadline, an answer that is not a commit id
        def fails(error):
            def live():
                raise error
            return live
        for live in (None, fails(RuntimeError('GitHub REST read failed')), fails(ingest.Throttled('429')),
                     fails(ledger.Deadline('late')), fails(ingest.OverBudget('cap')),
                     lambda: ledger.live_main(lambda *a: dict(sha='not a commit'), 'o/r', None, None)):
            self.store.state['rewind_hold'] = False
            got, followed = self.tip(live)
            self.assertEqual(got, 'main-rewound')
            self.assertTrue(self.store.state.get('rewind_hold'))
            self.assertEqual(followed, [])

    def test_b_a_rerun_through_run_goes_on_from_the_live_main(self):
        # the whole run: tip b, GITHUB_SHA a (a re-run), GitHub's main c: no hold, exit 0, the anchor is c; and with
        # the live read failing: the hold, exit 6
        self.store.state['main_tip'] = 'b' * 40
        self.gh.push_main('b' * 40, 'a' * 40)
        self.gh.push_main('c' * 40, 'b' * 40)
        self.gh.main = 'c' * 40
        sender = self.sender()
        with patch.object(ledger, 'store_view', side_effect=self.current), \
                patch.object(ledger, 'ledger_rows', return_value=list(self.HELD)):
            answers = ledger.run(self.root, 'o/r', 1, 'a' * 40, read=self.gh, db=self.store, sender=sender,
                                 clock=lambda: T0 + timedelta(minutes=5), monotonic=iter(range(0, 10**6)).__next__,
                                 sleep=no_sleep)
            self.assertNotIn('main-rewound', answers)
            self.assertEqual(ledger.exit_code(answers), 0, answers)
            self.assertFalse(self.store.state.get('rewind_hold'))
            self.assertEqual((sender.anchor, self.store.state.get('main_tip')), ('c' * 40, 'c' * 40))
            self.gh.main = None
            self.store.state['main_tip'] = 'b' * 40
            answers = ledger.run(self.root, 'o/r', 1, 'a' * 40, read=self.gh, db=self.store, sender=self.sender(),
                                 clock=lambda: T0 + timedelta(minutes=5), monotonic=iter(range(0, 10**6)).__next__,
                                 sleep=no_sleep)
        self.assertEqual(ledger.exit_code(answers), 6)
        self.assertTrue(self.store.state.get('rewind_hold'))

    # --- (c) and the docs -------------------------------------------------------------------------------------------
    def test_c_persistent_is_gone_and_r18c_is_documented(self):
        self.assertFalse(hasattr(ledger, 'PERSISTENT'))
        doc = ' '.join((ROOT / 'docs/pr-ledger-put.md').read_text().split())
        for text in ('The sender side of r18c', 'stale GITHUB_SHA', 'before any site write'):
            self.assertIn(text, doc)


class R18dTest(SweepSpeedBase):
    """r18d (Codex's r18c review with the real receiver): P1, an ordinary publication that was not acknowledged (its
    probe or a chunk busy, a 404, a 409) owes an invalidate ('publish-failed', posted at once; exit 7 unless
    acknowledged) unless the sender can vouch for the site's state (nothing new since its last acknowledgement); and
    the P2s: the page slot claimed on the database's clock only, 'reseed-failed' paid only by an acknowledged seed,
    the contract checked before the epoch, a 409 after a mid-run restore invalidated at once. Each fails on r18c
    (ae65f35) except the guards marked."""
    HELD = [row('proofs/p0.lean', T0 - timedelta(hours=3), 1), row('proofs/x.lean', T0 - timedelta(hours=2), 7)]

    def sender(self, post=None, clock=None):
        return ledger.Sender(post or self.site, clock=clock or (lambda: T0 + timedelta(minutes=5)))

    def full_run(self, post, minutes=1):
        """A whole run() against a store that can publish (a complete sweep, caught up) holding p0 and x, the site
        seeded by an earlier run (p0 known/free there)."""
        self.seed_site()
        self.store.state.update(complete_sweep=1, caught_up_sweep=1, through_at=z(T0 - timedelta(minutes=10)))
        sender = self.sender(post)
        ticks = iter(range(0, 10**6))
        with patch.object(ledger, 'store_view', side_effect=self.current), \
                patch.object(ledger, 'ledger_rows', side_effect=lambda db, prs=None: list(self.HELD)), \
                redirect_stdout(io.StringIO()):
            answers = ledger.run(self.root, 'o/r', minutes, 'f' * 40, read=self.gh, db=self.store, sender=sender,
                                 clock=lambda: T0 + timedelta(minutes=5), monotonic=lambda: next(ticks),
                                 sleep=no_sleep)
        return answers, sender

    def assert_never_silent(self, answers, sender):
        """Never exit 0 with nothing owed while the earlier seed is still readable."""
        code = ledger.exit_code(answers)
        old_seed = self.site.read(['proofs/p0.lean'])
        self.assertFalse(code == 0 and sender.owed is None and old_seed is not None,
                         (code, sender.owed, old_seed, answers))
        return code, old_seed

    # --- P1: the publish-failed fence -------------------------------------------------------------------------------
    def test_p1_a_replacement_seed_404_on_a_shadow_off_site_invalidates_the_old_seed(self):
        # Codex's repro: shadow off at the receiver (probe 200, invalidate 200, every chunk 404), an old seed known/free
        # there; the run's replacement seed is 404'd. r18c: 'busy', then back-off answers, owed None, exit 0 and the old
        # seed still readable (once shadow is back on). r18d: 'publish-failed' is owed and invalidated at once
        self.site.shadow = True

        def post(body):
            self.site.shadow = False   # switched off after the earlier run's seed
            return self.site(body)
        answers, sender = self.full_run(post)
        self.assertIn('accept_shadow_disabled', self.site.refused)                       # the seed was 404'd
        code, old_seed = self.assert_never_silent(answers, sender)
        self.assertIn(invalidated('publish-failed'), self.site.posts)                     # acknowledged (shadow off)
        self.assertIsNone(old_seed)                                                       # the old seed: unknown
        self.assertIsNone(sender.owed)
        self.assertEqual(code, 0)
        # bounded: r18d-r18e, by the chunks that failed (vouching); r18f (no vouching): one invalidate for each cycle
        # whose put did not go through (a 404, or the put back-off after it), never more
        self.assertLessEqual(self.site.posts.count(invalidated('publish-failed')), answers.count('busy'))

    def test_p1_a_seed_503_whose_invalidate_is_unanswered_exits_7(self):
        def post(body):
            if 'gen' in body or 'invalidate' in body:
                raise ledger.SiteBusy('HTTP 503')
            return self.site(body)
        answers, sender = self.full_run(post)
        code, old_seed = self.assert_never_silent(answers, sender)
        self.assertIsNotNone(old_seed)
        self.assertEqual(sender.owed, 'publish-failed')
        self.assertEqual(code, 7)

    def test_p1_an_ordinary_probe_503_on_a_store_the_sender_cannot_vouch_for_exits_7(self):
        # every exchange of this run 503 (the probe of an ordinary put included): r18c exited 0, nothing owed
        def post(body):
            raise ledger.SiteBusy('HTTP 503')
        answers, sender = self.full_run(post)
        self.assertNotIn('put', answers)
        code, old_seed = self.assert_never_silent(answers, sender)
        self.assertEqual(code, 7)

    def test_p1_a_back_off_after_an_acknowledged_put_still_invalidates(self):
        # r18d-r18e: nothing new since the last acknowledged put (no chunk, nothing dirty, the store unmoved): a busy
        # probe (or the put back-off) owed nothing and posted nothing (vouched). r18f: no vouching (another sender may
        # have seeded since): every failed publication invalidates, acknowledged here (only invalidates answered)
        current = [view(T0 - timedelta(minutes=1), store_gen=4)]
        busy = dict(on=False)

        def post(body):
            if busy['on'] and 'invalidate' not in body:
                raise ledger.SiteBusy('HTTP 503')
            return self.site(body)
        a = ledger.Sender(post, clock=lambda: T0 + timedelta(minutes=5))
        with patch.object(ledger, 'store_view', side_effect=lambda db: current[0]), \
                patch.object(ledger, 'ledger_rows', side_effect=lambda db, prs=None: list(self.HELD)), \
                redirect_stdout(io.StringIO()):
            self.assertEqual(a.send(None), 'put')
            busy['on'] = True
            for n in range(1, 4):
                self.assertEqual(a.send(None), 'busy')
                self.assertEqual(self.site.posts[-1], invalidated('publish-failed'))
                self.assertEqual(self.site.posts.count(invalidated('publish-failed')), n)
                self.assertIsNone(a.owed)                                                  # acknowledged
                self.assertIsNone(self.site.read(['proofs/p0.lean']))
        self.assertFalse(hasattr(a, 'vouched') or hasattr(ledger.Sender, 'vouches'))

    # --- P2 -----------------------------------------------------------------------------------------------------------
    def test_p2_the_page_slot_is_claimed_on_the_database_clock_only(self):
        # Codex: greatest(pace_page_at, next) on the claimer's clock: two runners ~15 s slow both found the slot "far
        # ahead", left it as it was and both paged. r18d: no runner clock in the claim (the real SQL:
        # test_pr_ledger_store test_r18d_*)
        self.assertNotIn('%(now)s', ledger.PAGE_SQL)
        self.assertEqual(ledger.PAGE_SQL.count('clock_timestamp()'), 3)
        self.assertNotIn('greatest', ledger.PAGE_SQL)
        self.store.claims = True
        db_now = T0 + timedelta(minutes=5)
        self.store.db_clock = lambda: db_now
        self.store.state['pace_page_at'] = (db_now + timedelta(seconds=ledger.PAGE_EVERY)).isoformat()   # claimed
        self.assertEqual([self.store(ledger.page_sql()) for _ in range(2)], ['', ''])    # both slow runners: no page

    def test_p2_reseed_failed_is_paid_only_by_an_acknowledged_seed(self):
        # Codex: 'reseed-failed' cleared on an acknowledged invalidate: the run exited 0 with the site unseeded
        a = self.sender()
        with patch.object(ledger, 'store_view', return_value=view(T0 - timedelta(minutes=2))), \
                patch.object(ledger, 'ledger_rows', return_value=list(self.HELD)), redirect_stdout(io.StringIO()):
            self.assertEqual(a.send(None), 'put')
            state = dict(raced=False, chunks=0)

            def racing(body):
                if 'gen' in body:
                    state['chunks'] += 1
                    if state['chunks'] == 2:
                        raise ledger.SiteBusy('HTTP 503')   # the reseed
                got = self.site(body)
                if 'probe' in body and not state['raced']:
                    state['raced'] = True
                    self.site.seeded = False
                return got
            a.post = racing
            a.dirty.add(1)
            self.assertEqual(a.send(None), 'busy')
            self.assertIn('seed_required', self.site.refused)
            self.assertEqual(self.site.posts[-1], invalidated('reseed-failed'))            # invalidated at once
            self.assertEqual(ledger.unacked(a), ['unacked'])
            self.assertEqual(a.invalidate('step-failed'), 'step-failed')                  # an acknowledged invalidate
            self.assertIsNone(a.owed)
            self.assertEqual(ledger.unacked(a), ['unacked'])                               # r18c: [] (exit 0)
            a.post = self.site
            self.assertEqual(a.send(None), 'put')                                          # a seed, acknowledged
            self.assertTrue([p for p in self.site.posts if 'gen' in p][-1]['seed'])
            self.assertEqual(ledger.unacked(a), [])

    def test_p2_the_contract_is_checked_before_the_epoch(self):
        a = self.sender()
        self.assertEqual(a.invalidate('step-failed'), 'step-failed')
        a.post = lambda body: dict(self.site(body), contract=11, epoch=0)   # off contract AND below the epoch seen
        with redirect_stdout(io.StringIO()):
            self.assertEqual(a.guard(a.probe), 'refused')                    # r18c: 'busy', owed 'epoch-rewound'
        self.assertEqual(a.owed, 'refused')
        self.assertEqual(a.stopped, 'refused')

    def test_p2_a_409_after_a_mid_run_restore_is_invalidated_at_once(self):
        # the probe answered, then the site restored from a backup (an older epoch, the old seed readable), then the
        # chunk: 409 stale_epoch. r18c: 'conflict', nothing owed, no re-probe: exit 0 with the restored seed readable
        self.seed_site()
        backup = {k: copy.deepcopy(v) for k, v in vars(self.site).items() if k not in ('clock', 'epoch_ms', 'events')}
        a = self.sender()
        self.assertEqual(a.invalidate('step-failed'), 'step-failed')
        with patch.object(ledger, 'store_view', return_value=view(T0 - timedelta(minutes=1))), \
                patch.object(ledger, 'ledger_rows', return_value=list(self.HELD)), redirect_stdout(io.StringIO()):
            self.assertEqual(a.send(None), 'put')
            for later in (False, True):
                restored = dict(done=False)

                def post(body):
                    if 'gen' in body and not restored['done']:
                        restored['done'] = True
                        top = a.epoch_seen
                        vars(self.site).update(copy.deepcopy(backup))   # D1 restored between probe and chunk
                        self.site.epoch_ms = (lambda: top + 60_000) if later else (lambda: 0)
                    return self.site(body)
                a.post, a.owed = post, None
                a.dirty.add(1)
                self.assertEqual(a.send(None), 'conflict')
                self.assertIn('stale_epoch', self.site.refused)
                self.assertEqual(self.site.posts[-1], invalidated('publish-failed'))     # posted at once
                if later:   # a max-rule receiver past the epoch seen: acknowledged, the restored seed unknown
                    self.assertIsNone(a.owed)
                    self.assertIsNone(self.site.read(['proofs/p0.lean']))
                else:       # an epoch not above every one seen: owed (exit 7)
                    self.assertEqual(a.owed, 'publish-failed')
                    self.assertEqual(ledger.unacked(a), ['unacked'])
                top = a.epoch_seen
                self.site.epoch_ms = lambda: top + 120_000
                a.post = self.site
                self.assertEqual(a.invalidate('step-failed'), 'step-failed')
                self.assertEqual(a.send(None), 'put')

    def test_r18d_is_documented(self):
        doc = ' '.join((ROOT / 'docs/pr-ledger-put.md').read_text().split())
        for text in ('The sender side of r18d', 'publish-failed', 'reseed-failed', "the database's clock",
                     'run vectors 1-78'):
            self.assertIn(text, doc)
        self.assertNotIn('run vectors 1-77', doc)
        vectors = doc.split('<!-- contract-12-vectors -->', 1)[1]
        self.assertIn('{"n": 78,', vectors)


class R18fTest(SweepSpeedBase):
    """r18f (Codex + Neon, the r18d/r18e review: two read-safety P1s, both from a "quiet" special case), fail safe by
    removing the special cases. P1-A: no vouching (r18d's Sender.vouches): any site exchange of a publication that was
    attempted and not acknowledged (a probe or a chunk busy, backed off, 404, 409, partial, 5xx, a timeout) owes
    'publish-failed' and invalidates at once. P1-B: no quiet deadline (r18c item (a)): every Deadline stop invalidates
    (owed, exit 7, unless acknowledged), and no run ends before its first cycle's gate decided. Each fails on r18e
    (4c3adc9) except the guards marked."""
    FREE = [row('proofs/p0.lean', T0 - timedelta(hours=3), 1)]                  # x free
    HELD = FREE + [row('proofs/x.lean', T0 - timedelta(hours=2), 7)]            # x held

    def sender(self, post=None, **kw):
        return ledger.Sender(post or self.site, clock=lambda: T0 + timedelta(minutes=5), **kw)

    def late(self, *args, **kwargs):
        raise ledger.Deadline('the run\'s deadline has passed: no new GitHub request')

    # --- P1-A: no vouching -------------------------------------------------------------------------------------------
    def two_senders(self, a_post, a_first):
        """Codex's repro: A's invalidate acknowledged (a_first: how A got there); B seeds x known/free; the store moves
        on to hold x; then A's next publication (a_post decides how it fails). A's send's outcome."""
        current, rows = [view(T0 - timedelta(minutes=2), store_gen=1)], [self.FREE]
        a, b = self.sender(a_post['post'], monotonic=lambda: 0.0), self.sender()
        with patch.object(ledger, 'store_view', side_effect=lambda db: current[0]), \
                patch.object(ledger, 'ledger_rows', side_effect=lambda db, prs=None: list(rows[0])), \
                redirect_stdout(io.StringIO()):
            a_first(a)
            self.assertIsNone(a.owed)                                                     # A: acknowledged
            self.assertEqual(self.site.posts[-1]['invalidate'], True)
            self.assertEqual(b.send(None), 'put')                                         # B seeds
            self.assertEqual(self.site.read(['proofs/x.lean']), {'proofs/x.lean': None})  # x known/free
            current[0], rows[0] = view(T0 - timedelta(minutes=1), store_gen=2), self.HELD  # the store holds x now
            a_post['on'] = True
            before = len(self.site.posts)
            got = a.send(None)
        return a, got, self.site.posts[before:]

    def test_p1_a_two_senders_a_probe_503_after_an_acknowledged_invalidate_invalidates(self):
        # r18e: A "vouched" for the site (its last exchange an acknowledged invalidate): owed None, nothing posted,
        # exit 0, x reads known/free while the store holds it
        state = dict(on=False)

        def post(body):
            if state['on'] and 'probe' in body:
                raise ledger.SiteBusy('HTTP 503')
            return self.site(body)
        state['post'] = post
        a, got, posts = self.two_senders(state, lambda a: self.assertEqual(a.invalidate('step-failed'), 'step-failed'))
        self.assertEqual(got, 'busy')
        self.assertEqual(posts, [invalidated('publish-failed')])
        self.assertIsNone(self.site.read(['proofs/x.lean']))                             # unknown, not free
        self.assertIsNone(a.owed)
        self.assertEqual(ledger.exit_code(['busy'] + ledger.unacked(a)), 0)

    def test_p1_a_two_senders_the_invalidate_unanswered_too_exits_7(self):
        # the same, the site 503 to A's invalidate as well: r18e exit 0 (nothing owed); r18f owed, exit 7
        state = dict(on=False)

        def post(body):
            if state['on'] and ('probe' in body or 'invalidate' in body):
                raise ledger.SiteBusy('HTTP 503')
            return self.site(body)
        state['post'] = post
        a, got, posts = self.two_senders(state, lambda a: self.assertEqual(a.invalidate('step-failed'), 'step-failed'))
        self.assertEqual(got, 'busy')
        self.assertEqual(self.site.read(['proofs/x.lean']), {'proofs/x.lean': None})     # the site: still free ...
        self.assertEqual(a.owed, 'publish-failed')                                        # ... and the run says so
        self.assertEqual(ledger.exit_code(['busy'] + ledger.unacked(a)), 7)

    def test_p1_a_two_senders_a_put_back_off_after_an_acknowledged_invalidate_invalidates(self):
        # A's chunk was busy (the put back-off starts), its fence invalidate acknowledged; B seeds, the store moves;
        # A's next put is backed off (no request at all). r18e: quiet (vouched 'invalidated'). r18f: owed, invalidated
        state = dict(on=False, chunk=True)

        def post(body):
            if 'gen' in body and state.pop('chunk', False):
                raise ledger.SiteBusy('HTTP 503')                                         # A's first chunk
            return self.site(body)
        state['post'] = post

        def first(a):
            self.assertEqual(a.send(None), 'busy')
            self.assertEqual(self.site.posts[-1], invalidated('publish-failed'))
            self.assertIsNotNone(a.backoff_until)
        a, got, posts = self.two_senders(state, first)
        self.assertEqual(got, 'busy')
        self.assertEqual(posts, [invalidated('publish-failed')])                          # no probe, no chunk
        self.assertIsNone(self.site.read(['proofs/x.lean']))
        self.assertIsNone(a.owed)

    def test_p1_a_vouching_is_gone(self):
        self.assertFalse(hasattr(ledger.Sender, 'vouches'))
        a = self.sender()
        for name in ('vouched', 'sent_view', 'writes', 'cycle_from'):
            self.assertFalse(hasattr(a, name), name)

    # --- P1-B: no quiet deadline -------------------------------------------------------------------------------------
    def test_p1_b_a_hidden_store_whose_main_binding_meets_the_deadline_invalidates(self):
        # Codex: the store hidden (a PR over 300 files), the probe 200, then bind_main's ancestry read meets the
        # deadline: r18e returned 'deadline' with nothing posted (exit 0, the old seed known/free)
        self.seed_site()
        for unanswered in (False, True):
            def post(body):
                if unanswered and 'invalidate' in body:
                    raise ledger.SiteBusy('HTTP 503')
                return self.site(body)
            a = self.sender(post, contains=self.late)
            hidden = view(T0 - timedelta(minutes=2), hidden=[dict(pr=9, reason='too-many-files')], store_gen=3)
            before = len(self.site.posts)
            with patch.object(ledger, 'store_view', return_value=hidden), \
                    patch.object(ledger, 'ledger_rows', return_value=list(self.HELD)), \
                    patch.object(ledger, 'main_state', return_value=dict(verified='a' * 40, merged=[], history=True)), \
                    redirect_stdout(io.StringIO()):
                self.assertEqual(a.send(None), 'deadline')
            if unanswered:   # owed: exit 7
                self.assertEqual(a.owed, 'deadline')
                self.assertEqual(ledger.exit_code(['deadline'] + ledger.unacked(a)), 7)
            else:
                self.assertEqual(self.site.posts[before:], [dict(probe=True), invalidated('deadline')])
                self.assertIsNone(self.site.read(['proofs/p0.lean']))
                self.assertIsNone(a.owed)

    def test_p1_b_a_cycle_that_records_a_hidden_pr_then_meets_the_deadline_invalidates(self):
        # Codex: cycle 1 puts; cycle 2's sweep page records a new hidden PR, then the deadline stops the listing:
        # r18e ended quietly (no site write that cycle): exit 0, the old seed readable over a hidden store
        self.store.state.update(complete_sweep=1, caught_up_sweep=1, through_at=z(T0 - timedelta(minutes=10)))
        state, real, pages = dict(hidden=False), ledger.sweep_page, []
        base = self.current

        def current(db):
            got = base(db)
            return dict(got, hidden=[dict(pr=61, reason='too-many-files')]) if state['hidden'] else got
        self.current = current

        def page(*args, **kwargs):
            pages.append(len(self.site.posts))
            if len(pages) == 2:
                state['hidden'] = True   # recorded, then the deadline
                raise ledger.Deadline('the run\'s deadline has passed: no new GitHub request')
            return real(*args, **kwargs)
        sender = self.sender()
        with patch.object(ledger, 'sweep_page', page), redirect_stdout(io.StringIO()):
            answers = self.run_ledger(minutes=5, sender=sender)
        self.assertIn('put', answers)
        self.assertEqual(answers[-1], 'deadline', answers)
        self.assertEqual(self.site.posts[pages[-1]:], [invalidated('deadline')])
        self.assertIsNone(self.site.read(['proofs/p0.lean']))
        self.assertIsNone(sender.owed)

    def test_p1_b_a_startup_ancestry_deadline_invalidates_a_bootstrap_store(self):
        # Codex: a bootstrap store (no complete sweep), the site holding an old seed; the main tip's ancestry read
        # meets the deadline: r18e returned before the first cycle's bootstrap gate (exit 0, the old seed readable)
        self.seed_site()
        self.store.state['main_tip'] = 'b' * 40
        with patch.object(ledger, 'contains', self.late), redirect_stdout(io.StringIO()):
            answers = self.run_ledger()
        self.assertIn(invalidated('deadline'), self.site.posts)
        self.assertIsNone(self.site.read(['proofs/p0.lean']))
        self.assertEqual(ledger.exit_code(answers), 0)

    def test_p1_b_a_startup_that_used_up_the_time_still_runs_the_gate(self):
        # the startup reads took the whole run (no Deadline raised there): r18e's cycle loop never ran (no gate), exit
        # 0 with the old seed readable over a bootstrap store. r18f: the first cycle always runs, its gate first
        self.seed_site()
        sender = self.sender()
        with redirect_stdout(io.StringIO()):
            answers = self.run_ledger(step=10**3, sender=sender)
        self.assertIn(invalidated('no-complete-sweep'), self.site.posts)
        self.assertIsNone(self.site.read(['proofs/p0.lean']))
        self.assertIsNone(sender.owed)

    def test_p1_b_the_quiet_deadline_is_gone(self):
        self.assertFalse(any(hasattr(ledger.Sender, n) for n in ('quiet_deadline', 'begin_cycle', 'wrote_this_cycle')))

    def test_r18f_is_documented(self):
        doc = ' '.join((ROOT / 'docs/pr-ledger-put.md').read_text().split())
        for text in ('The sender side of r18f', 'no vouching', 'no quiet deadline',
                     'UNKNOWN until the next acknowledged'):
            self.assertIn(text, doc)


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
        intake = (ROOT / 'tools/merger_intake.sh').read_text()
        if 'pr_ingest_batch' not in intake:
            # main's merger has no blob mode (pr-ingest r10's tools/merger_intake.sh change is not landed): it never
            # runs tools/pr_ingest.py, so pr-ingest.yml ('shadow') is the 039 store's only writer
            self.assertNotIn('pr_ingest.py', intake)
            return
        self.assertIn('[[ $mode == blobs ]] || return 0', intake)


if __name__ == '__main__':
    unittest.main()
