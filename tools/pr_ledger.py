#!/usr/bin/env python3
"""PR ledger, listing only, and its sender to the site's pr_ledger_put (r8). Run from a trusted main checkout:

    python3 -I tools/pr_ledger.py ROOT OWNER/REPO [--minutes N] [--main SHA] [--no-put]

ROOT/base is main's checkout (only .github/pr-ingest and tools/ are read). .github/pr-ingest 'shadow' records and
puts; anything else does nothing here ('blobs' is tools/pr_ingest.py's blob mode on the merger, 'use' is refused).
Needs migrations 039 and r8's 040 (pr_ingest_gone, pr_ingest_ledger, listed_at, the 120 s sweep margin).
The put/probe contract the site must implement is docs/pr-ledger-put.md.

The one invariant: a site file path is never read as ledger-free while an open or unsettled (merged, not yet in the
site's main) PR may still land it. When in doubt the ledger reads UNKNOWN (no put, or no new through_at), never free.

Record (039 tables, no git, no blob). Per open PR into main: number, createdAt, head, base, draft and its changed
paths of the proofs|statements|reductions shape (every change type), from the GraphQL API alone.
  - Filing time of a path (r8): the PR's createdAt for every path of its first complete observation (and after a
    too-many-files / unreadable one); a path that appears later is filed at greatest(createdAt, the previous complete
    listing's request time - MARGIN): the earliest the push can have been. Never later than the push.
  - Sweep: 039's page API (pr_ingest_begin / pr_ingest_page), ascending CREATED_AT, resumable. A read error is not
    counted (pr_ingest_fail is never called here): never lenient, never a cursor reset; the page is retried later.
    040's pr_ingest_page ends a complete sweep at through_at = scan_started (whole second) - 120 s = MARGIN. Only
    sweeps from pr_ingest_ledger.from_sweep on count (040 invalidates what was recorded before it).
  - Catch-up, every ~5 min and right after a complete sweep: a light listing (number, updatedAt, state) of OPEN and
    MERGED PRs into main by UPDATED_AT descending, keeping every PR with updatedAt >= the whole second of
    (bound - MARGIN), in passes until one pass is a single request; the PRs kept are then read in full by number
    (batched). through_at = that pass's start - MARGIN, raised only by the last write. A PR opened and merged
    between two catch-ups is recorded with its merge and held (below).
  - Visibility assumption (GitHub): a creation, push, reopen, retarget or merge shows in the listing (and moves
    updatedAt) within MARGIN = 120 s, the local clock is within that of GitHub's, and listing cursors are keyset
    cursors (an item that leaves the listing does not shift a later one past the cursor). A larger lag needs a
    larger MARGIN. A PR's file pages are pinned to one head AND one base commit (baseRefOid).
  - Vanished PRs (not listed by the last complete sweep) and merged PRs: held, paths and filing kept, until their
    state is read from the API (040 pr_ingest_gone). CLOSED releases once the store's through_at has passed the
    reading (a later catch-up did not list the PR again). MERGED releases only on proof that the main the site
    reports (mainSha, this or the last cycle) contains the merge commit; 45 min after mergedAt without it the
    ledger reads unknown (no put, ALERT). OPEN (retargeted, reopened) and unreadable stay held.
Send (docs/pr-ledger-put.md): every put is a generation (gen) of 1..n chunks; only the last is final and carries the
claim (capped at now - MARGIN: the store's clock may be ahead); a delta names the completed generation it builds on
(base_gen). Seeds after anything uncertain. Nothing is put before a complete sweep, while a live PR's files are
unknown, or while the store's through_at is behind the site's.
GitHub's 429 / secondary limits / gitmon refusals stop the run (exit 3), the request budget or points reserve stop it
(exit 4), 5 failed cycles in a row stop it (exit 5); ROOT/pr-ledger-reset-at holds the GraphQL rateLimit.resetAt.
"""
import argparse
from datetime import datetime, timedelta, timezone
import fcntl
import json
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import time
import urllib.error
import urllib.request

sys.path.insert(0, str(Path(__file__).resolve().parent))
import pr_ingest as ingest   # noqa: E402
from writer_admission import OID, PATH, literal, store   # noqa: E402

LIST_QUERY = '''query($owner:String!,$name:String!,$cursor:String,$n:Int!,$field:IssueOrderField!,$dir:OrderDirection!) {
  rateLimit { remaining resetAt cost }
  repository(owner:$owner,name:$name) { nameWithOwner
    pullRequests(states:OPEN,baseRefName:"main",first:$n,after:$cursor,orderBy:{field:$field,direction:$dir}) {
      pageInfo { hasNextPage endCursor }
      edges { cursor node { number headRefOid baseRefName baseRefOid state createdAt updatedAt isDraft
        files(first:100) { totalCount pageInfo { hasNextPage endCursor } nodes { path changeType } } } }
    }
  }
}'''
# r8: the catch-up's light listing (no files), OPEN and MERGED (a PR opened and merged between two catch-ups)
CATCHUP_QUERY = '''query($owner:String!,$name:String!,$cursor:String,$n:Int!) {
  rateLimit { remaining resetAt cost }
  repository(owner:$owner,name:$name) { nameWithOwner
    pullRequests(states:[OPEN,MERGED],baseRefName:"main",first:$n,after:$cursor,
                 orderBy:{field:UPDATED_AT,direction:DESC}) {
      pageInfo { hasNextPage endCursor }
      edges { cursor node { number updatedAt state baseRefName } }
    }
  }
}'''
NODE_FIELDS = ('number headRefOid baseRefName baseRefOid state merged mergedAt mergeCommit { oid } createdAt updatedAt '
               'isDraft files(first:100) { totalCount pageInfo { hasNextPage endCursor } nodes { path changeType } }')
PAGE_MIN, PAGE_START, PAGE_MAX = 5, 25, 50   # PRs per listing request; halved on a failed read, +5 on success
LIGHT_MIN, LIGHT_START, LIGHT_MAX = 25, 100, 100   # the catch-up's light listing (no files)
READ_TRIES = 3          # attempts of one listing request (shrinking) before the page fails
RETRY_SLEEP = (15, 30)  # seconds between attempts, and after a failed cycle
LIST_FILES = 3000       # GitHub's own cap of a PR's file list: more is a PR-level reason (put blocked, ALERT)
PIN_TRIES = 3           # reads of one PR's file list when its head or base commit moves between pages
REQUESTS = 1500         # GraphQL requests per run
POINTS_RESERVE = 300    # stop listing when the token's remaining GraphQL points fall below this
MARGIN = 120            # seconds: GitHub listing lag + clock skew (+ whole-second updatedAt); 040's sweep tail too
CATCHUP_EVERY = 300     # seconds between catch-ups
CATCHUP_PASSES = 6      # passes before a catch-up gives up (nothing proven, nothing written)
CATCHUP_REQUESTS = 400  # listing and node requests one catch-up may spend
CHUNK = 100             # PRs per catch-up write (one transaction each; the last raises through_at)
NODE_BATCH = 10         # PRs per node read (each with its first 100 files)
MERGE_LOOKBACK = 3600   # seconds: the catch-up's first pass also lists PRs merged this long before its bound
GONE_BATCH = 20         # vanished PRs per state query
GONE_PER_CYCLE = 200    # vanished PRs read per cycle
GONE_RECHECK = 1800     # seconds before a held OPEN/UNKNOWN PR is read again
FALLBACK_FAILS = 3      # single reads that fail in a row before the rest of a failed batch reads UNKNOWN
MERGE_HOLD = 45 * 60    # seconds after mergedAt a held merged PR may stay unproven before the ledger reads unknown
COMPARES = 30           # ancestry reads (REST compare) per cycle, least recently compared first
MAIN_FRESH = 2 * CATCHUP_EVERY   # seconds a site's mainSha answer is used for (older: no ancestry release)
ROWS_MAX = 2000         # lib/acceptshadow.ts PR_LEDGER_MAX_ROWS
BODY_MAX = 400_000      # bytes of rows per put (the queue reads at most 512,000 bytes, token included)
MAX_LAG = 3600          # seconds: the site reads the ledger as unknown past this (PR_LEDGER_MAX_LAG_MS)
FUTURE = 300            # seconds: the site refuses a through_at further ahead than this
EPOCH = datetime(2000, 1, 1, tzinfo=timezone.utc)
SITE = 'https://lefttosolve.com'
AUDIENCE = 'lefttosolve.com'         # lib/ghoidc.ts OIDC_AUDIENCE
PATH_SQL = r"^(proofs|statements|reductions)/[A-Za-z0-9_.''-]+\.lean$"
READ_ERRORS = (RuntimeError, ValueError, OSError, subprocess.SubprocessError)
RESET_FILE = 'pr-ledger-reset-at'
EXIT = {'throttled': 3, 'budget': 4, 'read-errors': 5, 'no-040': 6}   # pr-ingest.yml waits before the next run
NEEDS_040 = ("SELECT to_regclass('merger_handoff.pr_ingest_gone') IS NOT NULL "
             "AND to_regclass('merger_handoff.pr_ingest_ledger') IS NOT NULL;")   # r8's 040
LEDGER_STATE = ("SELECT row_to_json(x) FROM (SELECT s.*, l.from_sweep FROM merger_handoff.pr_ingest_state s "
                "LEFT JOIN merger_handoff.pr_ingest_ledger l ON l.singleton) x;")


class SiteOff(Exception):
    """The site does not take puts now (404: shadow and credit off). Recording goes on."""


class SiteRefused(Exception):
    """The site refused the put for good (401/403: identity; 400: refused body; 413). ALERT, no more puts."""


class SiteBusy(Exception):
    """429, 5xx, no answer or an answer off the contract: tried again next cycle, as a seed (it may have landed)."""


class SiteConflict(Exception):
    """409: a stale generation, out of order, a delta before the seed or on another base gen. Re-probe, then a seed."""


class LedgerBudget(ingest.Budget):
    """Requests per run, and the token's own GraphQL points (pr_ingest.graphql records 'remaining', 'resetAt')."""
    def __init__(self, requests=REQUESTS, reserve=POINTS_RESERVE):
        super().__init__(requests, 0)
        self.reserve, self.points, self.reset_at = reserve, None, None

    def request(self):
        if self.points is not None and self.points < self.reserve:
            raise ingest.OverBudget('GraphQL points below the reserve')
        super().request()


def utc_now():
    return datetime.now(timezone.utc)


def iso_ms(value):
    """ISO 8601, UTC, milliseconds, floored: a filing reads no later and a claim no larger than the store's."""
    value = value.astimezone(timezone.utc)
    return value.strftime('%Y-%m-%dT%H:%M:%S.') + f'{value.microsecond // 1000:03d}Z'


def floor_ms(value):
    return value.replace(microsecond=value.microsecond // 1000 * 1000)


def floor_s(value):
    """updatedAt is whole seconds (truncated): a bound compared with it is floored to its whole second (r8, P1-2)."""
    return value.replace(microsecond=0)


def retry_delay():
    return random.uniform(*RETRY_SLEEP)


class Pager:
    """One listing request, with an adaptive page size: a failed or timed-out read is retried smaller, 15-30 s on."""
    def __init__(self, n=PAGE_START, sleep=time.sleep, low=PAGE_MIN, high=PAGE_MAX):
        self.n, self.sleep, self.low, self.high = n, sleep, low, high

    def list(self, read, repo, root, budget, query, variables):
        for attempt in range(READ_TRIES):
            try:
                data = read(repo, query, dict(variables, n=self.n), root, budget)
            except (RuntimeError, ValueError, subprocess.TimeoutExpired):
                self.n = max(self.low, self.n // 2)
                if attempt + 1 == READ_TRIES:
                    raise
                self.sleep(retry_delay())
                continue
            self.n = min(self.high, self.n + 5)
            return data
        raise AssertionError('unreachable')


def checked_node(edge, light=False):
    """A listing edge's node: a PR into main (OPEN in the sweep; OPEN or MERGED in the catch-up's light listing)."""
    node = edge.get('node') if isinstance(edge, dict) else None
    if (not isinstance(node, dict) or not isinstance(edge.get('cursor'), str) or not edge['cursor']
            or type(node.get('number')) is not int or not 0 < node['number'] < 10**9
            or node.get('baseRefName') != 'main'
            or node.get('state', 'OPEN') not in (('OPEN', 'MERGED') if light else ('OPEN',))):
        raise ValueError('invalid PR listing')
    ingest.timestamp(node.get('updatedAt') if light else node.get('createdAt'))   # ValueError, never KeyError
    return node


def node_query(count):
    names = ''.join(f',$m{i}:Int!' for i in range(count))
    body = ' '.join(f'p{i}: pullRequest(number:$m{i}) {{ {NODE_FIELDS} }}' for i in range(count))
    return (f'query($owner:String!,$name:String!{names}) {{ rateLimit {{ remaining resetAt cost }} '
            f'repository(owner:$owner,name:$name) {{ nameWithOwner {body} }} }}')


def read_nodes(repo, numbers, root, budget, read, sleep=time.sleep):
    """{number: node | None} read by number, NODE_BATCH per request. A batch that fails is read one by one after a
    pause; a single read that fails raises (the caller's write is not made). Throttled and OverBudget propagate."""
    nodes = {}
    for i in range(0, len(numbers), NODE_BATCH):
        part = numbers[i:i + NODE_BATCH]
        try:
            got = read(repo, node_query(len(part)), {f'm{j}': n for j, n in enumerate(part)}, root, budget)
            nodes.update({n: got.get(f'p{j}') for j, n in enumerate(part)})
            continue
        except (RuntimeError, ValueError, subprocess.TimeoutExpired):
            sleep(retry_delay())
        for n in part:
            nodes[n] = read(repo, node_query(1), dict(m0=n), root, budget).get('p0')
    return {n: v if isinstance(v, dict) and v.get('number') == n else None for n, v in nodes.items()}


def pr_row(repo, node, root, budget, read, listed_at, sleep=time.sleep):
    """The 039 page row of one PR: its ledger paths ('listing-only': no blob is read) or a PR-level reason.
    The ledger is never lenient: a PR whose files cannot be read now fails the page (retried), except a PR over
    GitHub's 3,000-file cap, which is recorded as too-many-files (it blocks every put: ALERT). The file pages are
    pinned to one head and one base commit; when either moves, the PR is read again by number (PIN_TRIES).
    listed_at: when the listing that gave this node was requested (the filing rule of 040)."""
    created = node.get('createdAt')
    ingest.timestamp(created)   # a missing createdAt is a read error (ValueError), never a KeyError
    row = dict(pr=node['number'], created_at=created, draft=node.get('isDraft') is True, head=None, files=[],
               listed_at=iso_ms(listed_at))
    state = node.get('state', 'OPEN')
    for attempt in range(PIN_TRIES):
        if (not isinstance(node.get('headRefOid'), str) or not OID.fullmatch(node['headRefOid'])
                or type(node.get('isDraft')) is not bool):
            return dict(row, reason='invalid-pr')
        row.update(head=node['headRefOid'], draft=node['isDraft'])
        try:
            listed = ingest.all_files(repo, node, root, budget, read, max_files=LIST_FILES, pin_base=True)
            break
        except ingest.Excluded as excluded:
            if excluded.reason == 'too-many-files':
                return dict(row, reason=excluded.reason)
            if excluded.reason != 'changed-while-read' or attempt + 1 == PIN_TRIES:
                raise RuntimeError(f'PR files not read ({excluded.reason})') from None   # page not acknowledged
        fresh = read_nodes(repo, [node['number']], root, budget, read, sleep)[node['number']]
        if (fresh is None or fresh.get('state') != state or fresh.get('baseRefName') != 'main'
                or fresh.get('createdAt') != created):
            raise RuntimeError('PR changed while read (state, base or creation)')
        node = fresh
    row['files'] = [dict(path=f['path'], reason='listing-only') for f in listed if PATH.fullmatch(f['path'])]
    return row


# --- sweep (039's own page API) ---------------------------------------------------------------------------------------
def sweep_page(root, repo, budget, read, db, pager, main, clock=utc_now):
    """One ascending page of the 039 sweep. Returns ('page' | 'complete', [PR numbers recorded]). A failure is not
    counted in 039 (no pr_ingest_fail): the ledger never turns lenient and never resets the sweep's cursor."""
    state = json.loads(db(ingest.STATE))
    if state.get('scan_started') is None:   # the sweep starts BEFORE its first read
        state.update(json.loads(db('SET synchronous_commit = on;\n'
                                   f"SELECT merger_handoff.pr_ingest_begin({int(state['generation'])});")))
    listed_at = clock()
    response = pager.list(read, repo, root, budget, LIST_QUERY,
                          dict(cursor=state.get('cursor'), field='CREATED_AT', dir='ASC'))
    edges, info = ingest.connection(response.get('pullRequests'), 'edges')
    last = ingest.timestamp(state['last_created']) if state.get('last_created') else None
    rows, numbers, truncated = [], set(), False
    for edge in edges:
        node = checked_node(edge)
        created = ingest.timestamp(node.get('createdAt'))
        if node['number'] in numbers or last is not None and created < last:
            raise ValueError('PR listing is not in creation order')
        numbers.add(node['number'])
        last = created
        try:
            row = pr_row(repo, node, root, budget, read, listed_at, pager.sleep)
        except ingest.OverBudget:
            truncated = True
            break
        rows.append(dict(row, cursor=edge['cursor']))
    if not rows and truncated:
        raise ingest.OverBudget('no PR fits this run')
    complete = not truncated and not info['hasNextPage']
    next_cursor = rows[-1]['cursor'] if truncated else info['endCursor'] if info['hasNextPage'] else None
    payload = dict(generation=state['generation'], cursor=state.get('cursor'), main=main, complete=complete,
                   next_cursor=next_cursor, prs=[{k: v for k, v in r.items() if k != 'cursor'} for r in rows])
    answer = db('SET synchronous_commit = on;\n'
                f'SELECT merger_handoff.pr_ingest_page({literal(json.dumps(payload))}::jsonb);', timeout=60)
    print(f'PR ledger: sweep {answer}: {len(rows)} PRs, {sum(len(r["files"]) for r in rows)} paths, '
          f'page size {pager.n}', flush=True)
    return answer, [r['pr'] for r in rows]


# --- catch-up (UPDATED_AT descending down to the watermark) -----------------------------------------------------------
# pr_ingest_page's row rules (040: listed_at and the filing rule) for PRs read by number, without its cursor (which
# belongs to the sweep). Under the state row's lock; the generation moves (a page read before this is refused by 039,
# never interleaved). through_at only rises. Only on a complete sweep from pr_ingest_ledger.from_sweep on.
# r8 (P1-1): a merged PR (never listed open, or merged since) is recorded at its merge head with sweep below the last
# complete sweep and a MERGED pr_ingest_gone row at its new observed_at: held until the site's main has the merge.
# A PR already recorded as MERGED is left as it is (a later comment moves updatedAt, not the merge).
CATCHUP_SQL = '''DO $ledger$
DECLARE
    s merger_handoff.pr_ingest_state;
    from_sweep bigint;
    old merger_handoff.pr_ingest_pr;
    page jsonb := %s::jsonb;
    p jsonb;
    f jsonb;
    seen timestamptz := clock_timestamp();
    created timestamptz;
    filed timestamptz;
    merged boolean;
BEGIN
    SELECT * INTO s FROM merger_handoff.pr_ingest_state WHERE singleton FOR UPDATE;
    SELECT l.from_sweep INTO from_sweep FROM merger_handoff.pr_ingest_ledger l WHERE l.singleton;
    IF s.through_at IS NULL OR from_sweep IS NULL OR s.complete_sweep < greatest(1, from_sweep) THEN
        RAISE EXCEPTION 'no watermark to extend';
    END IF;
    IF coalesce(page->>'main', '') !~ '^[0-9a-f]{40}$' THEN RAISE EXCEPTION 'invalid catch-up'; END IF;
    FOR p IN SELECT value FROM jsonb_array_elements(page->'prs') LOOP
        created := (p->>'created_at')::timestamptz;
        merged := p ? 'merged';
        IF created IS NULL OR (p->>'pr')::integer IS NULL OR jsonb_typeof(p->'files') IS DISTINCT FROM 'array'
           OR jsonb_typeof(p->'draft') IS DISTINCT FROM 'boolean' OR p->>'head' IS NULL AND p->>'reason' IS NULL
           OR (p->>'listed_at')::timestamptz IS NULL
           OR merged AND ((p->'merged'->>'merged_at')::timestamptz IS NULL
                          OR coalesce(p->'merged'->>'merge_oid', '') !~ '^[0-9a-f]{40}$') THEN
            RAISE EXCEPTION 'invalid catch-up PR';
        END IF;
        CONTINUE WHEN merged AND EXISTS (SELECT FROM merger_handoff.pr_ingest_gone g
                                         WHERE g.pr = (p->>'pr')::integer AND g.state = 'MERGED');
        SELECT * INTO old FROM merger_handoff.pr_ingest_pr WHERE pr = (p->>'pr')::integer;
        IF NOT FOUND OR old.reason IS NOT NULL OR old.head IS NULL OR old.listed_at IS NULL THEN
            filed := created;
        ELSE
            filed := greatest(created, old.listed_at - interval '120 seconds');
        END IF;
        INSERT INTO merger_handoff.pr_ingest_pr(pr, created_at, first_seen, observed_at, head, draft, sweep, reason,
                                                listed_at)
            VALUES ((p->>'pr')::integer, created, seen, seen, (p->>'head')::merger_handoff.oid, (p->>'draft')::boolean,
                    CASE WHEN merged THEN s.complete_sweep - 1 ELSE s.sweep END, p->>'reason',
                    (p->>'listed_at')::timestamptz)
            ON CONFLICT (pr) DO UPDATE SET observed_at = excluded.observed_at, head = excluded.head,
                draft = excluded.draft, sweep = excluded.sweep, reason = excluded.reason,
                listed_at = excluded.listed_at;
        FOR f IN SELECT value FROM jsonb_array_elements(p->'files') LOOP
            IF p->>'head' IS NULL OR coalesce(f->>'path', '') = '' OR f->>'reason' IS NULL THEN
                RAISE EXCEPTION 'invalid catch-up file';
            END IF;
            INSERT INTO merger_handoff.pr_ingest_path(pr, path, first_seen, filing_at)
                VALUES ((p->>'pr')::integer, f->>'path', seen, filed)
                ON CONFLICT DO NOTHING;
            INSERT INTO merger_handoff.pr_ingest_file(pr, head, path, blob, mode, reason, observed_at, main)
                VALUES ((p->>'pr')::integer, (p->>'head')::merger_handoff.oid, f->>'path', NULL, NULL, f->>'reason',
                        seen, (page->>'main')::merger_handoff.oid)
                ON CONFLICT (pr, head, path) DO UPDATE SET
                    reason = excluded.reason, observed_at = excluded.observed_at, main = excluded.main;
        END LOOP;
        IF merged THEN
            INSERT INTO merger_handoff.pr_ingest_gone(pr, observed_at, state, merged_at, merge_oid, checked_at,
                                                      released_at, compared_at)
                VALUES ((p->>'pr')::integer, seen, 'MERGED', (p->'merged'->>'merged_at')::timestamptz,
                        (p->'merged'->>'merge_oid')::merger_handoff.oid, (p->>'listed_at')::timestamptz, NULL, NULL)
                ON CONFLICT (pr) DO UPDATE SET observed_at = excluded.observed_at, state = excluded.state,
                    merged_at = excluded.merged_at, merge_oid = excluded.merge_oid, checked_at = excluded.checked_at,
                    released_at = NULL, compared_at = NULL;
        END IF;
    END LOOP;
    UPDATE merger_handoff.pr_ingest_state SET generation = generation + 1,
        through_at = greatest(through_at, (page->>'through_at')::timestamptz) WHERE singleton;
END $ledger$;'''
KNOWN_MERGED = ("SELECT coalesce(json_agg(g.pr), '[]') FROM merger_handoff.pr_ingest_gone g "
                "WHERE g.state = 'MERGED';")


def ledger_state(db):
    """039's state row with 040's from_sweep; complete_sweep reads 0 until a sweep from from_sweep on completed."""
    state = json.loads(db(LEDGER_STATE))
    if state.get('from_sweep') is None or int(state.get('complete_sweep') or 0) < max(1, int(state['from_sweep'])):
        state['complete_sweep'] = 0
    return state


def catch_up(root, repo, budget, read, db, pager, main, clock=utc_now, requests=CATCHUP_REQUESTS, sleep=None):
    """Every open PR updated, and every PR merged, since the store's watermark. Returns (claim, [PR numbers]) once
    written, None when nothing could be proven (no complete sweep yet, no settled pass within the passes or
    requests, the budget).

    Pass k keeps every PR with updatedAt >= floor_s(bound_k - MARGIN), where bound_1 is the store's through_at (and
    the first pass also lists down to MERGE_LOOKBACK before that, for merges) and bound_k the start of pass k-1. A PR
    listed by several passes is read once, by number, after the last pass."""
    sleep = sleep or pager.sleep
    state = ledger_state(db)
    if not state.get('through_at') or not state.get('complete_sweep'):
        return None
    floor = ingest.timestamp(state['through_at'])
    open_lower = floor_s(floor - timedelta(seconds=MARGIN))
    merged_lower = floor_s(floor - timedelta(seconds=MARGIN + MERGE_LOOKBACK))
    lower, found, spent, claim = merged_lower, {}, 0, None
    for _ in range(CATCHUP_PASSES):
        start, cursor, pages = clock(), None, 0
        while True:
            if spent >= requests:
                print('PR ledger: catch-up over its request bound: watermark kept', flush=True)
                return None
            response = pager.list(read, repo, root, budget, CATCHUP_QUERY, dict(cursor=cursor))
            spent, pages = spent + 1, pages + 1
            edges, info = ingest.connection(response.get('pullRequests'), 'edges')
            done = False
            for edge in edges:
                node = checked_node(edge, light=True)
                if ingest.timestamp(node['updatedAt']) < lower:
                    done = True
                    break
                found[node['number']] = node   # a later pass's view replaces an earlier one (dedupe)
            if done or not info['hasNextPage']:
                break
            cursor = info['endCursor']
        if pages == 1:   # one request: an atomic view of everything updated since the previous bound - MARGIN
            claim = floor_ms(start - timedelta(seconds=MARGIN))
            break
        lower = floor_s(start - timedelta(seconds=MARGIN))
    if claim is None:
        print('PR ledger: catch-up did not settle: watermark kept', flush=True)
        return None
    known_merged = set(json.loads(db(KNOWN_MERGED)))
    wanted = sorted(n for n, node in found.items()
                    if node['state'] == 'OPEN' and ingest.timestamp(node['updatedAt']) >= open_lower
                    or node['state'] == 'MERGED' and n not in known_merged)
    rows = []
    try:
        for i in range(0, len(wanted), NODE_BATCH):
            part = wanted[i:i + NODE_BATCH]
            if spent >= requests:
                print('PR ledger: catch-up over its request bound: watermark kept', flush=True)
                return None
            listed_at = clock()
            nodes = read_nodes(repo, part, root, budget, read, sleep)
            spent += 1
            for n in part:
                node = nodes[n]
                if node is None or node.get('baseRefName') != 'main':
                    continue   # gone or retargeted since: not open into main (a held PR stays held)
                if node.get('state') == 'OPEN':
                    rows.append(pr_row(repo, node, root, budget, read, listed_at, sleep))
                elif node.get('state') == 'MERGED':
                    state_, merged_at, oid = pr_state(node, n)
                    if state_ != 'MERGED':
                        raise RuntimeError(f'merged PR #{n} without its merge commit')
                    rows.append(dict(pr_row(repo, node, root, budget, read, listed_at, sleep),
                                     merged=dict(merged_at=merged_at.isoformat(), merge_oid=oid)))
    except ingest.OverBudget:
        print('PR ledger: catch-up over budget: watermark kept', flush=True)
        return None
    chunks = [rows[i:i + CHUNK] for i in range(0, len(rows), CHUNK)] or [[]]
    for i, part in enumerate(chunks):
        last = i + 1 == len(chunks)
        page = dict(main=main, prs=part, through_at=iso_ms(claim if last else floor))
        db('SET synchronous_commit = on;\n' + CATCHUP_SQL % literal(json.dumps(page)), timeout=60)
    merged = sum(1 for r in rows if 'merged' in r)
    print(f'PR ledger: catch-up: {len(rows)} PRs ({merged} merged), watermark {iso_ms(max(claim, floor))}',
          flush=True)
    return claim, [r['pr'] for r in rows]


# --- vanished and merged PRs: held until their state is read (040 pr_ingest_gone) ------------------------------------
# A PR is live (its paths are in the ledger) when the last complete sweep or a later read listed it open, or when it
# is not, unless a reading of its state at its current observed_at released it.
LIVE_SQL = '''SELECT r.* FROM merger_handoff.pr_ingest_pr r CROSS JOIN merger_handoff.pr_ingest_state s
WHERE r.sweep >= s.complete_sweep OR NOT EXISTS (SELECT FROM merger_handoff.pr_ingest_gone g
    WHERE g.pr = r.pr AND g.observed_at = r.observed_at AND g.released_at IS NOT NULL)'''
# r8: a reading never releases by itself (released_at stays NULL); see confirm_gone
GONE_SQL = '''INSERT INTO merger_handoff.pr_ingest_gone(pr, observed_at, state, merged_at, merge_oid, checked_at,
    released_at, compared_at)
SELECT (x->>'pr')::integer, (x->>'observed_at')::timestamptz, x->>'state', (x->>'merged_at')::timestamptz,
    (x->>'merge_oid')::merger_handoff.oid, (x->>'checked_at')::timestamptz, NULL, NULL
FROM jsonb_array_elements(%s::jsonb) x
ON CONFLICT (pr) DO UPDATE SET observed_at = excluded.observed_at, state = excluded.state,
    merged_at = excluded.merged_at, merge_oid = excluded.merge_oid, checked_at = excluded.checked_at,
    released_at = NULL, compared_at = NULL;'''
# r8 (P1-3): a CLOSED reading takes effect only once the store's through_at has passed it: a catch-up (or sweep) that
# started at least MARGIN after the reading then ran without listing the PR open again. A PR that had reopened before
# the reading (a stale read) or reopens before that is listed again first, which moves its observed_at.
CLOSED_SQL = '''UPDATE merger_handoff.pr_ingest_gone g SET released_at = %s::timestamptz
FROM merger_handoff.pr_ingest_pr r CROSS JOIN merger_handoff.pr_ingest_state s
WHERE r.pr = g.pr AND r.observed_at = g.observed_at AND r.sweep < s.complete_sweep AND g.state = 'CLOSED'
    AND g.released_at IS NULL AND s.through_at >= g.checked_at
RETURNING g.pr;'''


def gone_query(count):
    names = ''.join(f',$n{i}:Int!' for i in range(count))
    body = ' '.join(f'p{i}: pullRequest(number:$n{i}) {{ number state merged mergedAt mergeCommit {{ oid }} '
                    'baseRefName }' for i in range(count))
    return (f'query($owner:String!,$name:String!{names}) {{ rateLimit {{ remaining resetAt cost }} '
            f'repository(owner:$owner,name:$name) {{ nameWithOwner {body} }} }}')


def pr_state(value, number):
    """(state, merged_at, merge_oid) of one pullRequest answer; UNKNOWN unless the answer is whole."""
    if not isinstance(value, dict) or value.get('number') != number or value.get('state') not in (
            'OPEN', 'CLOSED', 'MERGED'):
        return 'UNKNOWN', None, None
    if value['state'] == 'MERGED' or value.get('merged') is True:
        commit = value.get('mergeCommit')
        oid = commit.get('oid') if isinstance(commit, dict) else None
        try:
            merged = ingest.timestamp(value.get('mergedAt'))
        except ValueError:
            return 'UNKNOWN', None, None
        if not isinstance(oid, str) or not OID.fullmatch(oid):
            return 'UNKNOWN', None, None
        return 'MERGED', merged, oid
    return value['state'], None, None


def read_states(repo, numbers, root, budget, read, sleep=None):
    """{number: (state, merged_at, merge_oid)}. A batch that fails is read one PR at a time after a 15-30 s pause;
    after FALLBACK_FAILS single reads fail in a row, the rest of that batch is UNKNOWN (held) without a read.
    Throttled and OverBudget propagate."""
    sleep, states = sleep or time.sleep, {}
    for i in range(0, len(numbers), GONE_BATCH):
        part = numbers[i:i + GONE_BATCH]
        try:
            got = read(repo, gone_query(len(part)), {f'n{j}': n for j, n in enumerate(part)}, root, budget)
            states.update({n: pr_state(got.get(f'p{j}'), n) for j, n in enumerate(part)})
            continue
        except (RuntimeError, ValueError, subprocess.TimeoutExpired):
            sleep(retry_delay())   # r8: no zero-sleep retry burst
        fails = 0
        for n in part:
            if fails >= FALLBACK_FAILS:
                states[n] = ('UNKNOWN', None, None)
                continue
            try:
                states[n] = pr_state(read(repo, gone_query(1), dict(n0=n), root, budget).get('p0'), n)
                fails = 0
            except (RuntimeError, ValueError, subprocess.TimeoutExpired):
                states[n] = ('UNKNOWN', None, None)
                fails += 1
    return states


def compare_contains(repo, ancestor, descendant, root, budget):
    """True when commit `descendant` contains `ancestor` (REST compare: ahead or identical). False when unsure."""
    ingest.paused(root)
    budget.request()
    try:
        run = subprocess.run(['bash', '-c', 'gh api "repos/$1/compare/$2...$3" --jq .status', '_', repo, ancestor,
                              descendant], capture_output=True, text=True, timeout=30)
    except subprocess.TimeoutExpired as timed_out:
        ingest.note_github(root, timed_out.stderr)
        return False
    ingest.note_github(root, run.stderr)
    return run.returncode == 0 and run.stdout.strip() in ('ahead', 'identical')


def confirm_gone(root, repo, budget, read, db, site_main=None, clock=utc_now, contains=compare_contains,
                 sleep=None):
    """Read the state of vanished PRs and release the holds the rules allow. Returns the released PR numbers.
    site_main: the main the site reported in this cycle (None: no ancestry release; never an older answer's)."""
    candidates = json.loads(db(
        "SELECT coalesce(json_agg(json_build_object('pr', x.pr, 'observed_at', x.observed_at) ORDER BY x.n), '[]') "
        'FROM (SELECT r.pr, r.observed_at, row_number() OVER (ORDER BY g.checked_at NULLS FIRST, r.pr) AS n '
        'FROM merger_handoff.pr_ingest_pr r CROSS JOIN merger_handoff.pr_ingest_state s '
        'LEFT JOIN merger_handoff.pr_ingest_gone g ON g.pr = r.pr '
        'WHERE s.complete_sweep >= 1 AND r.sweep < s.complete_sweep AND (g.pr IS NULL '
        'OR g.observed_at IS DISTINCT FROM r.observed_at '
        "OR g.released_at IS NULL AND g.state IN ('OPEN', 'UNKNOWN') "
        f"AND g.checked_at < clock_timestamp() - interval '{GONE_RECHECK} seconds') "
        f'ORDER BY n LIMIT {GONE_PER_CYCLE}) x;'))
    writes = []
    if candidates:
        states = read_states(repo, [c['pr'] for c in candidates], root, budget, read, sleep)
        read_at = clock()   # after the reads: a reopen before it is listed by a catch-up that starts MARGIN later
        for c in candidates:
            state, merged_at, oid = states[c['pr']]
            writes.append(dict(pr=c['pr'], observed_at=c['observed_at'], state=state,
                               merged_at=merged_at.isoformat() if merged_at else None, merge_oid=oid,
                               checked_at=read_at.isoformat()))
        db('SET synchronous_commit = on;\n' + GONE_SQL % literal(json.dumps(writes)), timeout=60)
    now = clock()
    out = db('SET synchronous_commit = on;\n' + CLOSED_SQL % literal(now.isoformat()), timeout=60)
    released = [int(x) for x in (out or '').split() if x.strip().isdigit()]
    # merged and held: released ONLY when the site's main contains the merge commit (r8, P1-4: no timeout)
    merged = json.loads(db(
        "SELECT coalesce(json_agg(json_build_object('pr', g.pr, 'observed_at', g.observed_at, "
        "'merge_oid', g.merge_oid) ORDER BY g.compared_at NULLS FIRST, g.pr), '[]') "
        'FROM merger_handoff.pr_ingest_gone g JOIN merger_handoff.pr_ingest_pr r ON r.pr = g.pr AND r.observed_at = g.observed_at '
        "WHERE g.state = 'MERGED' AND g.released_at IS NULL;"))
    compared, proven = [], []
    if site_main and OID.fullmatch(site_main):
        for m in merged[:COMPARES]:
            compared.append(m)
            if contains(repo, m['merge_oid'], site_main, root, budget):
                proven.append(m)
    if compared:
        marks = [dict(m, proven=m in proven) for m in compared]
        db('SET synchronous_commit = on;\n'
           f'UPDATE merger_handoff.pr_ingest_gone g SET compared_at = {literal(now.isoformat())}::timestamptz, '
           f"released_at = CASE WHEN (x->>'proven')::boolean THEN {literal(now.isoformat())}::timestamptz END "
           f'FROM jsonb_array_elements({literal(json.dumps(marks))}::jsonb) x '
           "WHERE g.pr = (x->>'pr')::integer AND g.observed_at = (x->>'observed_at')::timestamptz "
           "AND g.state = 'MERGED' AND g.released_at IS NULL;", timeout=60)
        released += [m['pr'] for m in proven]
    if candidates or released or merged:
        print(f'PR ledger: vanished PRs: {len(candidates)} read, {len(released)} released, '
              f'{len(merged) - len(proven)} merged held ({len(compared)} compared'
              f'{"" if site_main else ", no site mainSha this cycle"})', flush=True)
    return released


# --- what the store proves ----------------------------------------------------------------------------------------
def store_view(db, now=None):
    """(through_at | None, complete_sweep, [hidden PRs]). complete_sweep is 0 until a sweep from 040's from_sweep on
    completed. Hidden: a live PR (open, or vanished and held) whose files are not recorded hides paths; and a merged
    PR the ledger saw merge after 040 was applied, still without the proof MERGE_HOLD after mergedAt, makes the
    ledger unknown (r8, P1-4). Nothing may be put while there is one."""
    now = now or utc_now()
    got = json.loads(db(
        "SELECT json_build_object('through_at', s.through_at, 'complete_sweep', s.complete_sweep, "
        "'from_sweep', l.from_sweep, "
        "'hidden', coalesce((SELECT json_agg(json_build_object('pr', r.pr, 'reason', r.reason) ORDER BY r.pr) "
        f"FROM ({LIVE_SQL}) r WHERE r.reason IS NOT NULL OR r.head IS NULL), '[]'), "
        "'unproven', coalesce((SELECT json_agg(json_build_object('pr', g.pr, 'reason', 'merged-unproven') "
        'ORDER BY g.pr) FROM merger_handoff.pr_ingest_gone g JOIN merger_handoff.pr_ingest_pr r '
        "ON r.pr = g.pr AND r.observed_at = g.observed_at WHERE g.state = 'MERGED' AND g.released_at IS NULL "
        f"AND g.merged_at < {literal(now.isoformat())}::timestamptz - interval '{MERGE_HOLD} seconds' "
        "AND g.merged_at >= l.applied_at), '[]')) "
        'FROM merger_handoff.pr_ingest_state s LEFT JOIN merger_handoff.pr_ingest_ledger l ON l.singleton;'))
    through = ingest.timestamp(got['through_at']) if got.get('through_at') else None
    complete = int(got['complete_sweep'])
    if got.get('from_sweep') is None or complete < max(1, int(got['from_sweep'])):
        complete = 0
    return through, complete, got['hidden'] + got['unproven']


def ledger_rows(db, prs=None):
    """Per path (every ledger-shaped path ever recorded, or those of PRs prs): the earliest filing of a live PR whose
    latest listing has it (pr_ingest_path.filing_at, 040's rule), and that PR; or None when no live PR has it."""
    scope = '' if prs is None else (f' AND pr IN (SELECT value::integer FROM '
                                     f'json_array_elements_text({literal(json.dumps(sorted(prs)))}::json))')
    got = json.loads(db(
        f'WITH live AS ({LIVE_SQL}), '
        'open AS (SELECT DISTINCT ON (f.path) f.path, coalesce(a.filing_at, r.created_at) AS filing_at, r.pr '
        'FROM live r JOIN merger_handoff.pr_ingest_file f ON f.pr = r.pr AND f.head = r.head '
        'AND f.observed_at = r.observed_at '
        'LEFT JOIN merger_handoff.pr_ingest_path a ON a.pr = r.pr AND a.path = f.path '
        'WHERE r.reason IS NULL ORDER BY f.path, coalesce(a.filing_at, r.created_at), r.pr), '
        f"paths AS (SELECT DISTINCT path FROM merger_handoff.pr_ingest_path WHERE path ~ '{PATH_SQL}'{scope}) "
        "SELECT coalesce(json_agg(json_build_object('path', a.path, 'filing_at', o.filing_at, 'pr', o.pr) "
        "ORDER BY a.path), '[]') FROM paths a LEFT JOIN open o ON o.path = a.path;", timeout=120))
    rows = []
    for x in got:
        if not PATH.fullmatch(x['path']):
            continue
        filed = ingest.timestamp(x['filing_at']) if x['filing_at'] else None
        rows.append(dict(path=x['path'], filing_at=filed, pr=x['pr'] if filed else None))
    return rows


# --- the site ---------------------------------------------------------------------------------------------------------
def oidc_token():
    url, bearer = os.environ.get('ACTIONS_ID_TOKEN_REQUEST_URL'), os.environ.get('ACTIONS_ID_TOKEN_REQUEST_TOKEN')
    if not url or not bearer:
        raise SiteRefused('no GitHub Actions OIDC token (id-token: write)')
    req = urllib.request.Request(f'{url}&audience={AUDIENCE}', headers={'Authorization': f'bearer {bearer}'})
    with urllib.request.urlopen(req, timeout=20) as answer:
        return json.load(answer)['value']


def site_post(body, site=None, token=oidc_token):
    """POST {action: pr_ledger_put, oidc, ...body} to /api/queue; the answer's JSON, or SiteOff / SiteRefused /
    SiteConflict / SiteBusy (docs/pr-ledger-put.md section 4)."""
    url = f"{site or os.environ.get('OMA_SITE') or SITE}/api/queue"
    try:
        data = json.dumps(dict(body, action='pr_ledger_put', oidc=token())).encode()
    except (OSError, ValueError, KeyError) as error:
        raise SiteBusy(f'OIDC token: {type(error).__name__}') from None
    req = urllib.request.Request(url, data=data, method='POST', headers={'Content-Type': 'application/json'})
    try:
        with urllib.request.urlopen(req, timeout=60) as answer:
            got = json.load(answer)
    except urllib.error.HTTPError as error:
        if error.code == 404:
            raise SiteOff('the site takes no ledger puts now (404)') from None
        if error.code == 409:
            raise SiteConflict('the site refused the chunk order, generation or base (409)') from None
        if error.code in (400, 401, 403, 413):
            raise SiteRefused(f'the site refused the put (HTTP {error.code})') from None
        raise SiteBusy(f'HTTP {error.code}') from None
    except (OSError, ValueError) as error:
        raise SiteBusy(type(error).__name__) from None
    if not isinstance(got, dict) or got.get('ok') is not True:
        raise SiteBusy('unexpected answer')
    return got


def answer_state(got):
    """The site's state from a 200 answer (docs/pr-ledger-put.md section 3): (through_at | None, seeded, gen, done_gen,
    main_sha | None, contract). contract is True only when the answer carries seeded, gen and doneGen (the r8
    receiver; otherwise seeds only). A field that is present but malformed raises SiteBusy: never guessed."""
    at = got.get('throughAt')
    try:
        at = ingest.timestamp(at) if at is not None else None
    except ValueError:
        raise SiteBusy('answer: throughAt') from None
    seeded, gen, done = got.get('seeded'), got.get('gen'), got.get('doneGen')
    if ('seeded' in got and type(seeded) is not bool or 'gen' in got and (type(gen) is not int or gen < 0)
            or 'doneGen' in got and (type(done) is not int or done < 0 or type(gen) is not int or done > gen)
            or type(got.get('applied', 0)) is not int):
        raise SiteBusy('answer: seeded / gen / doneGen / applied')
    contract = all(k in got for k in ('seeded', 'gen', 'doneGen'))
    main = got.get('mainSha')
    main = main if isinstance(main, str) and OID.fullmatch(main) else None
    return at, seeded is True, gen if type(gen) is int else 0, done if contract else None, main, contract


def parts_of(rows):
    """Chunks of at most ROWS_MAX rows and BODY_MAX bytes; at least one (an empty final chunk)."""
    parts, cur, cur_bytes = [], [], 0
    for r in rows:
        size = len(json.dumps(wire(r))) + 2   # json.dumps separates list items with ', '
        if cur and (len(cur) >= ROWS_MAX or cur_bytes + size > BODY_MAX):
            parts.append(cur)
            cur, cur_bytes = [], 0
        cur.append(r)
        cur_bytes += size
    parts.append(cur)
    return parts


def wire(row):
    return dict(path=row['path'], filing_at=iso_ms(row['filing_at']) if row['filing_at'] else None,
                pr=row['pr'] if row['filing_at'] else None)


class Sender:
    """The site's copy of the ledger (contract: docs/pr-ledger-put.md). site_through: the through_at the site holds."""
    def __init__(self, post=site_post, clock=utc_now):
        self.post, self.clock = post, clock
        self.site_through = None   # None: not probed yet this run (or re-probe after a conflict)
        self.site_gen = 0
        self.done_gen = None       # the site's last completed generation (doneGen); None: unknown / older site
        self.seeded = False
        self.contract = False      # the site answers seeded, gen and doneGen (r8 contract): deltas allowed
        self.site_main = None      # the site's main_state commit (mainSha) from its LAST answer, else None
        self.site_main_at = None
        self.full_sent = False     # False: the next put is a seed (every path)
        self.dirty = set()         # PRs re-recorded or released since the last put
        self.stopped = None        # why puts stopped for this run

    def uncertain(self, why):
        """A store write may have landed without its answer (or the site's state is unclear): the next put is a seed,
        so nothing the lost answer would have told us is missing from it."""
        if self.full_sent:
            print(f'PR ledger: {why}: the next put carries every path', flush=True)
        self.full_sent = False

    def forget(self):
        """The site's state is unknown (a lost answer, a conflict): probe again, seed next, no stale mainSha."""
        self.full_sent, self.site_through, self.site_main, self.site_main_at = False, None, None, None

    def absorb(self, got):
        at, seeded, gen, done, main, contract = answer_state(got)
        at = at or EPOCH
        self.site_through = at if self.site_through is None else max(self.site_through, at)
        self.site_gen = max(self.site_gen, gen)
        self.seeded, self.done_gen, self.contract = seeded, done, contract
        # r8 (P1-4): an answer without mainSha clears the old one; a held merge is only proven against the main the
        # site reports now
        self.site_main, self.site_main_at = main, self.clock() if main else None

    def fresh_main(self):
        """The site's mainSha, if its answer is recent (this cycle or the last): else None (no ancestry release)."""
        if self.site_main and self.site_main_at and (self.clock() - self.site_main_at).total_seconds() <= MAIN_FRESH:
            return self.site_main
        return None

    def probe(self):
        self.site_through = None
        self.absorb(self.post(dict(probe=True)))

    def send(self, db, full=False):
        """One put (one generation, possibly chunked). Returns what happened, for the log and the tests."""
        if self.stopped:
            return self.stopped
        if full:
            self.full_sent = False
        now = self.clock()
        through, complete_sweep, hidden = store_view(db, now)
        if complete_sweep < 1 or through is None:
            return 'no-complete-sweep'
        if hidden:
            shown = ', '.join(f"#{h['pr']} ({h['reason'] or 'no head'})" for h in hidden[:5])
            print(f'ALERT PR ledger: {len(hidden)} live PR(s) with unrecorded files or an unproven merge: nothing '
                  f'put ({shown})', flush=True)
            return 'hidden'
        # r8 (P1-8): never past now - MARGIN, whatever the store's (PostgreSQL's) clock says
        claim = floor_ms(min(through, now - timedelta(seconds=MARGIN)))
        try:
            if self.site_through is None:
                self.probe()
            if claim < self.site_through:
                print(f'ALERT PR ledger: the store\'s through_at {iso_ms(claim)} is behind the site\'s '
                      f'{iso_ms(self.site_through)}: nothing put until it passes it', flush=True)
                return 'behind-site'
            seed = not self.full_sent or not self.seeded or not self.contract or self.done_gen is None
            dirty = set(self.dirty)
            if not seed and not dirty and claim <= self.site_through:
                return 'not-newer'
            rows = ledger_rows(db, None if seed else dirty)
            parts = parts_of(rows)
            gen = max(self.site_gen + 1, int(self.clock().timestamp() * 1000))
            base, before = None if seed else self.done_gen, self.done_gen
            for i, part in enumerate(parts):
                final = i + 1 == len(parts)
                got = self.post(dict(gen=gen, part=i, parts=len(parts), seed=seed, base_gen=base, final=final,
                                     through_at=iso_ms(claim) if final else None, rows=[wire(r) for r in part]))
                self.absorb(got)
                self.site_gen = max(self.site_gen, gen)
                if got.get('applied') != len(part) or self.contract and self.done_gen != (gen if final else before):
                    self.forget()
                    print(f'ALERT PR ledger: the site applied {got.get("applied")} of {len(part)} rows (doneGen '
                          f'{got.get("doneGen")}, gen {gen}): the next put carries every path', flush=True)
                    return 'partial'
            if not self.seeded or not self.contract:
                self.full_sent = False
                print('ALERT PR ledger: the site does not report itself seeded (or no doneGen) after a final put',
                      flush=True)
                return 'not-seeded'
        except SiteOff as error:
            self.stopped = 'site-off'
            print(f'PR ledger: {error}: recording goes on', flush=True)
            return self.stopped
        except SiteRefused as error:
            self.stopped = 'refused'
            print(f'ALERT PR ledger: {error}: no more puts this run (pr-ingest.yml allowed by the queue?)', flush=True)
            return self.stopped
        except SiteConflict as error:
            self.forget()
            print(f'PR ledger: {error}: a new seed after a fresh probe', flush=True)
            return 'conflict'
        except SiteBusy as error:
            self.forget()   # a chunk (even the final) may have landed unanswered
            print(f'PR ledger: put not made ({error}); a seed next cycle', flush=True)
            return 'busy'
        self.full_sent = True
        self.dirty -= dirty
        lag = (self.clock() - claim).total_seconds()
        print(f'PR ledger: put {len(rows)} rows ({"seed" if seed else "delta"}) in {len(parts)} request(s), through '
              f'{iso_ms(claim)}{" (ALERT: older than 60 min, the site reads unknown)" if lag > MAX_LAG else ""}',
              flush=True)
        return 'put'


# --- the run ----------------------------------------------------------------------------------------------------------
def guarded(sender, why, fn, *args, **kwargs):
    """fn may write the store; if it raises, its writes may have landed unseen: the next put is a seed."""
    try:
        return fn(*args, **kwargs)
    except BaseException:
        if sender:
            sender.uncertain(why)
        raise


def run(root, repo, minutes, main, read=ingest.graphql, db=store, sender=None, clock=utc_now,
        monotonic=time.monotonic, sleep=time.sleep, budget=None, contains=compare_contains):
    budget = budget or LedgerBudget()
    pager, light, answers = Pager(sleep=sleep), Pager(LIGHT_START, sleep, LIGHT_MIN, LIGHT_MAX), []
    end = monotonic() + minutes * 60
    with (Path(root) / 'pr-ingest.lock').open('a') as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            return ['busy']
        if db(NEEDS_040).strip() != 't':
            print('ALERT PR ledger: migration 040 (r8: pr_ingest_gone, pr_ingest_ledger) is not applied: nothing runs',
                  flush=True)
            return ['no-040']

        def catch_up_and_confirm():
            got = guarded(sender, 'catch-up not acknowledged', catch_up, root, repo, budget, read, db, light, main,
                          clock, sleep=sleep)
            answers.append('catch-up' if got else 'catch-up-none')
            if got and sender:
                sender.dirty.update(got[1])
            released = guarded(sender, 'vanished-PR states not acknowledged', confirm_gone, root, repo, budget,
                               read, db, sender.fresh_main() if sender else None, clock, contains, sleep)
            if sender:
                sender.dirty.update(released)

        next_catch, failures, listing = 0.0, 0, True
        try:
            while monotonic() < end:
                full = False
                if listing:
                    try:
                        ingest.paused(root)
                        if monotonic() >= next_catch:
                            catch_up_and_confirm()
                            next_catch = monotonic() + CATCHUP_EVERY
                        while monotonic() < min(end, next_catch):
                            answer, prs = guarded(sender, 'sweep page not acknowledged', sweep_page, root, repo,
                                                  budget, read, db, pager, main, clock)
                            answers.append(answer)
                            if sender:
                                sender.dirty.update(prs)
                            if answer == 'complete':
                                full = True
                                # r8 (P1-7): the seed after a complete sweep is put only after a catch-up (and the
                                # vanished-PR readings) that ran after it: what moved during the sweep is in it
                                catch_up_and_confirm()
                                next_catch = monotonic() + CATCHUP_EVERY
                                break
                        failures = 0
                    except ingest.OverBudget as error:
                        print(f'PR ledger: listing stops ({error})', flush=True)
                        answers.append('budget')
                        listing = False
                    except ingest.Throttled:
                        print('PR ledger: stopped (rate limited, refused or paused)', flush=True)
                        answers.append('throttled')
                        listing = False
                    except READ_ERRORS as error:
                        failures += 1
                        print(f'PR ledger: page not acknowledged ({type(error).__name__})', flush=True)
                        answers.append('failed')
                        if failures >= 5:
                            print('ALERT PR ledger: 5 failed cycles in a row: the run stops', flush=True)
                            answers.append('read-errors')
                            listing = False
                if sender:
                    answers.append(sender.send(db, full))
                if not listing:
                    break
                if answers[-2:-1] == ['failed'] or answers[-1:] == ['failed']:
                    sleep(retry_delay())   # no tight retry after a failed cycle
                elif 'complete' in answers[-3:] and monotonic() < next_catch:
                    sleep(max(0.0, min(next_catch, end) - monotonic()))   # a new sweep waits for the next cycle
        finally:
            if budget.reset_at:
                try:
                    (Path(root) / RESET_FILE).write_text(f'{budget.reset_at}\n')
                except OSError:
                    pass
            try:
                ingest.alert(db)
            except Exception:   # pylint: disable=broad-except
                print('ALERT PR ledger: coverage lag unknown (store unreadable)', flush=True)
    return answers


def exit_code(answers):
    for name in ('throttled', 'budget', 'read-errors', 'no-040'):
        if name in answers:
            return EXIT[name]
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root', type=Path)
    parser.add_argument('repository')
    parser.add_argument('--minutes', type=int, default=45)
    parser.add_argument('--main', default='')
    parser.add_argument('--no-put', action='store_true')
    args = parser.parse_args()
    if not re.fullmatch(r'[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+', args.repository) or not 1 <= args.minutes <= 340:
        parser.error('invalid repository or minutes')
    current = ingest.mode(args.root)
    if current != 'shadow':
        print(f"PR ledger: {current}: nothing runs (shadow records and puts)")
        return 2 if current == 'use' else 0
    head = args.main or subprocess.run(['git', '-C', str(args.root / 'base'), 'rev-parse', 'HEAD'],
                                       capture_output=True, text=True, timeout=30).stdout.strip()
    if not OID.fullmatch(head):
        parser.error('main: 40 hex')
    try:
        (args.root / RESET_FILE).unlink(missing_ok=True)
        answers = run(args.root, args.repository, args.minutes, head, sender=None if args.no_put else Sender())
    except Exception as error:   # pylint: disable=broad-except
        print(f'PR ledger: stopped ({type(error).__name__})', file=sys.stderr)
        return 1
    print(f'PR ledger: {len(answers)} steps: ' + ' '.join(answers[-20:]), flush=True)
    return exit_code(answers)   # 3 limited, 4 over budget, 5 read errors, 6 no 040: the workflow waits


if __name__ == '__main__':
    sys.exit(main())
