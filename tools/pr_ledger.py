#!/usr/bin/env python3
"""PR ledger, listing only, and its sender to the site's pr_ledger_put (r7). Run from a trusted main checkout:

    python3 -I tools/pr_ledger.py ROOT OWNER/REPO [--minutes N] [--main SHA] [--no-put]

ROOT/base is main's checkout (only .github/pr-ingest and tools/ are read). .github/pr-ingest 'shadow' records and
puts; anything else does nothing here ('blobs' is tools/pr_ingest.py's blob mode on the merger, 'use' is refused).
Needs migrations 039 and 040 (040: pr_ingest_gone, the holds, and the 120 s sweep margin).

The one invariant: the site never reads "no open PR" for a path that has an earlier-filed open PR (or a just-merged
PR main_sync may not show yet). When in doubt the ledger reads UNKNOWN (no put, or no new through_at), never free.

Record (039 tables, no git, no blob). Per open PR into main: number, createdAt, head, base, draft and its changed
paths of the proofs|statements|reductions shape (every change type), from the GraphQL listing alone.
  - Filing time of every path of a PR is the PR's createdAt (pr_ingest_pr.created_at), also for a path pushed later
    and after a too-many-files / unreadable PR is read again: the earliest a PR can claim, so conservative.
  - Sweep: 039's page API (pr_ingest_begin / pr_ingest_page), ascending CREATED_AT, resumable. A read error is not
    counted (pr_ingest_fail is never called here): never lenient, never a cursor reset; the page is retried later.
    040's pr_ingest_page ends a complete sweep at through_at = scan_started (whole second) - 120 s = MARGIN.
  - Catch-up, every ~5 min: the listing by UPDATED_AT descending, keeping every PR with updatedAt >= the previous
    bound - MARGIN (updatedAt is whole seconds; a PR seen twice is read once), in passes until one pass is a single
    request; through_at = that pass's start - MARGIN, raised only by the last write.
  - Visibility assumption (GitHub): a creation, push, reopen or retarget shows in the listing (and moves updatedAt)
    within MARGIN = 120 s, the local clock is within that of GitHub's, and listing cursors are keyset cursors (an item
    that leaves the listing does not shift a later one past the cursor). A larger lag needs a larger MARGIN.
  - Vanished PRs (not listed by the last complete sweep): held, paths and filing kept, until their state is read
    from the API (040 pr_ingest_gone): CLOSED releases; MERGED releases once its merge commit is an ancestor of the
    main the site reports (mainSha) or 45 min after mergedAt; OPEN (retargeted, reopened) and unreadable stay held.
Send (the contract is in PR-INGEST-R7.md; summary):
  - Every put is a generation (gen, strictly increasing) of 1..n chunks (part, parts). Only the last chunk is final
    and carries the new through_at; earlier chunks carry the site's current through_at unchanged and move nothing.
  - seed: the generation carries every path ever recorded (nulls for paths with no open PR). The first put of a run,
    the put after a complete sweep, and every put after anything uncertain (a DB write whose answer was lost, a site
    answer lost, a refused or partial chunk) are seeds. Others carry the paths of PRs re-recorded or released since.
  - Nothing is put before a complete sweep, while an open or held PR's files are unknown (PR-level reason; ALERT),
    or while the store's through_at is behind the site's (the store cannot vouch for the site's claim).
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
      edges { cursor node { number headRefOid baseRefName createdAt updatedAt isDraft
        files(first:100) { totalCount pageInfo { hasNextPage endCursor } nodes { path changeType } } } }
    }
  }
}'''
PAGE_MIN, PAGE_START, PAGE_MAX = 5, 25, 50   # PRs per listing request; halved on a failed read, +5 on success
READ_TRIES = 3          # attempts of one listing request (shrinking) before the page fails
RETRY_SLEEP = (15, 30)  # seconds between attempts, and after a failed cycle
LIST_FILES = 3000       # GitHub's own cap of a PR's file list: more is a PR-level reason (put blocked, ALERT)
REQUESTS = 1500         # GraphQL requests per run
POINTS_RESERVE = 300    # stop listing when the token's remaining GraphQL points fall below this
MARGIN = 120            # seconds: GitHub listing lag + clock skew (+ whole-second updatedAt); 040's sweep tail too
CATCHUP_EVERY = 300     # seconds between catch-ups
CATCHUP_PASSES = 6      # passes before a catch-up gives up (nothing proven, nothing written)
CATCHUP_REQUESTS = 400  # listing requests one catch-up may spend
CHUNK = 100             # PRs per catch-up write (one transaction each; the last raises through_at)
GONE_BATCH = 20         # vanished PRs per state query
GONE_PER_CYCLE = 200    # vanished PRs read per cycle
GONE_RECHECK = 1800     # seconds before a held OPEN/UNKNOWN PR is read again
MERGE_HOLD = 45 * 60    # seconds a merged PR's paths stay after mergedAt unless the site's main has the merge
COMPARES = 10           # ancestry reads (REST compare) per cycle
ROWS_MAX = 2000         # lib/acceptshadow.ts PR_LEDGER_MAX_ROWS
BODY_MAX = 400_000      # bytes of rows per put (the queue reads at most 512,000 bytes, token included)
MAX_LAG = 3600          # seconds: the site reads the ledger as unknown past this (PR_LEDGER_MAX_LAG_MS)
FUTURE = 300            # seconds: the site refuses a through_at further ahead than this
PROBE = '2000-01-01T00:00:00.000Z'   # an empty non-final put without gen changes nothing and answers the state
EPOCH = datetime(2000, 1, 1, tzinfo=timezone.utc)
SITE = 'https://lefttosolve.com'
AUDIENCE = 'lefttosolve.com'         # lib/ghoidc.ts OIDC_AUDIENCE
PATH_SQL = r"^(proofs|statements|reductions)/[A-Za-z0-9_.''-]+\.lean$"
READ_ERRORS = (RuntimeError, ValueError, OSError, subprocess.SubprocessError)
RESET_FILE = 'pr-ledger-reset-at'
EXIT = {'throttled': 3, 'budget': 4, 'read-errors': 5, 'no-040': 6}   # pr-ingest.yml waits before the next run
NEEDS_040 = "SELECT to_regclass('merger_handoff.pr_ingest_gone') IS NOT NULL;"


class SiteOff(Exception):
    """The site does not take puts now (404: shadow and credit off). Recording goes on."""


class SiteRefused(Exception):
    """The site refused the put for good (401: identity not accepted; 400: refused body). ALERT, no more puts."""


class SiteBusy(Exception):
    """429, 5xx or no answer: the put is tried again next cycle, as a seed (it may have landed in part)."""


class SiteConflict(Exception):
    """409: out of order, a stale generation, or a delta before the site is seeded. Re-probe, then a seed."""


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


def retry_delay():
    return random.uniform(*RETRY_SLEEP)


class Pager:
    """One listing request, with an adaptive page size: a failed or timed-out read is retried smaller, 15-30 s on."""
    def __init__(self, n=PAGE_START, sleep=time.sleep):
        self.n, self.sleep = n, sleep

    def list(self, read, repo, root, budget, field, direction, cursor):
        for attempt in range(READ_TRIES):
            try:
                data = read(repo, LIST_QUERY, dict(cursor=cursor, n=self.n, field=field, dir=direction), root, budget)
            except (RuntimeError, ValueError, subprocess.TimeoutExpired):
                self.n = max(PAGE_MIN, self.n // 2)
                if attempt + 1 == READ_TRIES:
                    raise
                self.sleep(retry_delay())
                continue
            self.n = min(PAGE_MAX, self.n + 5)
            return data
        raise AssertionError('unreachable')


def checked_node(edge):
    node = edge.get('node') if isinstance(edge, dict) else None
    if (not isinstance(node, dict) or not isinstance(edge.get('cursor'), str) or not edge['cursor']
            or type(node.get('number')) is not int or not 0 < node['number'] < 10**9
            or node.get('baseRefName') != 'main'):
        raise ValueError('invalid PR listing')
    return node


def pr_row(repo, node, root, budget, read, lenient=False):
    """The 039 page row of one listed PR: its ledger paths ('listing-only': no blob is read) or a PR-level reason.
    The ledger is never lenient: a PR whose files cannot be read now fails the page (retried), except a PR over
    GitHub's 3,000-file cap, which is recorded as too-many-files (it blocks every put: ALERT)."""
    row = dict(pr=node['number'], created_at=node['createdAt'], draft=node.get('isDraft') is True,
               head=None, files=[])
    ingest.timestamp(node.get('createdAt'))
    if (not isinstance(node.get('headRefOid'), str) or not OID.fullmatch(node['headRefOid'])
            or type(node.get('isDraft')) is not bool):
        return dict(row, reason='invalid-pr')
    row['head'] = node['headRefOid']
    try:
        listed = ingest.all_files(repo, node, root, budget, read, max_files=LIST_FILES)
    except ingest.Excluded as excluded:
        if excluded.reason != 'too-many-files' and not lenient:
            raise RuntimeError(f'PR files not read ({excluded.reason})') from None   # transient: page not acknowledged
        return dict(row, reason=excluded.reason)
    except READ_ERRORS:
        if not lenient:
            raise
        return dict(row, reason='files-unreadable')
    row['files'] = [dict(path=f['path'], reason='listing-only') for f in listed if PATH.fullmatch(f['path'])]
    return row


# --- sweep (039's own page API) ---------------------------------------------------------------------------------------
def sweep_page(root, repo, budget, read, db, pager, main):
    """One ascending page of the 039 sweep. Returns ('page' | 'complete', [PR numbers recorded]). A failure is not
    counted in 039 (no pr_ingest_fail): the ledger never turns lenient and never resets the sweep's cursor."""
    state = json.loads(db(ingest.STATE))
    if state.get('scan_started') is None:   # the sweep starts BEFORE its first read
        state.update(json.loads(db('SET synchronous_commit = on;\n'
                                   f"SELECT merger_handoff.pr_ingest_begin({int(state['generation'])});")))
    response = pager.list(read, repo, root, budget, 'CREATED_AT', 'ASC', state.get('cursor'))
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
            row = pr_row(repo, node, root, budget, read)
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
# pr_ingest_page's row rules for listed PRs, without its cursor (which belongs to the sweep). Under the state row's
# lock; the generation moves (a page read before this is refused by 039, never interleaved). through_at only rises.
# filing_at is the PR's createdAt (the sender reads pr_ingest_pr.created_at anyway).
CATCHUP_SQL = '''DO $ledger$
DECLARE
    s merger_handoff.pr_ingest_state;
    page jsonb := %s::jsonb;
    p jsonb;
    f jsonb;
    seen timestamptz := clock_timestamp();
    created timestamptz;
BEGIN
    SELECT * INTO s FROM merger_handoff.pr_ingest_state WHERE singleton FOR UPDATE;
    IF s.through_at IS NULL OR s.complete_sweep < 1 THEN RAISE EXCEPTION 'no watermark to extend'; END IF;
    IF coalesce(page->>'main', '') !~ '^[0-9a-f]{40}$' THEN RAISE EXCEPTION 'invalid catch-up'; END IF;
    FOR p IN SELECT value FROM jsonb_array_elements(page->'prs') LOOP
        created := (p->>'created_at')::timestamptz;
        IF created IS NULL OR (p->>'pr')::integer IS NULL OR jsonb_typeof(p->'files') IS DISTINCT FROM 'array'
           OR jsonb_typeof(p->'draft') IS DISTINCT FROM 'boolean' OR p->>'head' IS NULL AND p->>'reason' IS NULL THEN
            RAISE EXCEPTION 'invalid catch-up PR';
        END IF;
        INSERT INTO merger_handoff.pr_ingest_pr(pr, created_at, first_seen, observed_at, head, draft, sweep, reason)
            VALUES ((p->>'pr')::integer, created, seen, seen, (p->>'head')::merger_handoff.oid, (p->>'draft')::boolean,
                    s.sweep, p->>'reason')
            ON CONFLICT (pr) DO UPDATE SET observed_at = excluded.observed_at, head = excluded.head,
                draft = excluded.draft, sweep = excluded.sweep, reason = excluded.reason;
        FOR f IN SELECT value FROM jsonb_array_elements(p->'files') LOOP
            IF p->>'head' IS NULL OR coalesce(f->>'path', '') = '' OR f->>'reason' IS NULL THEN
                RAISE EXCEPTION 'invalid catch-up file';
            END IF;
            INSERT INTO merger_handoff.pr_ingest_path(pr, path, first_seen, filing_at)
                VALUES ((p->>'pr')::integer, f->>'path', seen, created)
                ON CONFLICT DO NOTHING;
            INSERT INTO merger_handoff.pr_ingest_file(pr, head, path, blob, mode, reason, observed_at, main)
                VALUES ((p->>'pr')::integer, (p->>'head')::merger_handoff.oid, f->>'path', NULL, NULL, f->>'reason',
                        seen, (page->>'main')::merger_handoff.oid)
                ON CONFLICT (pr, head, path) DO UPDATE SET
                    reason = excluded.reason, observed_at = excluded.observed_at, main = excluded.main;
        END LOOP;
    END LOOP;
    UPDATE merger_handoff.pr_ingest_state SET generation = generation + 1,
        through_at = greatest(through_at, (page->>'through_at')::timestamptz) WHERE singleton;
END $ledger$;'''


def catch_up(root, repo, budget, read, db, pager, main, clock=utc_now, requests=CATCHUP_REQUESTS):
    """Every open PR updated since the store's watermark. Returns (claim, [PR numbers]) once written, None when
    nothing could be proven (no complete sweep yet, no settled pass within the passes or requests).

    Pass k keeps every PR with updatedAt >= bound_k - MARGIN, where bound_1 is the store's through_at and bound_k
    the start of pass k-1 (updatedAt is whole seconds: '>=' and the margin, never '<=' through_at). A PR listed by
    several passes is read once, from the last listing."""
    state = json.loads(db(ingest.STATE))
    if not state.get('through_at') or not state.get('complete_sweep'):
        return None
    floor = ingest.timestamp(state['through_at'])
    basis, found, spent, claim = floor, {}, 0, None
    for _ in range(CATCHUP_PASSES):
        start, cursor, pages = clock(), None, 0
        lower = basis - timedelta(seconds=MARGIN)
        while True:
            if spent >= requests:
                print('PR ledger: catch-up over its request bound: watermark kept', flush=True)
                return None
            response = pager.list(read, repo, root, budget, 'UPDATED_AT', 'DESC', cursor)
            spent, pages = spent + 1, pages + 1
            edges, info = ingest.connection(response.get('pullRequests'), 'edges')
            done = False
            for edge in edges:
                node = checked_node(edge)
                if ingest.timestamp(node.get('updatedAt')) < lower:
                    done = True
                    break
                found[node['number']] = node   # a later pass's view replaces an earlier one (dedupe)
            if done or not info['hasNextPage']:
                break
            cursor = info['endCursor']
        if pages == 1:   # one request: an atomic view of everything updated since the previous bound - MARGIN
            claim = floor_ms(start - timedelta(seconds=MARGIN))
            break
        basis = start
    if claim is None:
        print('PR ledger: catch-up did not settle: watermark kept', flush=True)
        return None
    rows = []
    for number in sorted(found):
        try:
            rows.append(pr_row(repo, found[number], root, budget, read))
        except ingest.OverBudget:
            print('PR ledger: catch-up over budget: watermark kept', flush=True)
            return None
    chunks = [rows[i:i + CHUNK] for i in range(0, len(rows), CHUNK)] or [[]]
    for i, part in enumerate(chunks):
        last = i + 1 == len(chunks)
        page = dict(main=main, prs=part, through_at=iso_ms(claim if last else floor))
        db('SET synchronous_commit = on;\n' + CATCHUP_SQL % literal(json.dumps(page)), timeout=60)
    print(f'PR ledger: catch-up: {len(rows)} PRs, watermark {iso_ms(max(claim, floor))}', flush=True)
    return claim, [r['pr'] for r in rows]


# --- vanished PRs: held until their state is read (040 pr_ingest_gone) -----------------------------------------------
# A PR is live (its paths are in the ledger) when the last complete sweep or a later read listed it, or when it is
# not, unless a reading of its state at its current observed_at released it.
LIVE_SQL = '''SELECT r.* FROM merger_handoff.pr_ingest_pr r CROSS JOIN merger_handoff.pr_ingest_state s
WHERE r.sweep >= s.complete_sweep OR NOT EXISTS (SELECT FROM merger_handoff.pr_ingest_gone g
    WHERE g.pr = r.pr AND g.observed_at = r.observed_at AND g.released_at IS NOT NULL)'''
GONE_SQL = '''INSERT INTO merger_handoff.pr_ingest_gone(pr, observed_at, state, merged_at, merge_oid, checked_at,
    released_at)
SELECT (x->>'pr')::integer, (x->>'observed_at')::timestamptz, x->>'state', (x->>'merged_at')::timestamptz,
    (x->>'merge_oid')::merger_handoff.oid, clock_timestamp(), (x->>'released_at')::timestamptz
FROM jsonb_array_elements(%s::jsonb) x
ON CONFLICT (pr) DO UPDATE SET observed_at = excluded.observed_at, state = excluded.state,
    merged_at = excluded.merged_at, merge_oid = excluded.merge_oid, checked_at = excluded.checked_at,
    released_at = excluded.released_at;'''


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


def read_states(repo, numbers, root, budget, read):
    """{number: (state, merged_at, merge_oid)}. A batch that fails is read one PR at a time; a PR that still
    cannot be read is UNKNOWN (held). Throttled and OverBudget propagate."""
    states = {}
    for i in range(0, len(numbers), GONE_BATCH):
        part = numbers[i:i + GONE_BATCH]
        try:
            got = read(repo, gone_query(len(part)), {f'n{j}': n for j, n in enumerate(part)}, root, budget)
            states.update({n: pr_state(got.get(f'p{j}'), n) for j, n in enumerate(part)})
            continue
        except (RuntimeError, ValueError, subprocess.TimeoutExpired):
            pass
        for n in part:
            try:
                states[n] = pr_state(read(repo, gone_query(1), dict(n0=n), root, budget).get('p0'), n)
            except (RuntimeError, ValueError, subprocess.TimeoutExpired):
                states[n] = ('UNKNOWN', None, None)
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


def confirm_gone(root, repo, budget, read, db, site_main=None, clock=utc_now, contains=compare_contains):
    """Read the state of vanished PRs and release the holds the rules allow. Returns the released PR numbers."""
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
    now = clock()
    released, writes = [], []
    if candidates:
        states = read_states(repo, [c['pr'] for c in candidates], root, budget, read)
        for c in candidates:
            state, merged_at, oid = states[c['pr']]
            free = state == 'CLOSED'
            writes.append(dict(pr=c['pr'], observed_at=c['observed_at'], state=state,
                               merged_at=merged_at.isoformat() if merged_at else None, merge_oid=oid,
                               released_at=now.isoformat() if free else None))
            if free:
                released.append(c['pr'])
        db('SET synchronous_commit = on;\n' + GONE_SQL % literal(json.dumps(writes)), timeout=60)
    # merged and held: released 45 min after mergedAt, or once the site's main has the merge commit
    merged = json.loads(db(
        "SELECT coalesce(json_agg(json_build_object('pr', g.pr, 'observed_at', g.observed_at, "
        "'merged_at', g.merged_at, 'merge_oid', g.merge_oid) ORDER BY g.pr), '[]') "
        'FROM merger_handoff.pr_ingest_gone g JOIN merger_handoff.pr_ingest_pr r ON r.pr = g.pr AND r.observed_at = g.observed_at '
        "WHERE g.state = 'MERGED' AND g.released_at IS NULL;"))
    late, compares = [], 0
    for m in merged:
        if (now - ingest.timestamp(m['merged_at'])).total_seconds() >= MERGE_HOLD:
            late.append(m)
        elif site_main and compares < COMPARES:
            compares += 1
            if contains(repo, m['merge_oid'], site_main, root, budget):
                late.append(m)
    if late:
        db('SET synchronous_commit = on;\n'
           'UPDATE merger_handoff.pr_ingest_gone g SET released_at = '
           f'{literal(now.isoformat())}::timestamptz FROM jsonb_array_elements({literal(json.dumps(late))}::jsonb) x '
           "WHERE g.pr = (x->>'pr')::integer AND g.observed_at = (x->>'observed_at')::timestamptz "
           "AND g.state = 'MERGED' AND g.released_at IS NULL;", timeout=60)
        released += [m['pr'] for m in late]
    if candidates or late:
        held = sum(1 for w in writes if not w['released_at'])
        print(f'PR ledger: vanished PRs: {len(candidates)} read, {len(released)} released, {held} held', flush=True)
    return released


# --- what the store proves ----------------------------------------------------------------------------------------
def store_view(db):
    """(through_at | None, complete_sweep, [hidden PRs]): a live PR (open, or vanished and held) whose files are not
    recorded hides paths: nothing may be put while there is one."""
    got = json.loads(db(
        "SELECT json_build_object('through_at', s.through_at, 'complete_sweep', s.complete_sweep, "
        "'hidden', coalesce((SELECT json_agg(json_build_object('pr', r.pr, 'reason', r.reason) ORDER BY r.pr) "
        f'FROM ({LIVE_SQL}) r WHERE r.reason IS NOT NULL OR r.head IS NULL), \'[]\')) '
        'FROM merger_handoff.pr_ingest_state s;'))
    through = ingest.timestamp(got['through_at']) if got.get('through_at') else None
    return through, int(got['complete_sweep']), got['hidden']


def ledger_rows(db, prs=None):
    """Per path (every ledger-shaped path ever recorded, or those of PRs prs): the earliest filing (the PR's
    createdAt) of a live PR whose latest listing has it, and that PR; or None when no live PR has it."""
    scope = '' if prs is None else (f' AND pr IN (SELECT value::integer FROM '
                                     f'json_array_elements_text({literal(json.dumps(sorted(prs)))}::json))')
    got = json.loads(db(
        f'WITH live AS ({LIVE_SQL}), '
        'open AS (SELECT DISTINCT ON (f.path) f.path, r.created_at AS filing_at, r.pr '
        'FROM live r JOIN merger_handoff.pr_ingest_file f ON f.pr = r.pr AND f.head = r.head '
        'AND f.observed_at = r.observed_at WHERE r.reason IS NULL ORDER BY f.path, r.created_at, r.pr), '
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
    SiteConflict / SiteBusy."""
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
            raise SiteConflict('the site refused the chunk order or generation (409)') from None
        if error.code in (400, 401, 403, 413):
            raise SiteRefused(f'the site refused the put (HTTP {error.code})') from None
        raise SiteBusy(f'HTTP {error.code}') from None
    except (OSError, ValueError) as error:
        raise SiteBusy(type(error).__name__) from None
    if (not isinstance(got, dict) or got.get('ok') is not True
            or not (got.get('throughAt') is None or isinstance(got.get('throughAt'), str))):
        raise SiteBusy('unexpected answer')
    return got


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
    """The site's copy of the ledger (contract: PR-INGEST-R7.md). site_through: the through_at the site holds."""
    def __init__(self, post=site_post, clock=utc_now):
        self.post, self.clock = post, clock
        self.site_through = None   # None: not probed yet this run (or re-probe after a conflict)
        self.site_gen = 0
        self.seeded = False
        self.site_main = None      # the site's main_state commit (mainSha), when it reports one
        self.full_sent = False     # False: the next put is a seed (every path)
        self.dirty = set()         # PRs re-recorded or released since the last put
        self.stopped = None        # why puts stopped for this run

    def uncertain(self, why):
        """A store write may have landed without its answer (or the site's state is unclear): the next put is a seed,
        so nothing the lost answer would have told us is missing from it."""
        if self.full_sent:
            print(f'PR ledger: {why}: the next put carries every path', flush=True)
        self.full_sent = False

    def absorb(self, got):
        at = ingest.timestamp(got['throughAt']) if got.get('throughAt') else EPOCH
        self.site_through = at if self.site_through is None else max(self.site_through, at)
        if type(got.get('gen')) is int:
            self.site_gen = max(self.site_gen, got['gen'])
        self.seeded = got.get('seeded') is True
        if isinstance(got.get('mainSha'), str) and OID.fullmatch(got['mainSha']):
            self.site_main = got['mainSha']

    def probe(self):
        self.site_through = None
        self.absorb(self.post(dict(through_at=PROBE, final=False, rows=[])))

    def send(self, db, full=False):
        """One put (one generation, possibly chunked). Returns what happened, for the log and the tests."""
        if self.stopped:
            return self.stopped
        if full:
            self.full_sent = False
        through, complete_sweep, hidden = store_view(db)
        if complete_sweep < 1 or through is None:
            return 'no-complete-sweep'
        if hidden:
            shown = ', '.join(f"#{h['pr']} ({h['reason'] or 'no head'})" for h in hidden[:5])
            print(f'ALERT PR ledger: {len(hidden)} live PR(s) with unrecorded files: nothing put ({shown})', flush=True)
            return 'hidden'
        claim = floor_ms(min(through, self.clock() + timedelta(seconds=FUTURE)))
        try:
            if self.site_through is None:
                self.probe()
            if claim < self.site_through:
                print(f'ALERT PR ledger: the store\'s through_at {iso_ms(claim)} is behind the site\'s '
                      f'{iso_ms(self.site_through)}: nothing put until it passes it', flush=True)
                return 'behind-site'
            seed = not self.full_sent or not self.seeded
            dirty = set(self.dirty)
            if not seed and not dirty and claim <= self.site_through:
                return 'not-newer'
            rows = ledger_rows(db, None if seed else dirty)
            parts = parts_of(rows)
            gen = max(self.site_gen + 1, int(self.clock().timestamp() * 1000))
            for i, part in enumerate(parts):
                final = i + 1 == len(parts)
                got = self.post(dict(gen=gen, part=i, parts=len(parts), seed=seed, final=final,
                                     through_at=iso_ms(claim if final else self.site_through),
                                     rows=[wire(r) for r in part]))
                self.absorb(got)
                self.site_gen = max(self.site_gen, gen)
                if got.get('applied') != len(part):
                    self.full_sent, self.site_through = False, None
                    print(f'ALERT PR ledger: the site applied {got.get("applied")} of {len(part)} rows: '
                          'the next put carries every path', flush=True)
                    return 'partial'
            if not self.seeded:
                self.full_sent = False
                print('ALERT PR ledger: the site does not report itself seeded after a final put', flush=True)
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
            self.full_sent, self.site_through = False, None
            print(f'PR ledger: {error}: a new seed after a fresh probe', flush=True)
            return 'conflict'
        except SiteBusy as error:
            self.full_sent, self.site_through = False, None   # a chunk (even the final) may have landed unanswered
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
    pager, answers = Pager(sleep=sleep), []
    end = monotonic() + minutes * 60
    with (Path(root) / 'pr-ingest.lock').open('a') as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            return ['busy']
        if db(NEEDS_040).strip() != 't':
            print('ALERT PR ledger: migration 040 (pr_ingest_gone) is not applied: nothing runs', flush=True)
            return ['no-040']
        next_catch, failures, listing = 0.0, 0, True
        try:
            while monotonic() < end:
                full = False
                if listing:
                    try:
                        ingest.paused(root)
                        if monotonic() >= next_catch:
                            got = guarded(sender, 'catch-up not acknowledged', catch_up, root, repo, budget, read, db,
                                          pager, main, clock)
                            next_catch = monotonic() + CATCHUP_EVERY
                            answers.append('catch-up' if got else 'catch-up-none')
                            if got and sender:
                                sender.dirty.update(got[1])
                            released = guarded(sender, 'vanished-PR states not acknowledged', confirm_gone, root,
                                               repo, budget, read, db, sender.site_main if sender else None, clock,
                                               contains)
                            if sender:
                                sender.dirty.update(released)
                        while monotonic() < min(end, next_catch):
                            answer, prs = guarded(sender, 'sweep page not acknowledged', sweep_page, root, repo,
                                                  budget, read, db, pager, main)
                            answers.append(answer)
                            if sender:
                                sender.dirty.update(prs)
                            if answer == 'complete':
                                full = True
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
                elif 'complete' in answers[-2:] and monotonic() < next_catch:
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
