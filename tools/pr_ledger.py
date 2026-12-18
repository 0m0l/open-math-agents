#!/usr/bin/env python3
"""PR ledger, listing only, and its sender to the site's pr_ledger_put (r6). Run from a trusted main checkout:

    python3 -I tools/pr_ledger.py ROOT OWNER/REPO [--minutes N] [--main SHA] [--no-put]

ROOT/base is main's checkout (only .github/pr-ingest and tools/ are read). .github/pr-ingest 'shadow' records and
puts; anything else does nothing here ('blobs' is tools/pr_ingest.py's blob mode on the merger, 'use' is refused).

Record (migration 039, unchanged, its tables and watermark): no git, no blob. Per open PR into main only number,
createdAt, head, draft and its changed paths of the proofs|statements|reductions shape (every change type), from the
GraphQL listing alone (files(first:100) nested, page size adaptive 5-50, overflow reads up to GitHub's 3,000 files).
  - Sweep: the 039 sweep (pr_ingest_begin / pr_ingest_page / pr_ingest_fail), ascending CREATED_AT, resumable.
    Its completion proves which PRs closed (sweep < complete_sweep).
  - Catch-up: between sweep pages, every ~5 min, the listing by UPDATED_AT descending down to the store's watermark
    (a creation, reopen, retarget or push moves a PR there). Passes repeat from each pass's start until one pass is a
    single request (an atomic snapshot): no PR that moved up during a paginated pass is missed. Its PRs are written
    to the same 039 tables with pr_ingest_page's own rules (filing_at = createdAt when new past the watermark, else
    first seen), under the state row's lock, and through_at is raised to the settled pass's start - MARGIN.
    So through_at stays what 039 says it is (every open PR created at or before it is recorded) and fresh, while a
    full sweep may take hours.
Send: rows {path, filing_at (earliest open filing), pr} or {path, null, null} (no open PR now), through_at = the
store's watermark. Never before a complete sweep, never while an open PR's files are unknown (a PR-level reason:
too many files, unreadable...; ALERT), never a through_at that is not newer than the site's own. The first put of a
run and the put after each complete sweep carry every path ever recorded; others the paths of PRs re-recorded since.
A put larger than one request is sent in chunks whose through_at stays at the site's previous one + 1 ms each (the
claim does not move) until the last chunk, which carries the watermark; rows filed after the site's claim go first.
So the site never reads "no open PR" for a path whose open PR was filed at or before the claim it holds.
GitHub's 429 / secondary limits / gitmon refusals stop the run (pr_ingest.note_github, ingest-only files); the
GraphQL points reserve and the request budget stop the listing (a last put is still made).
"""
import argparse
from datetime import datetime, timedelta, timezone
import fcntl
import json
import os
from pathlib import Path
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
      edges { cursor node { number headRefOid createdAt updatedAt isDraft
        files(first:100) { totalCount pageInfo { hasNextPage endCursor } nodes { path changeType } } } }
    }
  }
}'''
PAGE_MIN, PAGE_START, PAGE_MAX = 5, 25, 50   # PRs per listing request; halved on a failed read, +5 on success
READ_TRIES = 3          # attempts of one listing request (shrinking) before the page fails
LIST_FILES = 3000       # GitHub's own cap of a PR's file list: more is a PR-level reason (put blocked, ALERT)
REQUESTS = 1500         # GraphQL requests per run
POINTS_RESERVE = 300    # stop listing when the token's remaining GraphQL points fall below this
MARGIN = 120            # seconds: listing lag and clock skew, taken off every catch-up pass boundary and claim
CATCHUP_EVERY = 300     # seconds between catch-ups
CATCHUP_PASSES = 6      # passes before a catch-up gives up (nothing proven, nothing written)
CATCHUP_REQUESTS = 400  # listing requests one catch-up may spend
CHUNK = 100             # PRs per catch-up write (one transaction each; the last raises through_at)
ROWS_MAX = 2000         # lib/acceptshadow.ts PR_LEDGER_MAX_ROWS
BODY_MAX = 400_000      # bytes of rows per put (the queue reads at most 512,000 bytes, token included)
MAX_LAG = 3600          # seconds: the site reads the ledger as unknown past this (PR_LEDGER_MAX_LAG_MS)
FUTURE = 300            # seconds: the site refuses a through_at further ahead than this
PROBE = '2000-01-01T00:00:00.000Z'   # an empty put with this through_at changes nothing and answers the site's own
SITE = 'https://lefttosolve.com'
AUDIENCE = 'lefttosolve.com'         # lib/ghoidc.ts OIDC_AUDIENCE
PATH_SQL = r"^(proofs|statements|reductions)/[A-Za-z0-9_.''-]+\.lean$"
READ_ERRORS = (RuntimeError, ValueError, OSError, subprocess.SubprocessError)


class SiteOff(Exception):
    """The site does not take puts now (404: shadow and credit off). Recording goes on."""


class SiteRefused(Exception):
    """The site refused the put for good (401: identity not accepted; 400: refused body). ALERT, no more puts."""


class SiteBusy(Exception):
    """429, 5xx or no answer: the put is tried again next cycle."""


class LedgerBudget(ingest.Budget):
    """Requests per run, and the token's own GraphQL points (pr_ingest.graphql records 'remaining')."""
    def __init__(self, requests=REQUESTS, reserve=POINTS_RESERVE):
        super().__init__(requests, 0)
        self.reserve, self.points = reserve, None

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


class Pager:
    """One listing request, with an adaptive page size: a failed or timed-out read is retried smaller."""
    def __init__(self, n=PAGE_START):
        self.n = n

    def list(self, read, repo, root, budget, field, direction, cursor):
        for attempt in range(READ_TRIES):
            try:
                data = read(repo, LIST_QUERY, dict(cursor=cursor, n=self.n, field=field, dir=direction), root, budget)
            except (RuntimeError, ValueError, subprocess.TimeoutExpired):
                self.n = max(PAGE_MIN, self.n // 2)
                if attempt + 1 == READ_TRIES:
                    raise
                continue
            self.n = min(PAGE_MAX, self.n + 5)
            return data
        raise AssertionError('unreachable')


def checked_node(edge):
    node = edge.get('node') if isinstance(edge, dict) else None
    if (not isinstance(node, dict) or not isinstance(edge.get('cursor'), str) or not edge['cursor']
            or type(node.get('number')) is not int or not 0 < node['number'] < 10**9):
        raise ValueError('invalid PR listing')
    return node


def pr_row(repo, node, root, budget, read, lenient):
    """The 039 page row of one listed PR: its ledger paths ('listing-only': no blob is read) or a PR-level reason."""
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
    """One ascending page of the 039 sweep. Returns ('page' | 'complete', [PR numbers recorded])."""
    state = json.loads(db(ingest.STATE))
    try:
        return _sweep_page(root, repo, budget, state, read, db, pager, main)
    except (ingest.OverBudget, ingest.Throttled):
        raise
    except Exception:
        try:   # counted at this cursor: lenient from the 3rd, a new sweep from the 6th (039)
            db('SET synchronous_commit = on;\n'
               f"SELECT merger_handoff.pr_ingest_fail({int(state['generation'])});")
        except Exception:   # pylint: disable=broad-except
            pass
        raise


def _sweep_page(root, repo, budget, state, read, db, pager, main):
    lenient = state['failures'] >= ingest.LENIENT_AFTER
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
            row = pr_row(repo, node, root, budget, read, lenient)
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
# pr_ingest_page's own row rules for listed PRs, without its cursor (which belongs to the sweep). Under the state row's
# lock; the generation moves (a page read before this is refused by 039, never interleaved). through_at only rises.
CATCHUP_SQL = '''DO $ledger$
DECLARE
    s merger_handoff.pr_ingest_state;
    page jsonb := %s::jsonb;
    p jsonb;
    f jsonb;
    known boolean;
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
        known := EXISTS (SELECT FROM merger_handoff.pr_ingest_pr WHERE pr = (p->>'pr')::integer);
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
                VALUES ((p->>'pr')::integer, f->>'path', seen,
                        CASE WHEN NOT known AND created > s.through_at THEN created ELSE seen END)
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
    """Every open PR updated after the store's watermark. Returns (claim, [PR numbers]) once written, None when
    nothing could be proven (no complete sweep yet, no settled pass within the passes or requests)."""
    state = json.loads(db(ingest.STATE))
    if not state.get('through_at') or not state.get('complete_sweep'):
        return None
    floor = ingest.timestamp(state['through_at'])
    since, found, spent, claim = floor, {}, 0, None
    for _ in range(CATCHUP_PASSES):
        start, cursor, pages = clock(), None, 0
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
                if ingest.timestamp(node.get('updatedAt')) <= since:
                    done = True
                    break
                found[node['number']] = node   # a later pass's view replaces an earlier one
            if done or not info['hasNextPage']:
                break
            cursor = info['endCursor']
        if pages == 1:   # one request: an atomic view of everything updated since the previous pass began
            claim = floor_ms(start - timedelta(seconds=MARGIN))
            break
        since = start - timedelta(seconds=MARGIN)
    if claim is None:
        print('PR ledger: catch-up did not settle: watermark kept', flush=True)
        return None
    rows = []
    for number in sorted(found):
        try:
            rows.append(pr_row(repo, found[number], root, budget, read, lenient=False))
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


# --- what the store proves ----------------------------------------------------------------------------------------
def store_view(db):
    """(through_at | None, complete_sweep, [hidden open PRs]): an open PR (listed by the last complete sweep or since)
    whose files are not recorded hides paths: nothing may be put while there is one."""
    got = json.loads(db(
        "SELECT json_build_object('through_at', s.through_at, 'complete_sweep', s.complete_sweep, "
        "'hidden', coalesce((SELECT json_agg(json_build_object('pr', r.pr, 'reason', r.reason) ORDER BY r.pr) "
        'FROM merger_handoff.pr_ingest_pr r WHERE r.sweep >= s.complete_sweep '
        'AND (r.reason IS NOT NULL OR r.head IS NULL)), \'[]\')) FROM merger_handoff.pr_ingest_state s;'))
    through = ingest.timestamp(got['through_at']) if got.get('through_at') else None
    return through, int(got['complete_sweep']), got['hidden']


def ledger_rows(db, prs=None):
    """Per path (every ledger-shaped path ever recorded, or those of PRs prs): its earliest open filing and PR, or
    None when no open PR (listed by the last complete sweep or since) has it in its latest listing."""
    scope = '' if prs is None else (f' AND pr IN (SELECT value::integer FROM '
                                     f'json_array_elements_text({literal(json.dumps(sorted(prs)))}::json))')
    got = json.loads(db(
        'WITH open AS (SELECT DISTINCT ON (p.path) p.path, p.filing_at, p.pr '
        'FROM merger_handoff.pr_ingest_path p JOIN merger_handoff.pr_ingest_pr r ON r.pr = p.pr '
        'JOIN merger_handoff.pr_ingest_file f ON f.pr = p.pr AND f.path = p.path AND f.head = r.head '
        'AND f.observed_at = r.observed_at CROSS JOIN merger_handoff.pr_ingest_state s '
        'WHERE r.sweep >= s.complete_sweep AND r.reason IS NULL ORDER BY p.path, p.filing_at, p.pr), '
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
    """POST {action: pr_ledger_put, oidc, ...body} to /api/queue; the answer's JSON, or SiteOff/SiteRefused/SiteBusy."""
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
        if error.code in (400, 401, 403, 413):
            raise SiteRefused(f'the site refused the put (HTTP {error.code})') from None
        raise SiteBusy(f'HTTP {error.code}') from None
    except (OSError, ValueError) as error:
        raise SiteBusy(type(error).__name__) from None
    if not isinstance(got, dict) or got.get('ok') is not True or not isinstance(got.get('throughAt'), str):
        raise SiteBusy('unexpected answer')
    return got


def chunks(rows, site_through, claim):
    """[(through_at, rows)]: every chunk but the last at the site's claim + 1 ms each (a row replaces an older one only
    under a later through_at; the claim does not move), the last at claim. Rows filed after the site's claim go
    first, ascending, so no chunk's through_at covers a filing a later chunk brings. None when that cannot hold."""
    def size(r):
        return len(json.dumps(wire(r))) + 1
    new = sorted((r for r in rows if r['filing_at'] and r['filing_at'] > site_through), key=lambda r: r['filing_at'])
    old = [r for r in rows if not (r['filing_at'] and r['filing_at'] > site_through)]
    parts, cur, cur_bytes = [], [], 0
    for r in new + old:
        if cur and (len(cur) >= ROWS_MAX or cur_bytes + size(r) > BODY_MAX):
            parts.append(cur)
            cur, cur_bytes = [], 0
        cur.append(r)
        cur_bytes += size(r)
    parts.append(cur)
    plan = []
    for i, part in enumerate(parts):
        last = i + 1 == len(parts)
        through = claim if last else site_through + timedelta(milliseconds=i + 1)
        if not last:
            if through >= claim:
                return None
            later = [r['filing_at'] for p in parts[i + 1:] for r in p if r['filing_at']]
            if any(site_through < f <= through for f in later):
                return None
        plan.append((through, part))
    return plan


def wire(row):
    return dict(path=row['path'], filing_at=iso_ms(row['filing_at']) if row['filing_at'] else None,
                pr=row['pr'] if row['filing_at'] else None)


class Sender:
    """The site's copy of the ledger. site_through: the through_at the site holds (its answers)."""
    def __init__(self, post=site_post, clock=utc_now):
        self.post, self.clock = post, clock
        self.site_through = None
        self.full_sent = False     # this run's first put (and the one after a complete sweep) carries every path
        self.dirty = set()         # PRs re-recorded since the last put
        self.stopped = None        # why puts stopped for this run

    def probe(self):
        self.site_through = ingest.timestamp(self.post(dict(through_at=PROBE, rows=[]))['throughAt'])

    def send(self, db, full=False):
        """One put (possibly chunked). Returns what happened, for the log and the tests."""
        if self.stopped:
            return self.stopped
        if full:
            self.full_sent = False
        through, complete_sweep, hidden = store_view(db)
        if complete_sweep < 1 or through is None:
            return 'no-complete-sweep'
        if hidden:
            shown = ', '.join(f"#{h['pr']} ({h['reason'] or 'no head'})" for h in hidden[:5])
            print(f'ALERT PR ledger: {len(hidden)} open PR(s) with unrecorded files: nothing put ({shown})', flush=True)
            return 'hidden'
        claim = floor_ms(min(through, self.clock() + timedelta(seconds=FUTURE)))
        try:
            if self.site_through is None:
                self.probe()
            if claim <= self.site_through:
                return 'not-newer'
            dirty = set(self.dirty)
            rows = ledger_rows(db, None if not self.full_sent else dirty)
            plan = chunks(rows, self.site_through, claim)
            if plan is None:
                print('ALERT PR ledger: no chunk order keeps the claim honest: nothing put', flush=True)
                return 'unplannable'
            for at, part in plan:
                got = self.post(dict(through_at=iso_ms(at), rows=[wire(r) for r in part]))
                self.site_through = max(self.site_through, ingest.timestamp(got['throughAt']))
                if got.get('applied') != len(part):   # a row the site holds under a later through_at: not ours
                    self.full_sent = False
                    print(f'ALERT PR ledger: the site applied {got.get("applied")} of {len(part)} rows: '
                          'the next put carries every path', flush=True)
                    return 'partial'
        except SiteOff as error:
            self.stopped = 'site-off'
            print(f'PR ledger: {error}: recording goes on', flush=True)
            return self.stopped
        except SiteRefused as error:
            self.stopped = 'refused'
            print(f'ALERT PR ledger: {error}: no more puts this run (pr-ingest.yml allowed by the queue?)', flush=True)
            return self.stopped
        except SiteBusy as error:
            print(f'PR ledger: put not made ({error}); tried again next cycle', flush=True)
            return 'busy'
        self.full_sent = True
        self.dirty -= dirty
        lag = (self.clock() - claim).total_seconds()
        print(f'PR ledger: put {len(rows)} rows in {len(plan)} request(s), through {iso_ms(claim)}'
              f'{" (ALERT: older than 60 min, the site reads unknown)" if lag > MAX_LAG else ""}', flush=True)
        return 'put'


# --- the run ----------------------------------------------------------------------------------------------------------
def run(root, repo, minutes, main, read=ingest.graphql, db=store, sender=None, clock=utc_now,
        monotonic=time.monotonic, sleep=time.sleep, budget=None):
    budget = budget or LedgerBudget()
    pager, answers = Pager(), []
    end = monotonic() + minutes * 60
    with (Path(root) / 'pr-ingest.lock').open('a') as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            return ['busy']
        next_catch, failures, listing = 0.0, 0, True
        try:
            while monotonic() < end:
                full = False
                if listing:
                    try:
                        ingest.paused(root)
                        if monotonic() >= next_catch:
                            got = catch_up(root, repo, budget, read, db, pager, main, clock)
                            next_catch = monotonic() + CATCHUP_EVERY
                            answers.append('catch-up' if got else 'catch-up-none')
                            if got and sender:
                                sender.dirty.update(got[1])
                        while monotonic() < min(end, next_catch):
                            answer, prs = sweep_page(root, repo, budget, read, db, pager, main)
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
                            listing = False
                if sender:
                    answers.append(sender.send(db, full))
                if not listing:
                    break
                if 'complete' in answers[-2:] and monotonic() < next_catch:
                    sleep(max(0.0, min(next_catch, end) - monotonic()))   # a new sweep waits for the next cycle
        finally:
            try:
                ingest.alert(db)
            except Exception:   # pylint: disable=broad-except
                print('ALERT PR ledger: coverage lag unknown (store unreadable)', flush=True)
    return answers


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root', type=Path)
    parser.add_argument('repository')
    parser.add_argument('--minutes', type=int, default=50)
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
        answers = run(args.root, args.repository, args.minutes, head, sender=None if args.no_put else Sender())
    except Exception as error:   # pylint: disable=broad-except
        print(f'PR ledger: stopped ({type(error).__name__})', file=sys.stderr)
        return 1
    print(f'PR ledger: {len(answers)} steps: ' + ' '.join(answers[-20:]), flush=True)
    return 3 if 'throttled' in answers else 0   # 3: GitHub limited us; the workflow waits before the next run


if __name__ == '__main__':
    sys.exit(main())
