#!/usr/bin/env python3
"""Land audit (Phase C, C1a): the stock tools/check.sh, again, on every file that landed on the checking server's word.

Two lanes land a file without the stock check:
  [site]   tools/site_batch.sh in land mode (SITE_REMOTE_ACCEPT=land, forced by the site lane split and by
           OMA_NO_LOCAL_CHECKS=1): its landing commit names each such file on a "Land-audit: leanfast <path> <env>" line
           (env: the main the server checked it on); the sole publisher's [site] commit (tools/writer_publish.py, the
           lanes' rows of one or more claims) carries the same lines;
  [batch]  tools/batch_check.sh with BATCH_REMOTE=1: the checking server's accept is the verdict the merger lands. The
           merger's own landing (tools/git_merge.sh, single or in a group) names it on the same line in the "... (#<pr>)"
           commit. The landings that cannot carry it (the dedicated writer, tools/writer_publish.py; the merge API) are
           found from the batch checker's census (every bcensus artifact of a trusted batch-check.yml run on main not
           read yet, census-fetch), whose verdicts carry "checker": "remote", matched to the commit "... (#<pr>)" on main
           (with the pull request's head as second parent when it has two).
.github/workflows/land-audit.yml runs this in three steps, the state on the branch land-audit-state (never main):
  plan    (no Lean) main's first-parent commits after the cursor read; the [site] and [batch] lines, and the [batch]
          landings of the census's remote accepts (an index of the pull request landings of the last 72 hours, so an
          accept learnt late still finds its landing) queued; the cursor moved to main; at most LAND_AUDIT_MAX items
          (oldest first; an unresolved one only when due again) planned, in shards. A cursor off main resumes at
          start_at; a lost state branch (its birth tag still there, BORN_TAG), or one whose cursor is missing or
          damaged, is FATAL unless start_at is given (on main, and not newer than the last cursor known unless forced).
  audit   (Lean, the CI environment of check-proof.yml; read-only token, no secret) each planned file checked by the
          landing commit's own, unmodified tools/check.sh, at that commit, in bubblewrap (no network, the checkout
          read-only); one result line each, written by this process outside the sandbox. The first stock rejection
          ends the job (exit 3: the matrix stops, fail-fast, and the record job writes the stop at once).
  record  (no Lean) every result classified (a line counts only in its own shard's file, once): accepted (fine),
          rejected (MISMATCH: leanfast accepted, stock rejected), rejected at the landing's prerequisites when one
          changed since the server's check but accepted at the server's own (prereq-changed: alerted, kept unresolved
          for an operator, no MISMATCH; rejected at both: a MISMATCH), a timeout, a kill, a fault (a tool failure, as
          check.sh's exits tell it: classify) or no result (alerted with the check's output; tried once more; still so:
          kept on the unresolved list, never dropped, checked again every UNRESOLVED_RETRY_S until the stock check gives
          its word; alerted every time, never trips; every file of a run faulting: ALL-FAULT, the run red). The first MISMATCH (mode on):
          stop-pending.json, kept in the state until the workflow has the stop (.github/land-audit-stop on main, one
          commit, stop below) on main, the run red meanwhile; a newer one waits behind it (stop-pending-more.jsonl,
          never dropped: settle_stops) and is pending in its turn; the state is saved with it before any stop is tried,
          and every stop of a job has one deadline; every outcome in log.tsv, each MISMATCH in mismatch.tsv.
Every row of every state file is checked against its schema (queue_row_ok, remote_row_ok, prs_row_ok, stop_pending_ok):
one that is not is damage, FATAL as a damaged cursor is. A rejection of a file whose landing names no main for the
server's check (unknown provenance) is never a stop: "prereq-unknown", unresolved and alerted (audit); once a later
census names that main, plan fills it in and the file is checked again (a rejection then: a MISMATCH). The stop
pending from an earlier run is written by the workflow first, in its own early job, from the state branch
(tools/land_audit_stop.sh), only from a valid record and only while the switch on main is on; one written before (the
bot's own stop commit on main's first-parent line) and removed since by an operator is never added again, and a
history that cannot be read is never "not written before" (stop). A damaged record is kept (red, alerted) until a
dispatch with reset_pending drops it (an operator checks mismatch.tsv first). The alert: one comment a run at most,
on one issue (the bot's, or an admin's or maintainer's), an item said again only after 6 hours, kept until posted
(alert).
GitHub throttling the repository's git endpoints (a 429, a 5xx, a dropped connection; #314435) never makes the audit
lose ground: every read is tried again after a pause (net), refs are read once (refs: the REST API, else protocol v0,
else v2) and everything else fetched by id (fetch-oid; fetch-main --tip), a backlog is caught up by date, not walked
to (fetch-main, on main's first-parent line, the commits read never lost to a date cut), and a file whose landing
GitHub would not serve is "transport": left for the next run with no try counted, backed off and planned after the
others (record, plan; a share of every plan is kept for them: HELD_SHARE); held since HELD_FAULT_S (wall clock, in
the queue row: held_since): a fault (a try), since HELD_UNRESOLVED_S: unresolved; the files its job then leaves are
"unattempted" (nothing counted), its job never failing on them (the matrix stops only at a MISMATCH). A job whose
setup GitHub refused leaves its files the same way only while the refusal is one that passes (TRANSIENT) and for
SETUP_HELD_S at most (setup-held.json); a setup that fails for good (a pin GitHub will never serve) is red at once.
Every git command of stop, save-state and main_history runs within the job's deadline (deadline_scope). A status is
read as a status, never a bare number (TRANSIENT); "from promisor remote" alone is a fault.
Subcommands: plan, audit, record, stop (the commit of the stop), stop-done, stop-text, save-state, census-fetch, mode,
fetch-main, refs, fetch-oid, alert, alert-key.
"""
import io
import json
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
import zipfile

SUB_RE = re.compile(r"(proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean")
# (one claim: tools/site_batch.sh's own landing; "claims c1 c2 ...": the sole publisher's one [site] commit of a turn,
# tools/writer_publish.py site_message, which carries every row's line)
SITE_SUBJECT = re.compile(r"\[site\] [0-9]+ files "
                          r"\((?:claim [A-Za-z0-9_-]{1,80}|claims [A-Za-z0-9_-]{1,80}(?: [A-Za-z0-9_-]{1,80})+)\)")
PR_SUBJECT = re.compile(r".* \(#([1-9][0-9]{0,9})\)")
MARK = re.compile(r"Land-audit: leanfast (\S+)(?: ([0-9a-f]{40}))?")
OID = re.compile(r"[0-9a-f]{40}")
BOT_EMAIL = '41898282+github-actions[bot]@users.noreply.github.com'
WEBFLOW_EMAIL = 'noreply@github.com'   # the committer of a merge-API squash (tools/verdict_one.sh's fallback)
ERROR_LINE = re.compile(r'(^|:)[0-9]+:[0-9]+: error', re.M)   # a compiler error in check.sh's log (its own scan)
STOP_FILE = '.github/land-audit-stop'
SWITCH_FILE = '.github/land-audit'
KEEP_S = 72 * 3600          # remote accepts and pull request landings kept this long (the census holds 3 hours)
SCAN_MAX = 20000            # main commits read in one plan at most (the rest: the next run)
TRIES = 2                   # a timeout, a kill, a fault: tried once more, then reported (unresolved)
HELD_FAULT_S = 45 * 60      # a file left by GitHub's refusals (transport) since this long (wall clock): a fault (a try)
HELD_UNRESOLVED_S = 100 * 60   # ... since this long: unresolved (kept, alerted, checked again every UNRESOLVED_RETRY_S)
HELD_BACKOFF = (300, 900)   # a file left by GitHub's refusals: not planned again for 5 min, 10, then 15 at most (record)
HELD_SHARE = 4              # every plan keeps one place in this many (at least one) for the held files due (plan)
SETUP_HELD_S = 45 * 60      # GitHub refusing the audit jobs' setup since this long (setup-held.json): red (record)
SINCE_MARGIN = 2 * 86400    # fetch-main's catch-up: main read back to the oldest wanted commit's date, less this
UNRESOLVED_RETRY_S = 6 * 3600   # an unresolved file (never dropped) is checked again this often, until the stock check gives its word
LEAN_LOG_MAX = 16 << 20   # the lake wrapper's copy of Lean's messages: its first 16 MB,
LEAN_TAIL_MAX = 4 << 20   # and the last 4 MB of the rest (<copy>.tail)
PENDING_MORE = 'stop-pending-more.jsonl'   # the newer MISMATCHes whose stop waits behind stop-pending.json (settle_stops)
CARRY = ('log.tsv', 'mismatch.tsv', 'census-seen.json', 'stop-pending.json', PENDING_MORE, 'stop-done.json',
         'alert-unsent.md', 'setup-held.json')   # kept from run to run as they are
FETCH_OVER = "main's history could not be fetched in full within"   # (fetch-main's budget spent: plan is FATAL)
BORN_TAG = 'refs/tags/land-audit-state-born'   # pushed with the first state: a state branch gone while it is there is lost


_DEADLINE = [math.inf]   # (the deadline every git command runs within: deadline_scope; none: inf)


class deadline_scope:
    """with deadline_scope(end): every git() and left_s() inside ends by end (a time.time(); None or 0: no change),
    nested scopes keeping the earliest."""
    def __init__(self, end):
        self.end = end if end and end > 0 else math.inf

    def __enter__(self):
        self.saved = _DEADLINE[0]
        _DEADLINE[0] = min(self.saved, self.end)
        return _DEADLINE[0]

    def __exit__(self, *exc):
        _DEADLINE[0] = self.saved
        return False


def git(repo, *args, data=None, check=True):
    # (within the deadline in force: a command still running then raises subprocess.TimeoutExpired)
    out = subprocess.run(['git', '-C', str(repo), *args], input=data, capture_output=True, timeout=left_s(None, 300))
    if check and out.returncode:
        raise RuntimeError(f"git {args[0]}: {out.stderr.decode(errors='replace')[-300:]}")
    return out.stdout.decode('utf-8', errors='replace')


def jsonl(path):
    rows = []
    try:
        for line in Path(path).read_text(encoding='utf-8').splitlines():
            try:
                row = json.loads(line)
            except ValueError:
                continue
            if isinstance(row, dict):
                rows.append(row)
    except OSError:
        pass
    return rows


def _int(v, low=0):
    return type(v) is int and v >= low


def _oid_or_empty(v):
    return isinstance(v, str) and (v == '' or bool(OID.fullmatch(v)))


def queue_row_ok(r):
    """A queue.jsonl row as plan writes it (enqueue, record): id, source, commit, the file (a [site] item's path, a
    [batch] item's number), the counters. Anything else is damage, never a row read by halves."""
    if not (isinstance(r.get('id'), str) and r['id'] and r.get('source') in ('site', 'batch-remote')
            and isinstance(r.get('commit'), str) and OID.fullmatch(r['commit'])):
        return False
    if r['source'] == 'site' and not (isinstance(r.get('path'), str) and SUB_RE.fullmatch(r['path'])):
        return False
    if r['source'] == 'batch-remote' and not (_int(r.get('pr'), 1) and _oid_or_empty(r.get('head', ''))):
        return False
    if not _oid_or_empty(r.get('env', '')):
        return False
    for k in ('envs', 'unknown_heads'):
        if k in r and not (isinstance(r[k], list) and all(isinstance(e, str) and OID.fullmatch(e) for e in r[k])):
            return False
    for k in ('tries', 'queued', 'landed', 'not_before', 'held', 'held_since'):
        if k in r and not _int(r[k]):
            return False
    if 'named' in r and not (r['named'] is None or isinstance(r['named'], str)):
        return False
    if 'unresolved' in r and not isinstance(r['unresolved'], str):
        return False
    return 'parked' not in r or isinstance(r['parked'], bool)


def remote_row_ok(r):
    """A remote.jsonl row: a remote accept kept (pr, head, its time, the main the server checked it on or '')."""
    return (_int(r.get('pr'), 1) and isinstance(r.get('head'), str) and bool(OID.fullmatch(r['head']))
            and _int(r.get('t', 0)) and _oid_or_empty(r.get('env', '')))


def prs_row_ok(r):
    """A prs.jsonl row: a pull request landing kept (pr, its head or '' for a one-parent landing, commit, time)."""
    return (_int(r.get('pr'), 1) and _oid_or_empty(r.get('head')) and isinstance(r.get('commit'), str)
            and bool(OID.fullmatch(r['commit'])) and _int(r.get('t')) and isinstance(r.get('queued', False), bool))


def stop_pending_ok(text):
    """stop-pending.json: one object naming the MISMATCH (its landing commit and file)."""
    try:
        r = json.loads(text)
    except ValueError:
        return False
    return (isinstance(r, dict) and isinstance(r.get('commit'), str) and bool(OID.fullmatch(r['commit']))
            and isinstance(r.get('path'), str) and bool(r['path']))


def state_jsonl(path, required, valid=None):
    """A state file's rows, read strictly: (rows, problem or None). A line that is not a JSON object (or not a row of
    the file's schema: valid), a file that cannot be read, or a required file that is missing is a problem: never
    skipped quietly (jsonl() does that, for the census and the results, whose stray lines are not ours). The rows
    returned are the valid ones only."""
    p = Path(path)
    if not p.exists():
        return [], (f'{p.name} is missing' if required else None)
    try:
        text = p.read_text(encoding='utf-8')
    except (OSError, UnicodeDecodeError) as error:
        return [], f'{p.name} cannot be read ({str(error)[:100]})'
    rows, bad, first = [], 0, ''
    for line in text.splitlines():
        if not line.strip():
            continue
        try:
            row = json.loads(line)
        except ValueError:
            row = None
        if isinstance(row, dict) and (valid is None or valid(row)):
            rows.append(row)
        else:
            bad += 1
            first = first or line[:120]
    return rows, (f'{p.name} has {bad} damaged or invalid line(s), the first: {first!r}' if bad else None)


def same_mismatch(a, b):
    """Two MISMATCH records (JSON texts) about the same landing and file."""
    try:
        x, y = json.loads(a), json.loads(b)
    except ValueError:
        return False
    return (isinstance(x, dict) and isinstance(y, dict) and x.get('commit') == y.get('commit')
            and x.get('path') == y.get('path') and bool(x.get('commit')))


def pending_row_ok(r):
    """A stop-pending-more.jsonl row: a MISMATCH record, as stop-pending.json is one."""
    return stop_pending_ok(json.dumps(r))


def settle_stops(d, done='', new=()):
    """The pending stops of the state directory d (stop-pending.json: the oldest, tried first; stop-pending-more.jsonl:
    the newer ones, oldest first) after `done` (the record of a stop now on main, or written before and removed since:
    '' none; or a list of them, in the order they were done) and `new` (this run's MISMATCH records, JSON texts): done
    leaves them, its record kept (stop-done.json: the last one);
    a new one not pending already is queued behind them, never dropped because an older one waits (a stop removed by
    an operator after the older MISMATCH must not hide a newer one); the oldest left is stop-pending.json. A damaged
    stop-pending.json stays as it is (plan says it, every run; reset_pending drops it), unless a stop is done."""
    d = Path(d)
    cur = read_text(d / 'stop-pending.json')
    more, bad = [], []   # (a damaged line is kept as it is, never promoted: plan says it until reset_pending drops it)
    for line in read_text(d / PENDING_MORE).splitlines():
        try:
            r = json.loads(line)
        except ValueError:
            r = None
        if isinstance(r, dict) and pending_row_ok(r):
            more.append(json.dumps(r, sort_keys=True))
        elif line.strip():
            bad.append(line)
    dones = [x for x in ([done] if isinstance(done, str) else done) if x.strip()]
    for x in dones:
        (d / 'stop-done.json').write_text(x if x.endswith('\n') else x + '\n')
        if cur and (same_mismatch(cur, x) or not stop_pending_ok(cur)):
            cur = ''
        more = [m for m in more if not same_mismatch(m, x)]
    for m in new:
        if (stop_pending_ok(m) and not any(same_mismatch(m, x) for x in [cur, *more] if x)
                and not any(same_mismatch(m, x) for x in dones)):
            more.append(m)
    if not cur.strip() and more:
        cur = more.pop(0) + '\n'
    if cur:
        (d / 'stop-pending.json').write_text(cur)
    else:
        (d / 'stop-pending.json').unlink(missing_ok=True)
    if more or bad:
        (d / PENDING_MORE).write_text(''.join(m + '\n' for m in more + bad))
    else:
        (d / PENDING_MORE).unlink(missing_ok=True)


def held_backoff(held):
    """Seconds a file left by GitHub's refusals waits before it is planned again (its held-th hold in a row; record
    never lets it pass the time its hold becomes a fault: held_since + HELD_FAULT_S)."""
    return min(HELD_BACKOFF[1], HELD_BACKOFF[0] * 2 ** (max(1, held) - 1))


TSV_KEYS = ('t', 'cls', 'source', 'commit', 'path', 'pr', 'leanfast', 'stock', 'reason', 'run')   # log.tsv, mismatch.tsv


def alert_key(key):
    """An alert item's key, hidden in its line (an HTML comment): the same item is said again only once its last
    comment is UNRESOLVED_RETRY_S old (alert)."""
    import hashlib
    return f" <!-- la-key:{hashlib.sha1(key.encode()).hexdigest()[:16]} -->"


def write_jsonl(path, rows):
    Path(path).write_text(''.join(json.dumps(r, sort_keys=True) + '\n' for r in rows), encoding='utf-8')


def read_text(path, default=''):
    try:
        return Path(path).read_text(encoding='utf-8')
    except OSError:
        return default


def mode_of(text):
    """.github/land-audit: its first word, on|shadow|off; anything else (or no file): off."""
    words = text.split()
    return words[0] if words and words[0] in ('on', 'shadow', 'off') else 'off'


def item_id(source, commit, path, pr):
    return f"{source}:{commit}:{path or ''}:{pr or ''}"


def commits(repo, cursor, main, limit=None):
    """main's first-parent commits after cursor, oldest first, the oldest `limit` (SCAN_MAX) of them: (sha, parents,
    committer email, time, message). (Not log --reverse --max-count: that keeps the newest and skips the oldest.)"""
    limit = limit or SCAN_MAX
    shas = git(repo, 'rev-list', '--first-parent', '--reverse', f'{cursor}..{main}').split()
    if not shas:
        return []
    end = shas[min(limit, len(shas)) - 1]
    raw = git(repo, 'log', '--first-parent', '--reverse', '--format=%H%x00%P%x00%ce%x00%ct%x00%B%x1e', f'{cursor}..{end}')
    out = []
    for rec in raw.split('\x1e'):
        rec = rec.lstrip('\n')
        if not rec:
            continue
        sha, parents, email, when, body = rec.split('\x00', 4)
        out.append((sha, parents.split(), email, int(when), body))
    return out


def census_remote(paths):
    """(pr, head) -> (time, env commit or '') of the remote accepts in census verdicts.jsonl files."""
    found = {}
    for path in ([paths] if isinstance(paths, (str, Path)) else paths):
        for row in jsonl(path):
            try:
                pr, head, t = int(row['pr']), str(row['head']), int(row.get('t', 0))
            except (KeyError, TypeError, ValueError):
                continue
            if row.get('checker') == 'remote' and row.get('verdict') == 'accepted' and OID.fullmatch(head) and pr > 0:
                env = row.get('env_commit') if isinstance(row.get('env_commit'), str) and OID.fullmatch(row['env_commit']) else ''
                old_t, old_env = found.get((pr, head), (0, ''))
                found[(pr, head)] = (max(t, old_t), old_env or env)
    return found


def carry(state, out):
    for name in CARRY:
        if (state / name).is_file():
            (out / name).write_bytes((state / name).read_bytes())


def is_ancestor(repo, a, b):
    return subprocess.run(['git', '-C', str(repo), 'merge-base', '--is-ancestor', a, b],
                          capture_output=True, timeout=300).returncode == 0


def plan(args):
    state, out = Path(args.state), Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    now = int(args.now or time.time())
    main = args.main
    if not OID.fullmatch(main):
        raise SystemExit('plan: main is not a commit id')
    start_at = args.start_at if args.start_at and OID.fullmatch(args.start_at) else ''
    if args.start_at and not start_at:
        raise SystemExit('plan: start_at is not a full commit id')
    carry(state, out)
    if (state / 'census-problem.txt').is_file():
        (out / 'census-problem.txt').write_bytes((state / 'census-problem.txt').read_bytes())

    fetch_problem = read_text(args.fetch_problem).strip() if args.fetch_problem else ''

    def fatal(text, lost=False):
        # (nothing guessed: the state as it was, no plan; the record job alerts and the run is red)
        if fetch_problem:
            text += f' (fetching main: {fetch_problem})'
        (out / 'FATAL').write_text(text + '\n')
        if lost:
            (out / 'LOST').write_text('1\n')
        for name in ('cursor', 'queue.jsonl', 'remote.jsonl', 'prs.jsonl'):
            if (state / name).exists():
                (out / name).write_bytes((state / name).read_bytes())
        write_jsonl(out / 'plan.jsonl', [])
        (out / 'shards.json').write_text('[]')
        (out / 'backlog').write_text('0\n')
        print(text)
        return 0

    notes = []
    if fetch_problem.startswith(FETCH_OVER):
        # (main read only in part: nothing scanned, the state kept, red and alerted; the next run fetches again)
        return fatal("main's commits could not be read in full: nothing scanned")
    cursor = read_text(state / 'cursor').strip()
    # (the queue files of a state that is there (--state-present) are read strictly: a damaged line or a missing
    # queue.jsonl is red, as a damaged cursor is, never a queue silently shorter. Resumed only from a start_at, whose
    # scan queues the landings again)
    # (every row of every state file checked against its schema: a row that is valid JSON but not a row of ours, {} or
    # a remote accept with no head, is damage as a broken line is: never a crash halfway, never dropped quietly)
    queue, bad_q = state_jsonl(state / 'queue.jsonl', args.state_present, queue_row_ok)
    remote, bad_r = state_jsonl(state / 'remote.jsonl', False, remote_row_ok)
    prs, bad_p = state_jsonl(state / 'prs.jsonl', False, prs_row_ok)
    bad_s = None
    if (state / 'stop-pending.json').exists() and not stop_pending_ok(read_text(state / 'stop-pending.json')):
        # (no stop is ever written from it (stop-text, stop: refused, the run red). Kept, red and alerted every run, until
        # an operator dispatches with reset_pending, which drops it (pending-dropped tells the record job), nothing
        # else changed; a start_at, forced or not, never drops it. Nothing is rebuilt: the MISMATCH it was about is in
        # mismatch.tsv, and the operator writes .github/land-audit-stop by hand first if a stop is still owed)
        if args.reset_pending:
            (out / 'stop-pending.json').unlink(missing_ok=True)
            (out / 'pending-dropped').write_text('1\n')
            notes.append('stop-pending.json was damaged (not a MISMATCH record): dropped (reset_pending); nothing '
                         'rebuilt: check mismatch.tsv on land-audit-state and write .github/land-audit-stop by hand if '
                         'a stop is owed')
        else:
            bad_s = ('stop-pending.json is not a MISMATCH record (no stop is written from it; check mismatch.tsv on '
                     'land-audit-state, write .github/land-audit-stop by hand if a stop is owed, then dispatch with '
                     'reset_pending)')
    # (the newer MISMATCHes waiting behind it, read as strictly: a damaged line is said, and dropped only by
    # reset_pending, the valid lines kept)
    more, bad_m = state_jsonl(state / PENDING_MORE, False, pending_row_ok)
    if bad_m:
        if args.reset_pending:
            write_jsonl(out / PENDING_MORE, more)
            (out / 'pending-dropped').write_text('1\n')
            notes.append(f'{bad_m}: the damaged lines dropped (reset_pending), the valid ones kept')
            bad_m = None
        else:
            bad_m += (' (no stop is written from them; check mismatch.tsv on land-audit-state, then dispatch with '
                      'reset_pending)')
    damaged = '; '.join(x for x in (bad_q, bad_r, bad_p, bad_s, bad_m) if x)
    # The last cursor known: the state's own; else the last good one of the state branch's recent history (the workflow
    # reads it: --last-cursor). A start_at newer than it would skip the landings between them: refused, unless forced.
    last = cursor if OID.fullmatch(cursor) else (args.last_cursor if OID.fullmatch(args.last_cursor or '') else '')

    def bad_start(start):
        if not is_ancestor(args.repo, start, main):
            return f'start_at {start} is not on main {main}'
        if last and not args.force_start_at and not is_ancestor(args.repo, start, last):
            return (f'start_at {start} is not an ancestor of the last known cursor {last}: the landings between them '
                    'would never be audited; give an older start_at (or force_start_at)')
        return None

    if damaged and not args.state_lost:
        if not start_at:
            return fatal(f'the state of land-audit-state is damaged ({damaged}): nothing scanned; '
                         + ('a start_at does not drop it, a dispatch with reset_pending does'
                            if damaged == '; '.join(x for x in (bad_s, bad_m) if x) else
                            'run the workflow with start_at (a main commit from before the last audited landing) to resume'))
        if (why := bad_start(start_at)):
            return fatal(f'the state of land-audit-state is damaged ({damaged}) and {why}: nothing scanned')
        notes.append(f'the state was damaged ({damaged}): resumed from start_at {start_at[:12]}')
        cursor = start_at
    elif args.state_lost:
        # (the state branch is gone while its birth tag is there: never a silent new start at main, which would skip
        # every landing since the lost cursor)
        if not start_at:
            return fatal(f'the state branch land-audit-state is lost (its tag {BORN_TAG} is there): nothing scanned; '
                         'run the workflow with start_at (a main commit from before the last audited landing) to resume', True)
        if (why := bad_start(start_at)):
            return fatal(f'the state branch land-audit-state is lost and {why}: nothing scanned', True)
        notes.append(f'state lost: resumed from start_at {start_at[:12]}')
        cursor = start_at
    elif not OID.fullmatch(cursor):
        if args.state_present:
            # (the branch is there, its cursor missing or damaged: nothing guessed, red until an operator gives start_at)
            if not start_at:
                return fatal('the state branch land-audit-state is there but its cursor is missing or not a commit: nothing '
                             'scanned; run the workflow with start_at (a main commit from before the last audited landing)')
            if (why := bad_start(start_at)):
                return fatal(f'the cursor of land-audit-state is missing or damaged and {why}: nothing scanned')
            notes.append(f'the cursor was missing or damaged: resumed from start_at {start_at[:12]}')
        else:
            # (a first run starts at start_at, never at main: the landings between the audit's own landing on main and
            # its first run would be skipped. The workflow gives the commit that added land-audit.yml when no start_at
            # is given (the commits API, path history), so a first run only needs an operator when that lookup fails)
            if not start_at:
                return fatal('a first run needs start_at (no land-audit-state yet): nothing scanned; run the workflow with '
                             'start_at (the main commit that added .github/workflows/land-audit.yml, or older)')
            if (why := bad_start(start_at)):
                return fatal(f'a first run, and {why}: nothing scanned')
            notes.append(f'first run: from {start_at[:12]}')
        cursor = start_at
    elif not is_ancestor(args.repo, cursor, main):
        if start_at and not (why := bad_start(start_at)):
            notes.append(f'the cursor {cursor[:12]} is not on main'
                         + (' (or not fetched: force_start_at looks only for start_at)' if args.force_start_at else '')
                         + f': resumed from start_at {start_at[:12]}')
            cursor = start_at
        else:
            return fatal(f'the cursor {cursor} is not on main {main} (rewritten, or not fetched deep enough)'
                         + (f', and {why}' if start_at else '') + ': nothing scanned; run the workflow with start_at to resume')
    elif start_at and start_at != cursor:
        notes.append(f'start_at {start_at[:12]} ignored: the cursor is {cursor[:12]}')
    if not is_ancestor(args.repo, cursor, main):
        return fatal(f'start_at {cursor} is not on main {main}: nothing scanned')
    known = {r['id'] for r in queue if 'id' in r}

    def enqueue(item):
        item['id'] = item_id(item['source'], item['commit'], item.get('path') if item['source'] == 'site' else None,
                             item.get('pr'))
        if item['id'] not in known:
            known.add(item['id'])
            item.update(tries=0, queued=now)
            queue.append(item)

    # remote accepts: the census's, added to those kept (72 hours)
    acc = {}
    for r in remote:
        if isinstance(r.get('pr'), int) and isinstance(r.get('head'), str):
            acc[(r['pr'], r['head'])] = (int(r.get('t', 0)), r.get('env') or '')
    for k, (t, env) in census_remote(args.census or []).items():
        old_t, old_env = acc.get(k, (0, ''))
        acc[k] = (max(t, old_t), old_env or env)
    heads = {}
    for pr, head in acc:
        heads.setdefault(pr, set()).add(head)

    def mains(pr, hs):
        # (the mains these accepted heads of pull request pr were checked on, each once, in the heads' order: a one-
        # parent landing names no head, so it may be any of its pull request's accepted heads; several different mains
        # go with the row (envs), and audit calls its rejection a MISMATCH only if it is rejected at every one of them)
        found = []
        for h in hs:
            e = acc.get((pr, h), (0, ''))[1]
            if e and e not in found:
                found.append(e)
        return found

    def with_mains(item, found):
        item['env'] = found[0] if found else ''
        if len(found) > 1:
            item['envs'] = found
        return item

    def from_heads(item):
        # (a row with no head (a one-parent landing): the mains of every accepted head of its pull request known now,
        # merged into those it has (their order kept: accepts expire after 72 hours, a main once known is never
        # lost); unknown_heads: those accepted heads whose main is not known (kept until it is, even once expired).
        # While it names one, which head landed and what the server saw are not known: audit never calls its
        # rejection a MISMATCH ("prereq-unknown"))
        hs = sorted(set(heads.get(item['pr'], ())) | set(item.get('unknown_heads', ())))
        old = item.get('envs') or ([item['env']] if item.get('env') else [])
        with_mains(item, old + [e for e in mains(item['pr'], hs) if e not in old])
        item['unknown_heads'] = [h for h in hs if not acc.get((item['pr'], h), (0, ''))[1]]
        return item
    scanned = commits(args.repo, cursor, main, args.scan_max)
    for sha, parents, email, when, body in scanned:
        subject, _, rest = body.partition('\n')
        if SITE_SUBJECT.fullmatch(subject) and email == BOT_EMAIL and len(parents) == 1:
            for line in rest.splitlines():
                m = MARK.fullmatch(line.strip())
                if m and SUB_RE.fullmatch(m.group(1)):
                    enqueue(dict(source='site', commit=sha, path=m.group(1), env=m.group(2) or '', landed=when))
            continue
        m = PR_SUBJECT.fullmatch(subject)
        if m and len(parents) in (1, 2):
            row = dict(pr=int(m.group(1)), head=parents[1] if len(parents) == 2 else '', commit=sha, t=when)
            # (the merger's own landing of a checking server's accept names it: tools/git_merge.sh, and the dedicated
            # writer, tools/writer_publish.py, both as the bot; the merge API's squash, tools/verdict_one.sh, has GitHub
            # as its committer: its line is believed for the file, never for the main it names, which a squash message
            # written by someone else could forge (the census's, a trusted batch-check run's, is taken instead). The
            # census below still covers the landings whose line is missing)
            if email == BOT_EMAIL or (email == WEBFLOW_EMAIL and len(parents) == 1):
                for line in rest.splitlines():
                    mk = MARK.fullmatch(line.strip())
                    if mk and SUB_RE.fullmatch(mk.group(1)):
                        env = mk.group(2) or ''
                        item = dict(source='batch-remote', commit=sha, path=None, named=mk.group(1), pr=row['pr'],
                                    head=row['head'], landed=when)
                        if email != BOT_EMAIL:
                            # (the merge API's squash: one parent, no head)
                            enqueue(from_heads(item))
                        else:
                            if not env:
                                # (a line with no main: the dedicated writer's, for a row whose verdict file was not on
                                # its runner (tools/writer_publish.py); the census's main for that head, when it has one)
                                env = acc.get((row['pr'], row['head']), (0, ''))[1] if row['head'] else ''
                            enqueue(with_mains(item, [env] * bool(env)))
                        row['queued'] = True
                        break
            prs.append(row)
    # every pull request landing kept matched against every remote accept kept: an accept learnt after its landing
    # was scanned still finds it (a two-parent landing: its head must be the accept's; a one-parent one: its number)
    for row in prs:
        hs = heads.get(row['pr'])
        if not hs or row.get('queued'):
            continue
        if row['head'] and row['head'] not in hs:
            continue
        # (a one-parent landing keeps no head: which accepted head landed is not known; later accepts still count)
        item = dict(source='batch-remote', commit=row['commit'], path=None, pr=row['pr'], head=row['head'],
                    landed=row['t'])
        enqueue(with_mains(item, mains(row['pr'], [row['head']])) if row['head'] else from_heads(item))
        row['queued'] = True
    # a [batch] file queued with no main named (its landing seen before the census that names the server's main: the
    # merge API's squash, a cold durable writer) gets that main once the census has it, as at its enqueue above (its
    # head's accept; no head: the pull request's accepted heads). One parked as prereq-unknown is planned again: checked
    # with its main known, a stock rejection is then a MISMATCH (the stop) or prereq-changed (record), as any other's.
    # Still unknown: parked as it was, never a stop. A row with no head (its mains from its pull request's accepted
    # heads, from_heads) still waiting for a check (not parked: not audited yet, in fault/timeout retry, or released
    # from prereq-unknown), or parked as prereq-unknown while a head's main was unknown, has its mains read again every
    # run from every accepted head known now (one learnt later is never ignored), and is planned again once every one
    # is known (an audited row has left the queue; one parked as prereq-changed is left as it is)
    known_env = 0
    for item in queue:
        if item['source'] != 'batch-remote':
            continue
        missing = not item.get('env') or bool(item.get('unknown_heads'))
        parked_unknown = item.get('parked') and item.get('unresolved') == 'prereq-unknown'
        if item.get('head'):
            if item.get('env'):
                continue
            with_mains(item, mains(item['pr'], [item['head']]))
        elif ('unknown_heads' in item or not item.get('env')) and (not item.get('parked')
                                                                     or (parked_unknown and missing)):
            from_heads(item)
        else:
            continue
        if missing and item.get('env') and not item.get('unknown_heads'):
            known_env += 1
            if parked_unknown:
                item.pop('parked')
                item.pop('not_before', None)
    if known_env:
        notes.append(f'{known_env} [batch] files queued with no main named: the census names it now (planned again '
                     'if parked as prereq-unknown)')
    cut = now - KEEP_S
    prs = [r for r in prs if r.get('t', 0) >= cut]
    remote = [dict(pr=pr, head=head, t=t, env=env) for (pr, head), (t, env) in sorted(acc.items()) if t >= cut]
    new_cursor = scanned[-1][0] if scanned else main
    # the plan: the oldest first, at most max_items, in shards of per_job; an unresolved file waits its turn (not_before).
    # A file held by GitHub's refusals (held) goes after every other one, so a landing GitHub will not serve never
    # comes first in its job again and again, hiding the files behind it (its job stops at the first refusal). It is
    # never starved by fresh work either: one place in HELD_SHARE (at least one) is kept for the held files due, the
    # longest held first (held_since), so each is tried again before its hold turns into a fault (record); a place
    # they leave goes to the others, and theirs to the held ones
    due = [r for r in queue if int(r.get('not_before', 0)) <= now and not r.get('parked')]
    cap = max(0, args.max_items)
    fresh = sorted((r for r in due if not r.get('held')), key=lambda r: (r.get('landed', 0), r['id']))
    held_due = sorted((r for r in due if r.get('held')),
                      key=lambda r: (int(r.get('held_since') or 0), r.get('landed', 0), r['id']))
    room = min(len(held_due), max(1, cap // HELD_SHARE)) if cap else 0
    todo = fresh[:cap - room]
    todo += held_due[:cap - len(todo)]
    per = max(1, args.per_job)
    shards = []
    for k, item in enumerate(todo):
        item = dict(item, shard=k // per)
        shards.append(item)
    if (state / 'census-seen.next.json').is_file():
        (out / 'census-seen.json').write_bytes((state / 'census-seen.next.json').read_bytes())
    write_jsonl(out / 'plan.jsonl', shards)
    (out / 'shards.json').write_text(json.dumps(sorted({r['shard'] for r in shards})))
    (out / 'cursor').write_text(new_cursor + '\n')
    write_jsonl(out / 'queue.jsonl', queue)
    write_jsonl(out / 'remote.jsonl', remote)
    write_jsonl(out / 'prs.jsonl', prs)
    unresolved = [r for r in queue if r.get('unresolved')]
    summary = (f'land audit plan: {len(scanned)} commits of main read ({cursor[:12]}..{new_cursor[:12]}), '
               f'{len(queue)} files queued ({len(unresolved)} unresolved), {len(todo)} planned in '
               f'{len({r["shard"] for r in shards})} jobs, {len(remote)} remote accepts and {len(prs)} pull request '
               'landings kept')
    for n in notes:
        print(n)
    print(summary)
    (out / 'summary.txt').write_text('\n'.join(notes + [summary]) + '\n')
    (out / 'backlog').write_text(str(max(0, len(due) - len(todo))) + '\n')
    return 0


# ---- audit (the Lean job) -------------------------------------------------------------------------------------------
def changed_paths(repo, commit):
    raw = git(repo, 'diff-tree', '--no-commit-id', '-r', '--no-renames', '--name-only', '-z', f'{commit}^1', commit)
    return [p for p in raw.split('\0') if p]


def classify(verdict, rc, lean_errors=None):
    """accepted | rejected (the stock check's own rejection: its verdict and its exit 1) | timeout | fault (anything
    else, an exit check.sh does not give with that verdict included: retried, never a trip). lean_errors: how many
    error messages Lean itself gave for the file in full (run_check's copy of `lake env lean --json`'s output, taken
    before check.sh keeps only the last 6,000 characters of its log), None when not known."""
    if not isinstance(verdict, dict):
        return 'timeout' if rc in (124, 137) else 'fault'
    v, reason = verdict.get('verdict'), str(verdict.get('reason') or '')
    if v == 'accepted':
        return 'accepted' if rc == 0 else 'fault'
    if v == 'rejected':
        if rc != 1:
            # (check.sh rejects with exit 1 only: 2 is its fault, 126/127 a checker that did not run, 124/137 our
            # own limit; a verdict file with any of those is not the stock check's word)
            return 'timeout' if rc in (124, 137) else 'fault'
        # (check.sh's "timeout: over 30 minutes" and a kill (OOM, a signal) are the runner's as much as the file's)
        if reason.startswith('timeout:') or re.match(r'does not compile \(exit [0-9]+: killed\)', reason):
            return 'timeout'
        # (tools/check.sh: Lean's own "the file has errors" is its exit 1, "does not compile". Any other exit of
        # `lake env lean` is named "does not compile (exit N)": 126/127 (lake or lean could not be run), 125 (timeout
        # itself failed), 2 and the rest (lake's own failures): the checker's, never the file's word. And an exit 1 with
        # no compiler error in its log (check.sh keeps its last 6,000 characters) is lake failing before Lean ran, or
        # one that never reached the file: the checker's too. A fault: tried again, alerted, never a trip)
        if re.match(r'does not compile \(exit [0-9]+\)', reason):
            return 'fault'
        # (the error line can be cut off a long log, the error early and thousands of other messages after it: Lean's
        # own messages, read in full by run_check, settle it then; none there either is the checker's fault)
        if (reason == 'does not compile' and isinstance(verdict.get('log'), str) and not ERROR_LINE.search(verdict['log'])
                and not lean_errors):
            return 'fault'
        return 'rejected'
    return 'fault'


def sandbox_command(args, ws, outdir, fw, path, shim=None, leanlog=None):
    """tools/check.sh of the landing commit in bubblewrap, as tools/batch_check.sh runs it: no network, a clean
    environment, the checkout read-only, the formal-conjectures project a private copy, the results directory the
    only writable path outside it (the auditor writes results.jsonl itself, outside the sandbox)."""
    fc, elan = args.oma_fc, args.elan_home
    cmd = [args.bwrap, '--unshare-all', '--die-with-parent', '--new-session', '--clearenv',
           '--ro-bind', '/usr', '/usr', '--symlink', 'usr/bin', '/bin', '--symlink', 'usr/sbin', '/sbin',
           '--symlink', 'usr/lib', '/lib', '--symlink', 'usr/lib64', '/lib64',
           '--ro-bind', '/etc', '/etc', '--proc', '/proc', '--dev', '/dev', '--tmpfs', '/tmp']
    env = ['--setenv', 'PATH', (f'{shim}:' if shim else '') + (f'{elan}/bin:' if elan else '') + '/usr/bin:/bin',
           '--setenv', 'HOME', '/tmp', '--setenv', 'LANG', 'C.UTF-8']
    if shim:
        # (run_check's lake wrapper, read-only; its copy of Lean's messages goes to the results directory)
        cmd += ['--ro-bind', str(shim), str(shim)]
        env += ['--setenv', 'LAND_AUDIT_LEAN_LOG', str(leanlog)]
    if elan:
        cmd += ['--ro-bind', elan, elan]
        env += ['--setenv', 'ELAN_HOME', elan]
    if fc:
        cmd += ['--bind', str(fw), fc]
        if os.path.isdir(f'{fc}/.lake/packages'):
            cmd += ['--ro-bind', f'{fc}/.lake/packages', f'{fc}/.lake/packages']
        check_sh = read_text(Path(ws) / 'tools/check.sh')
        if 'OMA_FC_TEMPLATE' in check_sh:
            cmd += ['--ro-bind', fc, '/work/fc-template']
            env += ['--setenv', 'OMA_FC_TEMPLATE', '/work/fc-template']
            if 'OMA_FC_SHARED_SOURCES' in check_sh:
                env += ['--setenv', 'OMA_FC_SHARED_SOURCES', '1']
                for name in sorted(os.listdir(fc)):
                    src = os.path.join(fc, name)
                    if os.path.isdir(src) and not os.path.islink(src) and name not in ('.lake', 'OMAReductions', 'OMAStatements'):
                        cmd += ['--ro-bind', src, f'{fc}/{name}']
        env += ['--setenv', 'OMA_FC', fc]
    cmd += ['--ro-bind', str(ws), str(ws), '--bind', str(outdir), str(outdir), '--chdir', str(ws)]
    return cmd + env + ['bash', 'tools/check.sh', path, str(Path(outdir) / 'verdict.json')]


def prepare_fc(args, ws, fw):
    """The private formal-conjectures project for one check (tools/batch_check.sh sandbox()): empty when the landing
    commit's check.sh copies the template itself (OMA_FC_TEMPLATE), else a copy of the project, its build included."""
    shutil.rmtree(fw, ignore_errors=True)
    os.makedirs(os.path.join(fw, '.lake', 'packages'))
    fc = args.oma_fc
    if not fc or 'OMA_FC_TEMPLATE' in read_text(Path(ws) / 'tools/check.sh'):
        return
    subprocess.run(['bash', '-c', '(cd "$1" && tar --exclude=./.lake -cf - .) | tar -xf - -C "$2" && '
                    'cp -a "$1/.lake/build" "$2/.lake/build"', '_', fc, str(fw)], check=True, timeout=1800)


def blobs_at(repo, commit, paths):
    """path -> blob id at commit for the paths there (absent paths left out); raises when the tree cannot be read."""
    if not paths:
        return {}
    raw = git(repo, '--literal-pathspecs', 'ls-tree', '-z', commit, '--', *paths)
    found = {}
    for rec in raw.split('\0'):
        if rec:
            meta, _, name = rec.partition('\t')
            found[name] = meta.split()[2]
    return found


def prereq_changed(ws, item, commit, path, wanted, end=None):
    """The prerequisites (statement, reductions, proposal) of path changed on main between the main the checking server
    checked it on (item env) and its landing commit: a list of them; [] none; None unknown (no env commit, or the
    landing commit's own; raises when it cannot be read: Transport when GitHub refused it (net), RuntimeError
    otherwise). A prerequisite the landing commit itself brings (a [site] claim's own statement, which the server
    checked with it) is not counted."""
    env = item.get('env') or ''
    if not OID.fullmatch(env) or env == commit:
        return None
    net_or_raise(['git', '-C', str(ws), 'fetch', '-q', '--no-tags', '--filter=blob:none', '--depth', '1', 'origin', env],
                 end or time.time() + 900)
    own = set(changed_paths(ws, commit)) if item['source'] == 'site' else set()
    at_env, at_landing = blobs_at(ws, env, wanted), blobs_at(ws, commit, wanted)
    return [p for p in wanted if p != path and p not in own and at_env.get(p) != at_landing.get(p)]


# The full record of Lean's messages for the checked file. check.sh keeps only the last 6,000 characters of its log in
# the verdict, so a compiler error early in a long log is cut off, and "does not compile" would then read as the
# checker's fault (classify). check.sh is left as it is: in the sandbox, `lake` on PATH is this wrapper first, which
# runs the real lake (the next one on PATH) unchanged, by exec, and for `lake env lean ...` only also copies what it
# prints (Lean's JSON messages, the stream check.sh reads) into the check's own results directory. Same command, same
# exit status, same signals (exec: the timeout still reaches lake itself), same bytes to check.sh. The whole stream is
# also scanned for an error as it passes (LEAN_SCAN, line by line, bounded memory): the copy keeps only its head and
# tail, so an error in the middle of a long stream is seen by the scan alone.
LAKE_SHIM = r"""#!/bin/bash
self=$(cd "$(dirname "$0")" && pwd); real=""
IFS=: read -ra dirs <<< "$PATH"
for d in "${dirs[@]}"; do
  [[ -n $d && $d != "$self" && -x $d/lake && ! -d $d/lake ]] && { real=$d/lake; break; }
done
[[ -n $real ]] || { echo "lake: command not found" >&2; exit 127; }
if [[ ${1:-} == env && ${2:-} == lean && -n ${LAND_AUDIT_LEAN_LOG:-} ]]; then
  # (the copy: its first LEAN_LOG_MAX bytes, then the last LEAN_TAIL_MAX bytes of the rest in <copy>.tail (tail keeps
  # a rolling buffer, so nothing more is held); every byte still read through, so check.sh gets them all. The scan of
  # the whole stream: <copy>.scan ("1" or "0"; it reads to the end, and a scan that fails drains the rest, so tee never
  # meets a closed pipe). Neither writes to its stdout but each keeps it open: check.sh's $(...) ends only once the
  # tail and the scan are written)
  exec "$real" "$@" > >(exec tee >(head -c @MAX@ >> "$LAND_AUDIT_LEAN_LOG"; exec tail -c @TAIL@ > "$LAND_AUDIT_LEAN_LOG.tail") \
    >(python3 -I "$self/lean-scan.py" "$LAND_AUDIT_LEAN_LOG.scan" || exec cat > /dev/null))
fi
exec "$real" "$@"
""".replace('@MAX@', str(LEAN_LOG_MAX)).replace('@TAIL@', str(LEAN_TAIL_MAX))

# The wrapper's scan of Lean's whole stream (lean-scan.py next to it): one line at a time, at most LEAN_LOG_MAX bytes of a
# line held. A longer line is read whole for a "severity": "error" key outside any string (Lean puts it at the end of a
# message), in bounded pieces: each time more than LEAN_LOG_MAX bytes are held they are searched, then all but the last
# OVER bytes dropped, so a key cut between two pieces is whole in the next. Writes "1" at the first error (then reads
# on to the end, discarding), "0" at the end.
LEAN_SCAN = r"""import json, re, sys
MAX = @MAX@
OVER = 1 << 16
KEY = re.compile(rb'[{,]\s*"severity"\s*:\s*"error"')
def error(raw, over):
    if b'"error"' not in raw:
        return False
    if over:
        return bool(KEY.search(raw))
    try:
        m = json.loads(raw)
    except ValueError:
        return False
    return isinstance(m, dict) and m.get('severity') == 'error'
inp, found, line, over, hit = sys.stdin.buffer, False, bytearray(), False, False
while True:
    chunk = inp.read1(1 << 20)
    if not chunk:
        break
    start = 0
    while not found:
        nl = chunk.find(b'\n', start)
        line += chunk[start:] if nl < 0 else chunk[start:nl]
        if len(line) > MAX:
            over = True
            hit = hit or bool(KEY.search(line))
            del line[:len(line) - OVER]
        if nl < 0:
            break
        if hit or error(bytes(line), over):
            found = True
            open(sys.argv[1], 'w').write('1\n')
        line.clear()
        over = hit = False
        start = nl + 1
if not found and line and (hit or error(bytes(line), over)):
    found = True
open(sys.argv[1], 'w').write('1\n' if found else '0\n')
""".replace('@MAX@', str(LEAN_LOG_MAX))


def lean_error_count(path, limit=LEAN_LOG_MAX, tail_limit=LEAN_TAIL_MAX):
    """Whether Lean gave an error message, in `lake env lean --json`'s output (one JSON object a line): 1 at the first
    error, 0 none, None: no copy. The wrapper's scan of the whole stream (<copy>.scan: "1") first. Then the copy's first
    `limit` bytes; when they are all there (the wrapper's cap reached) and hold no error, the last part of the stream
    too (<copy>.tail, at most `tail_limit` bytes; when it holds the whole rest, its first line is joined to the copy's
    last, cut line; otherwise it is read as it is, a cut line simply not parsing) before "no error" is said."""
    scanned = Path(str(path) + '.scan')
    try:
        if scanned.is_file() and not scanned.is_symlink() and scanned.read_bytes()[:8].strip() == b'1':
            return 1
    except OSError:
        pass

    def scan(f, limit, first=b''):
        seen, raw = 0, b''
        while seen < limit:
            raw = f.readline(limit - seen)
            if not raw:
                break
            seen += len(raw)
            line, first = first + raw, b''
            if b'"error"' not in line:
                continue
            try:
                m = json.loads(line)
            except ValueError:
                continue
            if isinstance(m, dict) and m.get('severity') == 'error':
                return 1, seen, raw
        return 0, seen, raw

    try:
        f = open(path, 'rb')
    except OSError:
        return None
    with f:
        found, seen, last = scan(f, limit)
    if found or seen < limit:
        return found
    tail = Path(str(path) + '.tail')
    if not tail.is_file() or tail.is_symlink():
        return 0
    cut = last if not last.endswith(b'\n') and tail.stat().st_size < tail_limit else b''
    with tail.open('rb') as f:
        return scan(f, tail_limit, cut)[0]


def run_check(args, ws, work, tag, path, deadline):
    """One stock check of path as the checkout stands: (exit status, the verdict file's object or None, the last 1,500
    characters of its output, the error messages Lean gave in full or None: lean_error_count). The output goes to a
    file of this process's, outside the sandbox."""
    outdir = work / f'out-{tag}'
    shutil.rmtree(outdir, ignore_errors=True)
    outdir.mkdir(parents=True)
    fw = work / 'fw'
    prepare_fc(args, ws, fw)
    shim = work / 'lake-shim'
    shim.mkdir(exist_ok=True)
    (shim / 'lake').write_text(LAKE_SHIM)
    os.chmod(shim / 'lake', 0o755)
    (shim / 'lean-scan.py').write_text(LEAN_SCAN)
    leanlog = outdir / 'lean.jsonl'
    limit = int(min(args.check_timeout, max(60, deadline - time.time())))
    logfile = work / f'check-{tag}.log'
    with logfile.open('wb') as lf:
        rc = subprocess.run(['timeout', '-k', '30', str(limit), *sandbox_command(args, ws, outdir, fw, path, shim, leanlog)],
                            cwd=ws, stdin=subprocess.DEVNULL, stdout=lf, stderr=subprocess.STDOUT).returncode
    try:
        with logfile.open('rb') as lf:
            lf.seek(max(0, logfile.stat().st_size - 1500))
            tail = lf.read().decode('utf-8', errors='replace')
    except OSError:
        tail = ''
    vfile = outdir / 'verdict.json'
    try:
        # (written in the sandbox: a regular file only, read with a bound)
        verdict = json.loads(vfile.read_bytes()[:1 << 20]) if vfile.is_file() and not vfile.is_symlink() else None
    except (OSError, ValueError):
        verdict = None
    errors = lean_error_count(leanlog) if leanlog.is_file() and not leanlog.is_symlink() else None
    return rc, verdict, tail, errors


def set_prereqs(ws, source, changed, written, end=None):
    """The changed prerequisites in the checkout as they are at source (absent there: removed). Their blobs may come on
    demand from the promisor remote (GitHub): the restore is a read of GitHub's, tried again while GitHub refuses it
    (net), within end (none: 15 minutes); still refused: Transport; any other failure: RuntimeError."""
    at = blobs_at(ws, source, changed)
    for p in changed:
        if p not in at:
            (ws / p).unlink(missing_ok=True)
    back = [p for p in changed if p in at]
    written += [p for p in back if not (ws / p).exists() and p not in written]
    if back:
        net_or_raise(['git', '--literal-pathspecs', '-C', str(ws), 'restore', '--ignore-skip-worktree-bits',
                      f'--source={source}', '--worktree', '--', *back], end or time.time() + 900, timeout=300)


def recheck_at(args, ws, work, tag, path, deadline, env, changed, written):
    """The check again with the changed prerequisites as they are at env, then put back as they are at the landing
    (HEAD, the landing commit checked out): (exit status, verdict, tail, class, put back: True or False). The check's
    word stands once it is given: a failure to put the prerequisites back afterwards is said (stderr) and returned
    (False), never turning a rejection (or an accept) into a fault; the caller puts them back before it checks at
    another main (audit: else a fault), and the next item checks out its own commit (checkout -f) and its own
    prerequisites anyway. A check that could not run raises its own error, never one of the putting back."""
    end = min(deadline, time.time() + 900)
    set_prereqs(ws, env, changed, written, end)
    try:
        rc, verdict, tail, lean_errors = run_check(args, ws, work, tag, path, deadline)
    except BaseException:
        try:
            set_prereqs(ws, 'HEAD', changed, written, min(deadline, time.time() + 900))
        except Exception as error:   # (the check's own error is the one raised)
            print(f'audit: the prerequisites could not be put back: {str(error)[:200]}', file=sys.stderr)
        raise
    put_back = True
    try:
        set_prereqs(ws, 'HEAD', changed, written, min(deadline, time.time() + 900))
    except PUT_BACK_ERRORS as error:
        put_back = False
        print(f'audit: the prerequisites could not be put back after the check ({str(error)[:200]}): its verdict '
              'stands', file=sys.stderr)
    return rc, verdict, tail, classify(verdict, rc, lean_errors), put_back


def audit(args):
    """Each planned item of this shard: main at its commit checked out (sparse: tools data statements reductions), the
    file and its lint prerequisites written from that commit, then that commit's tools/check.sh <file> in bubblewrap
    (sandbox_command). One line of results per item, written by this process (never by the sandbox) before the next
    item starts. The first stock rejection ends the job (the rest: not run, planned again): exit 3, so the matrix
    stops (fail-fast) and the record job writes the stop at once. GitHub's refusals (a 429, a 5xx, a dropped
    connection) on the git commands that read the landing are tried again after a pause (net); still refused: the item
    is "transport" (nothing known about the file: left for the next run with no try counted, and backed off, record).
    The later items of this job are then not tried while GitHub refuses: "unattempted" (no try, no hold counted: they
    are not the item that failed, so the next plan, which skips the backed-off one, tries them first), and so are those
    the job's time (args.deadline: from the job's start, its setup charged) does not reach. The job ends with 0 on
    them: it never stops the matrix. A refusal that is not the network's (an object the server will never give: "could
    not fetch ... from promisor remote" with no throttling status) is a fault. The check itself has no network
    (bubblewrap): its own failures are never transport."""
    ws = Path(args.ws)
    res = Path(args.results)
    pin = read_text(args.pin).strip() if args.pin else ''
    items = [r for r in jsonl(args.plan) if str(r.get('shard')) == str(args.shard)]
    deadline = time.time() + args.budget
    if args.deadline:
        deadline = min(deadline, args.deadline)
    tripped = False
    held = ''   # (GitHub refused this job's git reads: the rest left for the next run)
    work = Path(args.work)
    work.mkdir(parents=True, exist_ok=True)
    for n, item in enumerate(items):
        out = dict(id=item['id'], source=item['source'], commit=item['commit'], pr=item.get('pr'), path=item.get('path'))
        t0 = time.time()
        written = []   # (files this check wrote outside the sparse checkout: removed after it)
        try:
            if tripped:
                out.update(cls='notrun', reason='not checked: a stock rejection earlier in this job ended it')
                continue
            if held:
                out.update(cls='unattempted', reason=f'not tried: GitHub refused an earlier read of this job ({held})')
                continue
            if time.time() + 60 > deadline:
                out.update(cls='unattempted', reason='not tried: no time left in this job')
                continue
            commit = item['commit']
            if not OID.fullmatch(commit):
                out.update(cls='skip', reason='not a commit id')
                continue
            # (each read from GitHub: tried again after a pause while it fails from the network, 15 minutes at most)
            end = min(deadline - 60, time.time() + 900)
            rc, _, err = net(['git', '-C', str(ws), 'fetch', '-q', '--no-tags', '--filter=blob:none', '--depth', '2',
                              'origin', commit], end)
            if rc is None or (rc and TRANSIENT.search(err)):
                raise Transport(f'the landing commit could not be fetched: {err.strip()[-200:]}')
            if rc:
                out.update(cls='fault', reason='the landing commit could not be fetched')
                continue
            paths = [p for p in changed_paths(ws, commit) if SUB_RE.fullmatch(p)]
            path = item.get('path')
            if item['source'] == 'batch-remote':
                if len(paths) != 1:
                    out.update(cls='skip', reason=f'the landing changes {len(paths)} Lean files, not one')
                    continue
                path = paths[0]
            elif path not in paths:
                # (a marker naming a file its commit did not change: not believed, nothing to audit)
                out.update(cls='skip', reason='the commit does not change the file it names')
                continue
            out['path'] = path
            # (the blobs of a partial clone come on demand from the promisor remote: GitHub, maybe refusing)
            net_or_raise(['git', '-C', str(ws), 'checkout', '-q', '-f', '--detach', commit], end)
            if pin:
                want = json.loads(net_or_raise(['git', '-C', str(ws), 'show', f'{commit}:data/catalog.json'],
                                               end, timeout=300))['meta']['upstreamCommit']
                if want != pin:
                    out.update(cls='fault', reason=f'formal-conjectures pin {want[:12]} at the commit, {pin[:12]} here')
                    continue
            target = ws / path
            target.parent.mkdir(parents=True, exist_ok=True)
            if not target.exists():
                written.append(path)
            target.write_bytes(net_or_raise(['git', '-C', str(ws), 'cat-file', 'blob', f'{commit}:{path}'], end,
                                            timeout=300, binary=True))
            pre = subprocess.run([sys.executable, '-I', 'tools/proof_checkout.py', '--prerequisites', path], cwd=ws,
                                 capture_output=True, text=True, timeout=60)
            if pre.returncode:
                # (a lookup that failed is no "no prerequisites": the check would reject for a missing statement)
                out.update(cls='fault', reason=f'the prerequisites could not be listed: {pre.stderr.strip()[-200:]}')
                continue
            wanted = [p for p in pre.stdout.split('\n') if p]
            if wanted:
                listed = git(ws, '--literal-pathspecs', 'ls-tree', '-z', '--name-only', commit, '--', *wanted)
                present = [p for p in listed.split('\0') if p]
                written += [p for p in present if not (ws / p).exists()]
                if present:
                    net_or_raise(['git', '--literal-pathspecs', '-C', str(ws), 'restore', '--ignore-skip-worktree-bits',
                                  f'--source={commit}', '--worktree', '--', *present], end, timeout=300)
            rc, verdict, tail, lean_errors = run_check(args, ws, work, n, path, deadline)
            cls = classify(verdict, rc, lean_errors)
            out.update(rc=rc, verdict=verdict.get('verdict') if isinstance(verdict, dict) else None,
                       reason=str(verdict.get('reason') or '')[:300] if isinstance(verdict, dict) else 'no verdict')
            if cls != 'accepted':
                out['tail'] = tail   # (what the check printed: said with the alert of a fault or a timeout)
            if cls == 'rejected' and item['source'] == 'batch-remote' and (not OID.fullmatch(item.get('env') or '')
                                                                          or item.get('unknown_heads')):
                # (a [batch] landing that names no main for the server's check: the dedicated writer's row whose verdict
                # file was not on its runner, a census accept with no env_commit; or a one-parent landing one of whose
                # pull request's accepted heads has no main known (that head may be the one that landed). What the
                # server saw is not known, so its rejection is never a stop: "prereq-unknown", unresolved and alerted,
                # for an operator. A [site] line always names its main (tools/site_batch.sh writes none without one))
                cls = 'prereq-unknown'
                out['reason'] = (f"rejected at the landing's prerequisites, no main named for the server's check"
                                 + (f" of {len(item['unknown_heads'])} of its pull request's accepted heads"
                                    if item.get('unknown_heads') and item.get('env') else '') + f": {out['reason']}")
            elif cls == 'rejected':
                # (a one-parent landing whose pull request's accepted heads name different mains (envs): which head
                # landed is not known, so it is a MISMATCH only if rejected at every one of those mains; accepted at
                # one: what the server saw is not known ("prereq-unknown": unresolved, alerted, never a stop))
                envs, first = item.get('envs') or [item['env']], out['reason']
                left = []   # (prerequisites a check at an earlier main left as they were there: not put back)
                for k, env in enumerate(envs):
                    if left:
                        # (each main is checked with the landing's prerequisites but for those it changed: one left from
                        # the main before would mix two mains (X of one, Y of another) and could hide a MISMATCH. Put
                        # back now, all of them; still not: no word at this main, a fault)
                        try:
                            set_prereqs(ws, 'HEAD', left, written, min(deadline - 60, time.time() + 900))
                            left = []
                        except PUT_BACK_ERRORS as error:
                            cls = 'fault'
                            out.update(reason=f"the prerequisites checked at {envs[k - 1][:12]} could not be put back "
                                              f"before the check at {env[:12]} ({str(error)[:200]}): {first}")
                            break
                    # (a fresh window for this read: the check before it may have taken most of the first)
                    changed = prereq_changed(ws, dict(item, env=env), commit, path, wanted,
                                             min(deadline - 60, time.time() + 900))
                    if not changed:
                        continue
                    # (rejected at the landing's own prerequisites, as it is on main; the server saw others: checked
                    # again at those it saw (item env). Rejected there too: a MISMATCH all the same. Accepted there: a
                    # prerequisite changed between its check and the landing ("prereq-changed": unresolved, alerted))
                    rc2, verdict2, tail2, cls2, put_back = recheck_at(args, ws, work, f'{n}-env' + (str(k) if k else ''),
                                                                      path, deadline, env, changed, written)
                    if not put_back:
                        left = list(changed)
                    what = f"at the checking server's prerequisites ({env[:12]}; changed: {', '.join(changed)[:200]})"
                    if cls2 == 'rejected':
                        out['reason'] = f"rejected at the landing's prerequisites and {what}: {first}"
                    elif cls2 == 'accepted':
                        cls = 'prereq-changed' if len(envs) == 1 else 'prereq-unknown'
                        out['reason'] = (f"rejected at the landing's prerequisites, accepted {what}"
                                         + (f' (one of the {len(envs)} mains its pull request\'s accepted heads name: '
                                            'which landed is not known)' if len(envs) > 1 else '') + f': {first}')
                        break
                    else:
                        cls = cls2
                        out.update(rc=rc2, tail=tail2, reason=f"rejected at the landing's prerequisites; {cls2} {what}: "
                                   + (str(verdict2.get('reason') or '')[:200] if isinstance(verdict2, dict) else 'no verdict'))
                        break
            out['cls'] = cls
            if cls == 'rejected':
                tripped = True
        except Transport as error:
            # (nothing known about the file: left for the next run (record: no try counted), and the rest of this job
            # with it, not tried while GitHub refuses)
            held = str(error)[:200]
            out.update(cls='transport', reason=f'GitHub refused a read of the landing (left for the next run): {held}')
        except (subprocess.SubprocessError, OSError, ValueError, KeyError, RuntimeError) as error:
            if isinstance(error, RuntimeError) and TRANSIENT.search(str(error)):
                # (a git read elsewhere (a blob on demand from the promisor remote) refused by GitHub's throttling: as
                # above. "from promisor remote" alone is no throttling: a fault)
                held = str(error)[:200]
                out.update(cls='transport', reason=f'GitHub refused a read of the landing (left for the next run): {held}')
            else:
                out.update(cls='fault', reason=f'the audit could not run: {str(error)[:200]}')
        finally:
            # (the file and its prerequisites written for this check: gone before the next commit is checked out)
            for p in written:
                if SUB_RE.fullmatch(p) or p.startswith('content/proposals/'):
                    (ws / p).unlink(missing_ok=True)
            shutil.rmtree(work / 'fw', ignore_errors=True)
            out['seconds'] = round(time.time() - t0, 1)
            with res.open('a', encoding='utf-8') as f:
                f.write(json.dumps(out, sort_keys=True) + '\n')
            print(f"{out.get('path') or item['id']}: {out.get('cls')} {out.get('reason', '')}", flush=True)
    return 3 if tripped else 0


# ---- record (no Lean) -----------------------------------------------------------------------------------------------
RESULTS_NAME = re.compile(r'results-([0-9]{1,4})\.jsonl')


def read_results(files, planned):
    """id -> result, from the audit jobs' results-<shard>.jsonl files only: a line is believed only in its own shard's
    file and for an item planned in that shard; an item with more than one line (or lines in two files) is a fault."""
    results, seen = {}, {}
    for f in files:
        m = RESULTS_NAME.fullmatch(Path(f).name)
        if not m:
            print(f'record: {f} ignored (not results-<shard>.jsonl)', file=sys.stderr)
            continue
        shard = str(int(m.group(1)))
        for r in jsonl(f):
            rid = r.get('id')
            if rid not in planned or str(planned[rid].get('shard')) != shard:
                print(f'record: a line of {Path(f).name} ignored (not an item of shard {shard})', file=sys.stderr)
                continue
            seen[rid] = seen.get(rid, 0) + 1
            results[rid] = r
    for rid, n in seen.items():
        if n > 1:
            results[rid] = dict(cls='fault', reason=f'{n} result lines for one file (only one is written)')
    return results


def record(args):
    """The plan's state (args.state, as plan wrote it) updated with the results; out: the new state, mismatch.json for
    the first MISMATCH of this run (none: no file), stop-pending.json (mode on: a MISMATCH whose stop is not on main
    yet, kept from run to run until it is), alerts.md (what must be said this run), report.md for the run's summary."""
    state, out = Path(args.state), Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    now = int(args.now or time.time())
    # (read loosely: a FATAL plan carries a damaged state as it was, which record keeps as it is (the state is not
    # saved then); a row with no id is kept, never a crash)
    queue = jsonl(state / 'queue.jsonl')
    planned = {r['id']: r for r in jsonl(args.plan) if isinstance(r.get('id'), str)}
    results = read_results(args.results, planned)
    tripped = any(r.get('cls') == 'rejected' for r in results.values())
    log, mismatches, unresolved, alerts, keep, checked, held, unattempted = [], [], [], [], [], [], [], []
    setup_held, setup_fault = [], []

    def row_of(item, cls, reason, r=None):
        r = r or {}
        return dict(t=now, cls=cls, source=item['source'], commit=item['commit'],
                    path=r.get('path') or item.get('path') or item.get('named') or '', pr=item.get('pr'),
                    leanfast='accepted', stock=r.get('verdict') or '', reason=reason, run=args.run_url,
                    tail=str(r.get('tail') or '')[-1500:])

    def unresolve_held(item, row):
        # (left by GitHub's refusals since HELD_UNRESOLVED_S: on the unresolved list, alerted, checked again every
        # UNRESOLVED_RETRY_S; never dropped, never a stop)
        row['cls'] = 'unresolved-transport'
        item.update(unresolved='transport', not_before=now + UNRESOLVED_RETRY_S)
        item.pop('held', None)
        item.pop('held_since', None)
        unresolved.append(row)
        alerts.append(row)
    for item in queue:
        if item.get('id') not in planned:
            keep.append(item)
            continue
        r = results.get(item['id'])
        if r is None:
            # (a job cancelled because another found a MISMATCH (fail-fast) costs its files no try)
            r = dict(cls='notrun', reason='not checked: the run stopped at a MISMATCH') if tripped else \
                dict(cls='fault', reason='no result (the audit job failed or was cancelled)')
        cls = r.get('cls')
        row = row_of(item, cls, r.get('reason', ''), r)
        if cls == 'notrun':
            keep.append(item)
            continue
        if cls == 'setup':
            # (its job's setup (main's checkout, formal-conjectures) failed: nothing is known about the file, nothing
            # counted for it. A refusal that passes (TRANSIENT: a 429, a 5xx, a timeout): left for the next run, red once
            # GitHub has refused the setup for SETUP_HELD_S (setup-held.json); any other failure (a pin GitHub will
            # never serve, a checkout that cannot work): red at once (SETUP-FAULT), never a quiet run)
            keep.append(item)
            row['err'] = ' '.join(str(r.get('err') or '').split())[-300:]
            if TRANSIENT.search(str(r.get('err') or '')):
                row['cls'] = 'setup-held'
                setup_held.append(row)
            else:
                row['cls'] = 'setup-fault'
                setup_fault.append(row)
            log.append(row)
            continue
        if cls == 'unattempted':
            # (not tried at all: behind a read GitHub refused in its job, or past the job's time (a setup that failed:
            # "setup", above). Nothing is known about it, nothing is counted (no try, no hold): kept as it was, due
            # again at once; said once in 6 h (its key))
            keep.append(item)
            unattempted.append(row)
            log.append(row)
            continue
        from_held = cls == 'transport'
        if cls == 'transport':
            # (GitHub refused the audit's git reads of this very item (a 429, a dropped connection): nothing is known
            # about the file; kept for the next run, no try counted, and backed off (not_before: held_backoff) so the
            # items behind it are tried first next run, never hidden behind it. Bounded by the wall clock, from the
            # first refusal of the streak (held_since, kept in the queue row): held since HELD_FAULT_S, a fault (a try;
            # the next one, unresolved); since HELD_UNRESOLVED_S, unresolved. A landing that can never be read ends on
            # the unresolved list within hours, never days)
            since = int(item.get('held_since') or now)
            item['held_since'] = since
            item['held'] = item.get('held', 0) + 1
            if now - since >= HELD_UNRESOLVED_S:
                row['reason'] = f"left by GitHub's refusals for {(now - since) // 60} min: {row['reason']}"
                unresolve_held(item, row)
                keep.append(item)
                log.append(row)
                continue
            if now - since < HELD_FAULT_S:
                row['cls'] = 'held-transport'
                item['not_before'] = min(now + held_backoff(item['held']), since + HELD_FAULT_S)
                keep.append(item)
                held.append(row)
                log.append(row)
                continue
            # (not counted towards ALL-FAULT: GitHub's throttling, not the audit's environment. Still held (planned
            # after the others, held_since kept): the bound to unresolved runs on)
            cls = 'fault'
            row.update(cls='fault', reason=f"left by GitHub's refusals for {(now - since) // 60} min: {row['reason']}")
            item.pop('not_before', None)
        else:
            item.pop('held', None)
            item.pop('held_since', None)
        if cls == 'accepted':
            row['cls'] = 'ok' if not item.get('unresolved') else 'ok-resolved'
        elif cls == 'rejected':
            row['cls'] = 'MISMATCH'
            mismatches.append(row)
        elif cls == 'skip':
            pass
        elif cls in ('prereq-changed', 'prereq-unknown'):
            # (rejected at the landing's prerequisites, accepted at those the checking server checked it with (or no
            # main named for its check: what the server saw is not known): kept on the unresolved list for an
            # operator, alerted, never planned again and never a stop)
            row['cls'] = f'unresolved-{cls}'
            item.update(unresolved=cls, parked=True)
            keep.append(item)
            unresolved.append(row)
            alerts.append(row)
        else:
            if cls == 'fault' and not from_held:
                checked.append(row)
            item['tries'] = item.get('tries', 0) + 1
            if item['tries'] < TRIES:
                row['cls'] = f'retry-{cls}'
                keep.append(item)
                if cls == 'fault':
                    alerts.append(row)
            else:
                # (kept, on the unresolved list, and checked again every UNRESOLVED_RETRY_S until the stock check
                # gives its word: never dropped; a timeout never trips; said every time)
                row['cls'] = f'unresolved-{cls}'
                item.update(unresolved=cls, not_before=now + UNRESOLVED_RETRY_S)
                item.pop('held', None)
                item.pop('held_since', None)
                keep.append(item)
                unresolved.append(row)
                alerts.append(row)
        if cls in ('accepted', 'rejected', 'timeout', 'prereq-changed', 'prereq-unknown'):
            checked.append(row)
        log.append(row)
    # (a held file not tried this run (not planned, or behind another's refusal) still ends on the unresolved list once
    # held for HELD_UNRESOLVED_S: the bound is the wall clock's, not the planner's)
    for item in keep:
        since = item.get('held_since')
        if _int(since, 1) and not item.get('unresolved') and now - since >= HELD_UNRESOLVED_S:
            row = row_of(item, 'transport', f"left by GitHub's refusals for {(now - since) // 60} min, not read since")
            unresolve_held(item, row)
            log.append(row)
    for name in ('cursor', 'remote.jsonl', 'prs.jsonl'):
        if (state / name).exists():
            (out / name).write_bytes((state / name).read_bytes())
    carry(state, out)
    # (the pending stop, tried first by the workflow (before this step, whatever the rest of the state is): done, it
    # leaves the state; its record (stop-done.json, with the stop's commit) is kept. A newer MISMATCH never waits in
    # place of an older one, nor is lost behind it: each is queued (stop-pending-more.jsonl) and becomes the pending
    # stop in its turn (settle_stops), mode on)
    settle_stops(out, [read_text(f) for f in args.stop_done],
                 [json.dumps(m, sort_keys=True) for m in mismatches] if args.mode == 'on' else [])
    write_jsonl(out / 'queue.jsonl', keep)
    write_jsonl(out / 'unresolved.jsonl', [r for r in keep if r.get('unresolved')])
    old_log = read_text(state / 'log.tsv')
    old_mm = read_text(state / 'mismatch.tsv')

    def tsv(r):
        return '\t'.join(str(r.get(k) if r.get(k) is not None else '').replace('\t', ' ').replace('\n', ' ')
                         for k in TSV_KEYS) + '\n'
    (out / 'log.tsv').write_text(old_log + ''.join(tsv(r) for r in log), encoding='utf-8')
    (out / 'mismatch.tsv').write_text(old_mm + ''.join(tsv(r) for r in mismatches), encoding='utf-8')
    if mismatches:
        (out / 'mismatch.json').write_text(json.dumps(mismatches[0], sort_keys=True) + '\n')
    al = []
    for r in alerts:
        what = {'unresolved-timeout': 'stock check.sh timed out again',
                'unresolved-fault': 'the stock check could not give its word again (a fault)',
                'retry-fault': 'the stock check could not give its word (a fault; tried again next run)',
                'unresolved-prereq-changed': 'rejected at its landing\'s prerequisites, accepted at those the checking '
                                             'server checked it with (a prerequisite changed since)',
                'unresolved-prereq-unknown': 'rejected by the stock check, but its landing names no main for the '
                                             'server\'s check, or several and accepted at one (what the server saw is '
                                             'not known: prereq-unknown)',
                'unresolved-transport': 'GitHub refused the audit\'s reads of its landing for too long (no word from '
                                        'the stock check)'}[r['cls']]
        after = ('Kept on the unresolved list for an operator; not a stop.'
                 if r['cls'] in ('unresolved-prereq-changed', 'unresolved-prereq-unknown') else
                 'Not a stop; tried again next run.' if r['cls'] == 'retry-fault' else
                 f'Not a stop; kept on the unresolved list and checked again in {UNRESOLVED_RETRY_S // 3600} h.')
        tail = ' '.join(r.get('tail', '').split())[-300:]
        al.append(f"- {what} on `{r['path']}` at {r['commit']} ({r['source']}{', #' + str(r['pr']) if r['pr'] else ''}), "
                  f"which leanfast accepted: {r['reason'][:200]}{' (output: ' + tail + ')' if tail else ''}. {after}"
                  + alert_key(f"{r['cls']}:{r['source']}:{r['commit']}:{r['path']}"))
    if held:
        # (said once in 6 h at most (its key): GitHub's throttling passes on its own; the files wait, none dropped)
        al.append(f"- **{len(held)} file{'s' if len(held) > 1 else ''} left for the next run**: GitHub refused the "
                  f"audit's git reads (throttling: a 429, or a dropped connection), e.g. {held[0]['reason'][:200]}. No try "
                  'counted; backed off, checked when GitHub answers again.' + alert_key('held-transport'))
    if unattempted:
        al.append(f"- **{len(unattempted)} file{'s' if len(unattempted) > 1 else ''} not tried this run** (nothing "
                  f"counted, planned again next run), e.g. {unattempted[0]['reason'][:200]}." + alert_key('unattempted'))
    # (the audit jobs' setup: refused for good, red at once; refused by GitHub's throttling, red once it has lasted
    # SETUP_HELD_S, the first refusal of the streak kept in the state (setup-held.json); a run whose every job was set up
    # ends the streak)
    try:
        since = json.loads(read_text(state / 'setup-held.json') or '{}').get('since')
    except (ValueError, AttributeError):
        since = None
    since = since if _int(since, 1) else now
    if setup_held:
        (out / 'setup-held.json').write_text(json.dumps(dict(since=since)) + '\n')
    elif planned and any(r.get('cls') != 'setup' for r in results.values()):
        (out / 'setup-held.json').unlink(missing_ok=True)
    if setup_fault:
        (out / 'SETUP-FAULT').write_text(f'{len(setup_fault)}\n')
        e = setup_fault[0]['err']
        al.insert(0, f"- **the audit job's setup failed for good** ({len(setup_fault)} file"
                     f"{'s' if len(setup_fault) > 1 else ''} not tried, nothing counted): not a refusal that passes, "
                     f"e.g. {setup_fault[0]['reason'][:200]}{' (' + e + ')' if e else ''}. Nothing is being audited until "
                     'it is fixed; the run is red.' + alert_key('setup-fault'))
    elif setup_held and now - since >= SETUP_HELD_S:
        (out / 'SETUP-FAULT').write_text(f'{len(setup_held)}\n')
        al.insert(0, f"- **GitHub has refused the audit job's setup for {(now - since) // 60} min** ({len(setup_held)} "
                     f"file{'s' if len(setup_held) > 1 else ''} not tried this run), e.g. {setup_held[0]['reason'][:200]}. "
                     'Nothing is being audited; the run is red.' + alert_key('setup-held-long'))
    elif setup_held:
        al.append(f"- **{len(setup_held)} file{'s' if len(setup_held) > 1 else ''} not tried this run**: GitHub refused "
                  f"the audit job's setup (since {(now - since) // 60} min; red after {SETUP_HELD_S // 60}), e.g. "
                  f"{setup_held[0]['reason'][:200]}." + alert_key('setup-held'))
    # (every file this run checked faulted: the sandbox or the environment is broken, not the files: red, alerted)
    all_fault = bool(checked) and all(r['cls'] in ('retry-fault', 'unresolved-fault') for r in checked)
    if all_fault:
        (out / 'ALL-FAULT').write_text(f'{len(checked)}\n')
        al.insert(0, f'- **every file this run checked ({len(checked)}) faulted**: the audit environment (bubblewrap, '
                     'the toolchain, the cache) is likely broken; nothing is being audited. The run is red.'
                     + alert_key('all-fault'))
    problem = read_text(state / 'census-problem.txt').strip()
    if problem:
        al.append('- **the census of the batch checker could not be read in full** ([batch] remote accepts it holds '
                  'are not matched yet; the run is red): ' + ' '.join(problem.split())[:600] + alert_key('census-problem'))
    if al:
        (out / 'alerts.md').write_text('**Land audit: needs attention**\n\n' + '\n'.join(al) + '\n')
    counts = {}
    for r in log:
        counts[r['cls']] = counts.get(r['cls'], 0) + 1
    lines = ['## Land audit', '', 'Results: ' + (', '.join(f'{k} {v}' for k, v in sorted(counts.items())) or 'none'),
             f'Queued after this run: {len(keep)} ({sum(1 for r in keep if r.get("unresolved"))} unresolved)']
    for r in mismatches:
        lines.append(f"- **MISMATCH** `{r['path']}` at {r['commit']} ({r['source']}{', #' + str(r['pr']) if r['pr'] else ''}): "
                     f"leanfast accepted, stock check.sh {r['stock'] or 'rejected'}: {r['reason'][:200]}")
    for r in unresolved:
        lines.append(f"- {r['cls']} `{r['path']}` at {r['commit']}: {r['reason'][:200]}")
    for r in log:
        if r['cls'] == 'prereq-changed':
            lines.append(f"- prereq changed (no stop) `{r['path']}` at {r['commit']}: {r['reason'][:200]}")
    (out / 'report.md').write_text('\n'.join(lines) + '\n')
    print('\n'.join(lines))
    return 0


def stop_text(row, run_url):
    """The stop's text, for a valid MISMATCH record (stop-text refuses a damaged one: no stop from it)."""
    row = row if isinstance(row, dict) else {}
    g = lambda k: str(row.get(k) or '?').split()[0] if str(row.get(k) or '').split() else '?'
    return (f"stop {int(time.time())} {g('commit')} {g('path')} {g('source')}\n"
            "\n"
            "Land audit stop (tools/land_audit.py, .github/workflows/land-audit.yml). While this file is on main, nothing\n"
            "lands on the checking server's word: tools/site_batch.sh runs as SITE_REMOTE_ACCEPT=check (a runner with no\n"
            "Lean claims nothing) and tools/batch_check.sh as BATCH_REMOTE=0.\n"
            f"The file {g('path')} landed at {g('commit')} ({g('source')}): leanfast accepted it, the stock\n"
            f"tools/check.sh {row.get('stock') or 'rejected'} it: {str(row.get('reason') or '')[:300]}\n"
            f"Audit run: {run_url}\n"
            "Clearing it is a manual step (an operator removes this file on main once the cause is understood).\n")


RACE = re.compile(r'fetch first|non-fast-forward|failed to update ref|cannot lock|incorrect old value')
# (a failure that may pass: the network's, GitHub's (a 5xx; a 429 or "rate-limited": its throttling), never the file's.
# A status is believed only as a status (after "HTTP", "error", "status" or "code"), never as a bare number in a path or
# a count. "could not fetch ... from promisor remote" alone is not one: git says it for an object the server will never
# give (a permanent refusal: a fault) as well as for a throttled read, which carries its own status or text)
TRANSIENT = re.compile(r'(?:\bHTTP(?:/[0-9.]+)?|\berror:?|\bstatus(?: code)?:?|\bcode:?)\s*(?:429|5[0-9][0-9])\b|'
                       r'RPC failed|unexpected disconnect|early EOF|remote end hung up|Could not resolve|'
                       r'timed out|Connection (?:reset|refused|timed out)|Internal Server Error|Service Unavailable|'
                       r'Bad Gateway|Gateway Time-?out|try again|temporarily|rate.?limit|too many requests|'
                       r'Failed to connect', re.I)
# (a wait the server asks for: an HTTP Retry-After header (GIT_CURL_VERBOSE, gh) or its words)
RETRY_AFTER = re.compile(r'retry-after:\s*([0-9]{1,5})\b|(?:try again|retry) (?:in|after) ([0-9]{1,5}) ?s(?:ec(?:ond)?s?)?\b',
                         re.I)


def backoff(attempt, err=''):
    """Seconds before try attempt+1: 30, 60, 120, 240, 300, 300, ... (four 429s in a row span 3.5 minutes, not 70 s),
    or longer when the server says how long to wait (Retry-After, at most 15 minutes). LAND_AUDIT_STOP_SLEEP scales
    them (0 in tests)."""
    scale = float(os.environ.get('LAND_AUDIT_STOP_SLEEP', '1'))
    pause = min(300, 30 * 2 ** (attempt - 1))
    m = RETRY_AFTER.search(err or '')
    if m:
        pause = max(pause, min(900, int(m.group(1) or m.group(2))))
    return pause * scale


class Transport(Exception):
    """A git command that talks to GitHub failed from the network (TRANSIENT: a 429, a 5xx, a dropped connection, a
    timeout) every time it was tried: nothing is known about the file (audit: "transport", left for the next run)."""


# (a failure to put prerequisites back: recheck_at, audit)
PUT_BACK_ERRORS = (subprocess.SubprocessError, OSError, RuntimeError, ValueError, Transport)


def net(cmd, end, tries=6, timeout=600, binary=False):
    """cmd (a git command that talks to GitHub) run; one that fails from the network (TRANSIENT) is tried again after
    a growing pause (backoff), `tries` times in all at most and never past `end` (a time.time()). (rc, stdout,
    stderr): rc None when the time ran out first, 124 a timeout, else git's own (0: done)."""
    attempt, err = 0, ''
    empty = b'' if binary else ''
    while True:
        left = end - time.time()
        if left <= 0:
            return None, empty, err or 'no time left'
        try:
            r = subprocess.run(cmd, capture_output=True, timeout=max(1, min(timeout, left)))
            rc, out, err = r.returncode, r.stdout, r.stderr.decode('utf-8', errors='replace')
        except subprocess.TimeoutExpired:
            if time.time() >= end - 1:
                return None, empty, f'timed out ({int(left)} s left)'
            rc, out, err = 124, b'', f'timed out after {int(min(timeout, left))} s'
        if rc == 0:
            return 0, out if binary else out.decode('utf-8', errors='replace'), err
        what = ' '.join(c for c in cmd if not c.startswith(('/', 'file:', 'http')))[:120]
        print(f'{what}: {err.strip()[-300:]}', file=sys.stderr)
        attempt += 1
        if attempt >= tries or not TRANSIENT.search(err):
            return rc, empty, err
        pause = backoff(attempt, err)
        if time.time() + pause >= end:
            return None, empty, err
        time.sleep(pause)


def net_or_raise(cmd, end, tries=6, timeout=600, binary=False):
    """net, its stdout; a failure from the network still: Transport; any other failure: RuntimeError (a fault)."""
    rc, out, err = net(cmd, end, tries, timeout, binary)
    if rc == 0:
        return out
    what = next((c for c in cmd[1:] if not c.startswith(('-', '/'))), '')
    if rc is None or TRANSIENT.search(err):
        raise Transport(f'git {what}: {err.strip()[-200:]}')
    raise RuntimeError(f'git {what}: {err.strip()[-300:]}')


def job_deadline(name='LAND_AUDIT_DEADLINE'):
    """The job's deadline from the environment (the workflow's LAND_AUDIT_DEADLINE, a time.time()): 0 none."""
    v = os.environ.get(name, '').strip()
    return int(v) if v.isdigit() else 0


def remote_refs(args):
    """The ids of args.refs (exact names) on the remote args.url, as "<id>\t<ref>" lines in args.out (a ref not there:
    no line): read_refs, within args.budget seconds and never past args.deadline (the job's: LAND_AUDIT_DEADLINE).
    0: listed (a ref missing is said by its absence); 1: not read by any (the caller says so: nothing is taken as
    absent)."""
    end = min(time.time() + args.budget, args.deadline or math.inf)
    rows = read_refs(args.repo, args.url, args.refs, args.must, end, args.gh_repo, args.gh, args.timeout, args.tries)
    if rows is None:
        return 1
    Path(args.out).write_text(''.join(r + '\n' for r in rows))
    return 0


def read_refs(repo, url, refs, must, end, gh_repo='', gh='gh', timeout=150, tries=3):
    """The ids of refs (exact names) on the remote url: "<id>\t<ref>" lines (a ref not there: no line), or None when no
    way could read them before end (a time.time()). Read by the REST API first (gh_repo: not git's endpoints, which
    GitHub throttles first), then by git ls-remote with protocol v0 (its plain advertisement is fast on this
    repository's ~367k refs, where v2's ref filter is slow), then v2; a round that fails is tried again after a pause,
    `tries` rounds at most. A listing without a ref of `must` (one that is always there: main) is not believed (a REST
    answer that lists nothing is never "the state branch is gone"): the next way is asked."""
    with deadline_scope(end):
        return _read_refs(repo, url, refs, must, end, gh_repo, gh, timeout, tries)


def _read_refs(repo, url, refs, must, end, gh_repo, gh, timeout, tries):
    refs = [r for r in refs if r.startswith('refs/')]

    def by_rest():
        rows = []
        for ref in refs:
            left = end - time.time()
            if left <= 0:
                return None
            try:
                r = subprocess.run([gh, 'api', '--paginate', f'repos/{gh_repo}/git/matching-refs/{ref[5:]}',
                                    '--jq', '.[] | [.ref, .object.sha] | @tsv'], capture_output=True, text=True,
                                   timeout=max(1, min(60, left)))
            except (subprocess.TimeoutExpired, OSError) as e:
                print(f'refs: the REST API: {e}', file=sys.stderr)
                return None
            if r.returncode:
                print(f'refs: the REST API: {r.stderr.strip()[-200:]}', file=sys.stderr)
                return None
            for line in r.stdout.splitlines():
                name, _, oid = line.partition('\t')
                if name == ref and OID.fullmatch(oid):
                    rows.append(f'{oid}\t{ref}')
        return rows

    def by_git(version):
        rc, out, _ = net(['git', '-C', str(repo), '-c', f'protocol.version={version}', 'ls-remote', url, *refs],
                         end, tries=1, timeout=timeout)
        if rc != 0:
            return None
        rows = []
        for line in out.splitlines():
            oid, _, name = line.partition('\t')
            if name in refs and OID.fullmatch(oid):
                rows.append(f'{oid}\t{name}')
        return rows

    ways = ([('the REST API', by_rest)] if gh_repo else []) + [
        ('git ls-remote (protocol v0)', lambda: by_git(0)), ('git ls-remote (protocol v2)', lambda: by_git(2))]
    attempt = 0
    while time.time() < end:
        for name, way in ways:
            if time.time() >= end:
                break
            rows = way()
            if rows is not None and not all(any(r.endswith('\t' + m) for r in rows) for m in must):
                print(f"refs: {name}: {', '.join(must)} not listed: not believed", file=sys.stderr)
                rows = None
            if rows is not None:
                print(f'refs: {len(rows)}/{len(refs)} read ({name})')
                return rows
        attempt += 1
        if attempt >= tries:
            break
        pause = backoff(attempt)
        if time.time() + pause >= end:
            break
        time.sleep(pause)
    print(f"refs: {' '.join(refs)} could not be read", file=sys.stderr)
    return None


def fetch_oid(args):
    """One commit fetched by its id (no ref lookup: with protocol v2 git lists no ref for an id), args.depth deep,
    tried again after a pause when it fails from the network, within args.budget seconds; then args.to set to it.
    0: fetched; 1: not."""
    if not OID.fullmatch(args.oid or ''):
        print('fetch-oid: not a commit id', file=sys.stderr)
        return 1
    cmd = ['git', '-C', args.repo, 'fetch', '-q', '--no-tags', *(['--depth', str(args.depth)] if args.depth else []),
           *([f'--filter={args.filter}'] if args.filter else []), args.url, args.oid]
    # (within args.budget, and never past the job's deadline: args.deadline, LAND_AUDIT_DEADLINE)
    end = min(time.time() + args.budget, args.deadline or math.inf)
    rc, _, err = net(cmd, end, args.tries, args.timeout)
    if rc != 0:
        print(f"fetch-oid: {args.oid} not fetched: {err.strip()[-300:]}", file=sys.stderr)
        return 1
    if args.to:
        try:
            with deadline_scope(end):
                git(args.repo, 'update-ref', args.to, args.oid)
        except (RuntimeError, subprocess.SubprocessError) as error:
            print(f'fetch-oid: {args.to} not set: {str(error)[-200:]}', file=sys.stderr)
            return 1
    return 0


def stop_key(text):
    """The MISMATCH a stop text is about: '<commit> <path>' from its first line, or None."""
    words = text.split('\n', 1)[0].split()
    if len(words) >= 4 and words[0] == 'stop' and OID.fullmatch(words[2]) and words[3] != '?':
        return f'{words[2]} {words[3]}'
    return None


def left_s(end, cap):
    """A subprocess's timeout: cap seconds, or what is left before end (a time.time(); None: no end) or before the
    deadline in force (deadline_scope), at least 1."""
    end = min(end or math.inf, _DEADLINE[0])
    return max(1, min(cap, end - time.time())) if end < math.inf else cap


def main_history(repo, src, t, filt, end=None):
    """main's history from src (a remote) into refs/land-audit/history of repo, from a week before t (a time;
    none: 2001) on (--shallow-since; failing that, all of it), with filt ('--filter=tree:0': commits only): the ref, or
    None when it could not be fetched before end (a time.time(); none: the deadline in force, deadline_scope). Every
    command within end: each fetch tried again while GitHub refuses it (net), a local one past it: None."""
    with deadline_scope(end):
        fin = _DEADLINE[0]
        since = max(int(t) - 7 * 86400 if type(t) is int else 0, 1000000000)
        stamp = time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime(since))
        ref = 'refs/land-audit/history'
        tries = [['--shallow-since', stamp]]
        try:
            shallow = git(repo, 'rev-parse', '--is-shallow-repository', check=False).strip() == 'true'
        except subprocess.SubprocessError:
            return None
        tries.append(['--unshallow'] if shallow else [])
        for extra in tries:
            if time.time() >= fin:
                return None
            rc, _, _ = net(['git', '-C', str(repo), 'fetch', '-q', '--no-tags', filt, *extra, src,
                            f'+refs/heads/main:{ref}'], fin, tries=3, timeout=600)
            if rc == 0:
                return ref
            if rc is None:
                return None
        return None


def stop_in_history(repo, key, pending, end=None):
    """A stop for this MISMATCH already written on main, whether or not it is still there (an operator may have
    removed it since: never added again): its commit, '' none, None when main's history could not be read. Only a
    commit of main's first-parent line since a week before the MISMATCH, authored and committed by the audit's bot
    (BOT_EMAIL), whose message has the line "Land-audit-stop: <key>" exactly, and which itself added
    .github/land-audit-stop (its diff with its first parent) counts: a pull request's commit, a squash written by
    someone else, a line that only starts so, or a commit that does not add the stop never makes a MISMATCH look
    handled. No key (no MISMATCH named): none. Every command within end (a time.time(); deadline_scope)."""
    with deadline_scope(end):
        return _stop_in_history(repo, key, pending, end)


def _stop_in_history(repo, key, pending, end):
    if not key:
        return ''
    t = pending.get('t') if isinstance(pending, dict) else None
    ref = main_history(repo, 'origin', t, '--filter=tree:0', end)
    if ref is None:
        return None
    trailer = f'Land-audit-stop: {key}'
    try:
        raw = git(repo, 'log', '--first-parent', '--format=%H%x00%ae%x00%ce%x00%B%x1e', '--fixed-strings',
                  f'--grep={trailer}', ref)
        for rec in raw.split('\x1e'):
            rec = rec.lstrip('\n')
            if not rec:
                continue
            sha, author, committer, body = rec.split('\x00', 3)
            if author != BOT_EMAIL or committer != BOT_EMAIL or trailer not in body.split('\n'):
                continue
            # (a candidate whose diff cannot be read (its trees not fetched) is unknown, never "not a stop": None, so
            # nothing is written and the stop stays pending (an operator's removal is never undone on a failed read))
            diff = ('diff-tree', '--no-commit-id', '-r', '--no-renames', '--name-status', f'{sha}^1', sha, '--', STOP_FILE)
            try:
                added = git(repo, *diff)
            except RuntimeError:
                # (its first parent not fetched: the oldest commit of the history read, a shallow boundary. One commit
                # deeper, once, and read again; still unreadable: unknown, as before)
                net(['git', '-C', str(repo), 'fetch', '-q', '--no-tags', '--filter=tree:0', '--deepen=1', 'origin',
                     f'+refs/heads/main:{ref}'], _DEADLINE[0], tries=3, timeout=600)
                added = git(repo, *diff)
            if added.split() == ['A', STOP_FILE]:
                return sha
    except (RuntimeError, ValueError, subprocess.SubprocessError):
        return None
    return ''


def isolated_stop_history(repo, main, key, pending, end=None):
    """Retry an unreadable history in a fresh bare store, without other shallow refs.

    Keep the same remote, first-parent scan and stop identity checks. An isolated
    answer is usable only for the exact tip being evaluated. Never push from it.
    """
    import tempfile
    try:
        url = git(repo, 'remote', 'get-url', 'origin').strip()
        if not (re.fullmatch(r'https://github[.]com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+', url)
                or re.fullmatch(r'file:///[^\r\n]+', url)):
            return None
        with tempfile.TemporaryDirectory(prefix='land-history-') as scratch:
            git(scratch, 'init', '-q', '--bare')
            git(scratch, 'remote', 'add', 'origin', url)
            result = stop_in_history(scratch, key, pending, end)
            if result is not None and git(scratch, 'rev-parse', '--verify',
                                          'refs/land-audit/history').strip() == main:
                return result
    except (OSError, RuntimeError, ValueError, subprocess.SubprocessError):
        pass
    return None


def stop(args):
    """One commit on main adding .github/land-audit-stop (the text from args.text), on main as fetched now, pushed
    without force. A race (main moved) is tried again at once on the new main; a failure that may pass (a fetch or a
    push that failed or timed out, a 5xx, a dropped connection) after a growing pause; args.tries tries in all.
    Already on main: nothing done. The switch (.github/land-audit) read on that main right before: not "on", nothing
    written (5). Written on main before (stop_in_history: the bot's own commit on main's first-parent line that added
    it, with its trailer "Land-audit-stop: <commit> <path>") and no longer there: an operator removed it; never added
    again (work/stop-earlier). The commit about to be pushed is recorded in args.pending first (stop_commit). The
    push's credentials come from git's configuration (the environment), never from an argument. 0: on main (or written
    before); 3: refused for good (a protected branch, a rule, the token: the caller may try another token); 5: the
    switch is not on (kept pending, not written); 1: not written this run (the caller keeps it pending and the run is
    red). The caller (tools/land_audit_stop.sh) never runs it for a pending record that is not valid.
    args.deadline (LAND_AUDIT_DEADLINE: one time for every stop of the job, so the job's last steps, the state saved,
    always have theirs): no try, no pause and no git command runs past it, the local ones included (deadline_scope: a
    command still running then is stopped, and the try fails); reached: 1 (kept pending; work/out-of-time)."""
    end = args.deadline if args.deadline and args.deadline > 0 else None
    with deadline_scope(end):
        return _stop(args, end)


def _stop(args, end):
    repo = args.repo
    fin = end or math.inf

    def out_of_time(pause=0):
        if end and time.time() + pause >= end - 5:
            print('stop: the job\'s time for the stop is spent: not written (kept pending)', file=sys.stderr)
            Path(args.work, 'out-of-time').write_text('1\n')
            return True
        return False
    text = Path(args.text).read_bytes()
    key = stop_key(text.decode('utf-8', errors='replace'))
    try:
        pending = json.loads(read_text(args.pending)) if args.pending else {}
    except ValueError:
        pending = {}
    pending = pending if isinstance(pending, dict) else {}
    if (args.pending and not stop_pending_ok(read_text(args.pending))) or not key:
        # (a damaged record names no MISMATCH: never a stop from it; red until an operator repairs the state)
        print('stop: the pending record is not a valid MISMATCH record: no stop written from it', file=sys.stderr)
        return 4
    for attempt in range(1, args.tries + 1):
        if out_of_time():
            return 1
        try:
            rc = _stop_try(args, repo, end, fin, attempt, key, pending, text, out_of_time)
        except (subprocess.SubprocessError, RuntimeError, OSError) as error:
            # (a git command that failed or ran out of the job's time: this try failed; the next one after a pause, if
            # there is time for it)
            print(f'stop: try {attempt} failed: {str(error)[-200:]}', file=sys.stderr)
            rc = 'again'
        if isinstance(rc, int):
            return rc
        if rc == 'race':
            time.sleep(min(5, attempt) * float(os.environ.get('LAND_AUDIT_STOP_SLEEP', '1')))
            continue
        err = rc[len('again'):] if rc.startswith('again') else ''
        if out_of_time(backoff(attempt, err)):
            return 1
        time.sleep(backoff(attempt, err))
    return 1


def _stop_try(args, repo, end, fin, attempt, key, pending, text, out_of_time):
    """One try of stop: an exit status (int), 'race' (main moved: again at once) or 'again<stderr>' (again after a
    pause)."""
    blob = git(repo, 'hash-object', '-w', '--stdin', data=text).strip()
    rc, _, err = net(['git', '-C', repo, 'fetch', '-q', '--no-tags', '--filter=blob:none', '--depth', '1', 'origin',
                      '+refs/heads/main:refs/land-audit/main'], fin, tries=1, timeout=300)
    if rc != 0:
        print(f'stop: main could not be fetched (try {attempt}): {err.strip()[-200:]}', file=sys.stderr)
        return 'again' + err
    main = git(repo, 'rev-parse', 'refs/land-audit/main').strip()
    if git(repo, 'ls-tree', main, '--', STOP_FILE).strip():
        print(f'stop: already on main ({main[:12]})')
        return 0
    # (the switch as it is on main now, right before the stop is written: only "on" writes it)
    try:
        word = mode_of(git(repo, 'cat-file', 'blob', f'{main}:{SWITCH_FILE}')) \
            if git(repo, 'ls-tree', main, '--', SWITCH_FILE).strip() else 'off'
    except (RuntimeError, subprocess.SubprocessError):
        print(f'stop: the switch on main could not be read (try {attempt})', file=sys.stderr)
        return 'again'
    if word != 'on':
        print(f'stop: the switch on main ({main[:12]}) is {word}, not on: not written (kept pending)')
        return 5
    earlier = stop_in_history(repo, key, pending, end)
    if earlier is None and attempt == 1 and not out_of_time():
        # One independent read. A second failure keeps the stop pending.
        earlier = isolated_stop_history(repo, main, key, pending, end)
    if earlier is None:
        # (unknown whether this stop was written and removed since: not written; still unknown at the last try,
        # exit 1: kept pending, tried again next run, the run red and alerted (work/history-unread))
        print(f"stop: main's history could not be read (try {attempt})", file=sys.stderr)
        Path(args.work, 'history-unread').write_text(f'{attempt}\n')
        return 'again'
    if earlier:
        print(f'stop: written on main before ({earlier}) and removed since (by an operator): not added again')
        Path(args.work, 'stop-commit').write_text(earlier + '\n')
        Path(args.work, 'stop-earlier').write_text(earlier + '\n')
        if args.pending:
            Path(args.pending).write_text(json.dumps(dict(pending, stop_commit=earlier), sort_keys=True) + '\n')
        return 0
    index = Path(args.work) / f'stop-index.{attempt}'
    env = dict(os.environ, GIT_INDEX_FILE=str(index))
    # (local, but within the job's time all the same: left_s, the deadline in force)
    for cmd in (['read-tree', main], ['update-index', '--add', '--cacheinfo', f'100644,{blob},{STOP_FILE}']):
        subprocess.run(['git', '-C', repo, *cmd], env=env, check=True, capture_output=True, timeout=left_s(end, 300))
    tree = subprocess.run(['git', '-C', repo, 'write-tree'], env=env, check=True, capture_output=True,
                          timeout=left_s(end, 300)).stdout.decode().strip()
    ident = dict(os.environ, GIT_AUTHOR_NAME='github-actions[bot]', GIT_AUTHOR_EMAIL=BOT_EMAIL,
                 GIT_COMMITTER_NAME='github-actions[bot]', GIT_COMMITTER_EMAIL=BOT_EMAIL)
    commit = subprocess.run(['git', '-C', repo, 'commit-tree', tree, '-p', main, '-m',
                             'Land audit stop: leanfast accepted a file the stock check.sh rejected\n\n'
                             'See .github/land-audit-stop.' + (f'\n\nLand-audit-stop: {key}' if key else '')],
                            env=ident, check=True, capture_output=True, timeout=left_s(end, 300)).stdout.decode().strip()
    if args.pending:
        Path(args.pending).write_text(json.dumps(dict(pending, stop_commit=commit), sort_keys=True) + '\n')
    if out_of_time():
        return 1
    rc, _, err = net(['git', '-C', repo, 'push', '-q', 'origin', f'{commit}:refs/heads/main'], fin, tries=1, timeout=300)
    if rc == 0:
        print(f'stop: written on main ({commit})')
        Path(args.work, 'stop-commit').write_text(commit + '\n')
        return 0
    if rc is None:
        # (the job's time ran out during the push: whether it landed is read next run (already on main))
        print('stop: the job\'s time for the stop is spent: not written (kept pending)', file=sys.stderr)
        Path(args.work, 'out-of-time').write_text('1\n')
        return 1
    print(f'stop: push refused (try {attempt}): {err.strip()[-200:]}', file=sys.stderr)
    if RACE.search(err):
        return 'race'
    if rc == 124 or TRANSIENT.search(err):
        return 'again' + err
    return 3   # (not a race, nothing that may pass: the caller may try another token)


def save_state(args):
    """The files of args.dir as the tree of a new commit on the branch args.branch (its parent: the branch's tip as
    read now; none: the first), pushed without force; then the birth tag (BORN_TAG) when it is not there yet, so a
    branch lost later is told from a first run. The tip is read once (read_refs: no ref filter) and fetched by id;
    every read and the push tried again while GitHub refuses them (net), args.tries times at most, and nothing runs
    past args.deadline (the job's: LAND_AUDIT_JOB_END; the local commands included, deadline_scope): the job ends with
    the state saved or said unsaved, never killed halfway. 0: saved; 1: not (the next run starts from the old state)."""
    end = args.deadline if args.deadline and args.deadline > 0 else None
    with deadline_scope(end):
        try:
            return _save_state(args, min(end or math.inf, time.time() + args.budget))
        except (subprocess.SubprocessError, RuntimeError, OSError) as error:
            print(f'state: not saved: {str(error)[-200:]}', file=sys.stderr)
            return 1


def _save_state(args, end):
    repo = args.repo
    branch = f'refs/heads/{args.branch}'
    rows = read_refs(repo, 'origin', ['refs/heads/main', branch, BORN_TAG], ['refs/heads/main'], end,
                     timeout=150, tries=args.tries)
    if rows is None:
        print('state: the state branch could not be read: not saved', file=sys.stderr)
        return 1
    ids = {ref: oid for oid, _, ref in (r.partition('\t') for r in rows)}
    parent = []
    if ids.get(branch):
        rc, _, err = net(['git', '-C', repo, 'fetch', '-q', '--no-tags', '--depth', '1', 'origin', ids[branch]], end,
                         args.tries, 300)
        if rc != 0:
            print(f'state: the state branch could not be fetched: not saved ({err.strip()[-200:]})', file=sys.stderr)
            return 1
        parent = ['-p', ids[branch]]
    entries = []
    for name in sorted(os.listdir(args.dir)):
        path = Path(args.dir, name)
        if path.is_file() and re.fullmatch(r'[A-Za-z0-9_.-]+', name) and name not in ('FATAL', 'LOST'):
            blob = git(repo, 'hash-object', '-w', '--', str(path)).strip()
            entries.append(f'100644 blob {blob}\t{name}\n')
    tree = git(repo, 'mktree', data=''.join(entries).encode()).strip()
    ident = dict(os.environ, GIT_AUTHOR_NAME='github-actions[bot]', GIT_AUTHOR_EMAIL=BOT_EMAIL,
                 GIT_COMMITTER_NAME='github-actions[bot]', GIT_COMMITTER_EMAIL=BOT_EMAIL)
    commit = subprocess.run(['git', '-C', repo, 'commit-tree', tree, *parent, '-m', args.message], env=ident,
                            check=True, capture_output=True, timeout=left_s(end, 120)).stdout.decode().strip()
    # (tried again while GitHub refuses it (a 5xx, a timeout): a push that landed but was not answered is "up to date"
    # the next time; a race (the branch moved) is never forced: not saved)
    rc, _, err = net(['git', '-C', repo, 'push', '-q', 'origin', f'{commit}:{branch}'], end, args.tries, 300)
    if rc != 0:
        print(f"state: push refused{' (no time left)' if rc is None else ''}: {err.strip()[-200:]}", file=sys.stderr)
        return 1
    print(f'state: saved ({commit[:12]})')
    if BORN_TAG not in ids:
        rc, _, _ = net(['git', '-C', repo, 'push', '-q', 'origin', f'{commit}:{BORN_TAG}'], end, args.tries, 300)
        print('state: birth tag ' + ('pushed' if rc == 0 else 'not pushed (tried again next run)'))
    return 0


# ---- the census (plan) ----------------------------------------------------------------------------------------------
def census_fetch(args):
    """The batch checker's census artifacts (bcensus) not read yet, oldest first, at most args.max a run (the rest: the
    next run), each one only from a run of .github/workflows/batch-check.yml on main of this repository started by a
    schedule, a dispatch or a push (as tools/batch_verdicts.sh): every artifact's run is checked before it is read, a
    first run included (which reads them all, in turns of args.max). Their verdicts.jsonl go to args.out/census-<id>.jsonl;
    the ids read (and those found untrusted) are kept in state/census-seen.json for 8 days. A listing, a run read or a
    download that fails is tried again (args.tries times, with pauses); still failing, the artifact stays unread (tried
    again next run, never passed over) and state/census-problem.txt says so: the run is red and alerted (record). An
    artifact that expires before it could be read is said the same way, once."""
    state, out = Path(args.state), Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    now = int(args.now or time.time())
    problems = []
    try:
        seen = json.loads(read_text(state / 'census-seen.json', '{}'))
        assert isinstance(seen, dict)
    except (ValueError, AssertionError):
        seen = {}
    gh = args.gh.split()
    pause = float(os.environ.get('LAND_AUDIT_CENSUS_SLEEP', '1'))

    def call(cmd, timeout, text=True):
        r = None
        for k in range(max(1, args.tries)):
            try:
                r = subprocess.run([*gh, *cmd], capture_output=True, text=text, timeout=timeout)
            except subprocess.TimeoutExpired:
                r = None
            if r is not None and r.returncode == 0:
                return r
            if k + 1 < args.tries:
                time.sleep(min(60, 5 * 2 ** k) * pause)
        return r

    def finish(read=0, left=0):
        kept = {k: v for k, v in seen.items() if isinstance(v, dict) and int(v.get('t', 0)) >= now - 8 * 86400}
        # (taken by plan into the new state only when it read these files: a FATAL plan keeps the old one)
        (state / 'census-seen.next.json').write_text(json.dumps(kept, sort_keys=True) + '\n')
        if problems:
            (state / 'census-problem.txt').write_text('\n'.join(problems) + '\n')
            for p in problems:
                print(f'::error title=Land audit census::{p}')
        print(f'census: {read} artifacts read, {left} left for the next run')
        return 0

    jq = ('.artifacts[] | select(.expired | not) | [.id, .created_at, .workflow_run.id, .workflow_run.head_branch] | @tsv')
    r = call(['api', '--paginate', f'repos/{args.repo_name}/actions/artifacts?name=bcensus&per_page=100', '--jq', jq], 300)
    if r is None or r.returncode:
        problems.append(f'the census artifacts could not be listed ({args.tries} tries): none read this run')
        return finish()
    arts = []
    for line in r.stdout.splitlines():
        f = line.split('\t')
        if len(f) == 4 and f[0].isdigit() and f[2].isdigit():
            arts.append((f[1], int(f[0]), int(f[2]), f[3]))
    arts.sort()
    listed = {str(a[1]) for a in arts}
    for key in [k for k in seen if k.startswith('fail-')]:
        if key[5:] not in listed:
            problems.append(f'census {key[5:]} expired before it could be read ({seen[key].get("n")} runs failed): the '
                            '[batch] remote accepts it held may never be matched to their landings')
            seen[f'lost-{key[5:]}'] = dict(t=now)
            seen.pop(key)
    todo = [a for a in arts if str(a[1]) not in seen]
    trusted = {}
    read = 0
    for created, aid, rid, branch in todo[:max(0, args.max)]:
        if branch != 'main':
            seen[str(aid)] = dict(t=now, skip='not main')
            continue
        if rid not in trusted:
            q = call(['api', f'repos/{args.repo_name}/actions/runs/{rid}', '--jq',
                      'select(.path == ".github/workflows/batch-check.yml" and .head_branch == "main" and '
                      '(.event == "schedule" or .event == "workflow_dispatch" or .event == "push") and '
                      f'.repository.full_name == "{args.repo_name}" and '
                      '.repository.full_name == .head_repository.full_name) | .id'], 120)
            if q is None or q.returncode:
                problems.append(f'census {aid}: its run {rid} could not be read ({args.tries} tries): not read, tried again next run')
                continue
            trusted[rid] = q.stdout.strip() == str(rid)
        if not trusted[rid]:
            seen[str(aid)] = dict(t=now, skip='untrusted run')
            print(f'census {aid}: not from a trusted batch-check run on main: ignored')
            continue
        data, error = None, 'download failed'
        z = call(['api', f'repos/{args.repo_name}/actions/artifacts/{aid}/zip'], 300, text=False)
        if z is not None and z.returncode == 0:
            try:
                with zipfile.ZipFile(io.BytesIO(z.stdout)) as zf:
                    data = zf.read('verdicts.jsonl')
            except (ValueError, KeyError, zipfile.BadZipFile) as e:
                error = str(e)
        if data is None:
            fails = int(seen.get(f'fail-{aid}', {}).get('n', 0)) + 1
            seen[f'fail-{aid}'] = dict(t=now, n=fails)
            problems.append(f'census {aid} could not be read ({error}; {args.tries} tries, {fails} runs): tried again next run')
            continue
        (out / f'census-{aid}.jsonl').write_bytes(data)
        seen[str(aid)] = dict(t=now)
        seen.pop(f'fail-{aid}', None)
        read += 1
    return finish(read, len([a for a in arts if str(a[1]) not in seen]))


# ---- main's commits (plan) ------------------------------------------------------------------------------------------
def repair_shallow(repo, path, before):
    """The shallow boundaries of repo (path: its shallow file) after a fetch that cut history short: the boundaries
    before it (before) and after it, together, less each one whose parents are all here (its history is read): no
    commit read before is cut off, nothing fetched since is hidden. Read from the object store itself (never fetched)."""
    union = set(before) | set(read_text(path).split())
    listing = git(repo, 'cat-file', '--batch-all-objects', '--batch-check=%(objectname) %(objecttype)')
    present = {ln.split()[0] for ln in listing.splitlines() if ln.endswith(' commit')}
    keep = []
    for c in sorted(union):
        if c not in present:
            continue
        parents = [ln[7:].strip() for ln in git(repo, 'cat-file', 'commit', c).split('\n\n', 1)[0].splitlines()
                   if ln.startswith('parent ')]
        if parents and any(p not in present for p in parents):
            keep.append(c)
    Path(path).write_text(''.join(c + '\n' for c in keep))


def fetch_main(args):
    """main's commits (no trees, no blobs: --filter=tree:0) into args.repo, deep enough to reach every commit of
    args.want (the cursor, the last cursor, start_at): first args.depth, then deepened (each step four times the last)
    until they are all there or main's whole history is, within args.budget seconds in all. Completeness is main's own:
    the wanted commits looked for in main's history only, and "whole" only when no shallow boundary is a commit of main
    (another ref of the repository, the state branch fetched shallow, never counts). One still missing then is not on
    main; the budget spent first: main's history could not be read in full. Either is said in args.problem (plan names
    it with its FATAL: nothing skipped). 0: fetched (complete, or the problem said); 1: a fetch failed (the run is red).
    args.force_start_at (a forced start_at, a recovery): only it is wanted; the old cursor, maybe off main, is never
    searched for (that search could spend the budget and make the run FATAL before start_at is read).
    A backlog (a wanted commit beyond the first args.depth): caught up first in two fetches, not a walk of deepenings:
    the wanted commits themselves, by id (one deep: their dates), then main back to the oldest one's date less
    args.since_margin (--shallow-since); only what is still missing then is walked to, as before. args.tip (main's id,
    read by the caller: refs) fetches main by id, so no fetch lists the repository's refs; every fetch that fails from
    the network (a 429, a 5xx, a timeout) is tried again after a pause (net), within the budget.
    "Reached" is on main's first-parent line (the line plan scans), never through a merged branch: a wanted commit
    fetched only as a second parent's ancestor, with main's own line cut above it, would let plan skip the landings
    between the cut and it. The --shallow-since catch-up can shorten history as well as deepen it (a commit dated before
    the date, clock skew, ends the walk there): the commits of main read before it are never lost to it (the shallow
    boundaries it moved up are put back: repair_shallow)."""
    want = list(dict.fromkeys(c for c in args.want if OID.fullmatch(c or '')))
    if OID.fullmatch(args.force_start_at or ''):
        want = [args.force_start_at]
    end = time.time() + args.budget
    tip = args.tip if OID.fullmatch(args.tip or '') else ''

    def fetch(*extra, oids=None):
        rc, _, _ = net(['git', '-C', args.repo, 'fetch', '-q', '--no-tags', '--filter=tree:0', *extra, args.url,
                        *(oids or [tip or '+refs/heads/main:refs/heads/main'])], end, args.tries, args.timeout)
        if rc is None:
            print(f"fetch-main: the budget spent ({' '.join(extra)})", file=sys.stderr)
            return None
        if rc == 0 and tip and not oids:
            git(args.repo, 'update-ref', 'refs/heads/main', tip)
        return rc == 0

    def main_commits():
        # (main's first-parent line only: the line plan scans)
        return set(git(args.repo, 'rev-list', '--first-parent', 'refs/heads/main').split())

    def main_shallow(have):
        # (main's own boundary: a shallow commit that is one of main's; the state branch's boundary is not main's)
        shallow = Path(args.repo, git(args.repo, 'rev-parse', '--git-path', 'shallow').strip())
        return any(c in have for c in read_text(shallow).split())

    def said(text):
        Path(args.problem).write_text(text + '\n')
        print(f'::error title=Land audit::FATAL: {text}')
        return 0

    over = f'{FETCH_OVER} the {args.budget} s budget (nothing scanned; tried again next run)'
    ok = fetch('--depth', str(args.depth))
    if ok is None:
        return said(over)
    if not ok:
        return 1
    step = args.depth
    have = main_commits()
    missing = [c for c in want if c not in have]
    if missing and main_shallow(have):
        # (the catch-up: each missing commit by id (one not on the server: left to the walk below), then main down to
        # the oldest one's date in one fetch)
        dates = []
        for c in missing:
            ok = fetch('--depth', '1', oids=[c])
            if ok is None:
                return said(f"{over}: {', '.join(x[:12] for x in missing)} not reached")
            if ok:
                d = int(git(args.repo, 'log', '-1', '--format=%ct', c).strip() or 0)
                if d > 0:   # (a date not read: no catch-up from it; the walk below reaches it)
                    dates.append(d)
        if dates:
            # (clamped: git selects no commit for a date of 0 or one past main's tip ("no commits selected for shallow
            # requests", which net would take for a dropped connection and try again until the budget is spent); a
            # commit dated after the tip (clock skew) is caught up from the tip's date, the walk below doing the rest)
            tip_t = int(git(args.repo, 'log', '-1', '--format=%ct', 'refs/heads/main').strip() or 0)
            since = max(min(dates) - args.since_margin, 1000000000)
            if tip_t > 0:
                since = min(since, tip_t)
            shallow = Path(args.repo, git(args.repo, 'rev-parse', '--git-path', 'shallow').strip())
            before, before_have = read_text(shallow).split(), main_commits()
            ok = fetch(f'--shallow-since={since}')
            if ok is None:
                return said(f"{over}: {', '.join(x[:12] for x in missing)} not reached")
            have = main_commits()   # (a failure here: the walk below, as before)
            if before_have - have:
                # (the date cut main's line above commits already read: they are kept, never lost to the catch-up)
                lost = len(before_have - have)
                repair_shallow(args.repo, shallow, before)
                have = main_commits()
                print(f'fetch-main: --shallow-since cut {lost} commits of main already read (a commit dated before '
                      f'it): kept ({len(before_have - have)} still cut)')
            print(f'fetch-main: caught up from {time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(since))}: '
                  f'{len([c for c in want if c in have])}/{len(want)} wanted commits reached')
    while [c for c in want if c not in have] and main_shallow(have):
        step *= 4
        ok = fetch('--deepen', str(step))
        if ok is None:
            left = [c for c in want if c not in main_commits()]
            return said(f"{over}: {', '.join(c[:12] for c in left)} not reached")
        if not ok:
            return 1
        have = main_commits()
    left = [c for c in want if c not in have]
    if left and not main_shallow(have):
        # (main's first-parent line read whole: a wanted commit off that line but in main's history (start_at given as a
        # merged branch's commit) is reached all the same: the scan from it is complete)
        left = [c for c in left if not is_ancestor(args.repo, c, 'refs/heads/main')]
    print(f"fetch-main: main's commits read{' (shallow)' if main_shallow(have) else ' (whole history)'}; "
          f"{len(want) - len(left)}/{len(want)} wanted commits reached")
    if left:
        return said(f"{', '.join(c[:12] for c in left)} not reached in main's whole history (not on main: rewritten, "
                    'or never on it)')
    return 0


# ---- the alert (record) ---------------------------------------------------------------------------------------------
ALERT_TITLE = 'land-audit alerts'
ALERT_KEY = re.compile(r'<!-- la-key:([0-9a-f]{16}) -->')


def alert_gate(body, said):
    """body without what was said already: a section (from a line that starts with "**" to the next) whose first
    line carries a key (alert_key) goes whole or not at all; in a section without one, each keyed line said already
    goes, and the section with it when every keyed line of it went. said: the keys of the recent comments. A key seen
    earlier in the same body (an unsent alert carried behind this run's: alert) goes too."""
    sections, cur = [], []
    for line in body.splitlines():
        if line.startswith('**') and cur:
            sections.append(cur)
            cur = []
        cur.append(line)
    if cur:
        sections.append(cur)
    kept, said = [], set(said)
    for sec in sections:
        head = ALERT_KEY.search(sec[0])
        if head:
            if head.group(1) not in said:
                kept.append(sec)
                said.update(ALERT_KEY.findall('\n'.join(sec)))
            continue
        keyed = [ln for ln in sec if ALERT_KEY.search(ln)]
        gone = [ln for ln in keyed if ALERT_KEY.search(ln).group(1) in said]
        if keyed and len(gone) == len(keyed):
            continue
        said.update(ALERT_KEY.findall('\n'.join(ln for ln in sec if ln not in gone)))
        kept.append([ln for ln in sec if ln not in gone])
    return '\n'.join('\n'.join(sec).strip('\n') + '\n' for sec in kept).strip('\n')


UNSENT_MAX = 30000    # (alert-unsent.md: what could not be posted, cut at whole items, the newest first)
COMMENT_MAX = 60000   # (one comment at most; GitHub refuses one over 65,536 characters: a longer alert is split)
URGENT = re.compile(r'\*\*Land audit( MISMATCH|[^*]*\bstop)')   # (a MISMATCH, a FATAL (stopped scanning), a stop)
DROPPED_HEAD = '**Land audit: older alerts dropped**'
DROPPED = re.compile(r'- ([0-9]+) older alert items? could not be kept')


def alert_sections(text):
    """text's sections: from a line that starts with "**" to the next (as alert_gate cuts them)."""
    sections, cur = [], []
    for line in text.splitlines():
        if line.startswith('**') and cur:
            sections.append(cur)
            cur = []
        cur.append(line)
    if cur:
        sections.append(cur)
    return sections


def alert_items(sec):
    """A section's head (its lines before the first item) and its whole items (a "- " line, with the lines after it)."""
    head, items = [], []
    for line in sec:
        if line.startswith('- '):
            items.append([line])
        elif items:
            items[-1].append(line)
        else:
            head.append(line)
    return head, items


def join_sections(secs):
    return '\n'.join('\n'.join(sec).strip('\n') + '\n' for sec in secs if sec).strip('\n')


def trim_unsent(text, budget=UNSENT_MAX):
    """What could not be posted, cut to budget characters at whole items only, the newest (first) kept. A MISMATCH, a
    FATAL or a stop section (URGENT) is never dropped, even past the budget; what is dropped is counted in one line
    (DROPPED_HEAD, its count carried by the next trim), so the loss is said, never silent."""
    size = lambda lines: sum(len(ln) + 1 for ln in lines)
    secs, dropped = [], 0
    for sec in alert_sections(text):
        if sec[0].startswith(DROPPED_HEAD):
            dropped += sum(int(m.group(1)) for ln in sec if (m := DROPPED.match(ln)))
        else:
            secs.append(sec)
    used = sum(size(sec) + 1 for sec in secs if URGENT.match(sec[0]))
    out, full = [], False
    for sec in secs:
        if URGENT.match(sec[0]):
            out.append(sec)
            continue
        head, items = alert_items(sec)
        if not items:
            head, items = [], [sec]
        kept = []
        for it in items:
            need = size(it) + (size(head) + 1 if not kept else 0)
            if full or used + need > budget:
                full = True
                dropped += 1
                continue
            used += need
            kept.append(it)
        if kept:
            out.append(head + [ln for it in kept for ln in it])
    if dropped:
        out.append([DROPPED_HEAD, '', f'- {dropped} older alert item{"s" if dropped > 1 else ""} could not be kept '
                    f'(the alerts could not be posted for several runs; what is kept unsent is capped at {budget} '
                    'characters, a MISMATCH, a FATAL or a stop never dropped): see the earlier runs\' summaries, and '
                    'log.tsv and mismatch.tsv on land-audit-state' + alert_key('older-alerts-dropped')])
        # (one fixed key, whatever the count: the notice is said at most once every UNRESOLVED_RETRY_S, even when a
        # FATAL run keeps posting the same saved alert-unsent.md)
    return join_sections(out)


def alert_chunks(text, cap=COMMENT_MAX):
    """text in parts of at most cap characters each (a comment each), cut between sections, else between whole items
    (the section's head said again in each part); an item longer than cap alone is cut, and says so."""
    size = lambda lines: sum(len(ln) + 1 for ln in lines)
    note = ('\n... (cut: this item is over {} characters; the whole alert is in the summary of the run below, and '
            'log.tsv and mismatch.tsv on land-audit-state)').format(cap)
    units = []
    for sec in alert_sections(text):
        if size(sec) + 1 <= cap:
            units.append(sec)
            continue
        head, items = alert_items(sec)
        if not items:
            head, items = [], [sec]
        part = list(head)
        for it in items:
            if size(it) + size(head) + 1 > cap:
                it = ['\n'.join(it)[:max(0, cap - size(head) - len(note) - 2)] + note]
            if len(part) > len(head) and size(part) + size(it) + 1 > cap:
                units.append(part)
                part = list(head)
            part += it
        units.append(part)
    chunks, cur = [], []
    for u in units:
        if cur and size(cur) + size(u) > cap:
            chunks.append('\n'.join(cur).strip('\n'))
            cur = []
        cur += u + ['']
    chunks.append('\n'.join(cur).strip('\n'))
    return [c for c in chunks if c.strip()]


TRUSTED_ROLES = ('admin', 'maintain')


def alert(args):
    """The alert of a run, posted as at most one comment: on the issue LAND_AUDIT_ISSUE names (args.issue), else on the
    oldest open issue titled ALERT_TITLE opened by the workflow's bot (args.bot_login: github-actions[bot], or the
    App's bot) or by a user whose role here is admin or maintain; an issue of that title opened by anyone else is never
    used (a title alone is no proof). One is opened only when there is none (never an issue a run). What a comment of
    the bot on that issue said in the last UNRESOLVED_RETRY_S (its keys, alert_key) is not said again: the same
    unresolved item at most once every 6 hours. A read that fails says it all (fail open); an issue list that cannot be
    read opens nothing (a warning). What could not be posted (args.unsent, kept in the state) is said again with the
    next run's alert until it is posted."""
    unsent = read_text(args.unsent).strip() if args.unsent else ''
    body = '\n\n'.join(x for x in (read_text(args.body).strip(), unsent) if x)

    def keep(text):
        if args.unsent:
            if text:
                Path(args.unsent).write_text(trim_unsent(text) + '\n')   # (whole items; urgent ones never dropped)
            else:
                Path(args.unsent).unlink(missing_ok=True)

    if not body:
        print('alert: nothing to say')
        keep('')
        return 0
    gh = args.gh.split()
    now = int(args.now or time.time())

    def call(*cmd):
        try:
            r = subprocess.run([*gh, *cmd], capture_output=True, text=True, timeout=120)
        except subprocess.TimeoutExpired:
            return None
        return r if r.returncode == 0 else None

    def failed(why):
        # (nothing posted: kept for the next run, its keys unsaid, so the gate lets it through then)
        print(f"::warning title=Land audit::{why}: no comment posted (kept, said with the next run's alert)")
        keep(alert_gate(body, set()))
        return 0

    bots = set(args.bot_login or ['github-actions[bot]'])
    issue = args.issue if re.fullmatch(r'[1-9][0-9]{0,9}', args.issue or '') else ''
    if not issue:
        r = call('api', '--paginate', f'repos/{args.repo_name}/issues?state=open&creator=github-actions%5Bbot%5D&per_page=100',
                 '--jq', f'.[] | select(.title == "{ALERT_TITLE}" and (.pull_request | not)) | "\\(.number) \\(.user.login)"')
        if r is None:
            return failed('the alerts issue could not be looked up')
        found = [ln.split() for ln in r.stdout.splitlines()]
        nums = sorted(int(f[0]) for f in found if len(f) == 2 and f[0].isdigit() and f[1] in bots)
        if not nums:
            # (none listed as the bot's: the search by its exact title, each one kept only when its author is the
            # bot or an admin or maintainer of the repository; a title alone is no proof)
            r = call('api', 'search/issues', '-X', 'GET', '-f', f'q=repo:{args.repo_name} is:issue is:open in:title "{ALERT_TITLE}"',
                     '--jq', f'.items[] | select(.title == "{ALERT_TITLE}") | "\\(.number) \\(.user.login)"')
            if r is None:
                return failed('the alerts issue could not be looked up')
            for f in sorted((ln.split() for ln in r.stdout.splitlines()), key=lambda f: int(f[0]) if f and f[0].isdigit() else 0):
                if len(f) != 2 or not f[0].isdigit() or not re.fullmatch(r'[A-Za-z0-9-]{1,39}(\[bot\])?', f[1]):
                    continue
                if f[1] in bots:
                    nums.append(int(f[0]))
                    break
                q = call('api', f'repos/{args.repo_name}/collaborators/{f[1]}/permission', '--jq', '.role_name')
                if q is not None and q.stdout.strip() in TRUSTED_ROLES:
                    nums.append(int(f[0]))
                    break
                print(f'alert: #{f[0]} has the title but was opened by {f[1]} (not the bot, an admin or a maintainer): not used')
        issue = str(nums[0]) if nums else ''
    said = set()
    if issue:
        since = time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime(now - UNRESOLVED_RETRY_S))
        bot = '(' + ' or '.join(f'.user.login == "{b}"' for b in sorted(bots)) + ')'
        for cmd in ([f'repos/{args.repo_name}/issues/{issue}/comments?since={since}&per_page=100', '--paginate',
                     '--jq', f'.[] | select({bot} and .created_at >= "{since}") | .body'],
                    [f'repos/{args.repo_name}/issues/{issue}', '--jq', f'select({bot} and .created_at >= "{since}") | .body']):
            r = call('api', *cmd)
            if r is not None:
                said.update(ALERT_KEY.findall(r.stdout))
    text = alert_gate(body, said)
    if not text:
        print(f'alert: nothing new (all said on #{issue} in the last {UNRESOLVED_RETRY_S // 3600} h)')
        keep('')
        return 0
    run = f'\n\nRun: {args.run_url}\n' if args.run_url else '\n'
    # (one comment, or several when the alert is over COMMENT_MAX: none is refused for its size)
    chunks = alert_chunks(text, COMMENT_MAX - len(run) - 1)
    for n, chunk in enumerate(chunks):
        Path(args.body + '.posted').write_text(chunk + run)
        if issue:
            ok = call('issue', 'comment', issue, '--repo', args.repo_name, '--body-file', args.body + '.posted')
            what = f'commented on #{issue}'
        else:
            ok = call('issue', 'create', '--repo', args.repo_name, '--title', ALERT_TITLE, '--body-file', args.body + '.posted')
            what = 'the alerts issue opened'
            m = re.search(r'/issues/([0-9]+)', ok.stdout) if ok else None
            issue = m.group(1) if m else ''
            if ok and not issue and n + 1 < len(chunks):
                # (opened, but its number unknown: the rest kept for the next run, which finds the issue)
                print(f'alert: {what} (part 1 of {len(chunks)}); its number not read: the rest kept for the next run')
                keep('\n\n'.join(chunks[n + 1:]))
                return 0
        if not ok:
            if n == 0:
                return failed('the alert could not be posted')
            print(f"::warning title=Land audit::the alert could not be posted in full (part {n + 1} of {len(chunks)}): "
                  "the rest kept, said with the next run's alert")
            keep('\n\n'.join(chunks[n:]))
            return 0
        print(f'alert: {what}' + (f' (part {n + 1} of {len(chunks)})' if len(chunks) > 1 else ''))
    keep('')
    return 0


def main(argv):
    import argparse
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest='cmd', required=True)
    p = sub.add_parser('plan')
    p.add_argument('--repo', required=True)
    p.add_argument('--state', required=True)
    p.add_argument('--out', required=True)
    p.add_argument('--main', required=True)
    p.add_argument('--census', nargs='*', default=[])
    p.add_argument('--state-lost', action='store_true')
    p.add_argument('--start-at', default='')
    p.add_argument('--state-present', action='store_true')
    p.add_argument('--last-cursor', default='')
    p.add_argument('--force-start-at', action='store_true')
    p.add_argument('--max-items', type=int, default=12)
    p.add_argument('--per-job', type=int, default=4)
    p.add_argument('--now', type=int, default=0)
    p.add_argument('--scan-max', type=int, default=SCAN_MAX)
    p.add_argument('--fetch-problem', default='')
    p.add_argument('--reset-pending', action='store_true')   # (a damaged stop-pending.json dropped: the workflow's input)
    a = sub.add_parser('audit')
    a.add_argument('--ws', required=True)
    a.add_argument('--plan', required=True)
    a.add_argument('--shard', required=True)
    a.add_argument('--results', required=True)
    a.add_argument('--work', required=True)
    a.add_argument('--pin', default='')
    a.add_argument('--check-timeout', type=int, default=3300)
    a.add_argument('--budget', type=int, default=4 * 3600)
    a.add_argument('--deadline', type=int, default=0)   # (the job's end, a time.time(): its setup charged; 0: none)
    a.add_argument('--bwrap', default='bwrap')
    a.add_argument('--oma-fc', default=os.environ.get('OMA_FC', ''))
    a.add_argument('--elan-home', default=os.environ.get('ELAN_HOME', ''))
    r = sub.add_parser('record')
    r.add_argument('--state', required=True)
    r.add_argument('--plan', required=True)
    r.add_argument('--out', required=True)
    r.add_argument('--run-url', default='')
    r.add_argument('--now', type=int, default=0)
    r.add_argument('--mode', default='on')
    r.add_argument('--stop-done', action='append', default=[])   # (each pending stop done this run, in turn)
    r.add_argument('results', nargs='*')
    s = sub.add_parser('stop')
    s.add_argument('--repo', required=True)
    s.add_argument('--text', required=True)
    s.add_argument('--work', required=True)
    s.add_argument('--pending', default='')
    s.add_argument('--tries', type=int, default=int(os.environ.get('LAND_AUDIT_STOP_TRIES', '8')))
    # (one time for every stop of the job (the workflow's LAND_AUDIT_DEADLINE, a time.time()); 0: none)
    s.add_argument('--deadline', type=int, default=job_deadline())
    sd = sub.add_parser('stop-done')
    sd.add_argument('--dir', required=True)
    sd.add_argument('--record', required=True)
    t = sub.add_parser('stop-text')
    t.add_argument('--mismatch', required=True)
    t.add_argument('--run-url', default='')
    v = sub.add_parser('save-state')
    v.add_argument('--repo', required=True)
    v.add_argument('--dir', required=True)
    v.add_argument('--branch', default='land-audit-state')
    v.add_argument('--message', default='land audit state')
    # (the job's end for the state (the workflow's LAND_AUDIT_JOB_END, a time.time()); 0: none)
    v.add_argument('--deadline', type=int, default=job_deadline('LAND_AUDIT_JOB_END'))
    v.add_argument('--budget', type=int, default=600)
    v.add_argument('--tries', type=int, default=4)
    m = sub.add_parser('mode')
    m.add_argument('file')
    c = sub.add_parser('census-fetch')
    c.add_argument('--repo-name', required=True)
    c.add_argument('--state', required=True)
    c.add_argument('--out', required=True)
    c.add_argument('--gh', default='gh')
    c.add_argument('--max', type=int, default=48)
    c.add_argument('--tries', type=int, default=3)
    c.add_argument('--now', type=int, default=0)
    f = sub.add_parser('fetch-main')
    f.add_argument('--repo', required=True)
    f.add_argument('--url', required=True)
    f.add_argument('--problem', required=True)
    f.add_argument('--depth', type=int, default=300)
    f.add_argument('--timeout', type=int, default=600)
    f.add_argument('--budget', type=int, default=480)   # (the whole fetch, every deepening included: 8 minutes)
    f.add_argument('--want', nargs='*', default=[])
    f.add_argument('--force-start-at', default='')   # (a forced start_at: only it is fetched for)
    f.add_argument('--tip', default='')   # (main's id, read by refs: main fetched by id, no ref listed)
    f.add_argument('--tries', type=int, default=6)   # (a fetch that fails from the network: tried this often in all)
    f.add_argument('--since-margin', type=int, default=SINCE_MARGIN)
    rr = sub.add_parser('refs')
    rr.add_argument('--url', required=True)
    rr.add_argument('--out', required=True)
    rr.add_argument('--repo', default='.')
    rr.add_argument('--gh-repo', default='')   # (owner/name: the REST API first; empty: git only)
    rr.add_argument('--gh', default='gh')
    rr.add_argument('--budget', type=int, default=420)
    rr.add_argument('--timeout', type=int, default=150)
    rr.add_argument('--tries', type=int, default=3)
    rr.add_argument('--must', action='append', default=[])   # (a ref always there: a listing without it is not believed)
    rr.add_argument('--deadline', type=int, default=job_deadline())   # (the job's: LAND_AUDIT_DEADLINE; 0 none)
    rr.add_argument('refs', nargs='+')
    fo = sub.add_parser('fetch-oid')
    fo.add_argument('--repo', required=True)
    fo.add_argument('--url', required=True)
    fo.add_argument('--oid', required=True)
    fo.add_argument('--to', default='')
    fo.add_argument('--depth', type=int, default=0)
    fo.add_argument('--filter', default='')
    fo.add_argument('--budget', type=int, default=300)
    fo.add_argument('--timeout', type=int, default=150)
    fo.add_argument('--tries', type=int, default=6)
    fo.add_argument('--deadline', type=int, default=job_deadline())   # (the job's: LAND_AUDIT_DEADLINE; 0 none)
    al = sub.add_parser('alert')
    al.add_argument('--repo-name', required=True)
    al.add_argument('--issue', default='')
    al.add_argument('--body', required=True)
    al.add_argument('--run-url', default='')
    al.add_argument('--gh', default='gh')
    al.add_argument('--now', type=int, default=0)
    al.add_argument('--unsent', default='')   # (kept in the state: what could not be posted, said again next run)
    al.add_argument('--bot-login', action='append', default=[])   # (whose alerts issue and comments are believed)
    ak = sub.add_parser('alert-key')
    ak.add_argument('key')
    ak.add_argument('--loose', action='store_true')
    args = ap.parse_args(argv)
    if args.cmd == 'fetch-main':
        return fetch_main(args)
    if args.cmd == 'refs':
        return remote_refs(args)
    if args.cmd == 'fetch-oid':
        return fetch_oid(args)
    if args.cmd == 'alert':
        return alert(args)
    if args.cmd == 'alert-key':
        # (--loose: commit ids and numbers left out, so a FATAL that names main (which moves) keeps its key)
        print(alert_key(re.sub(r'[0-9a-f]{7,40}|[0-9]+', '', args.key) if args.loose else args.key).strip())
        return 0
    if args.cmd == 'plan':
        return plan(args)
    if args.cmd == 'audit':
        return audit(args)
    if args.cmd == 'record':
        return record(args)
    if args.cmd == 'stop':
        return stop(args)
    if args.cmd == 'stop-done':
        # (the stop of stop-pending.json done (its record, with stop_commit): it leaves the state, the next one waiting
        # behind it becomes stop-pending.json)
        settle_stops(args.dir, read_text(args.record))
        return 0
    if args.cmd == 'stop-text':
        text = read_text(args.mismatch)
        if not stop_pending_ok(text):
            # (a damaged pending record: no stop text, so no stop; tools/land_audit_stop.sh exits 4, the run is red)
            print('stop-text: not a valid MISMATCH record (stop-pending.json is damaged): no stop written from it; '
                  'check mismatch.tsv on land-audit-state, write .github/land-audit-stop by hand if a stop is owed, '
                  'then dispatch the workflow with reset_pending to drop it', file=sys.stderr)
            return 4
        sys.stdout.write(stop_text(json.loads(text), args.run_url))
        return 0
    if args.cmd == 'save-state':
        return save_state(args)
    if args.cmd == 'mode':
        print(mode_of(read_text(args.file)))
        return 0
    if args.cmd == 'census-fetch':
        return census_fetch(args)
    return 2


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
