#!/usr/bin/env python3
"""PR intake ledger (migration 039), shadow only. Run from a trusted main checkout:

    python3 -I tools/pr_ingest.py ROOT OWNER/REPO [--pages N]

Lists open PRs into main in creation order, resuming the store's cursor, and records
each PR's files (blob and mode, or why it is excluded) in merger_handoff.pr_ingest_*.
The ledger holds, ranks and publishes nothing. .github/pr-ingest: 'shadow' runs it;
off/absent/malformed does nothing; 'use' is refused until a consumer exists. Since r6 this blob
mode runs on 'blobs' only; 'shadow' is the listing-only ledger (tools/pr_ledger.py, pr-ingest.yml): one
switch value, so the two never write the store at once.

PR heads are fetched into ROOT/pr-ingest.git, a self-contained bare repository (no
alternates: base is a shallow clone gc'd with --prune=now, so a new one is seeded with a
depth-1 copy of base's main, refs/ingest/base) under refs/ingest/pr/<n>, depth 1, without
FETCH_HEAD; one run at a time (ROOT/pr-ingest.lock), with its own gc. Every listed head it
has is pinned by its PR's ref; refs stay (fetch negotiation) until a complete sweep drops
those of closed or moved PRs. Git runs with auto maintenance and auto gc off (nothing detaches), under
timeout -k (TERM, then KILL: git removes its lock files on TERM), in a process group of its own that is
killed and gone before the call returns, so no git outlives the run's lock. A lock file older than 10
minutes is removed under the run's lock, and only while no git process works in pr-ingest.git (/proc);
when that cannot be told, the lock stays and the run is skipped.
ROOT/base is only read (main's tree, trusted tools): no PR code runs, base is never written.
Every invocation has a GraphQL request and git fetch budget. Its own rate limits and
refusals go to pr-ingest-429 / pr-ingest-failfast.tsv (never the review intake's
intake-429 / gh-failfast.tsv, which it only reads) and stop the run at once; so does a
timed-out read whose error output shows one. It also stops while the dispatcher's worker-health
backoff (gh-health.tsv, merger_backoff.sh) would pause review admissions.
"""
import argparse
import fcntl
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from writer_admission import OID, PATH, literal, store

QUERY = '''query($owner:String!,$name:String!,$cursor:String) {
  repository(owner:$owner,name:$name) { nameWithOwner
    pullRequests(states:OPEN,baseRefName:"main",first:100,after:$cursor,
                 orderBy:{field:CREATED_AT,direction:ASC}) {
      pageInfo { hasNextPage endCursor }
      edges { cursor node { number headRefOid createdAt isDraft
        files(first:100) { totalCount pageInfo { hasNextPage endCursor } nodes { path changeType } } } }
    }
  }
}'''
FILE_QUERY = '''query($owner:String!,$name:String!,$number:Int!,$cursor:String) {
  rateLimit { remaining resetAt cost }
  repository(owner:$owner,name:$name) { nameWithOwner
    pullRequest(number:$number) { number headRefOid baseRefName baseRefOid state
      files(first:100,after:$cursor) { totalCount pageInfo { hasNextPage endCursor } nodes { path changeType } }
    }
  }
}'''
REQUESTS = 25          # GraphQL requests per invocation (a 100-PR page costs about 1 point)
FETCHES = 10           # git fetch transports per invocation
MAX_FILES = 1000       # a PR with more is recorded whole as too-many-files: at most 9 overflow reads a PR
OVERFLOW = MAX_FILES // 100 - 1
LENIENT_AFTER = 3      # from the 3rd failed attempt at one cursor, what cannot be read is recorded as excluded
ALERT_LAG = 3600       # seconds; pr_ingest_through()'s default max_lag
# merger_intake.sh INTAKE_LIMITED, and Git's own wording of a 429 ('The requested URL returned error: 429')
LIMITED = r'HTTP 429|returned error: 429|gitmon|secondary rate limit|API rate limit exceeded|abuse detection'
FAILFAST = r'gitmon refuses to schedule us|fail-fast:network'
GONE = r"couldn't find remote ref|not our ref"
OWN = ((LIMITED, 'pr-ingest-429'), (FAILFAST, 'pr-ingest-failfast.tsv'))   # written here only
# Read between requests, never written: (file, seconds a line pauses this tool). The dispatcher's own and ours.
PAUSES = (('intake-429', 300), ('gh-failfast.tsv', 180), ('pr-ingest-429', 300), ('pr-ingest-failfast.tsv', 180))
# merger_backoff.sh github_backoff_update: of the worker outcomes in the last HEALTH_WINDOW seconds, at least
# HEALTH_MIN, half or more failed ('F'): the dispatcher halves its cap and pauses admissions. Read, never written.
# Outcomes up to 300 s old still count: a step-down pauses admissions for up to 300 s (GH_BACKOFF_PAUSE cap).
HEALTH_WINDOW, HEALTH_MIN = 300, 8
GC_EVERY = 3600        # seconds between gc of pr-ingest.git
STALE_LOCK = 600       # seconds: a Git lock file in pr-ingest.git older than this is left by a killed git
GRACE = ('timeout', '-k', '15')   # git gets TERM at its limit (removes its lock files), KILL 15 s later
# Every git this tool runs: no auto maintenance or auto gc, which can detach and outlive the run's lock.
GIT = ('git', '-c', 'maintenance.auto=false', '-c', 'gc.auto=0')
PROC = Path('/proc')
CHANGES = ('ADDED', 'MODIFIED', 'DELETED', 'RENAMED', 'COPIED', 'CHANGED')
STATE = 'SELECT row_to_json(s) FROM merger_handoff.pr_ingest_state s;'
READ_ERRORS = (RuntimeError, ValueError, OSError, subprocess.SubprocessError)


class OverBudget(Exception):
    """This invocation's request or fetch budget is spent: stop, not a failure."""


class Throttled(Exception):
    """GitHub limited or refused us, or the dispatcher is paused: stop the run, record nothing about it."""


class Excluded(Exception):
    def __init__(self, reason):
        super().__init__(reason)
        self.reason = reason


class Budget:
    def __init__(self, requests=REQUESTS, fetches=FETCHES):
        self.requests, self.fetches = requests, fetches

    def request(self):
        if self.requests <= 0:
            raise OverBudget('request budget spent')
        self.requests -= 1

    def fetch(self):
        if self.fetches <= 0:
            raise OverBudget('fetch budget spent')
        self.fetches -= 1

    def page_fits(self):
        # The listing, every overflow read of one PR, a batch fetch and one retry.
        return self.requests >= 1 + OVERFLOW and self.fetches >= 2


def mode(root):
    """A whole, single-word switch. Extra fields, invalid UTF-8 and absent = off."""
    try:
        fields = (Path(root) / 'base/.github/pr-ingest').read_text().split()
    except (OSError, UnicodeError):
        return 'off'
    return fields[0] if len(fields) == 1 and fields[0] in ('off', 'shadow', 'blobs', 'use') else 'off'


def timestamp(value):
    if not isinstance(value, str):
        raise ValueError('missing timestamp')
    value = datetime.fromisoformat(value.replace('Z', '+00:00'))
    if value.tzinfo is None:
        raise ValueError('timestamp without timezone')
    return value.astimezone(timezone.utc)


def note_github(root, stderr):
    """gh's or git's own error output only, never response data (titles are user text). Ingest-only files:
    a shadow tool's refusals must not throttle live review admissions. Any hit stops the run."""
    if isinstance(stderr, bytes):   # what a timed-out subprocess had written
        stderr = stderr.decode(errors='replace')
    now = int(datetime.now(timezone.utc).timestamp())
    hit = False
    for pattern, name in OWN:
        if re.search(pattern, stderr or '', re.IGNORECASE):   # r8: 'Secondary rate limit', 'api rate limit'...
            hit = True
            with (Path(root) / name).open('a') as f:
                f.write(f'{now}\n')
    if hit:
        raise Throttled('GitHub limited or refused PR intake')


def paused(root):
    """Before every request and fetch: budget_low, or a recent line in a pause file (read only)."""
    root = Path(root)
    if (root / 'budget_low').exists():
        raise Throttled('budget_low')
    now = int(datetime.now(timezone.utc).timestamp())
    for name, window in PAUSES:
        try:
            lines = (root / name).read_text(errors='replace').split()[-50:]
        except OSError:
            continue
        if any(t.isdigit() and len(t) == 10 and 0 <= now - int(t) < window for t in lines):
            raise Throttled(f'paused ({name})')
    try:
        lines = (root / 'gh-health.tsv').read_text(errors='replace').splitlines()[-400:]
    except OSError:
        lines = []
    marks = [m for t, m in (line.split()[:2] for line in lines if len(line.split()) >= 2)
             if t.isdigit() and len(t) == 10 and 0 <= now - int(t) <= HEALTH_WINDOW]
    if len(marks) >= HEALTH_MIN and 2 * marks.count('F') >= len(marks):
        raise Throttled('paused (gh-health.tsv: worker reads failing)')


def graphql(repo, query, variables, root, budget):
    paused(root)
    budget.request()
    owner, name = repo.split('/')
    payload = json.dumps(dict(query=query, variables=dict(owner=owner, name=name, **variables)))
    # Bash keeps the dispatcher's exported gh wrapper (installation-token rotation).
    try:
        run = subprocess.run(['bash', '-c', 'gh api graphql --input -'], input=payload,
                             capture_output=True, text=True, timeout=30)
    except subprocess.TimeoutExpired as timed_out:
        note_github(root, timed_out.stderr)   # a throttle signal before the limit stops the run
        raise
    try:
        reply = json.loads(run.stdout)
    except ValueError:
        reply = {}
    # r10 (P2): the rate limit is recorded BEFORE any error is raised, so a RATE_LIMITED answer keeps its points and
    # resetAt (tools/pr_ledger.py writes resetAt for the workflow's wait)
    envelope = reply.get('data') if isinstance(reply, dict) else None
    rate = envelope.get('rateLimit') if isinstance(envelope, dict) else None
    if isinstance(rate, dict) and type(rate.get('remaining')) is int:
        budget.points = rate['remaining']   # read by tools/pr_ledger.py (its points reserve)
        if isinstance(rate.get('resetAt'), str):
            budget.reset_at = rate['resetAt']   # tools/pr_ledger.py: the workflow waits for it when over budget
    note_github(root, run.stderr)
    if not isinstance(reply, dict) or not isinstance(reply.get('errors', []), list):
        raise ValueError('invalid GraphQL response')
    if any(isinstance(e, dict) and e.get('type') == 'RATE_LIMITED' for e in reply.get('errors', [])):
        note_github(root, 'HTTP 429')
    if run.returncode or reply.get('errors'):
        # Only the HTTP status and GitHub's own error types: never messages or response data.
        status = re.search(r'\bHTTP (\d{3})\b', run.stderr or '')
        kinds = sorted({e['type'] for e in reply.get('errors', []) if isinstance(e, dict)
                        and isinstance(e.get('type'), str) and re.fullmatch(r'[A-Z_]{1,40}', e['type'])})
        print(f"PR intake: GraphQL read failed (HTTP {status[1] if status else 'unknown'}, "
              f"{' '.join(kinds) or 'no error type'})", flush=True)
        raise RuntimeError('PR intake GraphQL read failed')
    data = envelope.get('repository') if isinstance(envelope, dict) else None
    if not isinstance(data, dict) or str(data.get('nameWithOwner', '')).casefold() != repo.casefold():
        raise ValueError('PR intake repository mismatch')
    return data


def connection(value, items='nodes'):
    if not isinstance(value, dict) or not isinstance(value.get(items), list) or len(value[items]) > 100:
        raise ValueError('incomplete connection')
    page = value.get('pageInfo')
    if (not isinstance(page, dict) or type(page.get('hasNextPage')) is not bool
            or page['hasNextPage'] and (not isinstance(page.get('endCursor'), str) or not page['endCursor'])
            or page.get('endCursor') is not None and not isinstance(page['endCursor'], str)
            or page['hasNextPage'] and not value[items]):
        raise ValueError('incomplete page info')
    return value[items], page


def all_files(repo, node, root, budget, read, max_files=MAX_FILES, pin_base=False):
    """Every changed file of the listed head, or Excluded. Transport errors and OverBudget propagate.

    Every overflow page must still show the listed head AND base (main; the listing reads baseRefName "main") and
    the listed state (OPEN, or MERGED for a merged PR the ledger reads): a push, a retarget, a close or a merge
    between pages changes the list, so the PR is Excluded (changed-while-read), never recorded from a mix of two
    lists. pin_base (tools/pr_ledger.py, r8): the base COMMIT (baseRefOid) is pinned too: when main moves, the merge
    base, and with it GitHub's file list and its cursors, can move (a path would be skipped between pages); the
    node must then carry a 40-hex baseRefOid and every page must show the same one."""
    files, cursors, value, total = [], set(), node.get('files'), None
    state = node.get('state', 'OPEN')
    if pin_base and (not isinstance(node.get('baseRefOid'), str) or not OID.fullmatch(node['baseRefOid'])):
        raise Excluded('files-unreadable')
    while True:
        try:
            nodes, page = connection(value)
        except ValueError:
            raise Excluded('files-unreadable') from None
        count = value.get('totalCount')
        if type(count) is not int or count < 0 or total is not None and total != count:
            raise Excluded('files-unreadable')
        if count > max_files:
            raise Excluded('too-many-files')
        total = count
        for item in nodes:
            if (not isinstance(item, dict) or not isinstance(item.get('path'), str) or not item['path']
                    or item.get('changeType') not in CHANGES):
                raise Excluded('files-unreadable')
        files.extend(nodes)
        if len({f['path'] for f in files}) != len(files) or len(files) > total:
            raise Excluded('files-unreadable')
        if not page['hasNextPage']:
            if len(files) != total:   # the list stops short (GitHub's 3,000-file cap, a racing push)
                raise Excluded('files-incomplete')
            return files
        if page['endCursor'] in cursors:
            raise Excluded('files-unreadable')
        cursors.add(page['endCursor'])
        other = read(repo, FILE_QUERY, dict(number=node['number'], cursor=page['endCursor']), root, budget)
        other = other.get('pullRequest')
        if (not isinstance(other, dict) or other.get('number') != node['number']
                or other.get('headRefOid') != node['headRefOid'] or other.get('state') != state
                or other.get('baseRefName') != node.get('baseRefName', 'main')
                or pin_base and other.get('baseRefOid') != node['baseRefOid']):
            raise Excluded('changed-while-read')
        value = other.get('files')


def wants_blob(item):
    return bool(PATH.fullmatch(item['path'])) and (
        item['changeType'] == 'ADDED' or item['changeType'] == 'MODIFIED' and item['path'].startswith('proofs/'))


def end_group(proc):
    """SIGKILL proc's process group (its own session) and wait until no live member is left; reap proc."""
    deadline = time.monotonic() + 10
    while True:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            break
        except PermissionError:   # the group id was reused by someone else's process: ours are gone
            break
        proc.poll()
        if proc.returncode is not None and not group_alive(proc.pid):
            break   # only zombies left for init to reap
        if time.monotonic() > deadline:
            print('PR intake: a git process survived SIGKILL', flush=True)
            break
        time.sleep(0.02)
    proc.wait()


def group_alive(pgid):
    """A live (non-zombie) process in group pgid; True when /proc cannot tell."""
    try:
        pids = [p for p in os.listdir(PROC) if p.isdigit()]
    except OSError:
        return True
    for pid in pids:
        try:
            stat = (PROC / pid / 'stat').read_text()
        except OSError:
            continue
        fields = stat[stat.rfind(')') + 2:].split()
        if len(fields) > 2 and fields[2] == str(pgid) and fields[0] not in 'ZX':
            return True
    return False


def run_git(cmd, input=None, capture_output=False, text=False, timeout=30, env=None, check=False, stdout=None):
    """subprocess.run for git, in a session (process group) of its own. However the call ends (done, timed
    out, interrupted), the whole group is killed and gone before it returns: no git child, remote helper or
    detached process stays behind holding a lock in pr-ingest.git once the run's lock is released."""
    proc = subprocess.Popen(cmd, stdin=subprocess.DEVNULL if input is None else subprocess.PIPE,
                            stdout=subprocess.PIPE if capture_output else stdout,
                            stderr=subprocess.PIPE if capture_output else None,
                            text=text, env=env, start_new_session=True)
    try:
        try:
            out, err = proc.communicate(input, timeout=timeout)
        except subprocess.TimeoutExpired:
            end_group(proc)
            try:
                out, err = proc.communicate(timeout=5)
            except subprocess.TimeoutExpired:   # an escaped child holds the pipes
                out = err = None
            raise subprocess.TimeoutExpired(cmd, timeout, output=out, stderr=err) from None
    finally:
        end_group(proc)
    if check and proc.returncode:
        raise subprocess.CalledProcessError(proc.returncode, cmd, out, err)
    return subprocess.CompletedProcess(cmd, proc.returncode, out, err)


def git(repo, *args, env=None):
    # Fail closed: never fetch a missing object implicitly.
    return run_git([*GIT, '-C', str(repo), *args], capture_output=True, text=True, timeout=30, check=True,
                   env=dict(env or os.environ, GIT_NO_LAZY_FETCH='1')).stdout.strip()


def has_commit(repo, head):
    return run_git([*GIT, '-C', str(repo), 'cat-file', '-e', f'{head}^{{tree}}'],
                   env=dict(os.environ, GIT_NO_LAZY_FETCH='1'), capture_output=True,
                   timeout=30).returncode == 0


def ingest_repo(root):
    """ROOT/pr-ingest.git: self-contained, never borrowing base's (shallow, pruned) objects. A repository
    left with alternates by an earlier version may hold refs to borrowed objects: it is rebuilt.

    A new one is built aside and seeded with a depth-1 copy of base's main (refs/ingest/base, kept), so the
    first PR fetches negotiate against main's tree instead of receiving all of it; its gc stamp starts now."""
    root = Path(root)
    bare = root / 'pr-ingest.git'
    if (bare / 'objects/info/alternates').exists():
        shutil.rmtree(bare)
    if (bare / 'HEAD').is_file():
        return bare
    new = root / 'pr-ingest.git.new'
    shutil.rmtree(new, ignore_errors=True)
    shutil.rmtree(bare, ignore_errors=True)
    run_git([*GIT, 'init', '--bare', '-q', str(new)], check=True, timeout=30, stdout=subprocess.DEVNULL)
    env = {k: v for k, v in os.environ.items() if not k.startswith('GIT_ALTERNATE')}
    run_git([*GRACE, '300', *GIT, '-C', str(new), 'fetch', '--quiet', '--no-tags', '--no-write-fetch-head',
             '--depth=1', f"file://{(root / 'base').resolve()}", '+HEAD:refs/ingest/base'],
            env=dict(env, GIT_NO_LAZY_FETCH='1', GIT_TERMINAL_PROMPT='0'), check=True, capture_output=True,
            timeout=330)
    os.rename(new, bare)
    (root / 'pr-ingest-gc-at').write_text(f'{int(time.time())}\n')
    return bare


def inside(repo, place):
    place = os.path.realpath(place)
    return place == repo or place.startswith(repo + os.sep)


def git_users(repo):
    """pids of the git processes working in repo: their cwd (-C), a --git-dir / -C / path argument or GIT_DIR
    there. None when that cannot be told (no /proc, or a git process whose details cannot be read)."""
    repo = os.path.realpath(repo)
    try:
        pids = [p for p in os.listdir(PROC) if p.isdigit()]
    except OSError:
        return None
    if not (PROC / 'self/cwd').exists():
        return None
    users = []
    for pid in pids:
        proc = PROC / pid
        try:
            argv = [a.decode(errors='replace') for a in (proc / 'cmdline').read_bytes().split(b'\0') if a]
            comm = (proc / 'comm').read_text().strip()
            if not argv or not (os.path.basename(argv[0]).startswith('git') or comm.startswith('git')):
                continue   # a kernel thread, a zombie or not git
            cwd = os.readlink(proc / 'cwd')
            environ = (proc / 'environ').read_bytes().split(b'\0')
        except (FileNotFoundError, ProcessLookupError):
            continue   # exited meanwhile
        except OSError:
            return None
        places = [cwd] + [os.path.join(cwd, a.split('=', 1)[1] if a.startswith('--git-dir=') else a)
                          for a in argv[1:]]
        places += [os.path.join(cwd, e[8:].decode(errors='replace')) for e in environ if e.startswith(b'GIT_DIR=')]
        if any(inside(repo, place) for place in places):
            users.append(int(pid))
    return users


def clear_stale_locks(root):
    """Under the run's lock (no other run of this tool, and every git of an earlier run is gone): a Git lock
    file older than STALE_LOCK (shallow.lock, packed-refs.lock, a ref's .lock) was left by a killed git and
    would fail every later fetch. It is removed only while no git process works in pr-ingest.git. False when
    one does, or that cannot be told: the lock stays and this run is skipped."""
    bare = Path(root) / 'pr-ingest.git'
    if not bare.is_dir():
        return True
    now = time.time()
    stale = []
    for path in bare.rglob('*.lock'):
        try:
            if path.is_file() and now - path.stat().st_mtime > STALE_LOCK:
                stale.append(path)
        except OSError:
            pass
    if not stale:
        return True
    users = git_users(bare)
    if users != []:
        shown = 'cannot tell whether a git process uses it' if users is None else f'git pid {users[0]} uses it'
        print(f'PR intake: skipped: {stale[0].relative_to(bare)} left in pr-ingest.git, {shown}', flush=True)
        return False
    for path in stale:
        try:
            path.unlink()
            print(f'PR intake: removed a stale {path.relative_to(bare)}', flush=True)
        except OSError:
            pass
    return True


def prune_refs(root, db):
    """After a complete sweep: keep refs/ingest/pr/<n> only at the head the ledger lists open now."""
    bare = Path(root) / 'pr-ingest.git'
    if not (bare / 'HEAD').is_file():
        return
    keep = set(db("SELECT coalesce(string_agg(r.pr || ':' || r.head::text, ' '), '') "
                  'FROM merger_handoff.pr_ingest_pr r, merger_handoff.pr_ingest_state s '
                  'WHERE r.sweep >= s.complete_sweep AND r.head IS NOT NULL;').split())
    refs = git(bare, 'for-each-ref', '--format=%(refname) %(objectname)', 'refs/ingest/pr/').splitlines()
    drop = [f'delete {ref}' for ref, oid in (line.split() for line in refs)
            if f"{ref.rsplit('/', 1)[1]}:{oid}" not in keep]
    if drop:
        run_git([*GIT, '-C', str(bare), 'update-ref', '--stdin'], input='\n'.join(drop) + '\n',
                text=True, check=True, timeout=30)


def collect(root):
    """pr-ingest.git's own occasional gc (base's gc never touches it). Under the run's lock; not while
    budget_low asks for less load."""
    bare, stamp = Path(root) / 'pr-ingest.git', Path(root) / 'pr-ingest-gc-at'
    try:
        last = int(stamp.read_text())
    except (OSError, ValueError):
        last = 0
    now = int(datetime.now(timezone.utc).timestamp())
    if not (bare / 'HEAD').is_file() or now - last < GC_EVERY or (Path(root) / 'budget_low').exists():
        return
    try:
        done = run_git([*GRACE, '300', *GIT, '-C', str(bare), 'gc', '-q', '--prune=now'],
                       capture_output=True, timeout=330)
    except subprocess.TimeoutExpired:
        print('PR intake: gc of pr-ingest.git timed out', flush=True)
        return
    if done.returncode == 0:   # a failed or killed gc is retried at the next run
        stamp.write_text(f'{now}\n')
    else:
        print(f'PR intake: gc of pr-ingest.git failed (exit {done.returncode})', flush=True)


def remote(base):
    """base's origin URL and its own http.* / url.* settings (actions/checkout's extraheader), added to the
    environment's config for the fetch only: never argv, never written to disk."""
    url = git(base, 'remote', 'get-url', 'origin')
    found = run_git([*GIT, '-C', str(base), 'config', '--local', '--get-regexp', r'^(http|url)\.'],
                    capture_output=True, text=True, timeout=30).stdout
    pairs = [line.split(' ', 1) for line in found.splitlines() if ' ' in line]
    env = {k: v for k, v in os.environ.items() if not k.startswith('GIT_ALTERNATE')}
    count = int(env.get('GIT_CONFIG_COUNT', '0') or 0)
    for i, (key, value) in enumerate(pairs, count):
        env[f'GIT_CONFIG_KEY_{i}'], env[f'GIT_CONFIG_VALUE_{i}'] = key, value
    env.update(GIT_CONFIG_COUNT=str(count + len(pairs)), GIT_NO_LAZY_FETCH='1', GIT_TERMINAL_PROMPT='0')
    return url, env


def fetch_heads(root, prs, budget, lenient):
    """prs: [(number, head)]. Returns ({number: reason} for heads that cannot be read, {unresolved numbers}).

    One transport for the page; if it fails, one per PR. A ref GitHub says is gone, or (lenient) any
    failure, is a recorded exclusion; otherwise a failure is transient and the page is not acknowledged.
    """
    bare = ingest_repo(root)
    missing = [(n, h) for n, h in prs if not has_commit(bare, h)]
    held = [f'update refs/ingest/pr/{n} {h}' for n, h in prs if (n, h) not in missing]
    if held:   # pin every cached head by its own PR's ref: the ref that brought it may be pruned
        run_git([*GIT, '-C', str(bare), 'update-ref', '--stdin'], input='\n'.join(held) + '\n',
                text=True, check=True, timeout=30, env=dict(os.environ, GIT_NO_LAZY_FETCH='1'))
    if not missing:
        return {}, set()
    url, env = remote(Path(root) / 'base')

    def run(part):
        paused(root)
        budget.fetch()
        try:
            done = run_git([*GRACE, '90', *GIT, '-C', str(bare), 'fetch', '--quiet', '--no-tags',
                            '--no-write-fetch-head', '--depth=1', url,
                            *(f'+refs/pull/{n}/head:refs/ingest/pr/{n}' for n, _ in part)],
                           env=env, capture_output=True, text=True, timeout=120)
        except subprocess.TimeoutExpired as timed_out:
            note_github(root, timed_out.stderr)   # a throttle signal before the limit stops the run
            return False, 'timed out'
        note_github(root, done.stderr)
        return done.returncode == 0, done.stderr

    unreadable, unresolved = {}, set()

    def settle(n, h):
        # A force-push racing the listing cannot make another head this one.
        if not has_commit(bare, h):
            unreadable[n] = 'head-moved'

    ok, _ = run(missing)
    if ok:
        for n, h in missing:
            settle(n, h)
        return unreadable, unresolved
    for i, (n, h) in enumerate(missing):
        try:
            ok, err = run([(n, h)])
        except OverBudget:
            unresolved.update(m for m, _ in missing[i:])
            break
        if ok:
            settle(n, h)
        elif lenient or re.search(GONE, err):
            unreadable[n] = 'head-unfetchable'
        else:
            raise RuntimeError('PR head fetch failed')
    return unreadable, unresolved


def prepare_file(base, main, head, item, extra):
    """One listed file: dict(path, blob, mode) or dict(path, reason). Reads base, borrowing the PR objects
    through `extra` (GIT_ALTERNATE_OBJECT_DIRECTORIES) for this call only."""
    path, change = item['path'], item['changeType']
    if not PATH.fullmatch(path):
        return dict(path=path, reason='unsupported-path')
    if not wants_blob(item):
        return dict(path=path, reason='unsupported-change')
    entry = git(base, 'ls-tree', head, '--', path, env=dict(os.environ, **extra))
    match = re.fullmatch(r'(\d{6}) (\w+) ([0-9a-f]{40})\t(.+)', entry)
    if not match or match[4] != path:
        return dict(path=path, reason='missing-at-head')
    if match[1] not in ('100644', '100755') or match[2] != 'blob':
        return dict(path=path, reason='not-regular-file')   # symlink, gitlink, directory
    result = dict(path=path, blob=match[3], mode='new' if change == 'ADDED' else 'replace')
    # The publisher's own new-file, prooflen and Credit/Source rules (trusted tools from base).
    from writer_publish import file_problem
    saved = {k: os.environ.get(k) for k in extra}
    os.environ.update(extra)
    try:
        reason = file_problem(Path(base), main, result)
    finally:
        for k, v in saved.items():
            if v is None:
                os.environ.pop(k, None)
            else:
                os.environ[k] = v
    return dict(path=path, reason=reason) if reason else result


def run_page(root, repo, budget, read=graphql, db=store, fetch=fetch_heads, prepare=prepare_file):
    root = Path(root)
    state = json.loads(db(STATE))
    try:
        return page(root, repo, budget, state, read, db, fetch, prepare)
    except (OverBudget, Throttled):
        raise
    except Exception:
        # Counted at this cursor: lenient from the 3rd, a new sweep from the 6th.
        try:
            db('SET synchronous_commit = on;\n'
               f"SELECT merger_handoff.pr_ingest_fail({int(state['generation'])});")
        except Exception:
            pass
        raise


def page(root, repo, budget, state, read, db, fetch, prepare):
    lenient = state['failures'] >= LENIENT_AFTER
    base = root / 'base'
    main = git(base, 'rev-parse', '--verify', 'HEAD^{commit}')
    # The sweep starts BEFORE its first read: a final page covers only that instant.
    if state.get('scan_started') is None:
        state.update(json.loads(db('SET synchronous_commit = on;\n'
                                   f"SELECT merger_handoff.pr_ingest_begin({int(state['generation'])});")))
    response = read(repo, QUERY, dict(cursor=state.get('cursor')), root, budget)
    edges, info = connection(response.get('pullRequests'), 'edges')
    last = timestamp(state['last_created']) if state.get('last_created') else None
    rows, numbers, truncated = [], set(), False
    for edge in edges:
        node = edge.get('node') if isinstance(edge, dict) else None
        if (not isinstance(node, dict) or not isinstance(edge.get('cursor'), str) or not edge['cursor']
                or type(node.get('number')) is not int or not 0 < node['number'] < 10**9):
            raise ValueError('invalid PR listing')
        created = timestamp(node.get('createdAt'))
        if node['number'] in numbers or last is not None and created < last:
            raise ValueError('PR listing is not in creation order')
        numbers.add(node['number'])
        last = created
        row = dict(pr=node['number'], created_at=node['createdAt'], draft=node.get('isDraft') is True,
                   head=None, files=[], cursor=edge['cursor'])
        if (not isinstance(node.get('headRefOid'), str) or not OID.fullmatch(node['headRefOid'])
                or type(node.get('isDraft')) is not bool):
            rows.append(dict(row, reason='invalid-pr'))
            continue
        row['head'] = node['headRefOid']
        try:
            row['listed'] = all_files(repo, node, root, budget, read)
        except Excluded as excluded:
            row['reason'] = excluded.reason
        except OverBudget:
            truncated = True
            break
        except READ_ERRORS:
            if not lenient:
                raise
            row['reason'] = 'files-unreadable'
        rows.append(row)
    wanted = [(r['pr'], r['head']) for r in rows if any(map(wants_blob, r.get('listed', [])))]
    unreadable, unresolved = fetch(root, wanted, budget, lenient) if wanted else ({}, set())
    if unresolved:
        truncated = True
        rows = rows[:next(i for i, r in enumerate(rows) if r['pr'] in unresolved)]
    if not rows and truncated:
        raise OverBudget('no PR fits this invocation')
    extra = dict(GIT_ALTERNATE_OBJECT_DIRECTORIES=str(root / 'pr-ingest.git/objects'), GIT_NO_LAZY_FETCH='1')
    for row in rows:
        for item in row.pop('listed', []):
            if wants_blob(item) and row['pr'] in unreadable:
                row['files'].append(dict(path=item['path'], reason=unreadable[row['pr']]))
                continue
            try:
                row['files'].append(prepare(base, main, row['head'], item, extra))
            except READ_ERRORS:
                if not lenient:
                    raise
                row['files'].append(dict(path=item['path'], reason='check-error'))
    complete = not truncated and not info['hasNextPage']
    next_cursor = rows[-1]['cursor'] if truncated else info['endCursor'] if info['hasNextPage'] else None
    payload = dict(generation=state['generation'], cursor=state.get('cursor'), main=main, complete=complete,
                   next_cursor=next_cursor, prs=[{k: v for k, v in r.items() if k != 'cursor'} for r in rows])
    answer = db('SET synchronous_commit = on;\n'
                f'SELECT merger_handoff.pr_ingest_page({literal(json.dumps(payload))}::jsonb);', timeout=60)
    files = [f for r in rows for f in r['files']]
    excluded = sum(1 for r in rows if r.get('reason')) + sum(1 for f in files if f.get('reason'))
    print(f'PR intake: {answer}: {len(rows)} PRs, {len(files)} files, {excluded} excluded', flush=True)
    return answer


def alert(db):
    lag = db("SELECT coalesce(extract(epoch FROM clock_timestamp() - through_at)::bigint::text, 'unknown') "
             'FROM merger_handoff.pr_ingest_state;')
    if lag == 'unknown' or int(lag) > ALERT_LAG:
        shown = lag if lag == 'unknown' else f'{int(lag) // 60} min'
        print(f'ALERT PR intake: coverage lags {shown} (> {ALERT_LAG // 60} min); '
              'pr_ingest_through() holds nothing until it catches up', flush=True)


def run(root, repo, pages, read=graphql, db=store, fetch=fetch_heads, budget=None):
    budget = budget or Budget()
    answers = []
    with (Path(root) / 'pr-ingest.lock').open('a') as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            return ['busy']
        throttled = False
        try:
            if not clear_stale_locks(root):   # a git process works in pr-ingest.git (or /proc cannot tell)
                answers.append('git-busy')
                throttled, pages = True, 0
            for _ in range(pages):
                if (Path(root) / 'budget_low').exists():
                    answers.append('budget_low')
                    break
                if not budget.page_fits():
                    answers.append('budget')
                    break
                try:
                    paused(root)   # before the run's first read too (and so between pages)
                    answer = run_page(root, repo, budget, read, db, fetch)
                except OverBudget:
                    answers.append('budget')
                    break
                except Throttled:
                    print('PR intake: stopped (rate limited, refused or paused)', flush=True)
                    answers.append('throttled')
                    throttled = True
                    break
                answers.append(answer)
                if answer == 'complete':
                    prune_refs(root, db)
                    break
            if not throttled:   # no gc while GitHub or the dispatcher asks for less load, or a git is busy
                collect(root)
        finally:
            try:
                alert(db)
            except Exception:   # pylint: disable=broad-except
                print('ALERT PR intake: coverage lag unknown (store unreadable)', flush=True)
    return answers


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root', type=Path)
    parser.add_argument('repository')
    parser.add_argument('--pages', type=int, default=1)
    args = parser.parse_args()
    if not re.fullmatch(r'[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+', args.repository) or not 1 <= args.pages <= 100:
        parser.error('invalid repository or page bound')
    current = mode(args.root)
    if current in ('off', 'shadow'):   # shadow: the listing ledger's (tools/pr_ledger.py, pr-ingest.yml)
        print('PR intake: off' if current == 'off' else 'PR intake: shadow is the listing ledger (pr-ingest.yml): '
              'blob mode runs on blobs only')
        return 0
    if current == 'use':
        print("PR intake: 'use' refused: nothing consumes the ledger yet (use shadow or off)", file=sys.stderr)
        return 2
    try:
        run(args.root, args.repository, args.pages)
    except Exception as error:   # pylint: disable=broad-except
        # Neither psql connection details nor a subprocess's untrusted output.
        print(f'PR intake: page not acknowledged ({type(error).__name__})', file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    sys.exit(main())
