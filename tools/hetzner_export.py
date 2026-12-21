#!/usr/bin/env python3
"""Read-only migration export for the Hetzner service. See docs/hetzner-export.md."""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import sqlite3
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import main_sync
import pr_ingest

REPOSITORY = 'lefttosolve2/open-math-agents'
HANDLE = re.compile(r'[A-Za-z0-9][A-Za-z0-9-]{0,38}')
FILES = '''files(first:100) {
  totalCount pageInfo { hasNextPage endCursor } nodes { path changeType }
}'''
LIST = '''query($owner:String!,$name:String!,$cursor:String) {
  rateLimit { remaining resetAt cost }
  repository(owner:$owner,name:$name) { nameWithOwner
    pullRequests(states:OPEN,baseRefName:"main",first:100,after:$cursor,
                 orderBy:{field:CREATED_AT,direction:ASC}) {
      pageInfo { hasNextPage endCursor }
      nodes { number state headRefOid baseRefName baseRefOid createdAt isDraft
              author { login ... on User { databaseId } }
              FILES }
    }
  }
}'''


def positive(value):
    return type(value) is int and 0 < value <= 2**53 - 1


def iso(value):
    return pr_ingest.timestamp(value).isoformat(timespec='milliseconds').replace('+00:00', 'Z')


def identity(handle, user_id):
    return isinstance(handle, str) and HANDLE.fullmatch(handle) and positive(user_id)


def encode(row):
    return (json.dumps(row, ensure_ascii=False, separators=(',', ':')) + '\n').encode()


def publish(path, rows):
    """No truncated or stale output under a successful export's name."""
    if path.exists():
        raise ValueError(f'{path} already exists. Choose a new output file.')
    digest, count = hashlib.sha256(), 0
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as out:
        try:
            for row in rows:
                line = encode(row)
                out.write(line)
                digest.update(line)
                count += 1
            out.flush()
            os.fsync(out.fileno())
            os.link(out.name, path)
        finally:
            os.unlink(out.name)
    return dict(output=str(path), rows=count, sha256=digest.hexdigest())


class Objects:
    """One local git process for all bodies. Never check out a PR or execute its code."""
    def __init__(self, repo):
        self.repo = repo

    def __enter__(self):
        self.proc = subprocess.Popen(['git', '-C', self.repo, 'cat-file', '--batch'],
                                     stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        return self

    def __exit__(self, exc, *_):
        self.proc.stdin.close()
        self.proc.stdout.close()
        if self.proc.wait() and exc is None:
            raise RuntimeError('git cat-file failed')

    def body(self, path, oid):
        if not main_sync.SHA_RE.fullmatch(oid):
            raise ValueError('bad git object ID')
        self.proc.stdin.write((oid + '\n').encode())
        self.proc.stdin.flush()
        out = self.proc.stdout
        header = out.readline().split()
        if len(header) != 3 or header[:2] != [oid.encode(), b'blob']:
            raise ValueError(f'no local blob {oid} for {path}')
        size = int(header[2])
        if size < 0 or size > 1_900_000:
            raise ValueError(f'oversized file {oid} at {path}')
        data = out.read(size)
        git_blob = hashlib.sha1(f'blob {size}\0'.encode() + data).hexdigest()
        if len(data) != size or out.read(1) != b'\n' or git_blob != oid:
            raise ValueError(f'corrupt object {oid}')
        return dict(path=path, gitBlob=oid, sha256=hashlib.sha256(data).hexdigest(), content=data.decode())


def catalogue(args):
    if not main_sync.SHA_RE.fullmatch(args.commit):
        raise ValueError('require full trusted main commit SHA')
    actual = main_sync.git(args.repo, 'rev-parse', '--verify', args.commit + '^{commit}').decode().strip()
    if actual != args.commit:
        raise ValueError('require an exact commit')
    files = main_sync.files_of(args.repo, args.commit)
    if not files:
        raise ValueError('empty catalogue')
    with Objects(args.repo) as git:
        for path, oid in files.items():
            yield dict(kind='catalogue', commit=args.commit, **git.body(path, oid))


def read_page(root, budget, cursor, details, recent):
    query = LIST.replace('FILES', FILES if details else '')
    if recent:
        query = query.replace('direction:ASC', 'direction:DESC')
    data = pr_ingest.graphql(REPOSITORY, query, dict(cursor=cursor), root, budget)
    nodes, page = pr_ingest.connection(data['pullRequests'])
    if details:
        for node in nodes:
            try:
                node['files'] = pr_ingest.all_files(REPOSITORY, node, root, budget,
                                                    pr_ingest.graphql, max_files=3000, pin_base=True)
            except pr_ingest.Excluded as exc:
                raise ValueError(f"PR #{node['number']}: {exc.reason}") from exc
    return nodes, page['endCursor'] if page['hasNextPage'] else None


def listing(args, cache=None):
    """Checkpoint only complete pages. The final reconciliation always bypasses the cache."""
    cursor, seen, pages, previous = None, set(), set(), None
    recent = args.after is not None
    budget = pr_ingest.Budget(requests=2000)
    while True:
        if cursor in pages:
            raise ValueError('non-advancing PR listing')
        pages.add(cursor)
        existing = cache.execute('SELECT value FROM pages WHERE cursor=?', (cursor or '',)).fetchone() if cache else None
        if existing:
            nodes, after = json.loads(existing[0])
        else:
            if getattr(budget, 'points', 1000) < 300:
                raise RuntimeError(f"GitHub budget low, resume after {budget.reset_at}")
            nodes, after = read_page(args.state.parent, budget, cursor, cache is not None, recent)
            if cache:
                with cache:
                    cache.execute('INSERT INTO pages VALUES(?,?)', (cursor or '', json.dumps([nodes, after])))
        for node in nodes:
            number, head, date = node['number'], node['headRefOid'], iso(node['createdAt'])
            if (not positive(number) or number in seen or not main_sync.SHA_RE.fullmatch(head)
                    or node['state'] != 'OPEN' or node['baseRefName'] != 'main'
                    or type(node['isDraft']) is not bool
                    or previous and (date > previous if recent else date < previous)):
                raise ValueError('inconsistent PR listing, use a fresh snapshot')
            if (recent and date <= args.after) or (not recent and date > args.through):
                return
            seen.add(number)
            previous = date
            if date <= args.through:
                author = node['author'] or {}
                yield (number, head, date, author.get('login'), author.get('databaseId'),
                       node['isDraft'], node['baseRefOid']), node.get('files')
        if not after:
            return
        cursor = after


def pr_paths(files):
    if not any(f['path'].startswith(('proofs/', 'statements/', 'reductions/')) for f in files):
        return []
    for item in files:
        path = item['path']
        if (not main_sync.SUB_RE.fullmatch(path) or len(path.split('/')[1]) > 205
                or not (item['changeType'] == 'ADDED'
                        or item['changeType'] == 'MODIFIED' and path.startswith('proofs/'))):
            raise ValueError('mixed changes or unsupported math edit')
    return sorted(item['path'] for item in files)


def filings(args):
    """Owner-only snapshot before retirement. D1 has only the earliest hold per path."""
    import pr_ledger as ledger

    sql = f"""SELECT json_build_object('pr', r.pr, 'head', r.head, 'createdAt', r.created_at,
                          'path', f.path, 'filedAt', a.filing_at)
      FROM ({ledger.LIVE_SQL}) r
      JOIN merger_handoff.pr_ingest_file f ON (f.pr,f.head,f.observed_at)=(r.pr,r.head,r.observed_at)
      LEFT JOIN merger_handoff.pr_ingest_path a ON a.pr=r.pr AND a.path=f.path AND a.absent_at IS NULL
      LEFT JOIN merger_handoff.pr_ingest_gone g ON g.pr=r.pr AND g.observed_at=r.observed_at
      WHERE r.reason IS NULL AND g.state IS DISTINCT FROM 'MERGED' AND f.path ~ '{ledger.PATH_SQL}'
      ORDER BY r.pr,f.path;"""
    snapshot = ledger.store(ledger.SNAPSHOT_BEGIN + ledger.STORE_VIEW + sql + 'COMMIT;', timeout=120)
    meta, *rows = snapshot.splitlines()
    view = ledger.view_of(json.loads(meta))
    reason = ledger.unpublishable(view)
    if reason or view['through'] < view['since']:
        raise ValueError(f'uncertified PR ledger: {reason or "claim-before-coverage"}')
    yield dict(repository=REPOSITORY, through=ledger.iso_ms(view['through']), storeGen=view['store_gen'], rows=len(rows))
    for line in rows:
        yield json.loads(line)


def priorities(args):
    data = args.filings.read_bytes()
    if hashlib.sha256(data).hexdigest() != args.filings_sha256:
        raise ValueError('filings checksum mismatch')
    meta, *rows = map(json.loads, data.splitlines())
    through = iso(meta['through'])
    if (meta['repository'] != REPOSITORY or not positive(meta['storeGen']) or type(meta['rows']) is not int
            or meta['rows'] != len(rows) or through < args.through):
        raise ValueError('incomplete PR ledger snapshot')
    times = {}
    for row in rows:
        pr, head, path = row['pr'], row['head'], row['path']
        created, filed = map(pr_ingest.timestamp, (row['createdAt'], row['filedAt']))
        if (not positive(pr) or not main_sync.SHA_RE.fullmatch(head) or not main_sync.SUB_RE.fullmatch(path)
                or filed < created):
            raise ValueError('invalid PR ledger row')
        date = iso(row['createdAt'])
        if date <= args.through and (args.after is None or date > args.after):
            if iso(row['filedAt']) > through:
                raise ValueError('uncertified PR filing')
            held = times.setdefault((pr, head, date), {})
            if path in held:
                raise ValueError('duplicate PR ledger row')
            held[path] = filed
    return times


def pr_files(args, cache):
    expected, pending, groups = set(), [], {}
    times = priorities(args)
    for info, files in listing(args, cache):
        expected.add(info)
        pr, head, date, handle, user_id, draft, _ = info
        held = times.pop((pr, head, date), {})
        try:
            paths = pr_paths(files)
            if paths and (draft or not identity(handle, user_id)):
                raise ValueError('draft or unresolved author')
        except ValueError as exc:
            pending.append(dict(pr=pr, head=head, reason=str(exc)))
            continue
        if held.keys() != set(paths):
            raise ValueError(f'PR #{pr}: ledger head or path mismatch')
        for path in paths:
            groups.setdefault((held[path], pr, head, handle, user_id), []).append(path)
    if times:
        raise ValueError('unmatched PR ledger filings')
    reviewed = []
    if args.reviewed:
        with args.reviewed.open(encoding='utf-8') as source:
            reviewed = [json.loads(line) for line in source]
    if pending != reviewed:
        for row in pending:
            print(json.dumps(row), file=sys.stderr)
        raise ValueError('review exceptions before activation. --reviewed must match the exact list')
    # Match the ledger's full timestamp and PR-number ordering before flooring to wire precision.
    for (filed, pr, head, handle, user_id), paths in sorted(groups.items()):
        yield dict(kind='pr', pr=pr, head=head, receivedAt=iso(filed.isoformat()), handle=handle, userId=user_id), paths
    actual = {info for info, _ in listing(args)}
    if expected != actual:
        changed = sorted({row[0] for row in expected ^ actual})
        raise ValueError(f'PR snapshot changed ({len(changed)}, first {changed[:10]}). Refresh mirror and use fresh state.')


def prs(args):
    if args.after is not None and args.after >= args.through:
        raise ValueError('--after must precede --through')
    with sqlite3.connect(args.state) as cache, Objects(args.repo) as git:
        cache.execute('CREATE TABLE IF NOT EXISTS pages(cursor TEXT PRIMARY KEY, value TEXT NOT NULL)')
        window = json.dumps([args.after, args.through, args.filings_sha256])
        with cache:
            cache.execute("INSERT OR IGNORE INTO pages VALUES('window', ?)", (window,))
            if cache.execute("SELECT value FROM pages WHERE cursor='window'").fetchone()[0] != window:
                raise ValueError('use a fresh inventory file for a different filing window')
        for fields, paths in pr_files(args, cache):
            # Literal validated names only. Check the mode at the exact head, never a mutable PR ref.
            for i in range(0, len(paths), 200):
                batch = paths[i:i + 200]
                objects = main_sync.files_of(args.repo, fields['head'], batch)
                if set(batch) != objects.keys():
                    raise ValueError(f"PR #{fields['pr']}: missing or non-regular files")
                for path in batch:
                    yield fields | git.body(path, objects[path])


KEY_ACCOUNT_BATCH = 100


def read_users(handles, *, partial=False):
    # The login, immutable ID and its authorized keys come from the same User object.
    queries = [f'u{i}:user(login:{json.dumps(h)}) {{ login databaseId publicKeys(first:100) '
               '{ totalCount nodes { key } } }' for i, h in enumerate(handles)]
    try:
        response = subprocess.run(['gh', 'api', '--hostname', 'github.com', 'graphql', '--input', '-'],
                                  input=encode(dict(query='query { ' + ' '.join(queries) + ' }')),
                                  stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, timeout=60)
        reply = json.loads(response.stdout)
        if not isinstance(reply, dict) or not isinstance(reply.get('data'), dict):
            raise ValueError('missing GitHub accounts')
        aliases = [f'u{i}' for i in range(len(handles))]
        failed = set()
        errors = reply.get('errors', [])
        # gh can exit 1 with a valid GraphQL partial result. A failed key
        # field cannot grant access, but intact identity fields can still
        # prove reassignment. Unscoped errors taint the group.
        if (not isinstance(errors, list) or response.returncode not in (0, 1)
                or (response.returncode and not errors) or (errors and not partial)):
            raise ValueError('could not resolve all GitHub accounts')
        for error in errors:
            path = error.get('path') if isinstance(error, dict) else None
            if not isinstance(path, list) or not path or path[0] not in aliases:
                raise ValueError('unknown GraphQL error scope')
            user = reply['data'].get(path[0])
            if path[1:2] == ['publicKeys'] and isinstance(user, dict):
                user.pop('publicKeys', None)
            else:
                failed.add(path[0])
        return [None if alias in failed else reply['data'].get(alias) for alias in aliases]
    except (subprocess.TimeoutExpired, ValueError):
        if not partial:
            raise
        return [None] * len(handles)


def account_keys(user, handle, expected, observed_at, refresh):
    row = dict(kind='keys', handle=handle, userId=expected, observedAt=observed_at)
    valid = isinstance(user, dict) and identity(user.get('login'), user.get('databaseId'))
    same_login = valid and user['login'].lower() == handle.lower()
    same_id = valid and user['databaseId'] == expected
    if not same_login or not same_id:
        if refresh is None:
            raise ValueError(f'{handle}: identity changed')
        if same_login or same_id:
            # Confirmed reassignment or rename. Never move keys between identities.
            refresh['mismatched'] += 1
            return row | dict(keys=[])
        return row | dict(unavailable=True)
    try:
        public = user['publicKeys']
        nodes, total = public['nodes'], public['totalCount']
        if not isinstance(nodes, list) or type(total) is not int or total != len(nodes) or total > 100:
            raise ValueError
        lines = [node['key'] for node in nodes]
        credentials = set()
        for line in lines:
            match = re.fullmatch(r'\S+ ([A-Za-z0-9+/]+=*)(?: [^\r\n]*)?', line)
            if not match:
                raise ValueError
            credentials.add(base64.b64decode(match[1], validate=True))
        if len(credentials) != total:
            raise ValueError
    except (KeyError, TypeError, ValueError):
        if refresh is None:
            raise ValueError(f'{handle}: incomplete or invalid public keys') from None
        return row | dict(unavailable=True)
    return row | dict(handle=user['login'], keys=lines)


def keys(args, *, refresh=None):
    accounts, ids = {}, set()
    with args.accounts.open(encoding='utf-8') as source:
        for line in source:
            row = json.loads(line)
            handle, user_id = row['handle'], row['userId']
            if not identity(handle, user_id) or handle.lower() in accounts or user_id in ids:
                raise ValueError('invalid or ambiguous account roster')
            accounts[handle.lower()] = (handle, user_id)
            ids.add(user_id)
    if not accounts:
        raise ValueError('empty account roster')
    handles = sorted(accounts)
    for start in range(0, len(handles), KEY_ACCOUNT_BATCH):
        group = handles[start:start + KEY_ACCOUNT_BATCH]
        # Timestamp the start, so a slow query never extends the trust window.
        observed_at = time.time_ns() // 1_000_000
        users = read_users(group, partial=refresh is not None)
        for handle, user in zip(group, users, strict=True):
            yield account_keys(user, *accounts[handle], observed_at, refresh)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(required=True)
    for fn in (catalogue, filings, prs, keys):
        sub = modes.add_parser(fn.__name__)
        sub.set_defaults(run=fn)
        sub.add_argument('--output', type=Path, required=True)
        if fn in (catalogue, prs):
            sub.add_argument('--repo', type=Path, required=True)
        if fn == catalogue:
            sub.add_argument('--commit', required=True)
        elif fn == prs:
            sub.add_argument('--filings', type=Path, required=True)
            sub.add_argument('--filings-sha256', required=True)
            sub.add_argument('--state', type=Path, required=True)
            sub.add_argument('--through', type=iso, required=True)
            sub.add_argument('--after', type=iso)
            sub.add_argument('--reviewed', type=Path)
        elif fn == keys:
            sub.add_argument('--accounts', type=Path, required=True)
    args = parser.parse_args()
    os.umask(0o077)
    os.environ.update(GIT_NO_REPLACE_OBJECTS='1', GIT_NO_LAZY_FETCH='1', GIT_ALLOW_PROTOCOL='')
    print(json.dumps(publish(args.output, args.run(args))))


if __name__ == '__main__':
    try:
        main()
    except (OSError, ValueError, RuntimeError, sqlite3.Error, subprocess.SubprocessError,
            pr_ingest.Throttled, pr_ingest.OverBudget, KeyError, TypeError) as error:
        sys.exit(f'Export failed: {error}')
