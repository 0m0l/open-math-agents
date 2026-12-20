"""Read-only migration export against synthetic git history and recorded-shape GraphQL."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import unittest

TOOL = Path(__file__).resolve().parents[1] / 'tools' / 'hetzner_export.py'
DATE = '2026-12-19T13:00:00Z'
FILE = "proofs/answer'.lean"
TEXT = 'theorem answer : True := by trivial\r\n-- π\n'


def connection(items, cursor=None):
    return dict(nodes=items, totalCount=len(items), pageInfo=dict(hasNextPage=bool(cursor), endCursor=cursor))


def page(*items, cursor=None):
    return dict(repository=dict(nameWithOwner='lefttosolve2/open-math-agents',
                                pullRequests=connection(items, cursor)))


class Export(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.output = self.root / 'out.ndjson'
        stub = self.root / 'gh'
        stub.write_text("""#!/usr/bin/env python3
import json, pathlib, sys
query = json.load(sys.stdin)
host = ['--hostname','github.com'] if 'u0:user(' in query['query'] else []
assert sys.argv[1:] == ['api',*host,'graphql','--input','-']
with open('log', 'a') as log:
    print(json.dumps(query), file=log)
p = pathlib.Path('replies')
replies = json.loads(p.read_text())
reply = replies.pop(0)
p.write_text(json.dumps(replies))
print(json.dumps({'data':reply} if reply is not None else {'errors':[{'type':'FAIL'}]}))
""")
        stub.chmod(0o700)
        self.git('init', '-q')
        (self.root / 'statements').mkdir()
        (self.root / 'statements' / 'a.lean').write_text('example : True := by trivial')
        self.base = self.commit()
        (self.root / 'proofs').mkdir()
        (self.root / FILE).write_bytes(TEXT.encode())
        self.head = self.commit()
        # Working tree content must never enter a snapshot.
        (self.root / FILE).write_text('stale')
        self.node = dict(number=9, headRefOid=self.head, baseRefOid=self.base, baseRefName='main',
                         state='OPEN', isDraft=False, createdAt=DATE, author=dict(login='Alice', databaseId=912),
                         files=connection([dict(changeType='ADDED', path=FILE)]))
        self.filing = dict(pr=9, head=self.head, createdAt=DATE, path=FILE, filedAt=DATE)
        self.ledger(self.filing)

    def ledger(self, *rows, through='2026-12-19T14:00:00.000Z'):
        (self.root / 'cache.sqlite').unlink(missing_ok=True)
        meta = dict(repository='lefttosolve2/open-math-agents', storeGen=3, through=through, rows=len(rows))
        data = ''.join(json.dumps(row) + '\n' for row in (meta, *rows)).encode()
        (self.root / 'filings').write_bytes(data)
        self.pr_args = ['prs', '--state', 'cache.sqlite', '--repo', '.', '--through', DATE,
                        '--filings', 'filings', '--filings-sha256', hashlib.sha256(data).hexdigest()]

    def git(self, *args):
        return subprocess.check_output(['git', *args], cwd=self.root, text=True).strip()

    def commit(self):
        self.git('add', 'proofs' if (self.root / 'proofs').exists() else 'statements')
        self.git('-c', 'user.name=Tester', '-c', 'user.email=a@example.invalid', '-c', 'commit.gpgsign=false',
                 'commit', '-qm', 'sample')
        return self.git('rev-parse', 'HEAD')

    def check(self, args, responses=(), error=None):
        (self.root / 'replies').write_text(json.dumps(responses))
        result = subprocess.run([sys.executable, '-I', TOOL, *args, '--output', self.output],
                                text=True, capture_output=True, cwd=self.root,
                                env=dict(os.environ, PATH=str(self.root) + os.pathsep + os.environ['PATH']))
        if error:
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(error, result.stderr)
            self.assertFalse(self.output.exists())
            return result.stderr
        self.assertEqual(result.returncode, 0, result.stderr)
        rows = [json.loads(line) for line in self.output.read_text().splitlines()]
        summary = json.loads(result.stdout)
        self.assertEqual(summary['rows'], len(rows))
        self.assertEqual(summary['sha256'], hashlib.sha256(self.output.read_bytes()).hexdigest())
        self.assertEqual(self.output.stat().st_mode & 0o077, 0)
        return rows

    def test_pinned_catalogue(self):
        args = ['catalogue', '--repo', '.', '--commit']
        self.check(args + ['HEAD'], error='require full trusted')
        rows = self.check(args + [self.base])
        self.assertEqual([(r['kind'], r['path'], r['commit']) for r in rows],
                         [('catalogue', 'statements/a.lean', self.base)])

    def test_exact_filing_time_author_and_git_body(self):
        other = self.node | dict(number=10, files=connection([dict(changeType='ADDED', path='docs/test')]))
        late = self.node | dict(number=11, createdAt='2026-12-20T13:00:01Z')
        snapshot = page(self.node, other, late)
        rows = self.check(self.pr_args, [snapshot, snapshot])
        self.assertEqual(rows, [dict(kind='pr', pr=9, head=self.head, receivedAt=DATE[:-1] + '.000Z',
                                     handle='Alice', userId=912, path=FILE,
                                     gitBlob=self.git('rev-parse', f'{self.head}:{FILE}'),
                                     sha256=hashlib.sha256(TEXT.encode()).hexdigest(), content=TEXT)])

    def test_resume_from_only_complete_pages_then_recheck(self):
        self.check(self.pr_args, [page(self.node, cursor='next'), None], error='GraphQL read failed')
        self.assertEqual(len(self.check(self.pr_args, [page(), page(self.node)])), 1)
        requests = [json.loads(line) for line in (self.root / 'log').read_text().splitlines()]
        self.assertEqual([r['variables']['cursor'] for r in requests], [None, 'next', 'next', None])
        self.assertNotIn('changeType', requests[-1]['query'])

    def test_catch_up_reads_only_recent_pages_in_filing_order(self):
        cutoff = '2026-12-19T12:00:00Z'
        snapshot = page(self.node, self.node | dict(number=8), self.node | dict(number=7, createdAt=cutoff),
                        cursor='older')
        self.ledger(self.filing, self.filing | dict(pr=8))
        args = self.pr_args + ['--after', cutoff]
        rows = self.check(args, [snapshot, snapshot])
        self.assertEqual([r['pr'] for r in rows], [8, 9])
        requests = [json.loads(line) for line in (self.root / 'log').read_text().splitlines()]
        self.assertEqual(len(requests), 2)
        self.assertTrue(all('direction:DESC' in r['query'] for r in requests))
        self.output.unlink()
        self.check(self.pr_args, error='fresh inventory')

    def test_stale_snapshot_fails_closed(self):
        for changed in [page(), page(self.node | dict(headRefOid=self.base)),
                        page(self.node | dict(author=dict(login='Alice', databaseId=22)))]:
            (self.root / 'cache.sqlite').unlink(missing_ok=True)
            self.check(self.pr_args, [page(self.node), changed], error='snapshot changed')

    def test_requires_exact_review_of_mixed_draft_and_deleted_files(self):
        mixed = self.node | dict(number=10, files=connection([dict(changeType='ADDED', path=FILE),
                                                               dict(changeType='ADDED', path='tools/check.sh')]))
        deleted = self.node | dict(number=11, files=connection([dict(changeType='DELETED', path=FILE)]))
        draft = self.node | dict(number=12, isDraft=True)
        snapshot = page(self.node, mixed, deleted, draft)
        errors = self.check(self.pr_args, [snapshot], error='review exceptions')
        cases = [line for line in errors.splitlines() if line.startswith('{')]
        self.assertEqual([json.loads(s)['pr'] for s in cases], [10, 11, 12])
        (self.root / 'reviewed').write_text('\n'.join(cases))
        rows = self.check(self.pr_args + ['--reviewed', 'reviewed'], [snapshot])
        self.assertEqual([r['pr'] for r in rows], [9])

    def test_per_path_priority_and_same_millisecond_order(self):
        path = 'statements/a.lean'
        node = self.node | dict(files=connection([dict(changeType='ADDED', path=p) for p in (FILE, path)]))
        snapshot = page(node, self.node | dict(number=10))
        self.ledger(self.filing | dict(path=path),
                    self.filing | dict(filedAt='2026-12-19T13:02:00.123900Z'),
                    self.filing | dict(pr=10, filedAt='2026-12-19T13:02:00.123001Z'))
        rows = self.check(self.pr_args, [snapshot, snapshot])
        self.assertEqual([(r['pr'], r['path'], r['receivedAt']) for r in rows], [
            (9, path, '2026-12-19T13:00:00.000Z'), (10, FILE, '2026-12-19T13:02:00.123Z'),
            (9, FILE, '2026-12-19T13:02:00.123Z')])

    def test_reject_stale_or_inconsistent_priority(self):
        (self.root / 'filings').write_bytes(b'')
        self.check(self.pr_args, error='checksum mismatch')
        self.ledger(self.filing, through='2026-12-18T00:00:00.000Z')
        self.check(self.pr_args, error='incomplete PR ledger')
        for change in (dict(head=self.base), dict(path='proofs/b.lean'), dict(pr=True),
                       dict(filedAt='2026-12-17T00:00:00Z')):
            self.ledger(self.filing | change)
            self.check(self.pr_args, [page(self.node)], error='ledger')

    def test_incomplete_files(self):
        self.node['files']['totalCount'] = 2
        self.check(self.pr_args, [page(self.node)], error='files-incomplete')

    def test_reject_symlink(self):
        path = self.root / FILE
        path.unlink()
        path.symlink_to('../statements/a.lean')
        self.node['headRefOid'] = self.commit()
        self.ledger(self.filing | dict(head=self.node['headRefOid']))
        self.check(self.pr_args, [page(self.node)], error='non-regular')

    def test_user_id_must_match_and_key_list_must_be_complete(self):
        (self.root / 'accounts').write_text(json.dumps(dict(handle='alice', userId=912)))
        args = ['keys', '--accounts', 'accounts']
        key = 'ssh-ed25519 AAAA'
        user = dict(login='Alice', databaseId=912, publicKeys=dict(totalCount=1, nodes=[dict(key=key)]))
        self.check(args, [dict(u0=user | dict(databaseId=1))], error='identity changed')
        self.check(args, [dict(u0=user | dict(publicKeys=dict(totalCount=2, nodes=[])))], error='incomplete')
        start = time.time_ns() // 1_000_000
        rows = self.check(args, [dict(u0=user)])
        observed = rows[0].pop('observedAt')
        self.assertIs(type(observed), int)
        self.assertLessEqual(start, observed)
        self.assertLessEqual(observed, time.time_ns() // 1_000_000)
        self.assertEqual(rows, [dict(kind='keys', handle='Alice', userId=912, keys=[key])])


if __name__ == '__main__':
    unittest.main()
