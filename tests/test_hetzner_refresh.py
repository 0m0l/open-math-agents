"""Offline timer tests. Only the two fixture executables are on PATH."""
import fcntl
import hashlib
import json
import os
from pathlib import Path
import shutil
import sqlite3
import subprocess
import sys
import tempfile
import time
import unittest

TOOL = Path(__file__).resolve().parents[1] / 'tools' / 'hetzner_refresh.py'


class Refresh(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.accounts = self.root / 'accounts'
        self.accounts.write_text(''.join(json.dumps(dict(handle=f'User{i:03}', userId=i)) + '\n'
                                         for i in range(1, 106)))
        self.db = self.root / 'db'
        self.db.write_bytes(b'fixture database')
        self.called = self.root / 'called'
        self.stub('gh', r"""
import base64, json, os, re, sys, time
from pathlib import Path
assert sys.argv[1:] == ['api','--hostname','github.com','graphql','--input','-']
assert os.environ['GH_PROMPT_DISABLED'] == '1' and os.environ['GH_TOKEN'] == 'fixture-secret'
with open('calls', 'a') as log:
    print(time.time_ns() // 1_000_000, file=log)
print('fixture-secret', file=sys.stderr)
mode = Path('mode').read_text()
users = {}
errors = []
query = json.load(sys.stdin)['query']
aliases = re.findall(r'(u\d+):user\(login:"(user\d+)"\)', query)
assert query.count('publicKeys(first:100)') == len(aliases)
assert [alias for alias, _ in aliases] == [f'u{i}' for i in range(len(aliases))]
assert len(aliases) in (100, 5, 2)
for alias, handle in aliases:
    uid = int(handle[4:])
    keys = [] if uid == 2 or mode == "removed" else [dict(key='ssh-ed25519 AAAA fixture-secret')]
    if uid == 100:
        keys = [dict(key='ssh-ed25519 ' + base64.b64encode(bytes([i])).decode()) for i in range(100)]
    count = len(keys)
    if mode == 'outage': sys.exit(1)
    if mode == 'unscoped': errors.append(dict(message='fixture-secret'))
    if uid == 1 and mode == 'reassigned': uid = 999
    if uid == 1 and mode in ('partial-swap', 'partial-rename', 'bad-id'):
        errors.append(dict(path=[alias, 'publicKeys', 'nodes', 0, 'key']))
        if mode == 'partial-rename': handle = 'renamed'
        else: uid = 999
        if mode == 'bad-id': errors.append(dict(path=[alias, 'databaseId']))
    if mode == 'move':
        keys = [] if uid == 1 else [dict(key='ssh-ed25519 AAAA')]
        count = len(keys)
    if mode == 'mixed':
        if uid == 1: errors.append(dict(path=[alias, 'publicKeys']))
        if uid == 2: keys, count = [dict(key='ssh-ed25519 AAAB fixture-secret')], 1
    if (uid == 3 and mode == 'graphql') or (uid == 103 and mode == 'graphql-second'):
        errors.append(dict(path=[alias, 'publicKeys'], message='fixture-secret'))
    if uid == 105:
        if mode == 'missing': continue
        if mode == 'renamed': handle = 'newlogin'
        if mode == 'truncated': keys, count = keys * 101, 101
        if mode == 'duplicate': keys, count = keys * 2, 2
        if mode == 'badkey': keys = [dict(key='ssh-ed25519 A')]
        if mode == 'null':
            users[alias] = None
            continue
        if mode == 'error': sys.exit(1)
        if mode == 'partial': count += 1
        if mode == 'changed': uid += 1
        if mode == 'roster': Path('accounts').write_text('changed')
        if mode == 'db': Path('mode').replace('db')
    users[alias] = dict(login=handle, databaseId=uid, publicKeys=dict(nodes=keys, totalCount=count))
print(json.dumps(dict(data=users, errors=errors)))
if errors: sys.exit(1)
""")
        self.stub('node', r"""
import hashlib, os, stat, sys
from pathlib import Path
admin, db, action, staged, pin = sys.argv[1:]
assert Path(admin).parts[-3:] == ('tools','hetzner','admin.mjs')
assert Path(db).samefile('db') and action == 'refresh-keys'
assert 'GH_TOKEN' not in os.environ and 'GH_HOST' not in os.environ
path = Path(staged)
assert path.parent.parent.samefile('.')
assert stat.S_IMODE(path.parent.stat().st_mode) == 0o700
assert stat.S_IMODE(path.stat().st_mode) == 0o600
data = path.read_bytes()
assert hashlib.sha256(data).hexdigest() == pin
Path('called').write_bytes(data)
print('fixture-secret')
print('fixture-secret', file=sys.stderr)
if Path('mode').read_text() == 'rejected': sys.exit(1)
""")

    def stub(self, name, source):
        exe = self.root / name
        exe.write_text(f'#!{sys.executable}\n' + source)
        exe.chmod(0o700)

    def invoke(self, mode='ok'):
        (self.root / 'mode').write_text(mode)
        result = subprocess.run([sys.executable, '-IB', TOOL, '--accounts', 'accounts', '--db', 'db'],
                                cwd=self.root, text=True, capture_output=True,
                                env=dict(os.environ, PATH=str(self.root), GH_TOKEN='fixture-secret',
                                         GH_HOST='example.invalid'))
        self.assertNotIn('fixture-secret', result.stdout + result.stderr)
        self.assertFalse(list(self.root.glob('.ssh-refresh-*')))
        self.assertEqual(result.returncode == 0, mode in ('ok', 'removed'), result.stderr)
        return result

    def test_complete_private_snapshot(self):
        start = time.time_ns() // 1_000_000
        self.assertEqual(json.loads(self.invoke().stdout), {'accounts': 105})
        rows = [json.loads(line) for line in self.called.read_text().splitlines()]
        self.assertEqual([row['userId'] for row in rows], list(range(1, 106)))
        self.assertEqual(rows[1]['keys'], [])
        self.assertEqual(rows[0]['keys'], ['ssh-ed25519 AAAA fixture-secret'])
        self.assertEqual(len(rows[99]['keys']), 100)
        self.assertEqual(len({row['observedAt'] for row in rows[100:]}), 1)
        first, second = map(int, (self.root / 'calls').read_text().splitlines())
        self.assertTrue(start <= rows[0]['observedAt'] <= first <= rows[100]['observedAt'] <= second)
        self.assertEqual(len({row['observedAt'] for row in rows[:100]}), 1)

    def test_coordinator_add_and_remove(self):
        # Keep the fake gh as the only client. Run real Node against a disposable DB.
        node = self.root / 'node'
        node.unlink()
        node.symlink_to(shutil.which('node'))
        self.db.unlink()
        self.accounts.write_text('{"handle":"User001","userId":1}\n{"handle":"User002","userId":2}\n')
        admin = [node, TOOL.parent / 'hetzner/admin.mjs', self.db]
        subprocess.run(admin + ['init'], check=True, stdout=subprocess.DEVNULL)
        seed = self.root / 'seed'
        seed.write_text(''.join(json.dumps(dict(kind='keys', handle=f'User{i:03}', userId=i, keys=[],
                                               observedAt=time.time_ns() // 1_000_000)) + '\n' for i in [1, 2]))
        subprocess.run(admin + ['import', 'keys', seed, hashlib.sha256(seed.read_bytes()).hexdigest()],
                       check=True, stdout=subprocess.DEVNULL)
        db = sqlite3.connect(self.db)
        self.addCleanup(db.close)
        for mode, owners in [('ok', [1]), ('outage', [1]), ('mixed', [1, 2]), ('reassigned', []),
                             ('ok', [1]), ('bad-id', [1]), ('partial-swap', []), ('ok', [1]),
                             ('partial-rename', []), ('ok', [1]), ('move', []), ('removed', []), ('move', []), ('ok', [1])]:
            result = self.invoke(mode)
            if mode in ('mixed', 'reassigned'):
                self.assertIn('applied', result.stderr)
            if mode == 'move':
                self.assertIn('conflicting keys withheld', result.stderr)
            actual = db.execute("SELECT user_id FROM hz_keys WHERE type='ssh' AND revoked_at IS NULL ORDER BY user_id")
            self.assertEqual([row[0] for row in actual], owners)
        self.assertFalse(db.execute('SELECT 1 FROM hz_accounts WHERE user_id=999').fetchone())

    def test_degraded_refresh(self):
        for mode in ('graphql', 'graphql-second', 'error', 'partial', 'truncated', 'missing', 'renamed',
                     'null', 'badkey', 'duplicate', 'changed'):
            with self.subTest(mode=mode):
                result = self.invoke(mode)
                self.assertIn('applied', result.stderr)
                self.assertNotIn('user', result.stderr.lower())
                counts = json.loads(result.stderr[result.stderr.index('{'):])
                uid = {'graphql': 3, 'graphql-second': 103}.get(mode, 105)
                mismatch = mode in ('changed', 'renamed')
                unavailable = list(range(101, 106)) if mode == 'error' else ([] if mismatch else [uid])
                self.assertEqual(counts, dict(accounts=105, unavailable=len(unavailable),
                                             mismatched=int(mismatch)))
                rows = [json.loads(line) for line in self.called.read_text().splitlines()]
                self.called.unlink()
                self.assertEqual([row['userId'] for row in rows], list(range(1, 106)))
                self.assertTrue(rows[0]['keys'])
                self.assertEqual(rows[1]['keys'], [])
                self.assertEqual([r['userId'] for r in rows if r.get('unavailable')], unavailable)
                affected = rows[uid - 1]
                self.assertIs(type(affected.pop('observedAt')), int)
                self.assertEqual(affected, dict(kind='keys', handle=f'User{uid:03}', userId=uid) |
                                 (dict(keys=[]) if mismatch else dict(unavailable=True)))

    def test_no_updates(self):
        for mode in ('outage', 'unscoped', 'roster'):
            with self.subTest(mode=mode):
                self.invoke(mode)
                self.assertFalse(self.called.exists())

    def test_database_replaced(self):
        self.invoke('db')
        self.assertFalse(self.called.exists())

    def test_admin_rejection(self):
        self.assertIn('coordinator', self.invoke('rejected').stderr)
        self.assertTrue(self.called.exists())

    def test_overlap_and_missing_database(self):
        with self.accounts.open('rb') as roster:
            fcntl.flock(roster, fcntl.LOCK_EX)
            self.assertIn('busy', self.invoke('locked').stderr)
        self.db.rename(self.root / 'original')
        self.invoke('missing')
        self.db.symlink_to('original')
        self.invoke('symlink')
        self.assertFalse((self.root / 'calls').exists())
        self.assertFalse(self.called.exists())


if __name__ == '__main__':
    unittest.main()
