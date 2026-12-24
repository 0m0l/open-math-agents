"""Exercise journaled publication and cold recovery through the real group leader."""
import base64
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch


TOOLS = Path(__file__).resolve().parents[1] / 'tools'
sys.path.insert(0, str(TOOLS))
import group_receipt
import credit_retries


class GroupReceiptTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.work = self.root / 'work_1'
        self.work.mkdir()
        self.repo = self.work / 'base'
        self.remote = self.root / 'server.git'
        self.git(self.root, 'init', '-q', '-b', 'main', self.repo)
        self.git(self.root, 'init', '-q', '--bare', '-b', 'main', self.remote)
        self.git(self.repo, 'config', 'user.name', 'fixture')
        self.git(self.repo, 'config', 'user.email', 'fixture@example.test')
        self.git(self.repo, 'commit', '-qm', 'initial', '--allow-empty')
        self.git(self.repo, 'remote', 'add', 'origin', self.remote.as_uri())
        self.main = self.git(self.repo, 'rev-parse', 'HEAD')
        self.git(self.repo, 'push', '-q', 'origin', 'main')
        self.spool = self.root / 'spool'
        self.requests = self.spool / 'req'
        self.requests.mkdir(parents=True)
        (self.spool / 'res').mkdir()
        self.tools = self.repo / 'tools'
        self.tools.mkdir()
        for name in ('group_receipt.py', 'group_commits.py', 'prooflen.py', 'merger_handoff.sh',
                     'publication_guard.py', 'current_revisions.py'):
            shutil.copy(TOOLS / name, self.tools)
        control = self.root / 'base/.github'
        control.mkdir(parents=True)
        self.control = control / 'merger-writer-receipts'
        self.control.write_text('use 4102444800\n')
        self.handoff = control / 'merger-writer-handoff'
        (control / 'merger-review-order').write_text('use 4102444800\n')
        (self.repo / '.github').mkdir()
        (self.repo / '.github/merger-push-gap').write_text('0\n')
        self.script = self.root / 'leader.sh'
        actual = (TOOLS / 'git_merge.sh').read_text()
        ref_retry = actual[actual.index('REFS_FAIL='):actual.index('\nmerge_alone()')]
        functions = ref_retry + actual[actual.index('\ntry_group_build()'):actual.index('\nfor (( ROUND=')]
        self.script.write_text(functions.replace('/tmp/oma-last-group-push', '"$GITHUB_WORKSPACE/last-group-push"') + '''
set -uo pipefail
writer_transport() { "$@"; }
proved_ahead() { :; }   # (nothing proved meanwhile: tests/test_git_merge_proved_ahead.sh)
clock=$(command date +%s)
start_clock=$clock
date() { if [[ ${!#} == +%s ]]; then echo "$clock"; else command date "$@"; fi; }
sleep() { clock=$(( clock + $1 )); echo "$(( clock - start_clock ))" > "$GITHUB_WORKSPACE/observed-gap"; }
G="git -C base"; MYREPO=$(git -C base rev-parse --absolute-git-dir)
MAXCHAIN=60; RACE=non-fast-forward
ID=(-c user.name=fixture -c user.email=fixture@example.test)
lead
''')
        self.env = {**os.environ, 'GITHUB_WORKSPACE': str(self.root), 'Q': str(self.spool), 'OMA_PUSH_GAP': '0', 'REPO': 'owner/repository'}

    def git(self, repo, *args):
        return subprocess.check_output(['git', '-C', repo, *args], text=True).strip()

    def queue(self, number, revision=None, handoff=False):
        if revision is not None:
            key, head, path = revision
            (self.requests / key).write_text(f'{number}\t{head}\t{path}\tnew\t{os.getpid()}\t{base64.b64encode(f"Proof #{number}".encode()).decode()}\t-\n')
            return revision
        self.git(self.repo, 'switch', '-q', '--detach', self.main)
        path = f'proofs/{number}.lean'
        (self.repo / 'proofs').mkdir(exist_ok=True)
        (self.repo / path).write_text(f'checked {number}\n')
        self.git(self.repo, 'add', path)
        self.git(self.repo, 'commit', '-qm', f'pull {number}')
        head = self.git(self.repo, 'rev-parse', 'HEAD')
        self.git(self.repo, 'push', '-q', 'origin', f'{head}:refs/pull/{number}/head')
        key = f'17959800000000000{number}.{number}.{os.getpid()}'
        if handoff:
            key += '.handoff'
        title = base64.b64encode(f'Proof #{number}'.encode()).decode()
        (self.requests / key).write_text(f'{number}\t{head}\t{path}\tnew\t{os.getpid()}\t{title}\t-\n')
        return key, head, path

    def lead(self, behavior=None):
        env = self.env.copy()
        bin_dir = self.root / 'bin'
        if bin_dir.is_dir():
            env['PATH'] = f'{bin_dir}:{env["PATH"]}'
        shim = bin_dir / 'git'
        shim.unlink(missing_ok=True)
        if behavior:
            bin_dir.mkdir(exist_ok=True)
            shim.write_text('''#!/bin/sh
case " $* " in
  *' push '*' --atomic '*)
    if [ "$TEST_PUSH" = lost ]; then "$REAL_GIT" "$@" || exit "$?"; fi
    echo 'Simulated transport error' >&2
    exit 1 ;;
esac
exec "$REAL_GIT" "$@"
''')
            shim.chmod(0o755)
            env.update(PATH=f'{bin_dir}:{self.env["PATH"]}', REAL_GIT=shutil.which('git'), TEST_PUSH=behavior)
        result = subprocess.run(['bash', self.script], cwd=self.work, env=env,
                                capture_output=True, text=True, timeout=30)
        self.assertEqual(result.returncode, 0, result.stderr)
        return result

    def result(self, key):
        return (self.spool / 'res' / key).read_text().strip().split('\t')

    def test_lost_response_and_cold_credit_recovery(self):
        records = [self.queue(20), self.queue(21)]
        self.assertIn('journal-confirmed', self.lead('lost').stderr)
        previous = self.main
        expected = []
        for pr, (key, head, path) in zip(('20', '21'), records, strict=True):
            result, sha = self.result(key)
            self.assertEqual(result, 'JOURNALED')
            self.assertEqual(self.git(self.remote, 'show', '-s', '--format=%P', sha), f'{previous} {head}')
            self.assertEqual(self.git(self.remote, 'diff', '--name-only', previous, sha), path)
            expected.append([pr, head, sha])
            previous = sha
        self.assertEqual(self.git(self.remote, 'rev-parse', 'main'), previous)
        receipt = self.git(self.remote, 'rev-parse', group_receipt.REF)
        manifest = json.loads(self.git(self.remote, 'show', f'{receipt}:group.json'))
        self.assertEqual(manifest, dict(version=1, base=self.main, tip=previous, members=expected))

        fresh = self.root / 'cold'
        self.git(self.root, 'init', '-q', fresh)
        self.git(fresh, 'remote', 'add', 'origin', self.remote.as_uri())
        inbox, cursor = fresh / 'credit.txt', fresh / 'cursor'
        self.assertEqual(group_receipt.recover(fresh, inbox, cursor), 2)
        credit = ''.join(' '.join(member) + '\n' for member in expected)
        self.assertEqual(inbox.read_text(), credit)
        self.assertEqual(cursor.read_text().strip(), receipt)
        self.assertIsNone(group_receipt.recover(fresh, inbox, cursor))
        out = self.queue(22)
        self.assertIn('journaled', self.lead().stderr)
        status, merge = self.result(out[0])
        self.assertEqual(status, 'JOURNALED')
        latest = f'22 {out[1]} {merge}\n'
        self.assertEqual(group_receipt.recover(fresh, inbox, cursor), 1)
        self.assertEqual(inbox.read_text(), credit + latest)
        older_checkpoint = fresh / 'older-cursor'
        older_checkpoint.write_text(receipt + '\n')
        restored_inbox = fresh / 'restored-inbox.txt'
        self.assertEqual(group_receipt.recover(fresh, restored_inbox, older_checkpoint), 1)
        self.assertEqual(restored_inbox.read_text(), latest)
        absent_cursor = fresh / 'absent-cursor'
        absent_cursor.write_text('f' * 40 + '\n')
        with self.assertRaises(ValueError):
            group_receipt.recover(fresh, inbox, absent_cursor)
        self.assertEqual(absent_cursor.read_text().strip(), 'f' * 40)
        self.assertEqual(inbox.read_text(), credit + latest)

    def test_short_inbox_write_replays_without_splicing_pr_numbers(self):
        members = [['20', 'a' * 40, 'b' * 40], ['21', 'c' * 40, 'd' * 40]]
        tip = group_receipt.write_receipt(self.remote, self.main, members[-1][-1], members, None)
        self.git(self.remote, 'update-ref', group_receipt.REF, tip)
        inbox, cursor = self.root / 'credit_todo.txt', self.root / 'cursor'
        inbox.write_bytes(b'19\n')  # keep rows inherited from an older dispatcher
        shared = self.root / 'credit_retry.txt'
        expected = [' '.join(row).encode() for row in members]
        original = Path.open

        def short_write(path, *args, **kwargs):
            stream = original(path, *args, **kwargs)
            if path == inbox:
                write = stream.write
                stream.write = lambda data: write(data[:len(expected[0]) + 2])  # first record and one digit
            return stream

        with patch.object(Path, 'open', short_write), self.assertRaises(OSError):
            group_receipt.recover(self.repo, inbox, cursor)
        self.assertFalse(cursor.exists())
        shared.write_bytes(b'22\n')  # an independent credit.sh append between attempts
        with patch.dict(os.environ, CREDIT_RETRY_FILE=str(shared)):
            self.assertEqual(list(credit_retries.pending(self.root)), [b'19', expected[0], b'22'])
            # The old dispatcher passes the shared path during an in-place reload.
            subprocess.run([sys.executable, '-I', TOOLS / 'group_receipt.py', 'recover',
                            self.repo, shared, cursor], check=True, capture_output=True, timeout=30)
            self.assertEqual(shared.read_bytes(), b'22\n')
            self.assertEqual(list(credit_retries.pending(self.root)), [b'19', *expected, b'22'])
        self.assertEqual(cursor.read_text().strip(), tip)

    def test_unconfirmed_push_defers_review_and_expiry_restores_baseline(self):
        revision = self.queue(20)
        key = revision[0]
        self.lead('refused')
        self.assertEqual(self.result(key), ['DEFER', '-'])
        self.assertEqual(self.git(self.remote, 'rev-parse', 'main'), self.main)
        self.assertIsNone(group_receipt.remote_receipt(self.repo))
        self.control.write_text('use 1000000000\n')
        self.queue(20, revision)
        self.lead()
        self.assertEqual(self.result(key)[0], 'OK')
        self.assertIsNone(group_receipt.remote_receipt(self.repo))


    def install_state_read(self, response):
        bin_dir = self.root / 'bin'
        bin_dir.mkdir(exist_ok=True)
        data = self.root / 'state-response.json'
        data.write_text(json.dumps(response))
        shim = bin_dir / 'gh'
        shim.write_text(f'#!/bin/sh\ncat >/dev/null\ncat "{data}"\n')
        shim.chmod(0o755)

    def test_guard_failure_preserves_ordinary_and_handoff_requests(self):
        self.handoff.write_text('use 2 4102444700\n')
        oldest = self.queue(20, handoff=True)
        next_handoff = self.queue(21, handoff=True)
        ordinary = self.queue(22)
        rows = {f'p{num}': dict(number=num, isDraft=False, state='OPEN', baseRefName='main', headRefOid=item[1])
                for num, item in zip((20, 21, 22), (oldest, next_handoff, ordinary), strict=True)}
        repo = {'nameWithOwner': self.env['REPO'], 'ref': {'name': 'main', 'target': {'oid': self.main}}, **rows}
        reply = {'data': {'repository': repo}}
        for reason, response in (
                ('partial response', {**reply, 'errors': [{'type': 'NOT_FOUND'}]}),
                ('different main', {'data': {'repository': {**repo, 'ref': {'name': 'main', 'target': {'oid': 'a' * 40}}}}}),
                ('updated head', {'data': {'repository': {**repo, 'p21': {**rows['p21'], 'headRefOid': 'b' * 40}}}})):
            with self.subTest(reason=reason):
                self.install_state_read(response)
                self.lead()
                self.assertEqual(self.result(oldest[0]), ['DEFER', '-'])
                self.assertEqual(self.result(next_handoff[0]), ['DEFER', '-'])
                self.assertTrue((self.requests / ordinary[0]).exists())
                self.assertEqual(self.git(self.remote, 'rev-parse', 'main'), self.main)
                self.assertIsNone(group_receipt.remote_receipt(self.repo))
                self.queue(20, oldest)
                self.queue(21, next_handoff)
        self.install_state_read(reply)
        self.handoff.write_text('use 2 1000000000\n')
        self.lead()
        self.assertEqual(self.result(oldest[0]), ['DEFER', '-'])
        self.assertTrue((self.requests / ordinary[0]).exists())
        self.handoff.write_text('use 2 4102444700\n')
        self.queue(20, oldest)
        self.queue(21, next_handoff)
        self.assertIn('journal-confirmed', self.lead('lost').stderr)
        self.assertEqual(self.result(oldest[0])[0], 'JOURNALED')
        self.assertEqual(self.result(next_handoff[0])[0], 'JOURNALED')
        self.assertTrue((self.requests / ordinary[0]).exists())
        # The first ordinary publisher inherits the pacing clock.
        (self.repo / '.github/merger-push-gap').write_text('90\n')
        stamp = int((self.root / 'last-group-push').read_text())
        self.script.write_text(self.script.read_text().replace('clock=$(command date +%s)', f'clock={stamp}'))
        self.lead()
        self.assertEqual((self.root / 'observed-gap').read_text().strip(), '90')
        self.assertEqual(self.result(ordinary[0])[0], 'OK')


if __name__ == '__main__':
    unittest.main()
