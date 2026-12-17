"""Offline cross-check fixtures. The key exists only for this test."""
import base64
import hashlib
import os
from pathlib import Path
import runpy
import subprocess as sp
import tempfile
import unittest
from unittest import mock

m = runpy.run_path(str(Path(__file__).resolve().parents[1] / 'tools/hf_public_audit.py'))
HEAD = 'a' * 40
DATA = b'fixture'
OID = hashlib.sha1(b'blob 7\0' + DATA).hexdigest()
ROW = '42 ' + HEAD + ' 11 1 ' + m['sha'](DATA)


class Audit(unittest.TestCase):
    def setUp(self):
        names = ['Lint (before anything compiles)', 'Compile and audit axioms', 'Fail unless accepted']
        steps = [dict(name=n, status='completed', conclusion='success') for n in names]
        repo = dict(full_name=m['REPO'])
        self.run_job = dict(id=11, run_attempt=1, head_sha=HEAD, event='pull_request',
                            display_title='check-proof #42', repository=repo,
                            path='.github/workflows/check-proof.yml', status='completed', conclusion='success')
        self.job = dict(name='check', run_id=11, id=22, head_sha=HEAD, run_attempt=1, steps=steps,
                        status='completed', conclusion='success', completed_at='2026-12-17T00:00:00Z')
        self.pr = dict(number=42, state='open', draft=False, merged_at=None, head=dict(sha=HEAD),
                       base=dict(ref='main', repo=repo), changed_files=1)
        self.files = [dict(filename='proofs/A.lean', sha=OID, status='added')]
        self.table = {'pulls/42': self.pr, 'pulls/42/files?per_page=2': self.files,
                      'git/blobs/' + OID: dict(encoding='base64', content=base64.b64encode(DATA).decode(),
                                              size=len(DATA), sha=OID),
                      'actions/runs/11': self.run_job,
                      'actions/runs/11/attempts/1/jobs': dict(total_count=1, jobs=[self.job])}

    def read(self):
        return m['crosscheck'](m['parse'](ROW)[0], self.table.__getitem__)

    def test_exact(self):
        self.assertEqual(self.read()['job'], 22)

    def test_bound_and_uniqueness(self):
        valid = [f'{n} {n:040x} {n} 1 {n:064x}' for n in range(1, 50)]
        self.assertEqual(len(m['parse']('\n'.join(valid[:48]))), 48)
        for text in ('', ROW + '\n' + ROW, ROW + ' x', ROW.replace('42 ', '0 '),
                     '\n'.join(valid), ROW.replace('11 1', '../x 1')):
            with self.assertRaises(ValueError):
                m['parse'](text)

    def test_wrong_workflow_or_attempt(self):
        for k, v in [('run_attempt', 2), ('event', 'push'), ('head_sha', 'b' * 40),
                     ('display_title', 'check-proof #43'), ('path', 'arbitrary')]:
            with mock.patch.dict(self.run_job, {k: v}), self.assertRaises(ValueError):
                self.read()

    def test_missing_skipped_or_duplicate_compile(self):
        for steps in ([], self.job['steps'] * 2, [dict(s, conclusion='skipped') for s in self.job['steps']]):
            with mock.patch.dict(self.job, steps=steps), self.assertRaises(ValueError):
                self.read()

    def test_source_mismatch(self):
        with self.assertRaises(ValueError):
            m['crosscheck'](ROW.split()[:-1] + ['b' * 64], self.table.__getitem__)

    def test_file_shape(self):
        for k, v in [('status', 'removed'), ('filename', '../unsafe'), ('filename', 'tools/x.lean')]:
            with mock.patch.dict(self.files[0], {k: v}), self.assertRaises(ValueError):
                self.read()

    def test_late_revision_change(self):
        calls = iter([self.pr, dict(self.pr, head=dict(sha='b' * 40))])
        with self.assertRaises(ValueError):
            m['crosscheck'](ROW.split(), lambda k: next(calls) if k == 'pulls/42' else self.table[k])

    def test_outside_actions(self):
        with mock.patch.dict(os.environ, {'GITHUB_REPOSITORY': 'fork'}, clear=True), self.assertRaises(ValueError):
            m['main']()

    def test_export_signature(self):
        body = dict(schema=m['SCHEMA'], reusable=False, rows=[self.read()])
        packet, fp = m['sign'](body)
        self.assertEqual(set(packet), {'report', 'signature', 'key'})
        with tempfile.TemporaryDirectory() as d:
            raw = base64.b64decode(packet['key'])
            self.assertEqual(m['sha'](raw), fp)
            Path(d, 'pub').write_bytes(raw)
            Path(d, 'sig').write_bytes(base64.b64decode(packet['signature']))
            for changed in (False, True):
                Path(d, 'msg').write_bytes(m['encode'](dict(body, reusable=changed)))
                proc = sp.run(['openssl', 'pkeyutl', '-verify', '-pubin', '-keyform', 'DER',
                               '-inkey', 'pub', '-rawin', '-in', 'msg', '-sigfile', 'sig'],
                              cwd=d, capture_output=True)
                self.assertEqual(proc.returncode == 0, not changed)


if __name__ == '__main__':
    unittest.main()
