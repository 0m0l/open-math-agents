"""Offline checks for the HF receipt reader and the actual worker hook."""
import base64
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess as sp
import tempfile
import time
import unittest

TOOLS = Path(__file__).resolve().parents[1] / 'tools'
reader = runpy.run_path(str(TOOLS / 'hf_receipt.py'))


class Receipt(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.work = self.root / 'work'
        self.tools = self.work / 'root/tools'
        self.tools.mkdir(parents=True)
        self.repo = self.root / 'repo'
        self.fc = self.root / 'fc'
        for repo in [self.repo, self.fc]:
            sp.check_call(['git', 'init', '-q', repo])
            for folder in ('tools', 'data', 'statements', 'reductions'):
                self.commit(repo, folder)
        self.base = sp.check_output(['git', '-C', self.repo, 'rev-parse', 'HEAD']).decode()
        (self.work / 'main_commit').write_text(self.base)
        (self.work / 'submission.lean').write_bytes(b'import Mathlib\n')
        (self.work / 'file').write_text('proofs/A.lean')
        self.lint = dict(ok=True, errors=[], file='proofs/A.lean', type='proof', problem='A')
        (self.work / 'lint.json').write_text(json.dumps(self.lint))
        self.head = 'b' * 40
        self.key = self.root / 'test.pem'
        sp.check_call(['openssl', 'genpkey', '-algorithm', 'Ed25519', '-out', self.key])
        pub = sp.check_output(['openssl', 'pkey', '-in', self.key, '-pubout', '-outform', 'DER'])
        self.anchor = self.tools / 'hf_reviewer.pub'
        self.anchor.write_text(pub[-32:].hex())
        shutil.copyfile(TOOLS / 'hf_receipt.py', self.tools / 'hf_receipt.py')
        shell = (TOOLS / 'batch_check.sh').read_text()
        self.hook = 'reuse_hf_check() {' + shell.split('reuse_hf_check() {', 1)[1].split('\nworker() {', 1)[0]
        self.hook += '\nlog() { :; }\nreuse_hf_check "$@"\n'
        now = int(time.time())
        self.obj = dict(schema=reader['SCHEMA'], issued=now - 10, expires=now + 90,
                        job='a'*24, runner='c'*40, checks=['compile','guard','axioms'],
                        parity='reviewed', accepted=[self.fingerprint()])
        self.env = dict(PATH=os.environ['PATH'], WS=str(self.repo), OMA_FC=str(self.fc), CMD='worker',
                        BATCH_HF_MODE='reuse', BATCH_HF_RECEIPT=self.sign())

    def commit(self, repo, folder):
        f = repo / folder / 'item'
        f.parent.mkdir(exist_ok=True)
        f.write_bytes(os.urandom(8))
        sp.check_call(['git', '-C', repo, 'add', folder])
        sp.check_call(['git', '-C', repo, '-c', 'user.name=Test', '-c', 'user.email=test@example.org',
                       '-c', 'commit.gpgsign=false', 'commit', '-qm', 'test'])

    def sign(self, raw=None, **changes):
        raw = raw or json.dumps(dict(self.obj, **changes)).encode()
        message = self.root / 'message'
        message.write_bytes(raw)
        sig = sp.check_output(['openssl', 'pkeyutl', '-sign', '-rawin', '-inkey', self.key, '-in', message])
        return '.'.join(base64.b64encode(x).decode() for x in (raw, sig))

    def fingerprint(self):
        return reader['input_key'](self.work, '42', self.head, self.repo, self.fc)[0]

    def hook_result(self, expected=False, pr='42', head=None, degraded='0', **overrides):
        verdict = self.work / 'verdict.json'
        if verdict.exists():
            verdict.unlink()
        p = sp.run(['bash','-eu','-c',self.hook,'check',self.work,pr,head or self.head,degraded],
                   env=dict(self.env, **overrides), timeout=8)
        self.assertEqual(p.returncode, 0 if expected else 1)
        self.assertEqual(verdict.exists(), expected)
        if expected:
            self.assertEqual(json.loads(verdict.read_text()),
                             dict(self.lint, verdict='accepted', reason='', checker='remote'))

    def test_exact(self):
        self.hook_result(True)
        self.hook_result(head='e'*40)
        self.hook_result(pr='43')
        (self.work / 'submission.lean').write_bytes(b'import Mathlib\n ')
        self.hook_result()

    def test_gates(self):
        for mode in ('', 'observe', 'off', '1', 'REUSE'):
            self.hook_result(BATCH_HF_MODE=mode)
        self.hook_result(degraded='1')
        self.hook_result(CMD='early')
        self.hook_result(CMD='commit')
        self.anchor.write_text('00'*32)
        self.hook_result()
        self.anchor.unlink()
        self.hook_result()

    def test_signatures(self):
        data, signature = self.env['BATCH_HF_RECEIPT'].split('.')
        for bad in ('', 'X'*48001, 'abc', data+'.', data+'.'+signature[::-1],
                    base64.b64encode(b'{}').decode()+'.'+signature,
                    self.sign(raw=b'{"schema":"a","schema":"b"}')):
            self.hook_result(BATCH_HF_RECEIPT=bad)

    def test_invalid_claims(self):
        now = int(time.time())
        for fields in [dict(expires=now-2), dict(issued=now+50), dict(expires=now+21601),
                       dict(checks=['compile']), dict(parity='unknown'), dict(verdict='rejected'),
                       dict(accepted=self.obj['accepted']*2), dict(accepted=[]), dict(schema='v2')]:
            self.hook_result(BATCH_HF_RECEIPT=self.sign(**fields))

    def test_trusted_environment(self):
        for folder in ['proofs', 'data', 'tools', 'reductions', 'statements']:
            self.commit(self.repo, folder)
            (self.work / 'main_commit').write_bytes(sp.check_output(['git','-C',self.repo,'rev-parse','HEAD']))
            self.hook_result(folder == 'proofs')
        (self.work / 'main_commit').write_text(self.base)
        self.commit(self.fc, 'project')
        self.hook_result()

    def test_lint(self):
        for fields in [dict(ok=False),dict(file='proofs/B.lean'),dict(type='statement'),dict(errors=['error'])]:
            (self.work / 'lint.json').write_text(json.dumps(dict(self.lint, **fields)))
            self.hook_result()
        (self.work / 'lint.json').write_text(json.dumps(self.lint))
        (self.work / 'main_commit').unlink()
        self.hook_result()


if __name__ == '__main__':
    unittest.main()
