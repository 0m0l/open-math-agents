"""tools/hf signer side against tools/hf_gate.py. Synthetic one-use keys made here; no network, Lean or HF."""
import base64
import json
import os
from pathlib import Path
import runpy
import subprocess as sp
import sys
import tempfile
import time
import unittest
from unittest import mock

TOOLS = Path(__file__).resolve().parents[1] / 'tools'
GATE_PATH = TOOLS / 'hf_gate.py'
W = runpy.run_path(str(TOOLS / 'hf' / 'hf_witness.py'))
R = runpy.run_path(str(TOOLS / 'hf' / 'hf_review.py'))
G = R['GATE']
enc, sha, blob = G['encode'], G['sha'], G['blob']

FAKE_REPLAY = r'''
import json, os, sys
args = sys.argv[1:]
olean, rest = args[0], args[1:]
thm = rest[rest.index('--') + 1]
mode = open(olean, 'rb').read().split(b'\n')[0].decode()
if mode == 'crash':
    sys.exit(1)
if mode == 'mutate':
    open(olean, 'ab').write(b'x')
out = dict(schema='lts/hf-replay/1', replayed=True, constants=3, theorem=thm, guard='ok',
           axioms=['propext', 'Classical.choice'])
if mode == 'guard':
    out['guard'] = 'fail: not the catalogued statement'
if mode == 'axiom':
    out['axioms'] = ['propext', 'sorryAx']
if mode == 'theorem':
    out['theorem'] = 'Other.thm'
print(json.dumps(out))
'''


def seed():
    return base64.b64encode(os.urandom(32)).decode()


class Fixture(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.d = Path(tmp.name)
        self.wkey, self.rkey = seed(), seed()
        self.witness_signer, self.review_signer = W['Signer'](self.wkey), W['Signer'](self.rkey)
        (self.d / 'replay.py').write_text(FAKE_REPLAY)
        self.replay = dict(argv=[sys.executable, '-I', str(self.d / 'replay.py')], sandbox=False, timeout=30)
        for name in ('lean', 'check.sh', 'lts_sandbox.py', 'hf_witness.py', 'hf_replay.lean'):
            (self.d / name).write_bytes(b'runtime ' + name.encode())
        self.runtime = dict(files={n: str(self.d / n) for n in ('lean', 'check.sh', 'lts_sandbox.py',
                                                                 'hf_witness.py', 'hf_replay.lean')},
                            values=dict(image='python@sha256:' + 'a' * 64, mathlib='b' * 40, cache='c' * 64))
        self.context = dict(base='1' * 40, cache='c' * 64, image=self.runtime['values']['image'])
        self.now = int(time.time())
        self.cases, self.bodies = {}, {}
        for pr in ('42', '43', '44'):
            name = 'proofs/P%s.lean' % pr
            data = ('import Mathlib\ntheorem P%s.proof : True := trivial\n' % pr).encode()
            self.bodies[pr] = (name, data)
            self.cases[pr] = dict(pr=int(pr), head=sha(pr.encode())[:40], old=None, files=[[name, blob(data), sha(data)]])
        self.job = dict(id='6b2478190b2303e815906183', status='COMPLETED', created=self.now - 120, ended=self.now - 5,
                        spec=dict(image=self.runtime['values']['image'], flavor='cpu-upgrade',
                                  command=['python3', '-I', '-u', 'lts_batch_check.py'], secrets=['LTS_WITNESS_KEY']))
        self.cfg = dict(schema=G['SCHEMA'], opens=self.now - 300, closes=self.now + 3600, challenge='9' * 64,
                        context=sha(enc(self.context)), request=sha(enc(self.job['spec'])),
                        runtime=W['measure'](self.runtime), witness=self.witness_signer.public,
                        reviewer=self.review_signer.public, fc='2' * 40,
                        files={p: '3' * 40 for p in G['FILES']}, cases=self.cases)
        self.raw = enc(self.cfg)
        self.keys = enc(dict(schema=G['KEYS_SCHEMA'], witness=[dict(key=self.witness_signer.public)],
                             reviewer=[dict(key=self.review_signer.public)]))
        self.keyfile = self.d / 'hf_trusted_keys.json'
        self.keyfile.write_bytes(self.keys)
        patch = mock.patch.dict(G['evidence'].__globals__, TRUSTED_KEYS=self.keyfile)
        patch.start()
        self.addCleanup(patch.stop)

    def obs(self, tag, path, data, verdict='accepted', olean='ok', lint_extra=None):
        base = Path(tempfile.mkdtemp(dir=self.d, prefix=tag + '-'))
        (base / 'sub.lean').write_bytes(data)
        theorem = path.split('/')[-1][:-5] + '.proof'
        lint = dict(ok=True, errors=[], type='proof', file=path, imports='Mathlib', target='type_of% @T',
                    theorem=theorem, **(lint_extra or {}))
        (base / 'lint.json').write_bytes(enc(lint))
        reason = 'kernel accepted; axioms within propext, Classical.choice, Quot.sound' if verdict == 'accepted' \
            else 'does not compile'
        (base / 'verdict.json').write_text(json.dumps(dict(lint, verdict=verdict, reason=reason, log='')))
        (base / 'sub.olean').write_bytes(olean.encode() + b'\n' + os.urandom(64))
        return dict(body=str(base / 'sub.lean'), lint=str(base / 'lint.json'), verdict=str(base / 'verdict.json'),
                    olean=str(base / 'sub.olean'))

    def witness(self, **kw):
        kw.setdefault('clock', iter([self.now - 100, self.now - 10]).__next__)
        return W['Witness'](self.witness_signer, self.raw, self.context, self.runtime, self.replay, **kw)

    def controls(self, w):
        pos = W['POSITIVE']
        self.assertTrue(w.control(W['CONTROL'][0], self.obs('cpos', pos, b'good')))
        self.assertFalse(w.control(W['CONTROL'][1], self.obs('cneg', pos, b'bad', verdict='rejected')))

    def run_job(self, modes=None):
        modes = modes or {}
        w = self.witness()
        self.controls(w)
        for pr in ('42', '43', '44'):
            name, data = self.bodies[pr]
            mode = modes.get(pr, 'ok')
            verdict = 'rejected' if mode == 'rejected' else 'accepted'
            w.observe(pr, self.obs('c' + pr, name, data, verdict=verdict, olean=mode))
        return w.finish()

    def native(self, records, prs=None):
        return {str(r['pr']): dict(verdict='accepted', lint=r['lint']) for r in records
                if r['observed'] == 'positive' and (prs is None or str(r['pr']) in prs)}


class EndToEnd(Fixture):
    def test_packet_verifies_with_the_worker_gate(self):
        part, records = self.run_job({'43': 'rejected'})
        packet = R['review'](self.raw, part, self.job, records, self.native(records), self.review_signer, self.keys,
                             self.now)
        obj = json.loads(packet)
        hold = '|' + '|'.join(n + '@' + self.cases[n]['head'] for n in sorted(self.cases, key=int)) + '|'
        raw, cfg, wire = G['delivery'](packet, sha(enc(obj['campaign'])), hold)
        accepted = G['evidence'](raw, cfg, wire, time.time())
        self.assertEqual(sorted(accepted), ['42', '44'])
        by_hash = {sha(enc(r)): r for r in records}
        for pr, row in accepted.items():
            self.assertEqual(by_hash[row['result']]['replay']['guard'], 'ok')

    def test_empty_allow_list_accepts_nothing(self):
        part, records = self.run_job()
        committed = enc(dict(schema=G['KEYS_SCHEMA'], witness=[], reviewer=[]))
        with self.assertRaises(ValueError):
            R['review'](self.raw, part, self.job, records, self.native(records), self.review_signer, committed,
                        self.now)
        packet = R['review'](self.raw, part, self.job, records, self.native(records), self.review_signer, self.keys,
                             self.now)
        self.keyfile.write_bytes(committed)
        wire = json.loads(packet)['receipt']
        with self.assertRaises(ValueError):
            G['evidence'](self.raw, self.cfg, wire, time.time())

    def test_committed_list_is_empty(self):
        doc = json.loads((TOOLS / 'hf_trusted_keys.json').read_text())
        self.assertEqual((doc['witness'], doc['reviewer']), ([], []))

    def test_check_sh_accept_alone_is_never_positive(self):
        for mode in ('crash', 'guard', 'axiom', 'theorem', 'mutate'):
            with self.subTest(mode=mode):
                w = self.witness()
                self.controls(w)
                name, data = self.bodies['42']
                self.assertFalse(w.observe('42', self.obs('m' + mode, name, data, olean=mode)))
                self.assertEqual(w.records['42']['observed'], 'review')

    def test_lint_and_verdict_disagreeing_is_not_positive(self):
        w = self.witness()
        self.controls(w)
        name, data = self.bodies['42']
        o = self.obs('lv', name, data)
        v = json.loads(Path(o['verdict']).read_text())
        v['theorem'] = 'Other.proof'
        Path(o['verdict']).write_text(json.dumps(v))
        self.assertFalse(w.observe('42', o))

    def test_job_faults_sign_nothing(self):
        Err = W['WitnessError']
        name, data = self.bodies['42']
        w = self.witness()
        with self.assertRaises(Err):  # controls first
            w.observe('42', self.obs('early', name, data))
        w = self.witness()
        with self.assertRaises(Err):  # a positive control that fails
            w.control(W['CONTROL'][0], self.obs('cp', W['POSITIVE'], b'x', verdict='rejected'))
        w = self.witness()
        with self.assertRaises(Err):  # a negative control that passes
            w.control(W['CONTROL'][1], self.obs('cn', W['POSITIVE'], b'x'))
        w = self.witness()
        self.controls(w)
        with self.assertRaises(Err):  # bytes other than the pinned case
            w.observe('42', self.obs('wrong', name, data + b'-- edit\n'))
        o = self.obs('link', name, data)
        os.unlink(o['lint'])
        os.symlink('/etc/hostname', o['lint'])
        with self.assertRaises(Err):  # a symlink planted by the sandbox
            w.observe('42', o)
        o = self.obs('fifo', name, data)
        os.unlink(o['lint'])
        os.mkfifo(o['lint'])
        with self.assertRaises(Err):  # a FIFO planted by the sandbox
            w.observe('42', o)
        w = self.witness()
        self.controls(w)
        Path(self.runtime['files']['lean']).write_bytes(b'swapped toolchain')
        with self.assertRaises(Err):  # runtime moved during the job
            w.finish()

    def test_campaign_must_name_this_witness_and_window(self):
        Err = W['WitnessError']
        other = W['Signer'](seed())
        with self.assertRaises(Err):
            W['Witness'](other, self.raw, self.context, self.runtime, self.replay)
        with self.assertRaises(Err):
            W['Witness'](self.witness_signer, self.raw, dict(self.context, base='0' * 40), self.runtime, self.replay)
        with self.assertRaises(Err):
            self.witness(clock=lambda: self.now + 7200)

    def test_unchecked_case_is_present_never_positive(self):
        w = self.witness()
        self.controls(w)
        name, data = self.bodies['42']
        w.observe('42', self.obs('only', name, data))
        part, records = w.finish()
        packet = R['review'](self.raw, part, self.job, records, self.native(records), self.review_signer, self.keys,
                             self.now)
        self.assertEqual(json.loads(packet)['receipt'].count('.'), 3)
        self.assertEqual([r['observed'] for r in records], ['positive', 'missing', 'missing'])


class Reviewer(Fixture):
    def test_sample_pending_then_mismatch_revokes(self):
        part, records = self.run_job()
        with self.assertRaises(R['Pending']) as p:
            R['review'](self.raw, part, self.job, records, {}, self.review_signer, self.keys, self.now)
        chosen = p.exception.prs
        self.assertTrue(chosen)
        native = self.native(records)
        native[chosen[0]] = dict(verdict='rejected', lint=native[chosen[0]]['lint'])
        with self.assertRaises(R['Mismatch']) as m:
            R['review'](self.raw, part, self.job, records, native, self.review_signer, self.keys, self.now)
        self.assertEqual(m.exception.alert['witness'], self.witness_signer.public)
        revoked = json.loads(R['revoke'](self.keys, self.witness_signer.public))
        self.assertEqual(revoked['witness'], [])
        self.assertEqual(revoked['reviewer'], [dict(key=self.review_signer.public)])

    def test_reviewer_checks_job_and_records(self):
        part, records = self.run_job({'43': 'rejected'})
        native = self.native(records)
        for job in (dict(self.job, status='ERROR'), dict(self.job, spec=dict(self.job['spec'], flavor='a10g-large')),
                    dict(self.job, created=self.now + 5), dict(self.job, id='x' * 24)):
            with self.assertRaises(ValueError):
                R['review'](self.raw, part, self.job | job, records, native, self.review_signer, self.keys, self.now)
        forged = [dict(r, observed='positive', why='') if r['pr'] == 43 else r for r in records]
        with self.assertRaises(ValueError):  # a record that does not hash to the signed row
            R['review'](self.raw, part, self.job, forged, native, self.review_signer, self.keys, self.now)
        with self.assertRaises(ValueError):  # only the key the campaign names
            R['review'](self.raw, part, self.job, records, native, W['Signer'](seed()), self.keys, self.now)

    def test_sample_is_deterministic_and_bounded(self):
        prs = [str(n) for n in range(100, 300)]
        a = R['sample'](prs, 's', 0.05)
        self.assertEqual(a, R['sample'](list(reversed(prs)), 's', 0.05))
        self.assertEqual(len(a), 10)
        self.assertNotEqual(a, R['sample'](prs, 't', 0.05))
        self.assertEqual(len(R['sample'](['1'], 's', 0.05)), 1)

    def test_stock_recheck(self):
        part, records = self.run_job()
        native = self.native(records)
        self.assertTrue(R['stock_recheck'](records, native, self.keys, self.witness_signer.public, rate=1.0))
        native['44'] = dict(verdict='rejected', lint=native['44']['lint'])
        with self.assertRaises(R['Mismatch']) as m:
            R['stock_recheck'](records, native, self.keys, self.witness_signer.public, rate=1.0)
        self.assertEqual(json.loads(m.exception.alert['revoked'])['witness'], [])


class KeysAndProcess(Fixture):
    def test_openssl_and_library_signers_agree(self):
        a, b = W['Signer'](self.wkey, force_openssl=True), W['Signer'](self.wkey)
        self.assertEqual(a.public, b.public)
        for s in (a, b):
            body, sig = s.part(dict(x=1)).split('.')
            self.assertEqual(G['verify'](a.public, body, sig), dict(x=1))

    def test_serve_takes_the_key_on_stdin_only(self):
        files = {}
        for k, v in dict(campaign=self.raw, context=enc(self.context), runtime=enc(self.runtime),
                         replay=enc(self.replay)).items():
            files[k] = self.d / (k + '.json')
            files[k].write_bytes(v)
        argv = [sys.executable, '-I', str(TOOLS / 'hf' / 'hf_witness.py'), 'serve']
        for k, p in files.items():
            argv += ['--' + k, str(p)]
        c = W['WitnessClient'](argv, self.wkey)
        try:
            for name, (tag, verdict) in zip(W['CONTROL'], (('sp', 'accepted'), ('sn', 'rejected'))):
                self.assertTrue(c.call(op='control', name=name, obs=self.obs(tag, W['POSITIVE'], b'c',
                                                                           verdict=verdict))['ok'])
            for part in ('environ', 'cmdline'):
                try:
                    raw = Path('/proc/%d/%s' % (c.p.pid, part)).read_bytes()
                except PermissionError:  # non-dumpable: unreadable is fine too
                    continue
                self.assertNotIn(self.wkey.encode(), raw)
            name, data = self.bodies['42']
            self.assertTrue(c.call(op='observe', pr='42', obs=self.obs('s42', name, data))['positive'])
            done = c.call(op='finish')
        finally:
            c.close()
        body, sig = done['wire'].split('.')
        self.assertEqual(G['verify'](self.witness_signer.public, body, sig)['report']['rows'][0]['observed'],
                         'positive')
        bad = W['WitnessClient'](argv, seed())  # a key the campaign does not name: exit 3, nothing signed
        bad.p.stdin.close()
        self.assertEqual(bad.p.wait(timeout=30), 3)
        self.assertEqual(bad.p.stdout.read(), b'')
        bad.p.stdout.close()


if __name__ == '__main__':
    unittest.main()
