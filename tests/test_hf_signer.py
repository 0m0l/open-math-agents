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

# The toolchain's `lean` in the fixture: `lean --run <hf_replay.lean> <olean> <import> ...` behaves as the replay
# would, per the first line of the olean. It logs what it was given next to the toolchain directory.
FAKE_REPLAY = r'''
import json, os, stat, sys
assert sys.argv[1] == '--run'
args = sys.argv[3:]
olean, allow, rest = args[0], args[1], args[2:]
thm = rest[rest.index('--') + 1]
mode = open(olean, 'rb').read().split(b'\n')[0].decode()
with open(os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))), 'replay.log'),
          'a') as log:
    log.write(json.dumps(dict(path=olean, mode=stat.S_IMODE(os.stat(olean).st_mode), allow=allow, argv=sys.argv,
                              env=dict(os.environ), cwd=os.getcwd(), cwd_entries=os.listdir('.'))) + '\n')
if mode == 'crash':
    sys.exit(1)
if mode == 'mutate':
    open(olean, 'ab').write(b'x')
out = dict(schema='lts/hf-replay/1', replayed=True, constants=3, theorem=thm, guard='ok',
           axioms=['propext', 'Classical.choice'], imports=['Init', allow],
           search_path=os.environ['LEAN_PATH'].split(os.pathsep))
if mode == 'imports':
    out['imports'] = ['Init', allow, 'Lean']
if mode == 'mathlib':
    out['imports'] = ['Init', allow, 'Mathlib.Data.Nat.Basic']
if mode == 'path':
    out['search_path'] = out['search_path'] + ['/usr/lib']
if mode == 'guard':
    out['guard'] = 'fail: not the catalogued statement'
if mode == 'axiom':
    out['axioms'] = ['propext', 'sorryAx']
if mode == 'theorem':
    out['theorem'] = 'Other.thm'
if mode == 'noallow':
    out['imports'] = ['Init', 'Mathlib.Data.Nat.Basic']
if mode == 'flood':  # a valid line, then 4 MB more: the witness keeps a bounded tail, and the last line is junk
    print(json.dumps(out))
    sys.stdout.write('x' * (4 << 20) + '\n')
    sys.exit(0)
if mode == 'nan':
    print('{"schema": NaN}')
    sys.exit(0)
print(json.dumps(out))
'''

# lts_sandbox.py in the fixture: the same command line contract (--uid N [--rw D] [--ro D] [--nproc N] -- CMD), logged,
# then exec of CMD with the environment it was given (no uid drop or Landlock here: the tests are not that sandbox).
FAKE_SANDBOX = r'''
import json, os, sys
argv = sys.argv[1:]
with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'sandbox.log'), 'a') as log:
    log.write(json.dumps(dict(argv=sys.argv, exe=sys.executable)) + '\n')
cmd = argv[argv.index('--') + 1:]
os.execve(cmd[0], cmd, dict(os.environ))
'''
PYTHON = os.path.realpath(sys.executable)


def seed():
    return base64.b64encode(os.urandom(32)).decode()


seed_b64 = seed


class Fixture(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.d = Path(tmp.name)
        self.wkey, self.rkey = seed(), seed()
        self.witness_signer, self.review_signer = W['Signer'](self.wkey), W['Signer'](self.rkey)
        self.d.chmod(0o755)
        self.lib = self.d / 'lib'  # the replay's search path: read-only to every sandbox uid
        (self.lib / 'OMAStatements').mkdir(parents=True)
        self.lib.chmod(0o755)
        (self.lib / 'OMAStatements').chmod(0o755)
        (self.lib / 'Mathlib.olean').write_bytes(b'mathlib olean')
        self.toolchain = self.d / 'toolchain'  # the toolchain: bin/lean (here a fake replay) and lib/lean
        (self.toolchain / 'bin').mkdir(parents=True)
        (self.toolchain / 'lib' / 'lean').mkdir(parents=True)
        lean = self.toolchain / 'bin' / 'lean'
        lean.write_text('#!%s -I\n' % PYTHON + FAKE_REPLAY)
        lean.chmod(0o755)
        (self.d / 'lts_sandbox.py').write_text(FAKE_SANDBOX)
        self.replay = dict(python=sys.executable, toolchain=str(self.toolchain), timeout=30,
                           search_path=[str(self.lib)])
        for name in ('check.sh', 'hf_witness.py', 'hf_replay.lean'):
            (self.d / name).write_bytes(b'runtime ' + name.encode())
        self.runtime = dict(files={n: str(self.d / n) for n in ('check.sh', 'lts_sandbox.py', 'hf_witness.py',
                                                                 'hf_replay.lean')},
                            values=dict(image='python@sha256:' + 'a' * 64, mathlib='b' * 40, cache='c' * 64))
        self.runtime['files'].update(lean=str(lean), python3=PYTHON)
        self.state = self.d / 'review-state'  # the reviewer's own state directory
        self.state.mkdir(mode=0o700)
        if os.geteuid() != 0:  # the replay's home is chowned to its sandbox uid; only root can do that
            chown = mock.patch('os.chown')
            chown.start()
            self.addCleanup(chown.stop)
        self.control_bodies = {W['CONTROL'][0]: b'good', W['CONTROL'][1]: b'bad'}
        self.context = dict(base='1' * 40, cache='c' * 64, image=self.runtime['values']['image'],
                            controls={n: [blob(b), sha(b)] for n, b in self.control_bodies.items()},
                            oleans={'Mathlib': sha(b'mathlib olean')})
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
        self.recampaign()
        self.keys = enc(dict(schema=G['KEYS_SCHEMA'], witness=[dict(key=self.witness_signer.public)],
                             reviewer=[dict(key=self.review_signer.public)]))
        self.keyfile = self.d / 'hf_trusted_keys.json'
        self.keyfile.write_bytes(self.keys)
        patch = mock.patch.dict(G['evidence'].__globals__, TRUSTED_KEYS=self.keyfile)
        patch.start()
        self.addCleanup(patch.stop)

    def recampaign(self):
        self.cfg = dict(schema=G['SCHEMA'], opens=self.now - 300, closes=self.now + 3600, challenge='9' * 64,
                        context=sha(enc(self.context)), request=sha(enc(self.job['spec'])),
                        runtime=W['measure'](self.runtime), witness=self.witness_signer.public,
                        reviewer=self.review_signer.public, fc='2' * 40,
                        files={p: '3' * 40 for p in G['FILES']}, cases=self.cases)
        self.raw = enc(self.cfg)

    def obs(self, tag, path, data, verdict='accepted', olean='ok', lint_extra=None):
        base = Path(tempfile.mkdtemp(dir=self.d, prefix=tag + '-'))
        (base / 'sub.lean').write_bytes(data)
        theorem = path.split('/')[-1][:-5] + '.proof'
        lint = dict(dict(ok=True, errors=[], type='proof', file=path, imports='Mathlib', target='type_of% @T',
                         theorem=theorem), **(lint_extra or {}))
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
        self.assertFalse(w.control(W['CONTROL'][1], self.obs('cneg', pos, b'bad', verdict='rejected', olean='axiom')))

    def run_job(self, modes=None, **kw):
        modes = modes or {}
        w = self.witness(**kw)
        self.controls(w)
        for pr in ('42', '43', '44'):
            name, data = self.bodies[pr]
            mode = modes.get(pr, 'ok')
            verdict = 'rejected' if mode == 'rejected' else 'accepted'
            w.observe(pr, self.obs('c' + pr, name, data, verdict=verdict, olean=mode))
        return w.finish()

    def native(self, records, prs=None):
        """The native re-check results the reviewer is given: {pr: {verdict, lint, head, blob}} (DESIGN.md R5)."""
        return {str(r['pr']): dict(verdict='accepted', lint=r['lint'], head=self.cases[str(r['pr'])]['head'],
                                   blob=r['blob']) for r in records
                if r['observed'] == 'positive' and (prs is None or str(r['pr']) in prs)}


class EndToEnd(Fixture):
    def test_packet_verifies_with_the_worker_gate(self):
        part, records = self.run_job({'43': 'rejected'})
        packet = R['review'](self.raw, part, self.job, records, self.native(records), self.review_signer, self.keys,
                             self.now, self.state)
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
                        self.now, self.state)
        packet = R['review'](self.raw, part, self.job, records, self.native(records), self.review_signer, self.keys,
                             self.now, self.state)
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
            w.control(W['CONTROL'][0], self.obs('cp', W['POSITIVE'], b'good', verdict='rejected'))
        w = self.witness()
        with self.assertRaises(Err):  # a negative control that passes
            w.control(W['CONTROL'][1], self.obs('cn', W['POSITIVE'], b'bad', olean='axiom'))
        w = self.witness()
        self.controls(w)
        with self.assertRaises(Err):  # bytes other than the pinned case
            w.observe('42', self.obs('wrong', name, data + b'-- edit\n'))
        # a symlink or a FIFO the sandbox planted as lint.json: never positive (and no crash of the job, item 11)
        o = self.obs('link', name, data)
        os.unlink(o['lint'])
        os.symlink('/etc/hostname', o['lint'])
        self.assertFalse(w.observe('42', o))
        self.assertEqual((w.records['42']['why'], w.records['42']['lint']), ('lint', '0' * 64))
        name, data = self.bodies['43']
        o = self.obs('fifo', name, data)
        os.unlink(o['lint'])
        os.mkfifo(o['lint'])
        self.assertFalse(w.observe('43', o))
        self.assertEqual(w.records['43']['why'], 'lint')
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
                             self.now, self.state)
        self.assertEqual(json.loads(packet)['receipt'].count('.'), 3)
        self.assertEqual([r['observed'] for r in records], ['positive', 'missing', 'missing'])


class Reviewer(Fixture):
    def test_sample_pending_then_mismatch_revokes(self):
        part, records = self.run_job()
        with self.assertRaises(R['Pending']) as p:
            R['review'](self.raw, part, self.job, records, {}, self.review_signer, self.keys, self.now,
                        self.state)
        chosen = p.exception.prs
        self.assertTrue(chosen)
        native = self.native(records)
        native[chosen[0]] = dict(native[chosen[0]], verdict='rejected')
        with self.assertRaises(R['Mismatch']) as m:
            R['review'](self.raw, part, self.job, records, native, self.review_signer, self.keys, self.now,
                        self.state)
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
                R['review'](self.raw, part, self.job | job, records, native, self.review_signer, self.keys, self.now,
                        self.state)
        forged = [dict(r, observed='positive', why='') if r['pr'] == 43 else r for r in records]
        with self.assertRaises(ValueError):  # a record that does not hash to the signed row
            R['review'](self.raw, part, self.job, forged, native, self.review_signer, self.keys, self.now,
                        self.state)
        with self.assertRaises(ValueError):  # only the key the campaign names
            R['review'](self.raw, part, self.job, records, native, W['Signer'](seed()), self.keys, self.now,
                        self.state)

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
        native['44'] = dict(native['44'], verdict='rejected')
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
            for name, (tag, verdict, olean) in zip(W['CONTROL'], (('sp', 'accepted', 'ok'),
                                                                 ('sn', 'rejected', 'axiom'))):
                self.assertTrue(c.call(op='control', name=name, obs=self.obs(tag, W['POSITIVE'],
                                                                           self.control_bodies[name],
                                                                           verdict=verdict, olean=olean))['ok'])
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


class MustFix(Fixture):
    """The six items to fix before a first key (review of claude/hf-signer f75f819)."""

    def test_1_sample_seed_is_a_reviewer_secret(self):
        part, records = self.run_job()
        body = part.split('.')[0]
        seed = R['sample_seed'](self.review_signer, part)
        self.assertEqual(seed, R['sample_seed'](W['Signer'](self.rkey, force_openssl=True), part))  # deterministic
        self.assertNotEqual(seed, R['sample_seed'](W['Signer'](seed_b64()), part))  # needs the reviewer key
        self.assertNotEqual(seed, sha(body.encode()))  # no longer computable by the job from its own body
        with self.assertRaises(R['Pending']) as p:
            R['review'](self.raw, part, self.job, records, {}, self.review_signer, self.keys, self.now,
                        self.state)
        positives = [str(r['pr']) for r in records if r['observed'] == 'positive']
        self.assertEqual(p.exception.prs, R['sample'](positives, seed, 1.0))  # D4: the first campaigns in full
        with self.assertRaises(R['Pending']) as again:  # the same sample after the native re-checks are added
            R['review'](self.raw, part, self.job, records, {}, self.review_signer, self.keys, self.now,
                        self.state)
        self.assertEqual(again.exception.prs, p.exception.prs)

    def test_1_stock_recheck_seed_is_fresh_urandom(self):
        records = [dict(pr=n, observed='positive', lint='a' * 64) for n in range(100, 300)]
        seeds, picks = set(), set()
        for _ in range(3):
            with self.assertRaises(R['Pending']) as p:
                R['stock_recheck'](records, {}, self.keys, self.witness_signer.public, rate=0.05)
            seeds.add(p.exception.seed)
            picks.add(tuple(p.exception.prs))
        self.assertEqual(len(seeds), 3)
        self.assertGreater(len(picks), 1)
        self.assertNotIn(sha(enc(sorted(str(r['pr']) for r in records))), seeds)
        seed, prs = p.exception.seed, p.exception.prs
        native = {pr: dict(verdict='accepted', lint='a' * 64) for pr in prs}
        self.assertEqual(R['stock_recheck'](records, native, self.keys, self.witness_signer.public, rate=0.05,
                                            seed=seed), prs)

    def test_2_reductions_values_and_replacements_are_native_only(self):
        name, data = self.bodies['42']
        w = self.witness()
        self.controls(w)
        self.assertFalse(w.observe('42', self.obs('val', name, data, lint_extra=dict(skipAxiomsOf=['P42.answer']))))
        self.assertEqual(w.records['42']['why'], 'native only: value')
        self.assertEqual(w.records['42']['kind'], 'value')
        self.cases['43'] = dict(self.cases['43'], old='5' * 40)
        self.recampaign()
        w = self.witness()
        self.controls(w)
        name, data = self.bodies['43']
        self.assertFalse(w.observe('43', self.obs('old', name, data)))
        self.assertEqual(w.records['43']['why'], 'native only: replacement')
        lint = dict(ok=True, errors=[], type='reduction', file='reductions/X.R1.lean', imports='Mathlib',
                    target='type_of% @T', theorem='X.R1.main', hypotheses=['h'])
        verdict = dict(lint, verdict='accepted', reason='kernel accepted')
        replay = dict(schema='lts/hf-replay/1', replayed=True, constants=2, theorem='X.R1.main', guard='ok',
                      axioms=[], imports=['Init', 'Mathlib'], search_path=[])
        self.assertEqual(W['judge']('reductions/X.R1.lean', lint, verdict, replay, 'f' * 64),
                         (False, 'native only: reduction'))
        # the reviewer refuses such a row even if a witness marked it positive
        part, records = self.run_job()
        rec = next(r for r in records if r['pr'] == 42)
        row = dict(pr=42, observed='positive', lint=rec['lint'], item=rec['item'], result=sha(enc(rec)))
        R['check_record'](rec, row, self.cases['42'], self.cfg, sha(self.raw))
        for bad, case in ((dict(rec, kind='value'), self.cases['42']), (dict(rec, kind='reduction'), self.cases['42']),
                          (rec, dict(self.cases['42'], old='5' * 40)), (dict(rec, extra=1), self.cases['42'])):
            with self.assertRaises(ValueError):
                R['check_record'](bad, dict(row, item=sha(enc(case))), case, self.cfg, sha(self.raw))

    def test_3_replay_imports_are_lint_imports_plus_mathlib(self):
        name, data = self.bodies['42']
        log = self.d / 'replay.log'
        w = self.witness()
        self.controls(w)
        self.assertFalse(w.observe('42', self.obs('imp', name, data, olean='imports')))
        self.assertEqual(w.records['42']['why'], 'replay imports')
        name, data = self.bodies['43']
        self.assertTrue(w.observe('43', self.obs('ml', name, data, olean='mathlib')))
        self.assertEqual({json.loads(l)['allow'] for l in log.read_text().splitlines()}, {'Mathlib'})
        lint = json.loads(Path(self.obs('j', name, data)['lint']).read_text())
        verdict = dict(lint, verdict='accepted', reason='kernel accepted')
        for imports, ok in ((['Init', 'Mathlib'], True), (['Init', 'Mathlib', 'Mathlib.A.B'], True),
                            (['Init', 'FormalConjectures.X'], False), (['Init', 'Lean'], False),
                            (['Init', 'OMAStatements.S_x', 'Mathlib.A.B'], False), ([], False)):
            replay = dict(schema='lts/hf-replay/1', replayed=True, constants=1, theorem=lint['theorem'], guard='ok',
                          axioms=[], imports=imports, search_path=[])
            self.assertEqual(W['judge'](lint['file'], lint, verdict, replay, 'f' * 64)[0], ok, imports)

    def test_4_search_path_is_read_only_and_deps_are_pinned(self):
        Err = W['WitnessError']
        for mode in (0o777, 0o775):
            self.lib.chmod(mode)
            with self.assertRaises(Err):  # a search path a sandbox uid could write
                self.witness()
        self.lib.chmod(0o755)
        f = self.lib / 'OMAStatements' / 'S_s.olean'  # prebuilt from main (H3) before the witness starts
        f.write_bytes(b'olean')
        f.chmod(0o666)
        with self.assertRaises(Err):  # one module in it a sandbox uid could replace
            self.witness()
        f.chmod(0o444)
        os.symlink('/etc', self.lib / 'out')
        with self.assertRaises(Err):  # a link out of it
            self.witness()
        os.unlink(self.lib / 'out')
        os.symlink('OMAStatements/S_s.olean', self.lib / 'alias.olean')  # a link inside it (as libfoo.so -> libfoo.so.1)
        self.assertEqual(W['trusted_dir'](str(self.lib)), str(self.lib))
        os.unlink(self.lib / 'alias.olean')
        # a replay that read modules from anywhere else is no replay
        w = self.witness()
        self.controls(w)
        name, data = self.bodies['42']
        self.assertFalse(w.observe('42', self.obs('sp', name, data, olean='path')))
        self.assertEqual(w.records['42']['why'], 'no replay')
        # a case with a merged statement: its source must be the pinned bytes, its olean the module the replay loads
        stmt = b'import Mathlib\ndef S : Prop := True\n'
        self.cases['44'] = dict(self.cases['44'], files=self.cases['44']['files'] + [['statements/s.lean', blob(stmt),
                                                                                      sha(stmt)]])
        self.context['oleans']['OMAStatements.S_s'] = sha(b'olean')  # the trusted builder's hash (H3)
        self.recampaign()
        src = self.d / 'prebuilt-s.lean'
        src.write_bytes(stmt)
        name, data = self.bodies['44']
        imp = dict(imports='OMAStatements.S_s')
        for deps in (None, [dict(source=str(self.d / 'check.sh'), olean=str(f))],
                     [dict(source=str(src), olean=str(self.d / 'check.sh'))]):
            w = self.witness()
            self.controls(w)
            o = self.obs('dep', name, data, lint_extra=imp)
            if deps is not None:
                o['deps'] = deps
            with self.assertRaises(Err):
                w.observe('44', o)
        w = self.witness()
        self.controls(w)
        o = dict(self.obs('dep', name, data, lint_extra=imp), deps=[dict(source=str(src), olean=str(f))])
        self.assertTrue(w.observe('44', o))
        self.assertEqual(w.records['44']['deps'], [['statements/s.lean', sha(b'olean')]])
        self.assertEqual(w.records['44']['statement'], ['OMAStatements.S_s', sha(b'olean')])
        self.lib.chmod(0o775)  # the search path changed during the job
        with self.assertRaises(Err):
            w.finish()
        self.lib.chmod(0o755)

    def test_5_replay_reads_a_witness_owned_copy(self):
        log = self.d / 'replay.log'
        w = self.witness()
        self.controls(w)
        name, data = self.bodies['42']
        o = self.obs('cp', name, data)
        linked = o['body'] + '.link'
        os.link(o['body'], linked)  # the harness hardlinks the staged submission (batch_check.sh)
        self.assertTrue(w.observe('42', o))
        seen = json.loads(log.read_text().splitlines()[-1])
        self.assertNotEqual(seen['path'], o['olean'])
        self.assertEqual(os.path.dirname(seen['path']), w.stage)
        self.assertEqual(seen['mode'], 0o444)
        self.assertFalse(os.path.exists(seen['path']))  # removed after the replay
        self.assertEqual(w.records['42']['olean'], sha(Path(o['olean']).read_bytes()))
        name, data = self.bodies['43']
        o = self.obs('nl', name, data)
        os.link(o['olean'], o['olean'] + '.2')  # a second name a sandbox process could write through
        self.assertFalse(w.observe('43', o))
        self.assertEqual(w.records['43']['why'], 'no olean')

    def test_6_controls_are_pinned_and_the_replay_rejects_the_negative(self):
        Err = W['WitnessError']
        pos, neg = W['CONTROL']
        with self.assertRaises(Err):  # the context must pin both controls
            ctx = dict(self.context)
            del ctx['controls']
            self.context = ctx
            self.recampaign()
            self.witness()
        self.setUp()
        w = self.witness()
        with self.assertRaises(Err):  # another file as the positive control
            w.control(pos, self.obs('p', W['POSITIVE'], b'other'))
        w = self.witness()
        self.assertTrue(w.control(pos, self.obs('p', W['POSITIVE'], b'good')))
        with self.assertRaises(Err):  # another file as the negative control
            w.control(neg, self.obs('n', W['POSITIVE'], b'other', verdict='rejected', olean='axiom'))
        for olean in ('ok', 'crash'):  # check.sh rejects, but the replay accepts it or does not run
            w = self.witness()
            w.control(pos, self.obs('p', W['POSITIVE'], b'good'))
            with self.assertRaises(Err):
                w.control(neg, self.obs('n' + olean, W['POSITIVE'], b'bad', verdict='rejected', olean=olean))
        w = self.witness()
        w.control(pos, self.obs('p', W['POSITIVE'], b'good'))
        o = self.obs('nn', W['POSITIVE'], b'bad', verdict='rejected', olean='axiom')
        os.unlink(o['olean'])
        with self.assertRaises(Err):  # no olean: the replay was not exercised
            w.control(neg, o)
        w = self.witness()
        w.control(pos, self.obs('p', W['POSITIVE'], b'good'))
        self.assertFalse(w.control(neg, self.obs('ng', W['POSITIVE'], b'bad', verdict='rejected', olean='guard')))


class MustFixR3(Fixture):
    """Review of claude/hf-signer-r2 5ad826c: the re-roll oracle (A), the replay's runtime (B), item 4's gaps, item 11
    (DoS), the gate's defense in depth (tests/test_hf_gate.py) and symlinks in any path component."""

    def review(self, part, records, native=None, job=None, signer=None):
        return R['review'](self.raw, part, job or self.job, records, {} if native is None else native,
                           signer or self.review_signer, self.keys, self.now, self.state)

    def test_A_one_witness_part_per_campaign(self):
        part, records = self.run_job()
        again, records2 = self.run_job(clock=iter([self.now - 100, self.now - 9]).__next__)  # re-signed: new finished
        self.assertNotEqual(part, again)
        with self.assertRaises(R['Pending']) as p:
            self.review(part, records)
        bound = json.loads((self.state / (sha(self.raw) + '.json')).read_text())
        self.assertEqual((bound['witness'], bound['job']), (sha(part.encode()), self.job['id']))
        self.assertEqual(os.stat(self.state / (sha(self.raw) + '.json')).st_mode & 0o777, 0o600)
        for other, job in ((again, None), (part, dict(self.job, id='6b2478190b2303e815906184'))):
            with self.assertRaises(R['Mismatch']) as m:  # another witness part (or job) for this campaign
                self.review(other, records2, self.native(records2), job=job)
            self.assertEqual(m.exception.alert['alert'], 'hf-witness-reroll')
            self.assertEqual(m.exception.alert['witness'], self.witness_signer.public)
        with self.assertRaises(R['Pending']) as q:  # the bound part itself: the same sample, as often as needed
            self.review(part, records)
        self.assertEqual(q.exception.prs, p.exception.prs)
        packet = self.review(part, records, self.native(records))
        self.assertTrue((self.state / (sha(self.raw) + '.signed')).exists())
        self.assertEqual(json.loads(packet)['receipt'].split('.')[:2], part.split('.'))
        with self.assertRaises(R['Mismatch']):  # still refused after signing
            self.review(again, records2, self.native(records2))
        self.state.chmod(0o770)  # a state directory someone else could write is no state
        with self.assertRaisesRegex(Exception, 'not read-only'):
            self.review(part, records, self.native(records))
        self.state.chmod(0o700)
        # the CLI needs a state directory
        with self.assertRaises(SystemExit), mock.patch('sys.stderr'):
            R['main'](['review', '--campaign', 'c', '--context', 'x', '--witness', 'w', '--job-record', 'j',
                       '--records', 'r', '--rechecks', 'n', '--keys', 'k'])

    def test_A_sampling_defaults_follow_D4(self):
        self.assertEqual((R['RATE'], R['MINIMUM']), (0.10, 2))
        self.assertGreaterEqual(R['FULL_CAMPAIGNS'], 1)
        prs = [str(n) for n in range(100, 200)]
        self.assertEqual(len(R['sample'](prs, 's', 0.10)), 10)
        self.assertEqual(len(R['sample'](prs[:5], 's', 0.10)), 2)
        part, records = self.run_job()
        positives = sorted((str(r['pr']) for r in records if r['observed'] == 'positive'), key=int)
        with self.assertRaises(R['Pending']) as p:  # the first campaigns: every positive is re-checked natively
            self.review(part, records)
        self.assertEqual(p.exception.prs, positives)
        R['resolve'](self.state, self.native(records))  # else the pending samples are drawn again (item 1 of r4)
        for i in range(R['FULL_CAMPAIGNS']):
            (self.state / ('%064x.signed' % i)).write_bytes(b'')
        self.cfg['challenge'] = '8' * 64
        self.raw = enc(self.cfg)
        part, records = self.run_job()
        with self.assertRaises(R['Pending']) as p:  # then 10 %, at least 2
            self.review(part, records)
        self.assertEqual(len(p.exception.prs), 2)
        self.assertEqual(json.loads((self.state / (sha(self.raw) + '.json')).read_text())['rate'], 0.1)
        with self.assertRaises(R['Pending']) as s:
            R['stock_recheck']([dict(pr=n, observed='positive', lint='a' * 64) for n in range(100, 110)], {},
                               self.keys, self.witness_signer.public)
        self.assertEqual(len(s.exception.prs), 2)

    def test_B_replay_is_the_toolchain_lean_in_the_measured_sandbox_without_lake(self):
        w = self.witness()
        self.controls(w)
        name, data = self.bodies['42']
        self.assertTrue(w.observe('42', self.obs('b', name, data)))
        sandbox = json.loads((self.d / 'sandbox.log').read_text().splitlines()[-1])
        argv = sandbox['argv']
        self.assertEqual(os.path.realpath(sandbox['exe']), PYTHON)
        self.assertEqual(argv[0], os.path.realpath(self.d / 'lts_sandbox.py'))
        self.assertEqual(argv[1], '--uid')
        self.assertIn(int(argv[2]), W['WITNESS_UIDS'])
        cmd = argv[argv.index('--') + 1:]
        self.assertEqual(cmd[:3], [str(self.toolchain / 'bin' / 'lean'), '--run', str(self.d / 'hf_replay.lean')])
        self.assertFalse([a for a in argv if 'lake' in a])
        seen = json.loads((self.d / 'replay.log').read_text().splitlines()[-1])
        self.assertEqual(set(seen['env']) - {'LC_CTYPE'}, {'LEAN_PATH', 'LEAN_SYSROOT', 'HOME', 'TMPDIR', 'PATH', 'LANG'})
        self.assertEqual((seen['env']['LEAN_PATH'], seen['env']['LEAN_SYSROOT']), (str(self.lib), str(self.toolchain)))
        self.assertEqual(seen['cwd_entries'], [])  # a fresh, empty working directory: no lakefile, manifest or .lake
        self.assertFalse(os.path.exists(seen['cwd']))
        Err = W['WitnessError']
        for change in (dict(sandbox=False), dict(argv=['lake', 'env', 'lean']), dict(env=dict(LEAN_PATH='/tmp')),
                       dict(cwd=str(self.d)), dict(python='/bin/sh'), dict(toolchain=str(self.d))):
            with self.subTest(change=change), self.assertRaises(Err):
                W['Witness'](self.witness_signer, self.raw, self.context, self.runtime, dict(self.replay, **change),
                             clock=lambda: self.now - 100)
        for label in ('python3', 'lts_sandbox.py'):  # the runtime must measure what the replay runs
            runtime = dict(self.runtime, files={k: v for k, v in self.runtime['files'].items() if k != label})
            with self.assertRaises(Err):
                W['Witness'](self.witness_signer, self.raw, self.context, runtime, self.replay)
        for path in (self.d / 'hf_replay.lean', self.d / 'lts_sandbox.py', self.toolchain / 'bin' / 'lean', self.d):
            with self.subTest(path=path):
                mode = path.stat().st_mode & 0o777
                path.chmod(mode | 0o020)  # writable by a sandbox uid (group): refused at the start
                with self.assertRaises(Err):
                    self.witness()
                path.chmod(mode)
                w = self.witness()
                self.controls(w)
                path.chmod(mode | 0o020)  # made writable during the job (A-B-A): no replay, and no signature
                name, data = self.bodies['43']
                self.assertFalse(w.observe('43', self.obs('aba', name, data)))
                self.assertEqual(w.records['43']['why'], 'no replay')
                with self.assertRaises(Err):
                    w.finish()
                path.chmod(mode)

    def test_4b_statement_olean_is_the_one_the_replay_imports(self):
        Err = W['WitnessError']
        fc = self.lib / 'FormalConjectures' / 'ErdosProblems'
        fc.mkdir(parents=True)
        (fc / '501.olean').write_bytes(b'fc 501')
        (self.lib / 'OMAStatements' / 'S_s.olean').write_bytes(b'olean s')
        (self.lib / 'OMAStatements' / 'S_t.olean').write_bytes(b'olean t')
        stmt = b'import Mathlib\ndef S : Prop := True\n'
        self.cases['44'] = dict(self.cases['44'], files=self.cases['44']['files'] + [['statements/s.lean', blob(stmt),
                                                                                      sha(stmt)]])
        self.recampaign()
        src = self.d / 'prebuilt-s.lean'
        src.write_bytes(stmt)
        dep = [dict(source=str(src), olean=str(self.lib / 'OMAStatements' / 'S_s.olean'))]
        self.context['oleans'].update({'FormalConjectures.ErdosProblems.«501»': sha(b'fc 501'),
                                       'OMAStatements.S_s': sha(b'olean s'), 'OMAStatements.S_t': sha(b'olean t')})
        self.recampaign()
        w = self.witness()
        self.controls(w)
        name, data = self.bodies['42']
        module = 'FormalConjectures.ErdosProblems.«501»'
        self.assertTrue(w.observe('42', self.obs('fc', name, data, lint_extra=dict(imports=module))))
        self.assertEqual(w.records['42']['statement'], [module, sha(b'fc 501')])
        name, data = self.bodies['43']
        self.assertFalse(w.observe('43', self.obs('miss', name, data,
                                                  lint_extra=dict(imports='FormalConjectures.Missing'))))
        self.assertEqual((w.records['43']['why'], w.records['43']['statement']), ('statement olean', None))
        name, data = self.bodies['44']
        o = dict(self.obs('t', name, data, lint_extra=dict(imports='OMAStatements.S_t')), deps=dep)
        self.assertFalse(w.observe('44', o))  # the dependency is not the module lint imports
        self.assertEqual(w.records['44']['why'], 'statement deps')
        (fc / '501.olean').write_bytes(b'fc 501, rebuilt')  # a statement olean that changed after it was used
        with self.assertRaises(Err):
            w.finish()
        (fc / '501.olean').write_bytes(b'fc 501')
        w = self.witness()
        self.controls(w)
        o = dict(self.obs('fcdep', name, data, lint_extra=dict(imports=module)), deps=dep)
        self.assertFalse(w.observe('44', o))  # a FormalConjectures target has no prerequisite
        self.assertEqual(w.records['44']['why'], 'statement deps')
        # a module shadowed by an earlier search path entry: the replay would load that one, not the prebuilt file
        shadow = self.d / 'lib0'
        (shadow / 'OMAStatements').mkdir(parents=True)
        (shadow / 'OMAStatements' / 'S_s.olean').write_bytes(b'other s')
        self.replay['search_path'] = [str(shadow), str(self.lib)]
        w = self.witness()
        self.controls(w)
        o = dict(self.obs('shadow', name, data, lint_extra=dict(imports='OMAStatements.S_s')), deps=dep)
        with self.assertRaises(Err):
            w.observe('44', o)
        self.replay['search_path'] = [str(self.lib)]
        w = self.witness()
        self.controls(w)
        (self.lib / 'OMAStatements' / 'S_s.olean').write_bytes(b'olean s, swapped after the start')
        o = dict(self.obs('swap', name, data, lint_extra=dict(imports='OMAStatements.S_s')), deps=dep)
        with self.assertRaises(Err):
            w.observe('44', o)
        (self.lib / 'OMAStatements' / 'S_s.olean').write_bytes(b'olean s')
        case = self.cases['44']
        self.cases['44'] = dict(case, files=case['files'][:1])
        self.recampaign()
        part, records = self.run_job()
        rec = next(r for r in records if r['pr'] == 42)
        row = dict(pr=42, observed='positive', lint=rec['lint'], item=rec['item'], result=sha(enc(rec)))
        R['check_record'](rec, row, self.cases['42'], self.cfg, sha(self.raw))
        self.assertEqual(rec['statement'], ['Mathlib', sha(b'mathlib olean')])
        for bad in (dict(rec, statement=None), dict(rec, statement=['Mathlib', 'x'])):
            with self.assertRaises(ValueError):
                R['check_record'](bad, row, self.cases['42'], self.cfg, sha(self.raw))
        rec = next(r for r in records if r['pr'] == 44)
        good = dict(rec, item=sha(enc(case)), deps=[['statements/s.lean', 'e' * 64]],
                    statement=['OMAStatements.S_s', 'e' * 64],
                    replay=dict(rec['replay'], imports=['Init', 'OMAStatements.S_s']))
        row = dict(row, pr=44, lint=rec['lint'], item=sha(enc(case)))
        R['check_record'](good, row, case, self.cfg, sha(self.raw))
        with self.assertRaises(ValueError):  # the dependency must be the statement olean
            R['check_record'](dict(good, statement=['OMAStatements.S_s', 'f' * 64]), row, case, self.cfg, sha(self.raw))

    def test_11_bad_sandbox_json_is_a_review_row_not_a_crash(self):
        name, data = self.bodies['42']
        bad_lint = (b'{"ok": NaN}', b'{"ok": true, "x": 1e400}', b'{"x": -Infinity}', b'not json', b'[1, 2]',
                    b'"lint"', b'[' * 200000, b'{"ok": true, "ok": false}')
        bad_verdict = (b'[1]', b'"accepted"', b'{"verdict": Infinity}', b'null', b'\xff\xfe')
        for which, contents in (('lint', bad_lint), ('verdict', bad_verdict), ('replay', (b'nan',))):
            for raw in contents:
                with self.subTest(which=which, raw=raw[:20]):
                    w = self.witness()
                    self.controls(w)
                    o = self.obs('bad', name, data, olean='nan' if which == 'replay' else 'ok')
                    if which != 'replay':
                        Path(o[which]).write_bytes(raw)
                    self.assertFalse(w.observe('42', o))
                    self.assertEqual(w.records['42']['observed'], 'review')
                    part, records = w.finish()  # the job still signs its other rows
                    self.assertEqual(G['verify'](self.witness_signer.public, *part.split('.'))['report']['rows'][0]
                                     ['result'], sha(enc(records[0])))

    def test_paths_refuse_symlinks_in_any_component(self):
        Err = W['WitnessError']
        real = self.d / 'real'
        real.mkdir()
        (real / 'f').write_bytes(b'x')
        os.symlink(real, self.d / 'via')
        self.assertEqual(W['safe_read'](str(real / 'f'), 10), b'x')
        for path in (str(self.d / 'via' / 'f'), str(real) + '/../real/f', str(real) + '//f', 'real/f'):
            with self.subTest(path=path), self.assertRaises(Err):
                W['safe_read'](path, 10)
        name, data = self.bodies['42']
        for key, why in (('lint', 'lint'), ('verdict', 'check.sh did not accept'), ('olean', 'no olean')):
            with self.subTest(key=key):
                w = self.witness()
                self.controls(w)
                o = self.obs('sym', name, data)
                os.symlink(os.path.dirname(o[key]), self.d / ('to-' + key))
                o[key] = str(self.d / ('to-' + key) / os.path.basename(o[key]))  # a symlinked parent directory
                self.assertFalse(w.observe('42', o))
                self.assertEqual(w.records['42']['why'], why)
        w = self.witness()
        self.controls(w)
        o = self.obs('symb', name, data)
        os.symlink(os.path.dirname(o['body']), self.d / 'to-body')
        o['body'] = str(self.d / 'to-body' / 'sub.lean')
        with self.assertRaises(Err):  # the harness's own staged file: a fault of the job
            w.observe('42', o)


class MustFixR4(Fixture):
    """Review of claude/hf-signer-r3 664b8c8 (fixed on claude/hf-e2e-r1): 1 re-roll by expiry, 2 native results bound
    to head and blob, 5 a reduction prerequisite is a row, 6 the lint statement must be replayed, 7 the daily stock
    sample is kept; nits: bounded replay output, per-case faults, measure()."""

    def review(self, part, records, native=None, now=None, **kw):
        return R['review'](self.raw, part, self.job, records, {} if native is None else native, self.review_signer,
                           self.keys, self.now if now is None else now, self.state, **kw)

    def test_1_expiry_with_pending_samples_alerts_and_the_heads_are_drawn_again(self):
        self.assertGreaterEqual(W['EXPIRY'], 2700)  # 45 min at least for Mathlib-sized native re-checks
        self.assertEqual((W['EXPIRY_MIN'], W['EXPIRY_MAX']), (G['EXPIRY_MIN'], G['EXPIRY_MAX']))
        part, records = self.run_job()
        finished = json.loads(base64.b64decode(part.split('.')[0]))['finished']
        self.assertEqual(json.loads(base64.b64decode(part.split('.')[0]))['expires'], finished + W['EXPIRY'])
        with self.assertRaises(R['Pending']) as p:
            self.review(part, records)
        late = finished + W['EXPIRY']
        with self.assertRaises(R['Alert']) as a:  # the window closed with re-checks missing: an alert, not exit 3
            self.review(part, records, now=late)
        self.assertEqual(a.exception.alert['alert'], 'hf-sample-expired')
        self.assertEqual(a.exception.alert['prs'], p.exception.prs)
        # the same heads in a new campaign, past the full-check phase and at the smallest sample: every pending
        # (pr, head, blob) is drawn again, whatever the new seed
        for i in range(R['FULL_CAMPAIGNS']):
            (self.state / ('%064x.signed' % i)).write_bytes(b'')
        self.cfg['challenge'] = '7' * 64
        self.raw = enc(self.cfg)
        part2, records2 = self.run_job()
        with self.assertRaises(R['Pending']) as q:
            self.review(part2, records2, minimum=1, rate=0.01)
        self.assertEqual(q.exception.prs, p.exception.prs)
        # a native result for another head is no result: still pending; for this head, it resolves the old sample too
        native = self.native(records2)
        stale = {k: dict(v, head='e' * 40) for k, v in native.items()}
        with self.assertRaises(R['Pending']):
            self.review(part2, records2, stale, minimum=1, rate=0.01)
        packet = self.review(part2, records2, native, minimum=1, rate=0.01)
        self.assertTrue(json.loads(packet)['receipt'])
        self.assertEqual([d for d in R['samples'](self.state).values() if not d['done']], [])
        # a context may choose the window, within the gate's bounds only
        for bad in (W['EXPIRY_MIN'] - 1, W['EXPIRY_MAX'] + 1, '3600'):
            self.context['expiry'] = bad
            self.recampaign()
            with self.assertRaisesRegex(W['WitnessError'], 'context expiry'):
                self.witness()
        # CLI: exit 5 and the alert name (the job record as the HF API gives it: R3, job_record())
        self.context.pop('expiry')
        spec = dict(self.job['spec'], command=self.job['spec']['command'] + ['--main-commit', self.context['base']])
        self.job = dict(self.job, spec=spec)
        self.recampaign()
        self.cfg['challenge'] = '6' * 64
        self.raw = enc(self.cfg)
        part3, records3 = self.run_job()
        iso = lambda t: time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime(t))  # noqa: E731
        record = dict(id=self.job['id'], createdAt=iso(self.job['created']), finishedAt=iso(self.job['ended']),
                      dockerImage=spec['image'], command=spec['command'], arguments=[], environment={},
                      secrets=spec['secrets'], flavor=spec['flavor'], status=dict(stage='COMPLETED'),
                      owner=dict(name='Left-To-Solve', type='org'))
        files = {}
        for k, v in dict(campaign=self.raw, context=enc(self.context), witness=part3.encode(),
                         **{'job-record': enc(record)}, records=b''.join(enc(r) + b'\n' for r in records3),
                         rechecks=b'{}', keys=self.keys).items():
            files[k] = self.d / ('cli-' + k)
            files[k].write_bytes(v)
        args = ['review'] + [x for k, f in files.items() for x in ('--' + k, str(f))] + ['--state', str(self.state),
                                                                                       '--job-id', self.job['id']]
        with mock.patch('sys.stdin', mock.Mock(readline=lambda: self.rkey + '\n')), \
                mock.patch('time.time', lambda: finished + 10 ** 5), mock.patch('builtins.print') as out:
            self.assertEqual(R['main'](args), 5)
        self.assertEqual(json.loads(out.call_args[0][0])['alert'], 'hf-sample-expired')

    def test_2_native_results_must_be_for_the_case_head_and_blob(self):
        part, records = self.run_job()
        native = self.native(records)
        for field in ('head', 'blob'):
            wrong = {k: dict(v, **{field: 'f' * 40}) for k, v in native.items()}
            with self.assertRaises(R['Pending']):  # not a result for this case
                self.review(part, records, wrong)
            missing = {k: {x: y for x, y in v.items() if x != field} for k, v in native.items()}
            with self.assertRaises(R['Pending']):
                self.review(part, records, missing)
        bad = dict(native)
        bad['42'] = dict(native['42'], lint='0' * 64)
        with self.assertRaises(R['Mismatch']):
            self.review(part, records, bad)

    def test_5_a_reduction_prerequisite_is_a_review_row_not_a_campaign_abort(self):
        red = b'import Mathlib\nnamespace OMA.R_r\ndef H1 : Prop := True\nend OMA.R_r\n'
        (self.lib / 'OMAReductions').mkdir(mode=0o755)
        (self.lib / 'OMAReductions' / 'R_r.olean').write_bytes(b'reduction olean')
        src = self.d / 'R_r.lean'
        src.write_bytes(red)
        self.cases['44'] = dict(self.cases['44'], files=self.cases['44']['files'] + [['reductions/r.lean', blob(red),
                                                                                      sha(red)]])
        self.recampaign()
        w = self.witness()
        self.assertEqual(w.prebuilt['reductions/r.lean'][2], sha(b'reduction olean'))  # measured at start, too
        self.controls(w)
        name, data = self.bodies['44']
        o = dict(self.obs('red', name, data, lint_extra=dict(imports='OMAReductions.R_r')),
                 deps=[dict(source=str(src), olean=str(self.lib / 'OMAReductions' / 'R_r.olean'))])
        self.assertFalse(w.observe('44', o))
        self.assertEqual(w.records['44']['why'], 'statement deps')  # native only, as hf_gate.import_matches()
        self.assertEqual(w.records['44']['deps'], [['reductions/r.lean', sha(b'reduction olean')]])
        # any other fault while judging one case is that case's review row
        name, data = self.bodies['42']
        with mock.patch.object(w, '_statement_ok', side_effect=KeyError('x')):
            self.assertFalse(w.observe('42', self.obs('boom', name, data)))
        self.assertEqual(w.records['42']['why'], 'witness error: KeyError')
        self.assertEqual([r['observed'] for r in w.finish()[1]], ['review', 'missing', 'review'])

    def test_6_the_recorded_statement_must_be_imported_by_the_replay(self):
        w = self.witness()
        self.controls(w)
        name, data = self.bodies['42']
        self.assertFalse(w.observe('42', self.obs('na', name, data, olean='noallow')))
        self.assertEqual(w.records['42']['why'], 'replay did not import the lint statement')
        self.assertIn('the olean does not import', (TOOLS / 'hf' / 'hf_replay.lean').read_text())

    def test_7_the_daily_stock_sample_is_kept_and_a_missed_day_alerts(self):
        records = [dict(pr=n, observed='positive', lint='a' * 64, blob='b' * 40) for n in range(100, 140)]
        recheck = lambda native, **kw: R['stock_recheck'](records, native, self.keys, self.witness_signer.public,
                                                          state=self.state, **kw)
        with self.assertRaises(R['Pending']) as p:
            recheck({}, today='2026-12-18')
        for rate in (0.5, 1.0):  # calling again (any rate) cannot draw another sample for the day
            with self.assertRaises(R['Pending']) as q:
                recheck({}, rate=rate, today='2026-12-18')
            self.assertEqual(q.exception.prs, p.exception.prs)
        with self.assertRaises(R['Alert']) as a:  # the next day, the 18th was never completed
            recheck({}, today='2026-12-19')
        self.assertEqual((a.exception.alert['alert'], a.exception.alert['days']),
                         ('hf-stock-recheck-missing', ['2026-12-18']))
        with self.assertRaises(R['Alert']) as b:  # completing it late is still an alert for the missing ones
            recheck({}, day='2026-12-18', today='2026-12-19')
        self.assertEqual(b.exception.alert['prs'], p.exception.prs)
        native = {pr: dict(verdict='accepted', lint='a' * 64, blob='b' * 40) for pr in p.exception.prs}
        self.assertEqual(recheck(native, day='2026-12-18', today='2026-12-19'), p.exception.prs)
        with self.assertRaises(R['Pending']):  # the 19th's own sample, no alert left
            recheck({}, today='2026-12-19')
        with self.assertRaises(ValueError):  # a past day is completed, never drawn late
            recheck({}, day='2026-12-01', today='2026-12-19')

    def test_nits_bounded_replay_output_and_measure(self):
        w = self.witness()
        self.controls(w)
        name, data = self.bodies['42']
        self.assertFalse(w.observe('42', self.obs('fl', name, data, olean='flood')))  # 4 MB of output: no replay
        self.assertIsNone(w.records['42']['replay'])
        rc, tail = W['bounded_run']([PYTHON, '-c', 'print("y" * 3000000)'], {}, str(self.d), 30, 1000)
        self.assertEqual((rc, len(tail)), (0, 1000))
        fifo = self.d / 'fifo'
        os.mkfifo(fifo)
        for bad in (str(fifo), str(self.d), 'relative/path'):
            with self.assertRaises(W['WitnessError']):
                W['measure'](dict(files={'x': bad}, values={}))
        link = self.d / 'python3-link'
        os.symlink(PYTHON, link)  # a link names the file it resolves to (as /usr/local/bin/python3)
        self.assertEqual(W['measure'](dict(files={'p': str(link)}, values={})),
                         W['measure'](dict(files={'p': PYTHON}, values={})))


class OleanPins(Fixture):
    """DESIGN.md H3 / §8 item 4: the statement oleans are pinned by the trusted builder through the context hash."""

    def test_context_must_pin_the_statement_oleans(self):
        Err = W['WitnessError']
        for bad in (None, [], {'Mathlib': 'x'}, {'not a name!': sha(b'x')}):
            with self.subTest(bad=bad):
                ctx = dict(self.context)
                if bad is None:
                    del ctx['oleans']
                else:
                    ctx['oleans'] = bad
                self.context = ctx
                self.recampaign()
                with self.assertRaises(Err):
                    self.witness()

    def test_a_statement_olean_other_than_the_pinned_one_is_never_positive(self):
        stmt = b'import Mathlib\ndef S : Prop := True\n'
        f = self.lib / 'OMAStatements' / 'S_s.olean'
        f.write_bytes(b'prebuilt in the job')
        src = self.d / 'prebuilt-s.lean'
        src.write_bytes(stmt)
        self.cases['44'] = dict(self.cases['44'], files=self.cases['44']['files'] + [['statements/s.lean', blob(stmt),
                                                                                      sha(stmt)]])
        imp = dict(imports='OMAStatements.S_s')
        for pins, want in (({'Mathlib': sha(b'mathlib olean')}, 'statement pin'),  # not pinned at all
                           ({'Mathlib': sha(b'mathlib olean'), 'OMAStatements.S_s': sha(b'built on GitHub')},
                            'statement pin'),  # pinned, another hash
                           ({'Mathlib': sha(b'other mathlib'), 'OMAStatements.S_s': sha(b'prebuilt in the job')},
                            '')):
            with self.subTest(pins=pins):
                self.context = dict(self.context, oleans=pins)
                self.recampaign()
                w = self.witness()
                self.controls(w)
                name, data = self.bodies['44']
                o = dict(self.obs('pin', name, data, lint_extra=imp), deps=[dict(source=str(src), olean=str(f))])
                self.assertEqual(w.observe('44', o), want == '')
                self.assertEqual(w.records['44']['why'], want)
                self.assertEqual(w.records['44']['statement'], ['OMAStatements.S_s', sha(b'prebuilt in the job')])
                name, data = self.bodies['42']  # imports Mathlib: positive only with Mathlib's pinned hash
                self.assertEqual(w.observe('42', self.obs('m', name, data)), pins['Mathlib'] == sha(b'mathlib olean'))
                part, records = w.finish()
                if want:
                    self.assertNotIn('44', [str(r['pr']) for r in records if r['observed'] == 'positive'])


class ReplaySelftestCases(unittest.TestCase):
    """Item 6, D6: tools/hf/replay_selftest.py covers every check.sh guard form and known-bad oleans, and its own
    verdict logic fails a replay that always says "ok" (run: replay_selftest.py --local DIR, or the HF Job)."""

    @classmethod
    def setUpClass(cls):
        cls.S = runpy.run_path(str(TOOLS / 'hf' / 'replay_selftest.py'))

    def test_every_guard_form_has_a_passing_and_a_failing_fixture(self):
        S = self.S
        by_form = {}
        for c in S['CASES']:
            self.assertIn(c.get('src') or c['name'], S['SYN'] if 'path' not in c else {c['name']: 1})
            self.assertIn(c['replay'], ('ok', 'reject', 'none'))
            if c.get('guard'):
                by_form.setdefault(c['guard'], set()).add(c['replay'])
        self.assertEqual(set(by_form), S['GUARD_FORMS'])
        for form, got in by_form.items():
            self.assertEqual(got, {'none'} if form == 'bad import' else {'ok', 'reject'}, form)

    def test_known_bad_oleans_must_be_refused_by_the_replay(self):
        S = self.S
        controls = [c for c in S['CASES'] if c.get('control')]
        names = {c['name'] for c in controls}
        self.assertTrue({'neg_fix_sorry', 'neg_fix_stmt', 'neg_erdos501_sorry', 'neg_erdos501_stmt'} <= names)
        for c in controls:
            self.assertEqual((c['replay'], c['expect']), ('reject', False), c['name'])
            self.assertFalse(c.get('tamper'))  # each compiles to a well-formed olean
        lying = dict(schema='lts/hf-replay/1', replayed=True, constants=1, theorem='OMA.solution', guard='ok',
                     axioms=[], imports=['Init'], search_path=[])
        for c in S['CASES']:
            lint = S['lint_of'](c)
            lying['imports'] = ['Init', lint['imports']]
            lying['theorem'] = lint['theorem']
            res = S['evaluate'](c, lint, dict(lying), 'f' * 64)
            self.assertEqual(res['ok'], c['replay'] == 'ok' and (c['expect'] or not res['positive']), c['name'])
            if c.get('control'):
                self.assertFalse(res['ok'], c['name'])

    def test_evaluate_accepts_the_expected_answers(self):
        S = self.S
        for c in S['CASES']:
            lint = S['lint_of'](c)
            replay = None
            if c['replay'] != 'none':
                replay = dict(schema='lts/hf-replay/1', replayed=True, constants=1, theorem=lint['theorem'],
                              guard='ok' if c['replay'] == 'ok' else 'fail: x', axioms=[],
                              imports=['Init', lint['imports']], search_path=[])
            self.assertTrue(S['evaluate'](c, lint, replay, 'f' * 64)['ok'], c['name'])


if __name__ == '__main__':
    unittest.main()
