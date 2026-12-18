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
import json, os, stat, sys
args = sys.argv[1:]
olean, allow, rest = args[0], args[1], args[2:]
thm = rest[rest.index('--') + 1]
mode = open(olean, 'rb').read().split(b'\n')[0].decode()
if os.environ.get('LOG'):
    with open(os.environ['LOG'], 'a') as log:
        log.write(json.dumps(dict(path=olean, mode=stat.S_IMODE(os.stat(olean).st_mode), allow=allow)) + '\n')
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
print(json.dumps(out))
'''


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
        (self.d / 'replay.py').write_text(FAKE_REPLAY)
        self.lib = self.d / 'lib'  # the replay's search path: read-only to every sandbox uid
        (self.lib / 'OMAStatements').mkdir(parents=True)
        self.lib.chmod(0o755)
        (self.lib / 'OMAStatements').chmod(0o755)
        self.replay = dict(argv=[sys.executable, '-I', str(self.d / 'replay.py')], sandbox=False, timeout=30,
                           search_path=[str(self.lib)])
        for name in ('lean', 'check.sh', 'lts_sandbox.py', 'hf_witness.py', 'hf_replay.lean'):
            (self.d / name).write_bytes(b'runtime ' + name.encode())
        self.runtime = dict(files={n: str(self.d / n) for n in ('lean', 'check.sh', 'lts_sandbox.py',
                                                                 'hf_witness.py', 'hf_replay.lean')},
                            values=dict(image='python@sha256:' + 'a' * 64, mathlib='b' * 40, cache='c' * 64))
        self.control_bodies = {W['CONTROL'][0]: b'good', W['CONTROL'][1]: b'bad'}
        self.context = dict(base='1' * 40, cache='c' * 64, image=self.runtime['values']['image'],
                            controls={n: [blob(b), sha(b)] for n, b in self.control_bodies.items()})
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
        self.assertFalse(w.control(W['CONTROL'][1], self.obs('cneg', pos, b'bad', verdict='rejected', olean='axiom')))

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
            w.control(W['CONTROL'][0], self.obs('cp', W['POSITIVE'], b'good', verdict='rejected'))
        w = self.witness()
        with self.assertRaises(Err):  # a negative control that passes
            w.control(W['CONTROL'][1], self.obs('cn', W['POSITIVE'], b'bad', olean='axiom'))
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
            R['review'](self.raw, part, self.job, records, {}, self.review_signer, self.keys, self.now)
        positives = [str(r['pr']) for r in records if r['observed'] == 'positive']
        self.assertEqual(p.exception.prs, R['sample'](positives, seed, 0.05))
        with self.assertRaises(R['Pending']) as again:  # the same sample after the native re-checks are added
            R['review'](self.raw, part, self.job, records, {}, self.review_signer, self.keys, self.now)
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
        self.replay['env'] = dict(LOG=str(log))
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
        f = self.lib / 'OMAStatements' / 'S_x.olean'
        f.write_bytes(b'olean')
        f.chmod(0o666)
        with self.assertRaises(Err):  # one module in it a sandbox uid could replace
            self.witness()
        f.chmod(0o444)
        os.symlink('/etc', self.lib / 'out')
        with self.assertRaises(Err):  # a link out of it
            self.witness()
        os.unlink(self.lib / 'out')
        with self.assertRaises(Err):  # the replay must not get LEAN_PATH from its config
            W['Witness'](self.witness_signer, self.raw, self.context, self.runtime,
                         dict(self.replay, env=dict(LEAN_PATH='/tmp')), clock=lambda: self.now - 100)
        # a replay that read modules from anywhere else is no replay
        w = self.witness()
        self.controls(w)
        name, data = self.bodies['42']
        self.assertFalse(w.observe('42', self.obs('sp', name, data, olean='path')))
        self.assertEqual(w.records['42']['why'], 'no replay')
        # a case with a merged statement: its source must be the pinned bytes, its olean in the search path
        stmt = b'import Mathlib\ndef S : Prop := True\n'
        self.cases['44'] = dict(self.cases['44'], files=self.cases['44']['files'] + [['statements/s.lean', blob(stmt),
                                                                                      sha(stmt)]])
        self.recampaign()
        src = self.d / 'prebuilt-s.lean'
        src.write_bytes(stmt)
        name, data = self.bodies['44']
        for deps in (None, [dict(source=str(self.d / 'replay.py'), olean=str(f))],
                     [dict(source=str(src), olean=str(self.d / 'replay.py'))]):
            w = self.witness()
            self.controls(w)
            o = self.obs('dep', name, data)
            if deps is not None:
                o['deps'] = deps
            with self.assertRaises(Err):
                w.observe('44', o)
        w = self.witness()
        self.controls(w)
        o = dict(self.obs('dep', name, data), deps=[dict(source=str(src), olean=str(f))])
        self.assertTrue(w.observe('44', o))
        self.assertEqual(w.records['44']['deps'], [['statements/s.lean', sha(b'olean')]])
        self.lib.chmod(0o775)  # the search path changed during the job
        with self.assertRaises(Err):
            w.finish()
        self.lib.chmod(0o755)

    def test_5_replay_reads_a_witness_owned_copy(self):
        log = self.d / 'replay.log'
        self.replay['env'] = dict(LOG=str(log))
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
