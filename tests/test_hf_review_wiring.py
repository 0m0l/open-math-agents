"""The reviewer's wiring (tools/hf/hf_review.py; DESIGN.md R3, R5, section 7): the HF job record read from the HF API
and bound to the campaign and the witness part, native re-check results, the plan the native job runs, the accepted
records kept for the daily stock re-check, and the signed append-only state branch. Throwaway keys, mocked HTTP; no
network, Lean, HF or GitHub."""
import base64
import io
import json
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys
import time
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_hf_signer as T  # noqa: E402  (its Fixture: a campaign, a witness, throwaway keys)

R, W, G = T.R, T.W, T.G
enc, sha = T.enc, T.sha
HF_REVIEW = T.TOOLS / 'hf' / 'hf_review.py'
JOB_ID = '6b2478190b2303e815906183'
IMAGE = 'python@sha256:' + 'a' * 64


def iso(t):
    return time.strftime('%Y-%m-%dT%H:%M:%S', time.gmtime(t)) + '.123Z'


class Wired(T.Fixture):
    """The fixture's campaign, with a job spec as the HF API reports it: the command names the context's commit."""

    def setUp(self):
        super().setUp()
        self.base = self.context['base']
        self.argv = ['/bin/bash', '-lc', 'set -e; C=%s; exec python3 -I -u tools/hf/lts_batch_check.py --witness '
                     '--main-commit $C' % self.base]
        self.job = dict(self.job, spec=dict(image=IMAGE, flavor='cpu-upgrade', command=self.argv,
                                            secrets=['LTS_WITNESS_KEY']))
        self.recampaign()

    def record(self, **kw):
        """An HF API job record (GET /api/jobs/<namespace>/<id>), camelCase as the API sends it."""
        rec = dict(id=JOB_ID, createdAt=iso(self.now - 120), finishedAt=iso(self.now - 5), dockerImage=IMAGE,
                   command=self.argv[:2], arguments=self.argv[2:], environment={},
                   secrets=['LTS_WITNESS_KEY'], flavor='cpu-upgrade', status=dict(stage='COMPLETED', message=None),
                   owner=dict(id='6b17ec3c01614624fc4cc3b3', name='Left-To-Solve', type='org'),
                   labels={'lts-campaign': sha(self.raw)})
        rec.update(kw)
        return rec

    def bound(self, rec, part, now=None):
        return R['job_record'](rec, JOB_ID, self.raw, self.context, part, now or self.now)


class R3JobRecord(Wired):
    def test_record_binds_and_signs(self):
        part, records = self.run_job()
        job = self.bound(self.record(), part)
        self.assertEqual(job['spec'], self.job['spec'])
        self.assertEqual((job['id'], job['status']), (JOB_ID, 'COMPLETED'))
        self.assertEqual(job['created'], self.now - 120)
        packet = R['review'](self.raw, part, job, records, self.native(records), self.review_signer, self.keys,
                             self.now, self.state)
        self.assertEqual(json.loads(packet)['campaign'], self.cfg)

    def test_snake_case_record_and_secret_map(self):
        part, _ = self.run_job()
        rec = self.record()
        snake = dict(id=JOB_ID, created_at=rec['createdAt'], finished_at=rec['finishedAt'], docker_image=IMAGE,
                     command=self.argv, arguments=[], environment_variable_names=[], secret_names=['LTS_WITNESS_KEY'],
                     flavor='cpu-upgrade', status=rec['status'], owner=rec['owner'])
        self.assertEqual(self.bound(snake, part)['spec'], self.job['spec'])
        self.assertEqual(self.bound(self.record(secrets={'LTS_WITNESS_KEY': '***'}), part)['spec'], self.job['spec'])

    def test_every_mismatch_is_an_alert(self):
        part, _ = self.run_job()
        other = '7' * 40
        bad = {
            'id': self.record(id='6b2478190b2303e815906184'),
            'owner': self.record(owner=dict(id='x', name='baudguillaume', type='user')),
            'status': self.record(status=dict(stage='ERROR', message='boom')),
            'running': self.record(status=dict(stage='RUNNING')),
            'space': self.record(spaceId='Left-To-Solve/x'),
            'tag': self.record(dockerImage='python:3.12'),
            'image': self.record(dockerImage='python@sha256:' + 'b' * 64),
            'flavor': self.record(flavor='a10g-large'),
            'command': self.record(arguments=self.argv[2:] + ['--extra']),
            'secret': self.record(secrets=['LTS_WITNESS_KEY', 'HF_TOKEN']),
            'env': self.record(environment={'LD_PRELOAD': '/x.so'}),
            'created': self.record(createdAt=iso(self.now + 60), finishedAt=iso(self.now + 90)),
            'unfinished': self.record(finishedAt=None),
            'label': self.record(labels={'lts-campaign': '0' * 64}),
            'notadict': [],
        }
        for why, rec in bad.items():
            with self.subTest(why), self.assertRaises(R['Alert']) as a:
                self.bound(rec, part)
            self.assertEqual(a.exception.alert['alert'], 'hf-job-mismatch')
            self.assertEqual(a.exception.alert['job'], JOB_ID)
        # the commit the harness checked (context.base) must be the one in the job command
        argv = [self.argv[0], self.argv[1], self.argv[2].replace(self.base, other)]
        self.job = dict(self.job, spec=dict(self.job['spec'], command=argv))
        self.recampaign()
        part2, _ = self.run_job()
        with self.assertRaises(R['Alert']) as a:
            self.bound(self.record(command=argv, arguments=[]), part2)
        self.assertEqual(a.exception.alert['why'], 'commit')

    def test_context_and_witness_claims(self):
        part, _ = self.run_job()
        with self.assertRaises(R['Alert']) as a:  # a context that is not the campaign's
            R['job_record'](self.record(), JOB_ID, self.raw, dict(self.context, base='7' * 40), part, self.now)
        self.assertEqual(a.exception.alert['why'], 'context')
        # a witness part that claims another request (made for another job spec)
        body, sig = part.split('.')
        doc = json.loads(base64.b64decode(body))
        forged = self.witness_signer.part(dict(doc, request='8' * 64))
        with self.assertRaises(R['Alert']) as a:
            self.bound(self.record(), forged)
        self.assertEqual(a.exception.alert['why'], 'witness request or context')
        with self.assertRaises(R['Alert']):
            self.bound(self.record(), 'garbage')

    def test_fetch_is_one_get_with_the_token_and_no_redirect(self):
        calls = []

        class Resp:
            def __init__(self, status, body):
                self.status, self._b = status, io.BytesIO(body)

            def read(self, n):
                return self._b.read(n)

        def connect(status, body):
            class Conn:
                def __init__(self, host, timeout):
                    calls.append(('connect', host))

                def request(self, method, path, headers):
                    calls.append((method, path, headers))

                def getresponse(self):
                    return Resp(status, body)

                def close(self):
                    calls.append('close')
            return Conn
        rec = self.record()
        got = R['fetch_job'](JOB_ID, 'hf_readonlytoken', connect=connect(200, json.dumps(rec).encode()))
        self.assertEqual(got, rec)
        self.assertEqual(calls[0], ('connect', 'huggingface.co'))
        method, path, headers = calls[1]
        self.assertEqual((method, path), ('GET', '/api/jobs/Left-To-Solve/' + JOB_ID))
        self.assertEqual(headers['Authorization'], 'Bearer hf_readonlytoken')
        self.assertEqual(calls[-1], 'close')
        for status in (301, 401, 404, 500):
            with self.subTest(status), self.assertRaises(R['Alert']) as a:
                R['fetch_job'](JOB_ID, 'hf_readonlytoken', connect=connect(status, b'{}'))
            self.assertEqual(a.exception.alert['alert'], 'hf-job-unreadable')
        for token in ('', 'a b c d e f g h', 'tok\nen12345'):
            with self.assertRaises(ValueError):
                R['fetch_job'](JOB_ID, token, connect=connect(200, b'{}'))
        with self.assertRaises(ValueError):
            R['fetch_job']('../../x', 'hf_readonlytoken', connect=connect(200, b'{}'))

    def test_cli_review_with_a_job_record(self):
        part, records = self.run_job()
        d = self.d
        files = dict(campaign=self.raw, context=enc(self.context), witness=part.encode(),
                     job=json.dumps(self.record()).encode(),
                     records=b''.join(enc(r) + b'\n' for r in records), rechecks=b'{}')
        for k, v in files.items():
            (d / k).write_bytes(v)

        def run(rechecks='rechecks'):
            argv = ['review', '--campaign', str(d / 'campaign'), '--context', str(d / 'context'), '--witness',
                    str(d / 'witness'), '--job-record', str(d / 'job'), '--job-id', JOB_ID, '--records',
                    str(d / 'records'), '--rechecks', str(d / rechecks), '--keys', str(self.keyfile), '--state',
                    str(self.state), '--packet-out', str(d / 'packet')]
            raw = io.BytesIO()
            out = io.TextIOWrapper(raw, encoding='utf-8')
            with mock.patch('sys.stdin', io.StringIO(self.rkey + '\n')), mock.patch('sys.stdout', out), \
                    mock.patch('time.time', return_value=self.now):
                rc = R['main'](argv)
            out.flush()
            return rc, raw.getvalue().decode()
        rc, out = run()
        self.assertEqual(rc, 2)
        pending = json.loads(out)['pending']
        self.assertTrue(pending)
        (d / 'native').write_text(json.dumps(self.native(records)))
        rc, _ = run('native')
        self.assertEqual(rc, 0)
        packet = (d / 'packet').read_bytes()
        self.assertEqual(packet, enc(json.loads(packet)))  # exact bytes, as hf_gate.delivery() requires
        # the accepted rows are kept for the daily stock re-check
        docs = R['accepted_docs'](self.state)
        self.assertEqual(len(docs), 1)
        self.assertEqual(docs[0]['base'], self.base)
        self.assertEqual([e['pr'] for e in docs[0]['entries']], ['42', '43', '44'])


class R5Native(Wired):
    def test_native_result_hashes_the_lint_as_the_witness_does(self):
        part, records = self.run_job()
        rec = next(r for r in records if r['pr'] == 42)
        name, data = self.bodies['42']
        lint = json.loads((Path(self.obs('n', name, data)['lint'])).read_text())
        self.assertEqual(sha(enc(lint)), rec['lint'])
        verdict = dict(lint, verdict='accepted', reason='kernel accepted', log='...')
        head, blob = self.cases['42']['head'], rec['blob']
        got = R['native_result']('42', verdict, head, blob)
        self.assertEqual(got, {'42': dict(verdict='accepted', lint=rec['lint'], head=head, blob=blob)})
        self.assertEqual(R['native_result']('42', dict(verdict='fault', reason='out of memory'), head, blob), {})
        self.assertEqual(R['native_result']('42', dict(verdict='defer', reason='x'), head, blob), {})
        self.assertEqual(R['native_result']('42', None, head, blob), {})
        self.assertEqual(R['native_result']('42', dict(lint, verdict='rejected', reason='no'), head, blob)['42']
                         ['verdict'], 'rejected')
        with self.assertRaises(ValueError):
            R['native_result']('42; rm', verdict, head, blob)
        # merged, and fed back to the reviewer: a fault is no result (pending), never a mismatch
        native = R['merge_native']([R['native_result'](str(r['pr']), dict(lint, verdict='fault'), head, blob)
                                    for r in records])
        self.assertEqual(native, {})
        with self.assertRaises(ValueError):
            R['merge_native']([{'42': dict(verdict='accepted')}, {'42': dict(verdict='rejected')}])

    def test_a_native_rejection_is_a_mismatch_and_a_fault_stays_pending(self):
        part, records = self.run_job()
        job = self.bound(self.record(), part)
        with self.assertRaises(R['Pending']) as p:
            R['review'](self.raw, part, job, records, {}, self.review_signer, self.keys, self.now, self.state)
        native = self.native(records)
        first = p.exception.prs[0]
        faulted = dict(native)
        del faulted[first]
        with self.assertRaises(R['Pending']):
            R['review'](self.raw, part, job, records, faulted, self.review_signer, self.keys, self.now, self.state)
        native[first] = dict(native[first], verdict='rejected')
        with self.assertRaises(R['Mismatch']):
            R['review'](self.raw, part, job, records, native, self.review_signer, self.keys, self.now, self.state)

    def test_plan_from_campaign_and_from_state(self):
        got = R['plan'](['43', 42], self.raw, self.context)
        self.assertEqual([e['pr'] for e in got], ['42', '43'])
        self.assertEqual(got[0], dict(pr='42', head=self.cases['42']['head'], path=self.bodies['42'][0],
                                      blob=self.cases['42']['files'][0][1], base=self.base))
        with self.assertRaises(ValueError):
            R['plan'](['42'], self.raw, dict(self.context, base='7' * 40))
        with self.assertRaises(KeyError):
            R['plan'](['999'], self.raw, self.context)
        part, records = self.run_job()
        packet = R['review'](self.raw, part, self.bound(self.record(), part), records, self.native(records),
                             self.review_signer, self.keys, self.now, self.state)
        R['remember_accepted'](self.state, self.raw, self.context, packet, self.now)
        self.assertEqual(R['plan'](['44'], state=self.state)[0]['head'], self.cases['44']['head'])
        recs, wkey = R['recent_accepted'](self.state, self.now)
        self.assertEqual((sorted(r['pr'] for r in recs), wkey), (['42', '43', '44'], self.witness_signer.public))
        self.assertEqual(R['recent_accepted'](self.state, self.now + 25 * 3600), ([], None))
        # the daily stock re-check draws from those records
        with self.assertRaises(R['Pending']) as p:
            R['stock_recheck'](recs, {}, self.keys, wkey, state=self.state)
        self.assertTrue(p.exception.prs)


class StateBranch(Wired):
    """--state between runs: signed, append-only snapshots on a branch."""

    def setUp(self):
        super().setUp()
        self.branch = self.d / 'branch'
        self.branch.mkdir()
        self.history = self.d / 'history'
        self.history.mkdir()

    def commit(self):
        """What the workflow does after state-save: commit the branch; the history gets that commit's files."""
        n = len(list(self.history.iterdir())) + 1
        h = self.history / ('%06d' % n)
        h.mkdir()
        shutil.copy(self.branch / 'snapshot.json', h / 'snapshot.json')
        shutil.copy(self.branch / 'manifest.json', h / 'manifest.json')

    def fresh(self, name):
        s = self.d / name
        s.mkdir(mode=0o700)
        return s

    def roundtrip(self, state, seq):
        seq = R['state_save'](state, self.branch, self.review_signer, seq)
        self.commit()
        s2 = self.fresh('s%d' % seq)
        self.assertEqual(R['state_load'](self.branch, self.history, self.keys, s2), seq)
        self.assertEqual(R['manifest'](s2), R['manifest'](state))
        return s2, seq

    def test_roundtrip_and_tampering(self):
        self.assertEqual(R['state_load'](self.branch, self.history, self.keys, self.fresh('s0')), 0)
        part, records = self.run_job()
        job = self.bound(self.record(), part)
        with self.assertRaises(R['Pending']):
            R['review'](self.raw, part, job, records, {}, self.review_signer, self.keys, self.now, self.state)
        s1, seq = self.roundtrip(self.state, 0)
        self.assertEqual(seq, 1)
        # a later run on the loaded state still knows the binding and the samples
        self.assertEqual(R['samples'](s1).keys(), R['samples'](self.state).keys())
        packet = R['review'](self.raw, part, job, records, self.native(records), self.review_signer, self.keys,
                             self.now, s1)
        R['remember_accepted'](s1, self.raw, self.context, packet, self.now)
        s2, seq = self.roundtrip(s1, 1)
        self.assertEqual(seq, 2)
        self.assertTrue(R['accepted_docs'](s2))

        def refused(mutate, retired=()):
            saved = self.d / 'saved'
            shutil.copytree(self.branch, saved)
            hist = self.d / 'savedh'
            shutil.copytree(self.history, hist)
            try:
                mutate()
                with self.assertRaises((ValueError, OSError, sp.CalledProcessError)):
                    R['state_load'](self.branch, self.history, self.keys, self.fresh('t%d' % len(os.listdir(self.d))),
                                    retired)
            finally:
                shutil.rmtree(self.branch)
                shutil.rmtree(self.history)
                shutil.move(saved, self.branch)
                shutil.move(hist, self.history)
        sample = next(n for n in os.listdir(self.branch / 'state') if n.startswith('sample-'))
        binding = sha(self.raw) + '.json'
        # a file removed (a pending sample, or the campaign binding: a re-roll), edited or added
        refused(lambda: (self.branch / 'state' / sample).unlink())
        refused(lambda: (self.branch / 'state' / binding).write_bytes(b'{}'))
        refused(lambda: (self.branch / 'state' / ('x' * 64 + '.signed')).write_bytes(b''))
        # a revert to the first snapshot, committed on top (rollback)
        def rollback():
            shutil.copy(self.history / '000001' / 'snapshot.json', self.branch / 'snapshot.json')
            shutil.copy(self.history / '000001' / 'manifest.json', self.branch / 'manifest.json')
            (self.branch / 'state' / ('accepted-%s.json' % sha(self.raw))).unlink()
            for n in os.listdir(self.branch / 'state'):
                if n.endswith('.native') or n.endswith('.signed'):
                    (self.branch / 'state' / n).unlink()
            self.commit()
        refused(rollback)
        # a snapshot signed by another key (the witness key, or anyone's)
        def forged(signer):
            def go():
                man = R['manifest'](self.state)
                (self.branch / 'manifest.json').write_bytes(enc(man))
                (self.branch / 'snapshot.json').write_text(signer.part(dict(
                    schema=R['SNAPSHOT_SCHEMA'], seq=3, key=signer.public, manifest=sha(enc(man)))))
                self.commit()
            return go
        refused(forged(self.witness_signer))
        refused(forged(W['Signer'](T.seed())))
        # a junk commit with the same snapshot (seq does not move)
        refused(self.commit)
        # the head must be signed by a key listed now; a retired key is accepted for history only
        other = W['Signer'](T.seed())
        keys2 = enc(dict(schema=G['KEYS_SCHEMA'], witness=[dict(key=self.witness_signer.public)],
                         reviewer=[dict(key=other.public)]))
        with self.assertRaises(ValueError):
            R['state_load'](self.branch, self.history, keys2, self.fresh('k1'))
        with self.assertRaises(ValueError):
            R['state_load'](self.branch, self.history, keys2, self.fresh('k2'), [self.review_signer.public])
        s3 = self.fresh('k3')
        R['state_load'](self.branch, self.history, self.keys, s3)
        (s3 / 'rotated.json').write_bytes(b'{}')
        os.chmod(s3 / 'rotated.json', 0o600)
        self.assertEqual(R['state_save'](s3, self.branch, other, 2), 3)  # the rotation: the new key signs the next one
        self.commit()
        with self.assertRaises(ValueError):  # the old key is no longer listed and not given as retired
            R['state_load'](self.branch, self.history, keys2, self.fresh('k4'))
        self.assertEqual(R['state_load'](self.branch, self.history, keys2, self.fresh('k5'),
                                         [self.review_signer.public]), 3)

    def test_save_is_append_only_and_load_needs_an_empty_dir(self):
        part, records = self.run_job()
        with self.assertRaises(R['Pending']):
            R['review'](self.raw, part, self.bound(self.record(), part), records, {}, self.review_signer, self.keys,
                        self.now, self.state)
        s1, seq = self.roundtrip(self.state, 0)
        victim = next(n for n in os.listdir(s1) if n.startswith('sample-'))
        os.unlink(os.path.join(s1, victim))
        with self.assertRaises(ValueError):
            R['state_save'](s1, self.branch, self.review_signer, seq)
        with self.assertRaises(ValueError):
            R['state_load'](self.branch, self.history, self.keys, self.state)  # not empty

    def test_cli_state_commands(self):
        out = io.StringIO()
        with mock.patch('sys.stdout', out):
            rc = R['main'](['state-load', '--branch', str(self.branch), '--history', str(self.history), '--keys',
                            str(self.keyfile), '--state', str(self.state)])
        self.assertEqual((rc, json.loads(out.getvalue())), (0, dict(ok=True, seq=0)))
        (self.state / 'x.json').write_bytes(b'{}')
        os.chmod(self.state / 'x.json', 0o600)
        out = io.StringIO()
        with mock.patch('sys.stdin', io.StringIO(self.rkey + '\n')), mock.patch('sys.stdout', out):
            rc = R['main'](['state-save', '--branch', str(self.branch), '--state', str(self.state), '--seq', '0'])
        self.assertEqual((rc, json.loads(out.getvalue())), (0, dict(ok=True, seq=1)))
        self.assertNotIn(self.rkey, (self.branch / 'snapshot.json').read_text())


class Workflow(unittest.TestCase):
    """.github/workflows/hf-review.yml: off unless BATCH_HF_MODE is reuse; the key only in the hf-reviewer
    environment's jobs, never in the job that compiles pull request files."""

    @classmethod
    def setUpClass(cls):
        try:
            import yaml
        except ImportError:
            raise unittest.SkipTest('PyYAML is not installed')
        cls.path = T.TOOLS.parent / '.github' / 'workflows' / 'hf-review.yml'
        cls.text = cls.path.read_text()
        cls.doc = yaml.safe_load(cls.text)

    def test_off_unless_reuse(self):
        for name, job in self.doc['jobs'].items():
            with self.subTest(name):
                self.assertIn("vars.BATCH_HF_MODE == 'reuse'", job.get('if', ''))

    def test_secrets_only_in_the_reviewer_environment(self):
        jobs = self.doc['jobs']
        for name, job in jobs.items():
            text = json.dumps(job)
            uses_secret = 'secrets.' in text
            with self.subTest(name):
                if uses_secret:
                    self.assertEqual(job.get('environment'), 'hf-reviewer')
                if 'batch_check.sh' in text:  # the job that compiles contributor files has no secret at all
                    self.assertFalse(uses_secret)
                    self.assertNotIn('environment', job)
                    self.assertEqual(job['permissions'], {'contents': 'read'})
        self.assertIn('HF_REVIEWER_KEY', self.text)
        self.assertIn('HF_JOBS_READ_TOKEN', self.text)

    def test_the_key_goes_through_stdin_only(self):
        for line in self.text.splitlines():
            if 'HF_REVIEWER_KEY' in line and 'secrets.HF_REVIEWER_KEY' not in line and not line.lstrip().startswith('#'):
                self.assertRegex(line, r'printf .%s\\n. "\$HF_REVIEWER_KEY" \|')

    def test_scripts_parse(self):
        for name, job in self.doc['jobs'].items():
            for step in job.get('steps', []):
                if 'run' in step:
                    with self.subTest(job=name, step=step.get('name')):
                        script = step['run'].replace('${{', '"').replace('}}', '"')
                        sp.run(['bash', '-n'], input=script.encode(), check=True)


if __name__ == '__main__':
    unittest.main()
