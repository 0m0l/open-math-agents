"""tools/hf/campaign.py (the trusted campaign builder, DESIGN.md §13) and .github/workflows/hf-campaign.yml.
Local git repositories and fake lean/lake only: no network, Lean, HF or GitHub."""
import base64
import contextlib
import io
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess as sp
import sys
import tempfile
import time
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
TOOLS = ROOT / 'tools'
sys.path.insert(0, str(Path(__file__).resolve().parent))
C = runpy.run_path(str(TOOLS / 'hf' / 'campaign.py'))
G = runpy.run_path(str(TOOLS / 'hf_gate.py'))
W = runpy.run_path(str(TOOLS / 'hf' / 'hf_witness.py'))
enc, sha, blob = G['encode'], G['sha'], G['blob']
WORKFLOW = ROOT / '.github' / 'workflows' / 'hf-campaign.yml'

FC_PROOF = ('import FormalConjectures.ErdosProblems.«7»\n\nopen Erdos7 in\ntheorem OMA.solution : type_of% @Erdos7.erdos_7 '
            ':= by\n  trivial\n').encode()
STMT_PROOF = b'import OMAStatements.S_my_problem\n\ntheorem OMA.solution : MyProblem.statement := trivial\n'
STATEMENT = b'import Mathlib\n\nnamespace MyProblem\ndef statement : Prop := True\nend MyProblem\n'

# fake toolchain: `lean --print-prefix|--print-libdir|--run <stage> <main> <module>`, `lake build M|env printenv X`
FAKE_LEAN = r'''#!/usr/bin/env python3
import os, sys
pre = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'toolchains',
                   'leanprover--lean4---v4.33.1')
a = sys.argv[1:]
if a == ['--print-prefix']: print(pre)
elif a == ['--print-libdir']: print(os.path.join(pre, 'lib', 'lean'))
elif a[0] == '--run':
    lib, name = a[3].split('.')
    os.makedirs(lib, exist_ok=True)
    src = os.path.join(a[2], 'statements', name[2:].replace('_', '-') + '.lean')
    open(os.path.join(lib, name + '.lean'), 'wb').write(open(src, 'rb').read())
else: sys.exit(2)
'''
FAKE_LAKE = r'''#!/usr/bin/env python3
import os, sys
a = sys.argv[1:]
lib = os.path.join(os.getcwd(), '.lake', 'build', 'lib', 'lean')
if a[:1] == ['build']:
    m = a[1]
    if 'Broken' in m: sys.exit(1)
    parts = [p.strip('«»') for p in m.split('.')]
    f = os.path.join(lib, *parts) + '.olean'
    os.makedirs(os.path.dirname(f), exist_ok=True)
    open(f, 'wb').write(('olean of ' + m).encode())
elif a == ['env', 'printenv', 'LEAN_PATH']:
    print(os.pathsep.join([os.path.join(os.getcwd(), '.lake', 'packages', 'mathlib', '.lake', 'build', 'lib', 'lean'), lib,
                           '/nonexistent/Cli/lib']))
else: sys.exit(2)
'''


def git(d, *args, **kw):
    return sp.run(['git', '-C', str(d), '-c', 'user.name=t', '-c', 'user.email=t@invalid', *args], check=True,
                  capture_output=True, **kw).stdout.decode().strip()


def commit_files(repo, files, message='c', parent=None):
    """A commit with exactly these files on top of `parent` (or HEAD), without moving HEAD."""
    env = dict(os.environ, GIT_INDEX_FILE=str(Path(repo, '.git', 'tmp-index')))
    base = parent or git(repo, 'rev-parse', 'HEAD')
    sp.run(['git', '-C', str(repo), 'read-tree', base], env=env, check=True)
    for path, data in files.items():
        oid = sp.run(['git', '-C', str(repo), 'hash-object', '-w', '--stdin'], input=data, capture_output=True,
                     check=True).stdout.decode().strip()
        sp.run(['git', '-C', str(repo), 'update-index', '--add', '--cacheinfo', '100644,%s,%s' % (oid, path)], env=env,
               check=True)
    tree = sp.run(['git', '-C', str(repo), 'write-tree'], env=env, capture_output=True, check=True).stdout.decode().strip()
    return git(repo, 'commit-tree', tree, '-p', base, '-m', message)


class Repo(unittest.TestCase):
    """A main repository (with tools/hf copied from this checkout) and the pull request heads as commits in it."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.d = Path(tmp.name)
        self.fc = self.d / 'fc'
        (self.fc / 'FormalConjectures' / 'ErdosProblems').mkdir(parents=True)
        for n in ('7', '8', '9', '10', '11'):
            (self.fc / 'FormalConjectures' / 'ErdosProblems' / (n + '.lean')).write_text('-- upstream\n')
        (self.fc / 'lakefile.toml').write_text('name = "formal_conjectures"\n')
        (self.fc / 'lean-toolchain').write_text('leanprover/lean4:v4.33.1\n')
        (self.fc / 'lake-manifest.json').write_text(json.dumps(dict(packages=[dict(name='mathlib', rev='a' * 40)])))
        sp.run(['git', 'init', '-q', str(self.fc)], check=True)
        git(self.fc, 'add', '-A')
        git(self.fc, 'commit', '-q', '-m', 'fc')
        self.fc_commit = git(self.fc, 'rev-parse', 'HEAD')
        self.main = self.d / 'main'
        self.main.mkdir()
        sp.run(['git', 'init', '-q', str(self.main)], check=True)
        git(self.main, 'config', 'uploadpack.allowFilter', 'true')
        git(self.main, 'config', 'uploadpack.allowAnySHA1InWant', 'true')
        self.wkey_seed = base64.b64encode(os.urandom(32)).decode()
        self.wkey, self.rkey = W['Signer'](self.wkey_seed), W['Signer'](base64.b64encode(os.urandom(32)).decode())
        files = {
            'tools/check.sh': b'#!/bin/bash\n# ${OMA_OLEAN_OUT:+-o "$OMA_OLEAN_OUT"}\n',
            'tools/hf_trusted_keys.json': enc(dict(schema=G['KEYS_SCHEMA'], witness=[dict(key=self.wkey.public)],
                                                   reviewer=[dict(key=self.rkey.public)])),
            'data/catalog.json': json.dumps(dict(meta=dict(upstreamCommit=self.fc_commit))).encode(),
            'data/placeholders.json': json.dumps({'Erdos9.erdos_9': ['Erdos9.answer']}).encode(),
            'statements/my-problem.lean': STATEMENT,
            'proofs/Erdos501.erdos_501.variants.gladysz_size2.lean': b'import FormalConjectures.ErdosProblems.\xc2\xab501\xc2\xbb\n',
            'proofs/Erdos3.erdos_3.lean': b'merged\n',
            'content/proposals/prop-problem.json': b'{}\n',
        }
        for f in G['FILES']:
            files.setdefault(f, ('checker file ' + f + '\n').encode())
        for p in C['CODE']:
            files[p] = (ROOT / p).read_bytes()
        for path, data in files.items():
            (self.main / path).parent.mkdir(parents=True, exist_ok=True)
            (self.main / path).write_bytes(data)
        git(self.main, 'add', '-A')
        git(self.main, 'commit', '-q', '-m', 'main')
        self.base = git(self.main, 'rev-parse', 'HEAD')
        self.elan = self.d / 'elan'
        self.prefix = self.elan / 'toolchains' / 'leanprover--lean4---v4.33.1'
        (self.prefix / 'bin').mkdir(parents=True)
        (self.prefix / 'lib' / 'lean').mkdir(parents=True)
        (self.prefix / 'bin' / 'lean.real').write_bytes(b'the real lean binary')
        (self.elan / 'bin').mkdir(parents=True)
        for name, src in (('lean', FAKE_LEAN), ('lake', FAKE_LAKE)):
            (self.elan / 'bin' / name).write_text(src)
            (self.elan / 'bin' / name).chmod(0o755)
        # the toolchain's own lean is what the runtime pins: here a regular file next to the fake front end
        shutil.copyfile(self.prefix / 'bin' / 'lean.real', self.prefix / 'bin' / 'lean')
        self.rows = []

    def pr(self, n, files, title='Proof', draft=False, change='ADDED', changed=None):
        head = commit_files(self.main, files, 'pr %d' % n)
        git(self.main, 'update-ref', 'refs/pull/%d/head' % n, head)
        self.rows.append(dict(number=n, head=head, draft=draft, title=title,
                              changed=len(files) if changed is None else changed,
                              files=[[p, change] for p in files][:2]))
        return head

    def standard_prs(self):
        self.pr(101, {'proofs/Erdos7.erdos_7.lean': FC_PROOF})                       # FormalConjectures problem
        self.pr(102, {'proofs/my-problem.lean': STMT_PROOF})                         # merged statement
        self.pr(103, {'proofs/Erdos9.erdos_9.lean': FC_PROOF})                       # value problem (placeholders)
        self.pr(104, {'proofs/Erdos8.erdos_8.R1.H1.lean': FC_PROOF})                 # step: a merged reduction
        self.pr(105, {'proofs/Erdos3.erdos_3.lean': FC_PROOF}, change='MODIFIED')    # replacement
        self.pr(106, {'proofs/Erdos3.erdos_3.lean': FC_PROOF})                       # on main already: old
        self.pr(107, {'proofs/prop-problem.lean': FC_PROOF})                         # proposal
        self.pr(108, {'proofs/Erdos10.erdos_10.lean': FC_PROOF, 'proofs/x.lean': b'x'})  # two files
        self.pr(109, {'proofs/Erdos11.erdos_11.lean': FC_PROOF}, draft=True)
        self.pr(110, {'proofs/Erdos11.erdos_11.lean': FC_PROOF}, title='[infra] x')
        self.pr(111, {'statements/new.lean': STATEMENT})                             # not proofs/
        self.pr(112, {'proofs/Erdos10.erdos_10.lean': b'import Lean\n' + FC_PROOF})  # not the problem's module
        self.pr(113, {'proofs/Erdos7.erdos_7.lean': FC_PROOF + b'-- again\n'})        # same path as 101
        self.pr(114, {'proofs/Erdos11.erdos_11.lean': FC_PROOF.replace(b'7', b'11')})  # second good FC case

    def select(self, max_cases=24):
        main = C['GitTree'](self.main, self.base)
        heads = C['Heads'](self.d / 'heads', 'file://' + str(self.main))
        placeholders = json.loads((self.main / 'data/placeholders.json').read_text())
        return C['select_cases'](self.rows, main, heads, self.fc, placeholders, G['_SELECTED'], max_cases)

    def build(self, max_cases=24, now=None, **kw):
        out = self.d / 'out'
        prs = self.d / 'prs.json'
        prs.write_text(json.dumps(self.rows))
        args = dict(main=str(self.main), fc=str(self.fc), prs=str(prs), image='python@sha256:' + 'b' * 64,
                    python_path='/usr/local/bin/python3.12', python_sha256='c' * 64, out=str(out), elan=str(self.elan),
                    repo='x/y', max_cases=max_cases, witness_key='', reviewer_key='',
                    cache_prefix=C['CACHE_PREFIX'], cache_index=C['CACHE_INDEX'], now=now or int(time.time()))
        args.update(kw)
        git(self.main, 'checkout', '-q', self.base)
        with mock.patch.dict(C['build'].__globals__,
                             Heads=lambda d, url: C['Heads'](d, 'file://' + str(self.main))):
            rc = C['build'](mock.Mock(**args))
        return rc, out


class Selection(Repo):
    def test_only_cases_the_gate_can_accept(self):
        self.standard_prs()
        cases, bodies, modules, skipped = self.select()
        self.assertEqual(sorted(cases, key=int), ['101', '102', '114'])
        self.assertEqual(modules, {'101': 'FormalConjectures.ErdosProblems.«7»', '102': 'OMAStatements.S_my_problem',
                                   '114': 'FormalConjectures.ErdosProblems.«11»'})
        for pr, case in cases.items():
            path, oid, digest = case['files'][0]
            self.assertEqual((case['old'], blob(bodies[pr]), sha(bodies[pr])), (None, oid, digest))
            self.assertTrue(path.startswith('proofs/'))
        # the merged statement is the case's one prerequisite (files[1:]), pinned by blob and sha256 from main
        self.assertEqual(cases['101']['files'][1:], [])
        self.assertEqual(cases['102']['files'][1:], [['statements/my-problem.lean', blob(STATEMENT), sha(STATEMENT)]])
        for why in ('value problem', 'step (merged reduction)', 'not one added file', 'replacement (old)', 'proposal',
                    'draft or infra', 'not proofs/', 'statement import', 'duplicate'):
            self.assertIn(why, skipped)
        # what hf_gate.policy() takes, one path / sha256 / head per case
        raw = enc(dict(schema=G['SCHEMA'], opens=1, closes=2, challenge='1' * 64, witness=self.wkey.public,
                       reviewer=self.rkey.public, request='2' * 64, context='3' * 64, runtime='4' * 64, fc='5' * 40,
                       files={f: '6' * 40 for f in G['FILES']}, cases=cases))
        G['policy'](raw, list(cases))

    def test_max_cases_is_the_cost_cap(self):
        self.standard_prs()
        cases, _, _, _ = self.select(max_cases=2)
        self.assertEqual(sorted(cases, key=int), ['101', '102'])

    def test_a_statement_with_another_header_is_skipped(self):
        bad = self.d / 'main' / 'statements' / 'my-problem.lean'
        git(self.main, 'checkout', '-q', self.base)
        bad.write_bytes(b'import Mathlib\nimport Lean\n')
        git(self.main, 'commit', '-q', '-am', 'bad header')
        self.base = git(self.main, 'rev-parse', 'HEAD')
        self.pr(102, {'proofs/my-problem.lean': STMT_PROOF})
        cases, _, _, skipped = self.select()
        self.assertEqual((cases, skipped), ({}, {'statement import': 1}))

    def test_first_import_reads_data_only(self):
        f = C['first_import']
        self.assertEqual(f(b'-- c\n\nimport A.B\nimport C\n'), 'A.B')
        self.assertIsNone(f(b'/- x -/\nimport A\n'))
        self.assertIsNone(f(b'\xff\xfe'))


class Pins(Repo):
    def test_statement_oleans_are_built_from_main_and_hashed(self):
        env = C['lean_env'](self.elan, self.d)
        H = C['harness']()
        mods = {'FormalConjectures.ErdosProblems.«7»', 'OMAStatements.S_my_problem', 'FormalConjectures.Broken'}
        git(self.main, 'checkout', '-q', self.base)
        pins, failed = C['build_pins'](self.fc, self.main, mods, env, H['configure_lakefile'], W['module_file'])
        self.assertEqual(pins, {m: sha(('olean of ' + m).encode()) for m in mods if 'Broken' not in m})
        self.assertEqual(list(failed), ['FormalConjectures.Broken'])
        # staged and configured as the job's deps phase does (the same lakefile text, the same staged source)
        self.assertEqual((self.fc / 'OMAStatements' / 'S_my_problem.lean').read_bytes(), STATEMENT)
        self.assertIn('name = "OMAStatements"', (self.fc / 'lakefile.toml').read_text())
        self.assertEqual(C['toolchain'](self.fc, env), (str(self.prefix), 'leanprover/lean4:v4.33.1'))


class Build(Repo):
    def test_campaign_bundle_and_job_spec(self):
        self.standard_prs()
        rc, out = self.build()
        self.assertEqual(rc, 0)
        raw = (out / 'campaign.json').read_bytes()
        cfg = G['policy'](raw, list(json.loads(raw)['cases']))
        launch = json.loads((out / 'launch.json').read_text())
        self.assertEqual(launch['pin'], sha(raw))
        self.assertEqual(sorted(cfg['cases'], key=int), ['101', '102', '114'])
        self.assertEqual((cfg['witness'], cfg['reviewer'], cfg['fc']), (self.wkey.public, self.rkey.public, self.fc_commit))
        self.assertEqual(cfg['files'], {f: C['GitTree'](self.main).oid(f) for f in G['FILES']})
        self.assertEqual(cfg['closes'] - cfg['opens'], C['WINDOW'])
        raw2, ctx, spec, bodies = C['open_bundle']((out / 'bundle.json').read_bytes(), sha(raw))
        self.assertEqual(raw2, raw)
        # H3 / §8 item 4: every statement module a case imports, pinned in the hashed context
        self.assertEqual(ctx['oleans'], {m: sha(('olean of ' + m).encode()) for m in
                                         ('FormalConjectures.ErdosProblems.«11»', 'FormalConjectures.ErdosProblems.«7»',
                                          'OMAStatements.S_my_problem')})
        self.assertEqual(sha(enc(ctx)), cfg['context'])
        self.assertEqual(ctx['controls'], C['harness']()['control_pins'](
            (self.main / C['POSITIVE']).read_bytes(), C['harness']()['NEGATIVE_BODY']))
        self.assertEqual((ctx['base'], ctx['expiry'], ctx['image']), (self.base, 3600, 'python@sha256:' + 'b' * 64))
        # the runtime: the files the witness measures (python3, lean, lts_sandbox.py, hf_replay.lean required)
        self.assertLessEqual({'python3', 'lean', 'lts_sandbox.py', 'hf_replay.lean', 'check.sh'}, set(spec['files']))
        self.assertEqual(spec['files']['lean'], '/w/elan/toolchains/leanprover--lean4---v4.33.1/bin/lean')
        self.assertEqual(spec['values']['toolchain'], 'leanprover/lean4:v4.33.1')
        digests = {'hf_witness.py': sha((ROOT / 'tools/hf/hf_witness.py').read_bytes()),
                   'hf_replay.lean': sha((ROOT / 'tools/hf/hf_replay.lean').read_bytes()),
                   'lts_sandbox.py': sha((ROOT / 'tools/hf/lts_sandbox.py').read_bytes()),
                   'lts_batch_check.py': sha((ROOT / 'tools/hf/lts_batch_check.py').read_bytes()),
                   'campaign.py': sha((ROOT / 'tools/hf/campaign.py').read_bytes()),
                   'check.sh': sha((self.main / 'tools/check.sh').read_bytes()), 'python3': 'c' * 64,
                   'lean': sha(b'the real lean binary')}
        self.assertEqual(cfg['runtime'], C['runtime_digest'](spec, digests))
        # R3: the job spec hash; the command pins the code by commit and sha256, and holds no campaign data
        self.assertEqual(sha(enc(C['request_spec'](launch['image'], launch['command']))), cfg['request'])
        self.assertEqual(json.loads(launch['command'][-2]), {p: sha((ROOT / p).read_bytes()) for p in C['CODE']})
        self.assertEqual(launch['command'][-3], self.base)  # context.base is in the command (reviewer contract)
        self.assertRegex(launch['command'][-1], '^[0-9a-f]{32}$')
        self.assertEqual(launch['command'][-1], launch['ticket'])
        self.assertNotIn(sha(raw), json.dumps(launch['command']))
        self.assertEqual(C['request_spec'](launch['image'], launch['command'])['secrets'], ['LTS_WITNESS_KEY'])
        with self.assertRaises(C['CampaignError']):  # the image must be pinned by digest
            C['request_spec']('python:3.12', launch['command'])
        self.assertEqual((launch['flavor'], launch['secrets'], launch['namespace']),
                         ('cpu-upgrade', ['LTS_WITNESS_KEY'], 'Left-To-Solve'))
        self.assertEqual(launch['hold'], '|' + '|'.join('%s@%s' % (p, cfg['cases'][p]['head'])
                                                        for p in ('101', '102', '114')) + '|')
        compile(C['BOOT_SCRIPT'], 'boot', 'exec')

    def test_no_case_no_campaign_and_unlisted_keys_refused(self):
        rc, out = self.build()
        self.assertEqual(rc, 0)
        self.assertFalse((out / 'campaign.json').exists())
        self.standard_prs()
        with self.assertRaises(C['CampaignError']):
            self.build(witness_key=W['Signer'](base64.b64encode(os.urandom(32)).decode()).public)

    def test_a_case_whose_statement_olean_is_not_built_is_left_out(self):
        self.pr(120, {'proofs/Erdos8.erdos_8.lean': FC_PROOF.replace(b'\xc2\xab7\xc2\xbb', b'Broken')})
        (self.fc / 'FormalConjectures' / 'ErdosProblems' / 'Broken.lean').write_text('-- upstream\n')
        self.pr(121, {'proofs/Erdos7.erdos_7.lean': FC_PROOF})
        rc, out = self.build()
        cfg = json.loads((out / 'campaign.json').read_bytes())
        self.assertEqual(list(cfg['cases']), ['121'])
        self.assertEqual(json.loads((out / 'summary.json').read_text())['skipped']['statement olean not built'], 1)

    def test_launch_checks_before_any_hf_compute(self):
        self.standard_prs()
        rc, out = self.build()
        raw, cfg, launch = C['check_launch'](out, self.wkey.public)
        with self.assertRaises(C['CampaignError']):  # the secret is not the campaign's witness key
            C['check_launch'](out, self.rkey.public)
        good = (out / 'launch.json').read_text()
        for change in (dict(flavor='a10g-large'), dict(timeout=10 * 3600), dict(command=launch['command'] + ['x']),
                       dict(secrets=['LTS_WITNESS_KEY', 'HF_TOKEN']), dict(namespace='someone'),
                       dict(ticket='0' * 32), dict(image='python:3.12')):
            (out / 'launch.json').write_text(json.dumps(dict(launch, **change)))
            with self.assertRaises(Exception):
                C['check_launch'](out, self.wkey.public)
        (out / 'launch.json').write_text(good)

    def test_collect_writes_the_reviewer_artifact_and_launch_sets_no_env(self):
        """The reviewer contract (claude/hf-reviewer-r1): artifact hf-witness = campaign.json, context.json (base in the
        command), witness.wire, records.jsonl, job_id; the HF job: image by digest, secrets by name, no env."""
        import datetime
        import types
        self.standard_prs()
        rc, out = self.build()
        launch = json.loads((out / 'launch.json').read_text())
        calls = {}
        buf = io.StringIO()
        C['emit']('witness.wire', b'body.sig\n', buf)
        C['emit']('records.jsonl', b'{}\n', buf)
        t = datetime.datetime(2026, 12, 18, tzinfo=datetime.timezone.utc)
        info = types.SimpleNamespace(id='6' * 24, status=types.SimpleNamespace(stage='COMPLETED'), created_at=t,
                                     finished_at=t + datetime.timedelta(hours=1), docker_image=launch['image'],
                                     command=launch['command'], flavor='cpu-upgrade', secrets={'LTS_WITNESS_KEY': None})

        class Api:
            def __init__(self, token=None):
                pass

            def run_job(self, **kw):
                calls.update(kw)
                return types.SimpleNamespace(id=info.id, url='u')

            def wait_for_job(self, *a, **k):
                return info

            def inspect_job(self, **k):
                return info

            def fetch_job_logs(self, **k):
                return buf.getvalue().splitlines()
        hub = types.SimpleNamespace(HfApi=Api, Volume=lambda **k: k)
        environ = {'LTS_WITNESS_KEY': self.wkey_seed, 'HF_TOKEN': 'x'}
        with mock.patch.dict(sys.modules, huggingface_hub=hub), \
                mock.patch.dict(C['collect'].__globals__, check_outputs=lambda raw, w, r: (w.decode().strip(), dict(
                    expires=0, report=dict(rows=[])), 0)):
            self.assertEqual(C['launch_job'](mock.Mock(dir=str(out), out=str(self.d / 'job'), wait=10), environ), 0)
            self.assertEqual(C['collect'](mock.Mock(dir=str(out), job=info.id, out=str(self.d / 'hfw')), {}), 0)
        self.assertNotIn('env', calls)
        self.assertEqual((calls['image'], calls['secrets']), (launch['image'], {'LTS_WITNESS_KEY': self.wkey_seed}))
        self.assertRegex(calls['image'], '@sha256:[0-9a-f]{64}$')
        w = self.d / 'hfw'
        self.assertLessEqual({'campaign.json', 'context.json', 'witness.wire', 'records.jsonl', 'job_id', 'job.json'},
                             set(os.listdir(w)))
        ctx = json.loads((w / 'context.json').read_bytes())
        self.assertEqual(sha((w / 'context.json').read_bytes()), json.loads((w / 'campaign.json').read_bytes())['context'])
        self.assertIn(ctx['base'], calls['command'])
        self.assertEqual((w / 'job_id').read_text().strip(), info.id)
        job = json.loads((w / 'job.json').read_bytes())
        self.assertEqual(sha(enc(job['spec'])), json.loads((w / 'campaign.json').read_bytes())['request'])

    def test_bundle_is_refused_unless_it_is_the_campaign(self):
        self.standard_prs()
        rc, out = self.build()
        raw = (out / 'bundle.json').read_bytes()
        pin = json.loads((out / 'launch.json').read_text())['pin']
        doc = json.loads(raw)
        Err = C['CampaignError']
        with self.assertRaises(Err):
            C['open_bundle'](raw, '0' * 64)
        for bad in (dict(doc, context=dict(doc['context'], oleans={})),
                    dict(doc, bodies=dict(doc['bodies'], **{'101': base64.b64encode(b'other').decode()})),
                    dict(doc, bodies={k: v for k, v in doc['bodies'].items() if k != '101'}),
                    dict(doc, extra=1)):
            with self.assertRaises((Err, ValueError)):
                C['open_bundle'](enc(bad), pin)


class Runtime(unittest.TestCase):
    def test_runtime_digest_is_what_the_witness_measures(self):
        with tempfile.TemporaryDirectory() as d:
            spec = C['runtime_spec']('/usr/bin/python3', '/x/lean', dict(image='i', main='m'))
            local = dict(files={}, values=spec['values'])
            digests = {}
            for label in spec['files']:
                p = Path(d, label)
                p.write_bytes(os.urandom(100))
                local['files'][label] = str(p)
                digests[label] = sha(p.read_bytes())
            self.assertEqual(C['runtime_digest'](spec, digests), W['measure'](local))

    def test_encoding_matches_the_gate(self):
        obj = dict(b=[1, 'é', None], a={'«x»': True})
        self.assertEqual(C['encode'](obj), enc(obj))
        self.assertEqual((C['sha'](b'x'), C['blob'](b'x')), (sha(b'x'), blob(b'x')))


class Frames(unittest.TestCase):
    def test_round_trip_and_forgeries(self):
        buf = io.StringIO()
        wire, records = b'abc.def', b'{"a":1}\n' * 2000
        C['emit']('witness.wire', wire, buf)
        C['emit']('records.jsonl', records, buf, width=100)
        lines = ['LTSEV {"x":"LTSOUT-BEGIN witness.wire ' + '0' * 64 + ' 1 1"}'] + buf.getvalue().splitlines()
        got = C['frames'](lines)
        self.assertEqual(got, {'witness.wire': wire, 'records.jsonl': records})
        forged = 'LTSOUT-BEGIN witness.wire %s %d 1' % (sha(b'x.y'), 3)
        with self.assertRaises(C['CampaignError']):  # a second, different copy is refused, whatever came first
            C['frames']([forged] + buf.getvalue().splitlines())
        cut = [l for l in buf.getvalue().splitlines() if not l.startswith('LTSOUT records.jsonl 3 ')]
        with self.assertRaises(C['CampaignError']):
            C['frames'](cut)


class Outputs(unittest.TestCase):
    def test_collect_checks_the_witness_part_and_records(self):
        import test_hf_signer as T
        case = T.Fixture('setUp')
        case.setUp()
        try:
            part, records = case.run_job({'43': 'rejected'})
            rec_raw = ''.join(json.dumps(r) + '\n' for r in records).encode()
            got, doc, positive = C['check_outputs'](case.raw, part.encode(), rec_raw)
            self.assertEqual((got, positive), (part, 2))
            with self.assertRaises(Exception):  # a record that is not the signed row's
                C['check_outputs'](case.raw, part.encode(), rec_raw.replace(b'"review"', b'"positive"'))
            with self.assertRaises(Exception):  # another signer
                C['check_outputs'](case.raw, (part[:-8] + 'AAAAAAA=').encode(), rec_raw)
        finally:
            case.doCleanups()


class Job(unittest.TestCase):
    """The HF job side, with the harness and the network replaced: the key goes to the harness's environment only,
    tokens are refused, and the outputs are printed after the harness exited."""

    def test_job_hands_the_key_to_the_harness_only(self):
        with tempfile.TemporaryDirectory() as d:
            raw, ctx, spec, bodies, pin = self.bundle(d)
            seen = {}

            def run(argv, env):
                seen.update(argv=argv, env=dict(env), environ_key=os.environ.get('LTS_WITNESS_KEY'))
                out = Path(d, 'w', 'out')
                out.mkdir(parents=True, exist_ok=True)
                (out / 'witness.wire').write_text('body.sig\n')
                (out / 'records.jsonl').write_text('{}\n')
                return mock.Mock(returncode=0)

            buf = io.StringIO()
            env = {'LTS_WITNESS_KEY': 'k' * 44, 'PATH': '/bin'}
            with self.patched(d, raw) as fetched:
                self.assertEqual(C['job'](self.args, env, run=run, out=buf), 0)
            self.assertEqual(fetched, [('jobs/%s.json' % self.ticket, 'hf-receipts')])
            self.assertNotIn('LTS_WITNESS_KEY', env)
            self.assertEqual(seen['env']['LTS_WITNESS_KEY'], 'k' * 44)
            self.assertNotIn('k' * 44, ' '.join(seen['argv']))
            self.assertIn('--witness', seen['argv'])
            self.assertEqual(seen['argv'][seen['argv'].index('--main-commit') + 1], ctx['base'])
            got = C['frames'](buf.getvalue().splitlines())
            self.assertEqual(got, {'witness.wire': b'body.sig\n', 'records.jsonl': b'{}\n'})
            inputs = [json.loads(l) for l in Path(d, 'w', 'campaign', 'inputs.jsonl').read_text().splitlines()]
            self.assertEqual([i['pr'] for i in inputs], ['5'])
            self.assertEqual(Path(inputs[0]['body_file']).read_bytes(), bodies['5'])
            for bad in ({'HF_TOKEN': 'x'}, {'LTS_WITNESS_KEY': ''}):
                env = dict({'LTS_WITNESS_KEY': 'k'}, **bad)
                with self.patched(d, raw), self.assertRaises(C['CampaignError']):
                    C['job'](self.args, env, run=run, out=io.StringIO())
            # a bundle whose campaign pins another command (another ticket, another main commit) is refused
            other = list(self.args)
            other[3] = 'f' * 32
            other_base = list(self.args)
            other_base[1] = '9' * 40
            for args in (other, other_base, self.args[:3]):
                with self.patched(d, raw), self.assertRaises(C['CampaignError']):
                    C['job'](args, {'LTS_WITNESS_KEY': 'k'}, run=run, out=io.StringIO())

    def test_a_failed_harness_prints_nothing_to_publish(self):
        with tempfile.TemporaryDirectory() as d:
            raw, ctx, spec, bodies, pin = self.bundle(d)
            buf = io.StringIO()
            env = {'LTS_WITNESS_KEY': 'k'}
            with self.patched(d, raw):
                rc = C['job'](self.args, env, run=lambda argv, env: mock.Mock(returncode=1), out=buf)
            self.assertEqual((rc, buf.getvalue()), (1, ''))

    def bundle(self, d):
        body = b'import Mathlib\n'
        lean = Path(d, 'lean')
        lean.write_bytes(b'lean')
        spec = C['runtime_spec'](os.path.realpath(sys.executable), str(lean), dict(image='i'))
        image = 'python@sha256:' + 'b' * 64
        ctx = dict(base='1' * 40, cache='2' * 64, cache_prefix='p', image=image, expiry=3600, controls={}, oleans={})
        cases = {'5': dict(pr=5, head='3' * 40, old=None, files=[['proofs/a.lean', blob(body), sha(body)]])}
        self.ticket = 'a' * 32
        hashes = enc({p: '4' * 64 for p in C['CODE']}).decode()
        self.args = ['x/y', ctx['base'], hashes, self.ticket]
        command = C['job_command'](ctx['base'], json.loads(hashes), self.ticket, 'x/y')
        camp = dict(schema=G['SCHEMA'], opens=int(time.time()) - 10, closes=int(time.time()) + C['WINDOW'],
                    context=sha(enc(ctx)), cases=cases, request=sha(enc(C['request_spec'](image, command))))
        raw = enc(dict(schema=C['BUNDLE_SCHEMA'], campaign=camp, context=ctx, runtime=spec,
                       bodies={'5': base64.b64encode(body).decode()}))
        return raw, ctx, spec, {'5': body}, sha(enc(camp))

    @contextlib.contextmanager
    def patched(self, d, bundle_raw):
        fake_harness = {'restore_cache': lambda *a: dict(skipped=True)}
        fetched = []

        def fetch(path, branch, limit, repo):
            fetched.append((path, branch))
            return bundle_raw
        with mock.patch.dict(C['job'].__globals__, WORK=str(Path(d, 'w')), fetch=fetch, harness=lambda: fake_harness):
            yield fetched


class Push(unittest.TestCase):
    def test_write_once_on_the_receipts_branch(self):
        with tempfile.TemporaryDirectory() as d:
            remote = Path(d, 'remote.git')
            sp.run(['git', 'init', '-q', '--bare', str(remote)], check=True)
            src = Path(d, 'src')
            src.mkdir()
            (src / 'witness.wire').write_text('a.b\n')
            env = {'PATH': os.environ['PATH'], 'HOME': d}
            first = C['push'](src, 'witness/' + 'a' * 64, url=str(remote), env=env)
            self.assertEqual(C['push'](src, 'witness/' + 'a' * 64, url=str(remote), env=env), first)  # idempotent
            (src / 'records.jsonl').write_text('{}\n')
            second = C['push'](src, 'witness/' + 'a' * 64, url=str(remote), env=env)
            self.assertNotEqual(second, first)
            (src / 'witness.wire').write_text('other\n')
            with self.assertRaises(C['CampaignError']):  # never replaced
                C['push'](src, 'witness/' + 'a' * 64, url=str(remote), env=env)
            with self.assertRaises(C['CampaignError']):
                C['push'](src, 'x', branch='main', url=str(remote), env=env)
            with self.assertRaises(C['CampaignError']):
                C['push'](src, '../x', url=str(remote), env=env)
            listing = git(remote, 'ls-tree', '-r', '--name-only', 'hf-receipts')
            self.assertEqual(listing.split(), ['witness/%s/records.jsonl' % ('a' * 64), 'witness/%s/witness.wire' % ('a' * 64)])
            self.assertEqual(git(remote, 'branch', '--list').split(), ['hf-receipts'])


class Workflow(unittest.TestCase):
    """hf-campaign.yml: off by default, least privilege, secrets by name in one step, no secret values."""

    def setUp(self):
        self.text = WORKFLOW.read_text()

    def test_actionlint(self):
        exe = shutil.which('actionlint')
        if not exe:
            self.skipTest('actionlint not installed')
        r = sp.run([exe, str(WORKFLOW)], capture_output=True, text=True)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)

    def test_structure(self):
        try:
            import yaml
        except ImportError:
            self.skipTest('PyYAML not installed (the text checks below still run)')
        wf = yaml.safe_load(self.text)
        self.assertEqual(wf['permissions'], {})
        self.assertEqual(wf['concurrency'], {'group': 'hf-campaign', 'cancel-in-progress': False})
        jobs = wf['jobs']
        self.assertEqual(set(jobs), {'build', 'stage', 'launch', 'publish'})
        self.assertIn("vars.BATCH_HF_MODE == 'reuse'", jobs['build']['if'])
        self.assertIn("github.ref == 'refs/heads/main'", jobs['build']['if'])
        self.assertEqual(jobs['build']['permissions'], {'contents': 'read', 'pull-requests': 'read'})
        self.assertEqual(jobs['stage']['permissions'], {'contents': 'write'})
        self.assertEqual(jobs['publish']['permissions'], {'contents': 'write'})
        self.assertEqual(jobs['launch']['permissions'], {'contents': 'read'})
        self.assertEqual(jobs['launch']['environment'], 'hf-campaign')
        for name, job in jobs.items():
            self.assertIn('timeout-minutes', job, name)
            for step in job['steps']:
                env = step.get('env', {})
                if any('secrets.' in str(v) for v in env.values()):
                    self.assertEqual(name, 'launch', step.get('name'))
                if 'LTS_WITNESS_KEY' in env:
                    self.assertEqual(step['name'], 'Launch the HF job and wait')
                if step.get('uses', '').startswith('actions/'):
                    self.assertRegex(step['uses'], r'@[0-9a-f]{40}$')
                if step.get('uses', '').startswith('actions/checkout'):
                    self.assertEqual(step['with']['persist-credentials'], False)
        collect = next(s for s in jobs['launch']['steps'] if s.get('id') == 'collect')
        self.assertNotIn('LTS_WITNESS_KEY', collect['env'])

    def test_text_rules(self):
        t = self.text
        self.assertNotRegex(t, r'run:[^\n]*\$\{\{\s*secrets\.')  # secrets only through env, never inlined in a script
        self.assertEqual(sorted(set(re.findall(r'secrets\.([A-Z_]+)', t))), ['HF_CAMPAIGN_TOKEN', 'LTS_WITNESS_KEY'])
        self.assertEqual(t.count('secrets.LTS_WITNESS_KEY'), 1)
        self.assertNotRegex(t, r'(?i)(hf_[a-z0-9]{20,}|ghp_[a-z0-9]{20,}|BEGIN [A-Z ]*PRIVATE KEY)')
        self.assertNotIn('refs/heads/main\n', re.sub(r"github\.ref == 'refs/heads/main'", '', t))
        self.assertIn('cron:', t)
        self.assertIn('cancel-in-progress: false', t)


if __name__ == '__main__':
    unittest.main()
