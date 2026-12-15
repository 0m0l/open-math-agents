"""Offline Git fixtures and synthetic, one-use Ed25519 keys. No network or Lean."""
import base64
import contextlib
import io
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess as sp
import sys
import tempfile
import time
import unittest
from unittest import mock

TOOLS = Path(__file__).resolve().parents[1] / 'tools'
GATE = TOOLS / 'hf_gate.py'
g = runpy.run_path(str(GATE))
enc, sha, blob = g['encode'], g['sha'], g['blob']


def b64(raw):
    return base64.b64encode(raw).decode()


def pair():
    private = sp.check_output(['openssl', 'genpkey', '-algorithm', 'Ed25519'])
    public = sp.check_output(['openssl', 'pkey', '-pubout', '-outform', 'DER'], input=private)
    return private, b64(public)


def sign(private, obj):
    with tempfile.TemporaryDirectory() as folder:
        msg = Path(folder) / 'data'
        msg.write_bytes(enc(obj))
        signature = sp.check_output(['openssl', 'pkeyutl', '-sign', '-inkey', '/dev/stdin',
                                     '-rawin', '-in', msg], input=private)
    return b64(enc(obj)) + '.' + b64(signature)


class Gate(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.hkey, cls.hpub = pair()
        cls.rkey, cls.rpub = pair()

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        self.repo = self.work / 'git'
        self.root = self.work / 'root'
        self.repo.mkdir()
        self.env = dict(os.environ, BATCH_HF_MODE='reuse', GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM='1', GIT_ALLOW_PROTOCOL='file')
        for k in ('GIT_DIR','GIT_WORK_TREE','GIT_INDEX_FILE','GIT_ALTERNATE_OBJECT_DIRECTORIES','GIT_OBJECT_DIRECTORY','GIT_COMMON_DIR'):
            self.env.pop(k, None)
        self.git('init', '-q')

    def git(self, *args):
        return sp.check_output(['git', *args], cwd=self.repo, env=self.env).decode().strip()

    def commit(self):
        self.git('add','-A')
        self.git('-c','user.name=Test','-c','user.email=test@example.invalid','commit','-qm','fixture')
        return self.git('rev-parse','HEAD')

    def init(self, old=None):
        data = b'import Mathlib\n'
        name = 'proofs/A.lean'
        for f in g['FILES']:
            p = self.repo / f
            p.parent.mkdir(parents=True, exist_ok=True)
            if f in ('tools/proof_checkout.py','tools/prooflen.py'):
                shutil.copyfile(TOOLS / p.name, p)
            else:
                p.write_text('fixture')
        (self.repo/'proofs').mkdir()
        if old is not None:
            (self.repo/name).write_bytes(old)
            (self.work/'old.lean').write_bytes(old)
        self.base = self.commit()
        for d in ('tools','data'):
            shutil.copytree(self.repo/d,self.root/d)
        (self.repo/name).write_bytes(data)
        self.merge = self.commit()
        self.git('checkout','-q','--detach',self.base)
        (self.root/'proofs').mkdir()
        (self.root/name).write_bytes(data)
        (self.work/'submission.lean').write_bytes(data)
        (self.work/'file').write_text(name)
        (self.work/'diff.txt').write_text(('A' if old is None else 'M')+'\t'+name+'\n')
        (self.work/'hf_base').write_text(self.base+'\n')
        self.lint = dict(ok=True, errors=[], type='proof', file=name, imports='Mathlib',target='A',theorem='A.proof')
        (self.work/'lint.json').write_bytes(enc(self.lint))
        self.now = int(time.time())
        item = dict(pr=42,head=self.merge,old=blob(old) if old is not None else None,
                    files=[[name,blob(data),sha(data)]])
        self.item = item
        self.cfg = dict(schema=g['SCHEMA'],opens=self.now-300,closes=self.now+1800,
                        challenge='a'*64,context='b'*64,request='c'*64,runtime='d'*64,
                        witness=self.hpub,reviewer=self.rpub,fc=self.base,
                        files={p:blob((self.root/p).read_bytes())for p in g['FILES']},cases={'42':item})
        (self.root/'tools/hf_scope.txt').write_text('42\n')
        (self.root/'tools/hf_campaign.json').write_bytes(enc(self.cfg))
        self.row = dict(pr=42,item=sha(enc(item)),observed='positive',lint=sha(enc(self.lint)),result='e'*64)
        self.report = dict(context=self.cfg['context'],measurements=[self.cfg['runtime']]*2,
                           controls=g['CONTROL'],rows=[self.row])

    def wire(self, witness=None, reviewer=None):
        message = dict(schema='lts/isolated-observation/1',request=self.cfg['request'],
                       challenge=self.cfg['challenge'],started=self.now-60,finished=self.now-5,
                       expires=self.now+895,reusable=False,report=self.report)
        message.update(witness or {})
        review = dict(schema=g['SCHEMA'],campaign=sha(enc(self.cfg)),job='1'*24,report=sha(enc(message)),
                      issued=self.now-1,parity='reviewed',checks=['compile','guard','axioms'],accepted=['42'])
        review.update(reviewer or {})
        return sign(self.hkey,message)+'.'+sign(self.rkey,review)

    def invoke(self, wire, code=20, mode='worker', degraded='0', pr='42', head=None, merge=None):
        proc = sp.run([sys.executable,'-IB',GATE,self.work,pr,head or self.merge,self.repo,self.repo,
                       merge or self.merge,mode,degraded],capture_output=True,timeout=6,
                      env=dict(self.env,BATCH_HF_RECEIPT=wire))
        self.assertEqual(proc.returncode,code,proc.stderr)
        if code == 0:
            self.assertEqual(json.loads(proc.stdout),dict(self.lint,verdict='accepted',reason='',checker='remote'))
        else:
            self.assertEqual(proc.stdout,b'')

    def dynamic(self):
        self.init()
        (self.root/'tools/hf_scope.txt').write_bytes(b'')
        (self.root/'tools/hf_campaign.json').write_bytes(b'{}\n')
        self.env.update(BATCH_HF_CAMPAIGN_SHA256=sha(enc(self.cfg)),
                        BATCH_HF_HOLD='|42@' + self.merge + '|', BATCH_HF_RECEIPT='',
                        GITHUB_REPOSITORY='lefttosolve2/open-math-agents',
                        GITHUB_REF='refs/heads/main', GITHUB_EVENT_NAME='schedule', GITHUB_RUN_ATTEMPT='1',
                        GITHUB_WORKFLOW_REF='lefttosolve2/open-math-agents/.github/workflows/batch-check.yml@refs/heads/main')
        return enc(dict(campaign=self.cfg, receipt=self.wire()))

    def deliver(self, packet, **changes):
        stream = io.StringIO()
        with mock.patch.dict(os.environ, dict(self.env, **changes), clear=True), \
                mock.patch.dict(g['run'].__globals__, fetch_packet=lambda pin: packet), \
                contextlib.redirect_stdout(stream):
            self.assertEqual(g['run'](self.work, '42', self.merge, self.repo, self.repo,
                                      self.merge, 'worker', '0'), 0)
        self.assertEqual(json.loads(stream.getvalue()), dict(self.lint, verdict='accepted', reason='', checker='remote'))

    def test_delivery_exact_scope_and_environment(self):
        packet = self.dynamic()
        self.deliver(packet)
        for key, value in dict(BATCH_HF_HOLD='|42@'+self.merge+'|43@'+'a'*40+'|',
            BATCH_HF_MODE='observe', BATCH_HF_RECEIPT='stale', BATCH_HF_CAMPAIGN_SHA256='f'*64,
            GITHUB_REPOSITORY='other/fork', GITHUB_REF='refs/heads/feature', GITHUB_EVENT_NAME='pull_request',
            GITHUB_RUN_ATTEMPT='2', GITHUB_WORKFLOW_REF='other').items():
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.deliver(packet, **{key:value})
        (self.root/'tools/hf_scope.txt').write_text('42\n')
        with self.assertRaises(ValueError):
            self.deliver(packet)

    def test_delivery_malformed_stale_or_mismatched(self):
        packet = self.dynamic()
        for bad in (b'', packet[:-1], packet+b' ', b'{"campaign":{},'+packet[1:],
                    enc(dict(campaign=self.cfg, receipt=self.wire(), extra=1)),
                    enc(dict(campaign=self.cfg, receipt=self.wire(reviewer={'campaign':'d'*64}))),
                    enc(dict(campaign=self.cfg, receipt=self.wire(witness={'expires':self.now-1}))),
                    enc(dict(campaign=self.cfg, receipt=self.wire(reviewer={'accepted':[]}))),
                    enc(dict(campaign=dict(self.cfg, reviewer=pair()[1]),receipt=self.wire()))):
            with self.assertRaises(ValueError):
                self.deliver(bad)
        (self.work/'submission.lean').write_text('changed')
        with self.assertRaises(ValueError):
            self.deliver(packet)

    def test_delivery_transport(self):
        packet = self.dynamic()
        pin = sha(enc(self.cfg))
        with mock.patch('http.client.HTTPSConnection') as connect:
            conn = connect.return_value
            response = conn.getresponse.return_value
            response.status = 200
            response.getheader.return_value = None
            response.read.return_value = packet
            self.assertEqual(g['fetch_packet'](pin), packet)
            connect.assert_called_once_with('raw.githubusercontent.com', timeout=2)
            args, kw = conn.request.call_args
            self.assertEqual(args[0], 'GET')
            self.assertRegex(args[1], r'^/lefttosolve2/open-math-agents/refs/heads/hf-receipts/campaigns/'
                             + pin + r'\.json\?window=[0-9]+$')
            self.assertEqual(kw, {'headers':{'Accept':'application/json','Cache-Control':'no-cache'}})
            response.read.assert_called_once_with(g['PACKET_LIMIT']+1)
            conn.close.assert_called_once()
            for status, coding, data in [(301,None,packet),(404,None,packet),(200,'gzip',packet),
                                         (200,None,b'x'*(g['PACKET_LIMIT']+1))]:
                response.status = status
                response.getheader.return_value = coding
                response.read.return_value = data
                with self.assertRaises(ValueError):
                    g['fetch_packet'](pin)
            with self.assertRaises(ValueError):
                g['fetch_packet']('../path')

    def test_delivery_worker_records_once(self):
        packet = self.dynamic()
        # A local fixture replaces only the GET. All cryptographic checks, the
        # worker gate, file comparison and ordinary verdict writer are real.
        gate = self.root/'tools/hf_gate.py'
        source = GATE.read_text().replace('def fetch_packet(pin):', 'def fetch_packet(pin):\n    return ' + repr(packet))
        gate.write_text(source)
        shell = (TOOLS/'batch_check.sh').read_text()
        functions = []
        for name in ('judged_commit','hf_route','record','hf_hold','hf_delivery_tick','past_deadline','log'):
            start = shell.index('\n'+name+'() {')
            end = shell.index('\n', start+1) if name=='log' else shell.index('\n}',start)+2
            functions.append(shell[start:end])
        cmd = '\n'.join(functions) + '''
pick() { [[ -s $BC/done.tsv ]] || echo "42 $REV $REV"; }
prepare() { return 1; }
sandbox() { touch "$BC/unexpected-compile"; }
hf_delivery_tick
hf_delivery_tick
'''
        (self.work/'open.txt').write_text('open\n')
        (self.work/'meta.tsv').write_text('meta\n')
        (self.work/'hf-delivery').symlink_to(self.work, target_is_directory=True)
        proc = sp.run(['bash','-c',cmd], capture_output=True, timeout=12,env=dict(self.env, REV=self.merge,
                      WS=str(self.repo),BC=str(self.work),OMA_FC=str(self.repo)))
        self.assertEqual(proc.returncode,0,proc.stderr)
        self.assertFalse((self.work/'unexpected-compile').exists())
        self.assertFalse((self.work/'hf-wait.tsv').exists(),proc.stdout)
        lines=(self.work/'verdicts.jsonl').read_text().splitlines()
        self.assertEqual(len(lines),1)
        verdict=json.loads(lines[0])
        self.assertEqual((verdict['pr'],verdict['head'],verdict['verdict']),(42,self.merge,'accepted'))
        self.assertEqual(len((self.work/'done.tsv').read_text().splitlines()),1)

    def test_exact_native_and_hold(self):
        self.init()
        wire = self.wire()
        self.invoke(wire,0)
        self.invoke('',10,pr='442')
        self.invoke('',10,head='2'*40)
        self.invoke('')
        self.invoke(wire,degraded='1')
        self.invoke(wire,merge=self.base)
        for mode in ('early','solo','single'):
            self.invoke(wire,mode=mode)

    def test_inactive_mode_and_unbound_guard(self):
        self.init()
        for setting in ('off','observe',''):
            self.env['BATCH_HF_MODE'] = setting
            self.invoke(self.wire())
        self.env['BATCH_HF_MODE'] = 'reuse'
        for change in (dict(target=''),dict(theorem=None),dict(imports='Local'),dict(type='reduction')):
            lint = dict(self.lint,**change)
            (self.work/'lint.json').write_bytes(enc(lint))
            self.row['lint'] = sha(enc(lint))
            self.invoke(self.wire())

    def test_two_independent_signatures(self):
        self.init()
        parts = self.wire().split('.')
        for i in range(4):
            altered = parts.copy()
            altered[i] = b64(b'x'*64)
            self.invoke('.'.join(altered))
        self.invoke('.'.join(parts[:2]))
        self.invoke(self.wire(reviewer={'report':'e'*64}))
        self.invoke(self.wire(reviewer={'campaign':'e'*64}))
        self.invoke(self.wire(reviewer={'accepted':['42','42']}))
        self.invoke(self.wire(reviewer={'checks':['compile']}))
        self.invoke(self.wire(reviewer={'parity':'unknown'}))
        self.cfg['reviewer']=self.hpub
        with self.assertRaises(ValueError):
            g['policy'](enc(self.cfg),['42'])

    def test_controls_expiry_context(self):
        self.init()
        for change in (dict(challenge='1'*64),dict(request='1'*64),dict(finished=self.now+30),
                       dict(expires=self.now-1),dict(started=self.now-1200),dict(reusable=True)):
            self.invoke(self.wire(witness=change))
        for change in (dict(controls=[]),dict(measurements=[]),dict(context='e'*64),
                       dict(rows=[]),dict(rows=[self.row,self.row])):
            self.invoke(self.wire(witness={'report':dict(self.report,**change)}))

    def test_non_success_is_never_rejected_or_accepted(self):
        self.init()
        for change in (dict(observed='review'),dict(observed='timeout'),dict(item='f'*64),
                       dict(pr=43),dict(lint='a'*64)):
            report = dict(self.report,rows=[dict(self.row,**change)])
            self.invoke(self.wire(witness={'report':report}))

    def test_staged_inputs(self):
        self.init()
        wire = self.wire()
        for f in ('lint.json','submission.lean','file','diff.txt','hf_base','root/tools/check.sh',
                  'root/data/catalog.json','root/proofs/A.lean','root/tools/hf_campaign.json'):
            path = self.work/f
            original = path.read_bytes()
            path.write_bytes(b'changed')
            self.invoke(wire)
            path.write_bytes(original)

    def test_shorter(self):
        self.init(b'import Mathlib\n'+b'a'*100)
        self.invoke(self.wire(),0)
        (self.work/'old.lean').write_text('changed')
        self.invoke(self.wire())

    def test_length_rule(self):
        self.init(b'import OtherLib\n')
        self.invoke(self.wire())

    def test_statement_module(self):
        path = 'statements/example-1.lean'
        file = self.repo / path
        file.parent.mkdir()
        file.write_text('import Mathlib\n')
        base = self.commit()
        lint = dict(prerequisite=path, imports='OMAStatements.S_example_1')
        def check():
            g['import_matches'](lint,{path:None},self.repo,base,self.repo)
        check()
        file.write_text('import Mathlib\nimport X\n')
        with self.assertRaises(ValueError):
            check()
        file.write_text('import Mathlib\n')
        (file.parent/'example_1.lean').write_text('import Mathlib\n')
        base = self.commit()
        with self.assertRaises(ValueError):
            check()

    def test_worker_end_to_end(self):
        self.init()
        shutil.copyfile(GATE, self.root/'tools/hf_gate.py')
        shell = (TOOLS/'batch_check.sh').read_text()
        functions = []
        for name in ('judged_commit', 'hf_route'):
            start = shell.index('\n' + name + '() {')
            functions.append(shell[start:shell.index('\n}', start) + 2])
        cmd = '\n'.join(functions) + '\nhf_route "$@"'
        merge = 'f' * 40  # synthetic merge tree deliberately unavailable locally
        via = self.work/'via-head.tsv'
        verdict = self.work/'verdict.json'
        def route(receipt, expected):
            proc = sp.run(['bash','-c',cmd,'test',self.work,'42',self.merge,merge,'worker','0'],
                          capture_output=True,timeout=8,env=dict(self.env,WS=str(self.repo),BC=str(self.work),
                          OMA_FC=str(self.repo),BATCH_HF_RECEIPT=receipt))
            self.assertEqual(proc.returncode,expected,proc.stderr)
            self.assertEqual(verdict.exists(),expected == 0)
        receipt = self.wire()
        route(receipt,20)
        via.write_text(merge+'\t'+self.base+'\n')
        route(receipt,20)
        via.write_text(merge+'\t'+self.merge+'\n')
        route('',20)
        route(receipt,0)
        self.assertEqual(json.loads(verdict.read_bytes()),
                         dict(self.lint,verdict='accepted',reason='',checker='remote'))

    def test_consistent_scope(self):
        scope = (TOOLS/'hf_scope.txt').read_text()
        raw = (TOOLS/'hf_campaign.json').read_bytes()
        if scope.strip():
            self.assertEqual(scope, ' '.join(scope.split())+'\n')
            g['policy'](raw,scope.split())
        else:
            self.assertEqual(g['decode'](raw),{})


if __name__ == '__main__':
    unittest.main()
