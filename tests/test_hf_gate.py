"""Offline Git fixtures and synthetic, one-use Ed25519 keys. No network or Lean."""
import base64
import concurrent.futures
import contextlib
import copy
import zlib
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
        isolated = {k:v for k,v in os.environ.items() if not k.startswith('BATCH_HF_')}
        self.env = dict(isolated, BATCH_HF_MODE='reuse', GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM='1', GIT_ALLOW_PROTOCOL='file')
        for k in ('GIT_DIR','GIT_WORK_TREE','GIT_INDEX_FILE','GIT_ALTERNATE_OBJECT_DIRECTORIES','GIT_OBJECT_DIRECTORY','GIT_COMMON_DIR'):
            self.env.pop(k, None)
        self.git('init', '-q')

    def git(self, *args):
        return sp.check_output(['git', *args], cwd=self.repo, env=self.env).decode().strip()

    def commit(self):
        self.git('add','-A')
        self.git('-c','user.name=Test','-c','user.email=test@example.invalid','commit','-qm','fixture')
        return self.git('rev-parse','HEAD')

    def init(self, old=None, name='proofs/A.lean'):
        data = b'import Mathlib\n'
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
        (self.repo/'.github').mkdir()
        (self.repo/'.github/land-audit').write_text('shadow\n')
        self.base = self.commit()
        for d in ('tools','data'):
            shutil.copytree(self.repo/d,self.root/d)
        # The gate reads signer keys next to itself, as from the trusted main snapshot.
        shutil.copyfile(GATE, self.root/'tools/hf_gate.py')
        self.enterContextCompat(mock.patch.dict(g['run'].__globals__,
                                                TRUSTED_KEYS=self.root/'tools/hf_trusted_keys.json'))
        self.trust()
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

    def trust(self, witness=None, reviewer=None):
        doc = dict(schema=g['KEYS_SCHEMA'], witness=[dict(key=self.hpub)] if witness is None else witness,
                   reviewer=[dict(key=self.rpub)] if reviewer is None else reviewer)
        (self.root/'tools/hf_trusted_keys.json').write_bytes(enc(doc))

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
        proc = sp.run([sys.executable,'-IB',self.root/'tools/hf_gate.py',self.work,pr,head or self.merge,self.repo,self.repo,
                       merge or self.merge,mode,degraded],capture_output=True,timeout=6,
                      env=dict(self.env,BATCH_HF_RECEIPT=wire))
        self.assertEqual(proc.returncode,code,proc.stderr)
        if code == 0:
            self.assertEqual(json.loads(proc.stdout),dict(self.lint,verdict='accepted',reason='',checker='remote'))
        else:
            self.assertEqual(proc.stdout,b'')

    def dynamic(self, name='proofs/A.lean'):
        self.init(name=name)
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

    def indexed(self):
        self.dynamic('proofs/a.lean')
        owner = zlib.crc32(b'proofs/a.lean') % 64
        def row(n):
            key = str(n)
            start = 0
            while True:
                path = 'proofs/unit-' + key + '-' + str(start) + '.lean'
                if n not in (43, 100) or zlib.crc32(path.encode()) % 64 == owner:
                    break
                start += 1
            return [key, sha(('head'+key).encode())[:40], path,
                    sha(('blob'+key).encode())[:40], sha(('digest'+key).encode())]
        for n in range(43, 52):
            key, head, *file = row(n)
            item = dict(pr=n, head=head, files=[file], old=None)
            self.cfg['cases'][key] = item
            self.report['rows'].append(dict(pr=n, item=sha(enc(item)), observed='review',
                                            lint='1'*64, result='2'*64))
        self.pin = sha(enc(self.cfg))
        self.packet = enc(dict(campaign=self.cfg, receipt=self.wire()))
        first = [[n, item['head'], *item['files'][0]] for n, item in self.cfg['cases'].items()]
        second = [row(n) for n in range(100, 110)]
        self.groups = [dict(pin=self.pin, rows=first), dict(pin='4'*64, rows=second)]
        self.index = enc(dict(schema=g['INDEX_SCHEMA'], groups=self.groups))
        self.anchor = sha(self.index)
        census = self.work/'census'
        bc = self.work/'batch'
        census.mkdir()
        bc.mkdir()
        self.env.update(BATCH_HF_CAMPAIGN_SHA256='', BATCH_HF_INDEX_SHA256=self.anchor,
                        BATCH_HF_HOLD=g['group_hold'](first+second), SHARD=str(owner), SHARDS='64',
                        BATCH_CENSUS=str(census), OUT=str(census), BC=str(bc))
        self.calls = []
        def fetch(pin, folder='campaigns', *, window=None):
            self.calls.append((folder, pin))
            if (folder, pin) == ('indexes', self.anchor):
                return self.index
            if (folder, pin) == ('campaigns', self.pin):
                return self.packet
            raise ValueError('unavailable')
        self.enterContextCompat(mock.patch.dict(g['run'].__globals__, fetch_packet=fetch))
        self.enterContextCompat(mock.patch.dict(os.environ, self.env, clear=True))
        g['stage_index']()
        owners, hold = g['shard_routes']()
        self.assertTrue({'42', '43', '100'}.issubset(owners))
        os.environ['BATCH_HF_LOCAL_HOLD'] = hold
        self.checked_call = lambda: g['run'](self.work, '42', self.merge, self.repo, self.repo,
                                                self.merge, 'worker', '0')
        return owners

    def enterContextCompat(self, patch):
        patch.start()
        self.addCleanup(patch.stop)

    def test_indexed_groups_independent_and_cached(self):
        owners = self.indexed()
        self.assertEqual(self.calls, [('indexes', self.anchor)])
        with mock.patch('time.time', return_value=self.now):
            for _ in range(3):
                with self.assertRaises(ValueError):
                    g['indexed_packet']('100', owners['100'][0])
            self.assertEqual(self.calls.count(('campaigns', self.groups[1]['pin'])), 1)
            with concurrent.futures.ThreadPoolExecutor(max_workers=5) as pool:
                approved = list(pool.map(lambda n: g['indexed_packet'](n, owners[n][0])[-1], ['42','43']*5))
            self.assertTrue(all(list(result) == ['42'] for result in approved))
            stream = io.StringIO()
            with contextlib.redirect_stdout(stream):
                self.assertEqual(self.checked_call(), 0)
            self.assertEqual(json.loads(stream.getvalue()),
                             dict(self.lint, verdict='accepted', reason='', checker='remote'))
            self.assertEqual(self.calls.count(('campaigns', self.pin)), 1)
        with mock.patch('time.time', return_value=self.now+60), self.assertRaises(ValueError):
            g['indexed_packet']('100', owners['100'][0])
        self.assertEqual(self.calls.count(('campaigns', self.groups[1]['pin'])), 2)
        with mock.patch('time.time', return_value=self.now+895), self.assertRaises(ValueError):
            self.checked_call()
        # Even a valid cache hit cannot make a late match publishable.
        with mock.patch('time.time', side_effect=[self.now, self.now+895]), self.assertRaises(ValueError):
            self.checked_call()
        # A signer key that expires while the match runs is refused after it.
        self.trust([dict(key=self.hpub, not_after=self.now+30)], None)
        with mock.patch('time.time', side_effect=[self.now, self.now+30]), self.assertRaises(ValueError):
            self.checked_call()
        with mock.patch('time.time', side_effect=[self.now, self.now+29]), \
                contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(self.checked_call(), 0)
        self.trust()
        file = Path(self.env['BC']) / ('hf-packets-'+self.anchor) / (self.pin+'.json')
        file.write_bytes(enc(dict(campaign=self.cfg, receipt=self.wire(reviewer={'accepted':['43']}))))
        with self.assertRaises(ValueError):
            self.checked_call()
        self.assertEqual(self.calls.count(('campaigns', self.pin)), 1)

    def test_indexed_scope_and_ownership(self):
        owners = self.indexed()
        for key, value in dict(BATCH_HF_HOLD='|42@'+self.merge+'|', BATCH_HF_LOCAL_HOLD='|',
                BATCH_HF_CAMPAIGN_SHA256='b'*64, BATCH_HF_INDEX_SHA256='1'*64, BATCH_HF_RECEIPT='x',
                BATCH_HF_MODE='observe', SHARD='64', SHARDS='63', GITHUB_EVENT_NAME='pull_request',
                GITHUB_REF='refs/heads/topic', GITHUB_RUN_ATTEMPT='2').items():
            with self.subTest(key=key), mock.patch.dict(os.environ,{key:value}), self.assertRaises(ValueError):
                self.checked_call()
        with mock.patch.dict(os.environ, SHARD=str((int(self.env['SHARD'])+1)%64)):
            os.environ['BATCH_HF_LOCAL_HOLD'] = g['shard_routes']()[1]
            with self.assertRaises(KeyError):
                self.checked_call()
        with self.assertRaises(ValueError):
            g['indexed_packet']('42', owners['43'][0])
        self.assertEqual(self.calls, [('indexes', self.anchor)])
        (Path(self.env['BATCH_CENSUS'])/'hf-index.json').write_bytes(self.index + b'\n')
        with self.assertRaises(ValueError):
            self.checked_call()
        self.assertEqual(self.calls, [('indexes', self.anchor)])

    def test_indexed_identity_and_membership(self):
        self.indexed()
        for field in range(5):
            groups = copy.deepcopy(self.groups)
            groups[1]['rows'][0][field] = groups[0]['rows'][0][field]
            self.assertInvalidIndex(groups)
        for groups in (self.groups[::-1], self.groups*2, self.groups*26, [],
                       [dict(self.groups[0], pin=self.groups[1]['pin']),self.groups[1]],
                       [dict(self.groups[0], rows=self.groups[0]['rows'][:-1])],
                       [dict(self.groups[0], rows=self.groups[0]['rows'][::-1])]):
            self.assertInvalidIndex(groups)
        for raw in (self.index+b'\n', b'{"groups":[],'+self.index[1:]):
            with self.assertRaises(ValueError):
                g['index_routes'](raw, sha(raw), self.env['BATCH_HF_HOLD'])
        group = copy.deepcopy(self.groups[0])
        group['rows'][0][2] = 'proofs/different.lean'
        with self.assertRaises(ValueError):
            g['verified_group'](self.packet, group)

    def assertInvalidIndex(self, groups):
        hold = g['group_hold']([row for group in groups for row in group['rows']])
        raw = enc(dict(schema=g['INDEX_SCHEMA'], groups=groups))
        with self.assertRaises(ValueError):
            g['index_routes'](raw, sha(raw), hold)

    def test_indexed_carry_is_hold_only(self):
        self.indexed()
        first, second = self.groups
        carry = second['rows']
        doc = dict(schema=g['CARRY_SCHEMA'], groups=[first], carry=carry)
        data = enc(doc)
        hold = self.env['BATCH_HF_HOLD']
        pin = sha(data)
        routes = g['index_routes'](data, pin, hold)
        self.assertEqual(set(routes), set(self.cfg['cases']))
        self.assertEqual(g['group_hold']([]), '|')
        (Path(self.env['BATCH_CENSUS'])/'hf-index.json').write_bytes(data)
        with mock.patch.dict(os.environ, BATCH_HF_INDEX_SHA256=pin):
            local, scope = g['shard_routes']()
            self.assertIn('42', local)
            self.assertNotIn('100', local)
            os.environ['BATCH_HF_LOCAL_HOLD'] = scope
            with self.assertRaises(KeyError):
                g['indexed_packet']('100', carry[0][1])
            self.assertEqual(self.calls, [('indexes', self.anchor)])
            self.assertEqual(list(g['indexed_packet']('42', self.merge)[-1]), ['42'])
        for bad in (dict(doc, schema=g['INDEX_SCHEMA']), dict(doc, carry=[]),
                    dict(doc, carry=carry[::-1]), dict(doc, carry=[first['rows'][0]]+carry),
                    dict(doc, carry=carry+carry), dict(doc, extra=False)):
            raw = enc(bad)
            with self.assertRaises(ValueError):
                g['index_routes'](raw, sha(raw), hold)
        for incomplete in (g['group_hold'](first['rows']), g['group_hold'](carry), hold+'x', 'x'*48001):
            with self.assertRaises(ValueError):
                g['index_routes'](data, pin, incomplete)

    def test_full_wave_and_cross_wave_replay(self):
        # Distinguish the group limit from rejection of duplicate identifiers.
        def row(n):
            key = str(n).encode()
            return [str(n), sha(b'head'+key)[:40], 'proofs/wave-'+str(n)+'.lean',
                    blob(key), sha(b'source'+key)]
        rows = [row(n) for n in range(110000, 110510)]
        groups = [dict(pin=sha(str(i).encode()), rows=rows[i:i+10])
                  for i in range(0, 510, 10)]
        self.assertInvalidIndex(groups)
        carry = [row(100000)]
        doc = dict(schema=g['CARRY_SCHEMA'], groups=groups[:50], carry=carry)
        data = enc(doc)
        hold = g['group_hold'](rows[:500]+carry)
        routes = g['index_routes'](data, sha(data), hold)
        self.assertEqual(set(routes), {r[0] for r in rows[:500]})
        for column in range(5):
            prior = copy.deepcopy(carry)
            prior[0][column] = rows[499][column]
            bad = enc(dict(doc, carry=prior))
            with self.subTest(column=column), self.assertRaises(ValueError):
                g['index_routes'](bad, sha(bad), g['group_hold'](rows[:500]+prior))

    def test_small_groups_keep_global_and_per_worker_limits(self):
        def row(n):
            key = str(n).encode()
            return [str(n), sha(b'head'+key)[:40], 'proofs/wave-'+str(n)+'.lean',
                    blob(key), sha(b'source'+key)]

        def make(count, width):
            rows = [row(n) for n in range(110000, 110000+count*width)]
            groups = [dict(pin=sha(str(i).encode()), rows=rows[i:i+width])
                      for i in range(0, len(rows), width)]
            return dict(schema=g['SMALL_SCHEMA'], groups=groups, width=width, carry=[row(100000)])

        def inspect(doc):
            data = enc(doc)
            rows = [r for group in doc['groups'] for r in group['rows']]
            hold = g['group_hold'](rows + doc['carry'])
            return g['index_routes'](data, sha(data), hold)

        for count, width in ((100, 5), (83, 6), (1, 6)):
            routes = inspect(make(count, width))
            self.assertEqual(len(routes), count*width)
            self.assertEqual(len({record[2]['pin'] for record in routes.values()}), count)
            self.assertNotIn('100000', routes)
        for count, width in ((101, 5), (84, 6), (1, 4), (1, 7)):
            with self.assertRaises(ValueError):
                inspect(make(count, width))
        doc = make(100, 5)
        for width in (6, True, 5.0, '5'):
            with self.assertRaises(ValueError):
                inspect(dict(doc, width=width))
        doc['groups'][-1]['rows'][-1][4] = doc['groups'][0]['rows'][0][4]
        with self.assertRaises(ValueError):
            inspect(doc)

    def test_indexed_capacity_per_shard(self):
        rows = []
        trial = 0
        while len(rows) < 50:
            trial += 1
            path = 'proofs/cap-'+str(trial)+'.lean'
            if zlib.crc32(path.encode()) % 64 == 0:
                rows.append([str(trial),sha(path.encode())[:40],path,blob(path.encode()),sha(('b'+path).encode())])
        groups = [dict(pin=sha(str(i).encode()),rows=rows[i:i+10]) for i in range(0,50,10)]
        self.assertInvalidIndex(groups)
        for i in (0,1):
            rows[i][2] = 'proofs/other-'+str(i)+'.lean'
            self.assertNotEqual(zlib.crc32(rows[i][2].encode()) % 64, 0)
        raw = enc(dict(schema=g['INDEX_SCHEMA'], groups=groups))
        self.assertEqual(len(g['index_routes'](raw, sha(raw), g['group_hold'](rows))), 50)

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
            self.assertEqual(g['fetch_packet'](pin, 'indexes', window=310), packet)
            self.assertTrue(conn.request.call_args.args[1].endswith('/indexes/'+pin+'.json?window=310'))
            for folder,window in (('../other', 310), ('campaigns', 'x'), ('campaigns', -1)):
                with self.assertRaises(ValueError):
                    g['fetch_packet'](pin, folder, window=window)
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
        self.record_once(self.dynamic())

    def test_indexed_worker_records_once(self):
        self.indexed()
        self.env['BATCH_HF_LOCAL_HOLD'] = os.environ['BATCH_HF_LOCAL_HOLD']
        self.record_once(self.packet)

    def test_delivery_audit_stop(self):
        packet = self.dynamic()
        (self.repo/'.github/land-audit-stop').write_text('stop')
        self.commit()
        self.record_once(packet, held=True)

    def test_delivery_refresh_failed(self):
        packet = self.dynamic()
        (self.work/'main-refresh-failed').touch()
        self.record_once(packet, held=True)

    def test_delivery_marker_collision(self):
        packet = self.dynamic()
        (self.work/'remote.accept').write_text('untrusted')
        self.record_once(packet, held=True)

    def test_delivery_audit_off(self):
        packet = self.dynamic()
        (self.repo/'.github/land-audit').write_text('off')
        self.commit()
        self.record_once(packet, held=True)

    def test_delivery_unreadable_marker(self):
        self.record_once(self.dynamic(), held=True, lose_marker=True)

    def test_delivery_new_stop_during_verification(self):
        self.record_once(self.dynamic(), held=True, late_stop=True)

    def test_delivery_move_failure(self):
        self.record_once(self.dynamic(), held=True, fail_move=True)
        self.assertFalse((self.work/'remote.accept').exists())

    def test_delivery_wrong_marker(self):
        self.record_once(self.dynamic(), held=True, replace_marker=True)

    def test_delivery_stop_before_record(self):
        self.record_once(self.dynamic(), held=True, stop_before_record=True)

    def test_delivery_write_verdict_error(self):
        self.record_once(self.dynamic(), write_failure='verdict')

    def test_delivery_write_done_error(self):
        self.record_once(self.dynamic(), write_failure='done')

    def test_delivery_write_verdict_short(self):
        self.record_once(self.dynamic(), write_failure='short')

    def test_delivery_write_fsync_error(self):
        self.record_once(self.dynamic(), write_failure='fsync')

    def test_delivery_rename_failure(self):
        self.record_once(self.dynamic(), write_failure='rename')

    def test_delivery_write_io_success(self):
        self.record_once(self.dynamic(), write_failure='success')

    def test_delivery_prior_done_without_verdict(self):
        self.record_once(self.dynamic(), write_failure='archive')

    def test_delivery_prior_verdict_without_done(self):
        # A previous worker wrote the verdict but never committed its done row.
        # The local guard directory is absent after an artifact restore.
        packet = self.dynamic()
        line = enc(dict(pr=42, head=self.merge, verdict='accepted')) + b'\n'
        journal = self.work/'verdicts.jsonl'
        journal.write_bytes(line)
        self.record_once(packet, write_failure='restored_verdict')
        self.assertEqual(journal.read_bytes(), line)

    def test_delivery_lost_file(self):
        self.record_once(self.dynamic(), write_failure='missing')

    def test_delivery_unreadable_file(self):
        self.record_once(self.dynamic(), write_failure='unreadable')

    def test_delivery_file_tab(self):
        self.record_once(self.dynamic(), write_failure='tab')

    def test_delivery_file_newline(self):
        self.record_once(self.dynamic(), write_failure='newline')

    def test_delivery_different_valid_file(self):
        self.record_once(self.dynamic(), write_failure='different')

    def record_once(self, packet, held=False, lose_marker=False, late_stop=False,
                    fail_move=False, replace_marker=False, stop_before_record=False, write_failure=None):
        # A local fixture replaces only the GET. All cryptographic checks, the
        # worker gate, file comparison and ordinary verdict writer are real.
        gate = self.root/'tools/hf_gate.py'
        header = "def fetch_packet(pin, folder='campaigns', *, window=None):"
        self.assertIn(header, GATE.read_text())
        source = GATE.read_text().replace(header, header + '\n    return ' + repr(packet))
        if late_stop:
            source = source.replace(header, header+"\n    (Path(os.environ['BC'])/'main-refresh-failed').touch()")
        gate.write_text(source)
        shell = (TOOLS/'batch_check.sh').read_text()
        functions = []
        for name in ('land_audit_on','land_stopped','hf_audit_ready','hf_audit_accept','judged_commit','hf_dynamic','hf_route','record','hf_hold','hf_delivery_tick','past_deadline','log'):
            start = shell.index('\n'+name+'() {')
            end = shell.index('\n', start+1) if name=='log' else shell.index('\n}',start)+2
            functions.append(shell[start:end])
        cmd = '\n'.join(functions) + '''
pick() { [[ -s $BC/hf-record.42.$REV/committed ]] || echo "42 $REV $REV"; }
prepare() { return 1; }
sandbox() { touch "$BC/unexpected-compile"; }
hf_delivery_tick
hf_delivery_tick
'''
        if write_failure:
            # Repeat with a fresh work file, as prepare would, against the same journals.
            cmd = cmd.replace('prepare() { return 1; }',
                              'prepare() { rm -f "$BC/remote.accept" "$BC/verdict.json"; return 1; }')
            cmd = cmd.replace('[[ -s $BC/hf-record.42.$REV/committed ]] || echo', 'echo')
            attacks = {
                'missing': 'rm "$w/file"',
                'unreadable': 'chmod 000 "$w/file"',
                'tab': r'''printf 'proofs/A\tB.lean' > "$w/file"''',
                'newline': r'''printf 'proofs/A\nB.lean' > "$w/file"''',
                'different': r'''printf 'proofs/B.lean' > "$w/file"''',
            }
            if write_failure in attacks:
                anchor = '    record "$w" "$p" "$m" "$h" hf'
                self.assertIn(anchor, cmd)
                cmd = cmd.replace(anchor, '    '+attacks[write_failure]+'\n'+anchor)
            if write_failure == 'archive':
                old = '42\t'+self.merge+'\t1234567890\tproofs/A.lean\n'
                (self.work/'done.tsv').write_text(old)
            anchor = 'def append(fd, line):'
            self.assertIn(anchor, cmd)
            fault = {
                'verdict': "if line == verdict: raise OSError('injected verdict failure')",
                'done': "if line == done: raise OSError('injected done failure')",
                'short': "os.write(fd, line[:5]); raise OSError()",
                'fsync': "os.fsync = lambda fd: sys.exit(1)",
                'rename': "os.rename = lambda *args: sys.exit(1)",
                'success': 'pass',
            }.get(write_failure, 'pass')
            cmd = cmd.replace(anchor, anchor+'\n    '+fault)
        if fail_move:
            cmd = 'mv() { return 1; }\n' + cmd
        if lose_marker or replace_marker or stop_before_record:
            anchor = '    record "$w" "$p" "$m" "$h" hf'
            self.assertIn(anchor,cmd)
            action = ('rm "$w/remote.accept"' if lose_marker else
                      'echo '+('0'*40)+' > "$w/remote.accept"' if replace_marker else
                      'touch "$BC/main-refresh-failed"')
            cmd = cmd.replace(anchor, '    '+action+'\n'+anchor)
        (self.work/'open.txt').write_text('open\n')
        (self.work/'meta.tsv').write_text('meta\n')
        (self.work/'hf-delivery').symlink_to(self.work, target_is_directory=True)
        proc = sp.run(['bash','-c',cmd], capture_output=True, timeout=12,env=dict(self.env, REV=self.merge,
                      WS=str(self.repo),BC=str(self.work),OMA_FC=str(self.repo)))
        self.assertEqual(proc.returncode,0,proc.stderr)
        self.assertFalse((self.work/'unexpected-compile').exists())
        if write_failure:
            if write_failure == 'restored_verdict':
                self.assertNotIn(b'reviewed HF acceptance', proc.stdout)
                self.assertTrue((self.work/'hf-wait.tsv').exists())
                self.assertEqual((self.work/'done.tsv').read_bytes(), b'')
                return
            if write_failure in attacks or write_failure == 'archive':
                self.assertNotIn(b'reviewed HF acceptance', proc.stdout)
                self.assertTrue((self.work/'hf-wait.tsv').exists())
                self.assertFalse((self.work/'verdicts.jsonl').exists())
                if write_failure == 'archive':
                    self.assertEqual((self.work/'done.tsv').read_text(), old)
                    self.assertFalse((self.work/('hf-record.42.'+self.merge)).exists())
                else:
                    self.assertFalse((self.work/'done.tsv').exists())
                return
            pub = self.publish_pairs(shell)
            verdicts = (pub/'verdicts.jsonl').read_bytes().splitlines()
            marks = (pub/'done.tsv').read_bytes().splitlines()
            valid = write_failure == 'success'
            self.assertEqual(len(verdicts), int(valid))
            self.assertEqual(len(marks), int(valid))
            self.assertEqual(proc.stdout.count(b'reviewed HF acceptance'), int(valid))
            self.assertTrue((self.work/'hf-wait.tsv').exists())
            self.assertTrue((self.work/('hf-record.42.'+self.merge)).is_dir())
            for line in verdicts:
                row = json.loads(line)
                self.assertEqual((row['checker'], row['env_commit'], row['head']), ('remote', self.base, self.merge))
            return
        if held:
            self.assertTrue((self.work/'hf-wait.tsv').exists())
            self.assertFalse((self.work/'verdicts.jsonl').exists())
            self.assertFalse((self.work/'done.tsv').exists())
            return
        self.assertFalse((self.work/'hf-wait.tsv').exists(),proc.stdout)
        pub = self.publish_pairs(shell)
        lines=(pub/'verdicts.jsonl').read_text().splitlines()
        self.assertEqual(len(lines),1)
        verdict=json.loads(lines[0])
        self.assertEqual((verdict.get('checker'), verdict.get('env_commit')), ('remote', self.base))
        audit=runpy.run_path(str(TOOLS/'land_audit.py'))['census_remote']
        self.assertEqual(audit(pub/'verdicts.jsonl'), {(42,self.merge):(verdict['t'],self.base)})
        self.assertEqual((verdict['pr'],verdict['head'],verdict['verdict']),(42,self.merge,'accepted'))
        self.assertEqual(len((pub/'done.tsv').read_text().splitlines()),1)

    def publish_pairs(self, shell):
        # Both views must be built from one snapshot. Neither shared input is mutated.
        for filename in ('verdicts.jsonl', 'done.tsv'):
            self.assertEqual((self.work/filename).read_bytes(), b'')
        pub = self.work/'pub'
        pub.mkdir()
        (self.work/'open.txt').write_text('43 head merge\n')  # partial refresh
        start = shell.index('publish_now() {')
        block = shell[start:shell.index('\n}', start)+2]
        cmd = 'set -e\nlog() { :; }\n' + block + '\npublish_now\npublish_now'
        sp.run(['bash','-c',cmd], check=True, timeout=8,
               env=dict(self.env, WS=str(TOOLS.parent), BC=str(self.work), SHARD='0', SHARDS='1'))
        if (pub/'verdicts.jsonl').stat().st_size:
            # Even a restored half alongside the committed pair must export one pair.
            for name in ('verdicts.jsonl', 'done.tsv'):
                before = (pub/'verdicts.jsonl').read_bytes(), (pub/'done.tsv').read_bytes()
                (self.work/name).write_bytes((pub/name).read_bytes())
                sp.run(['bash','-c',cmd], check=True, timeout=8,
                       env=dict(self.env, WS=str(TOOLS.parent), BC=str(self.work), SHARD='0', SHARDS='1'))
                self.assertEqual(before, ((pub/'verdicts.jsonl').read_bytes(), (pub/'done.tsv').read_bytes()))
                (self.work/name).write_bytes(b'')
        else:
            self.assertEqual((pub/'done.tsv').read_bytes(), b'')
        self.assertGreaterEqual(int((self.work/'published.count').read_text()),
                         len((pub/'verdicts.jsonl').read_bytes().splitlines()))
        return pub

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

    def test_signer_keys_come_from_main(self):
        self.init()
        wire = self.wire()
        self.invoke(wire,0)
        W, R, other = dict(key=self.hpub), dict(key=self.rpub), dict(key=pair()[1])
        for name, witness, reviewer in (('witness not listed', [other], [R]),
                                        ('reviewer not listed', [W], [other]),
                                        ('wrong roles', [R], [W]),
                                        ('empty', [], []), ('no reviewer', [W], []), ('no witness', [], [R]),
                                        ('witness expired', [dict(W, not_after=self.now-1)], [R]),
                                        ('reviewer expired', [W], [dict(R, not_after=self.now)]),
                                        ('one key in both roles', [W], [W, R])):
            with self.subTest(name):
                self.trust(witness, reviewer)
                self.invoke(wire)
        self.trust([other, dict(W, not_after=self.now+600)], [dict(R, not_after=self.now+600)])
        self.invoke(wire,0)
        for raw in (None, b'', b'{}', b'[]', b'not json'):
            path = self.root/'tools/hf_trusted_keys.json'
            with self.subTest(raw=raw):
                path.unlink(missing_ok=True)
                if raw is not None:
                    path.write_bytes(raw)
                self.invoke(wire)
        path.unlink()
        path.symlink_to(self.work/'keys.json')
        (self.work/'keys.json').write_bytes(enc(dict(schema=g['KEYS_SCHEMA'], witness=[W], reviewer=[R])))
        self.invoke(wire)

    def test_one_key_for_both_roles(self):
        self.init()
        self.rkey, self.rpub = self.hkey, self.hpub
        self.cfg['reviewer'] = self.hpub
        (self.root/'tools/hf_campaign.json').write_bytes(enc(self.cfg))
        for witness, reviewer in (([dict(key=self.hpub)], [dict(key=self.hpub)]),
                                  ([dict(key=self.hpub)], [])):
            self.trust(witness, reviewer)
            self.invoke(self.wire())
        with self.assertRaises(ValueError):
            g['trusted'](self.cfg, self.now)

    def test_pinned_campaign_cannot_introduce_signers(self):
        packet = self.dynamic()
        self.deliver(packet)
        # Whoever sets the pin and supplies the packet holds both keys named in it.
        self.hkey, self.hpub = pair()
        self.rkey, self.rpub = pair()
        self.cfg.update(witness=self.hpub, reviewer=self.rpub)
        forged = enc(dict(campaign=self.cfg, receipt=self.wire()))
        pin = sha(enc(self.cfg))
        with self.assertRaises(ValueError):
            self.deliver(forged, BATCH_HF_CAMPAIGN_SHA256=pin)
        self.trust()
        self.deliver(forged, BATCH_HF_CAMPAIGN_SHA256=pin)
        with self.assertRaises(ValueError):
            self.deliver(packet)

    def test_indexed_signers_come_from_main(self):
        owners = self.indexed()
        self.trust([], [])
        with mock.patch('time.time', return_value=self.now), self.assertRaises(ValueError):
            g['indexed_packet']('42', owners['42'][0])
        self.trust()
        with mock.patch('time.time', return_value=self.now+60):
            self.assertEqual(list(g['indexed_packet']('42', owners['42'][0])[-1]), ['42'])
            self.trust([dict(key=self.hpub, not_after=self.now+60)], None)
            with self.assertRaises(ValueError):
                g['indexed_packet']('42', owners['42'][0])

    def test_trusted_keys_parse_strictly(self):
        def fake():
            return b64(g['DER'] + os.urandom(32))
        def noncanon(text):
            # Same bytes, but the unused low bits of the last data character are set.
            abc = 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/'
            body = text.rstrip('=')
            last = abc[abc.index(body[-1]) | 1]
            out = body[:-1] + last + text[len(body):]
            self.assertNotEqual(out, text)
            self.assertEqual(base64.b64decode(out, validate=True), base64.b64decode(text, validate=True))
            return out
        W, R = dict(key=self.hpub), dict(key=self.rpub)
        good = dict(schema=g['KEYS_SCHEMA'], witness=[W], reviewer=[dict(R, not_after=2000000000)])
        roles = g['trusted_keys'](enc(good))
        self.assertEqual({k: list(v.values()) for k, v in roles.items()},
                         dict(witness=[None], reviewer=[2000000000]))
        self.assertEqual(g['trusted_keys'](json.dumps(dict(good, witness=[], reviewer=[]), indent=2).encode()),
                         dict(witness={}, reviewer={}))
        bads = [dict(good, extra=[]), dict(good, schema='lts/hf-trusted-keys/2'),
                {k: v for k, v in good.items() if k != 'reviewer'}, dict(good, witness=None),
                dict(good, witness=W), dict(good, witness=[self.hpub]), dict(good, witness=[W, W]),
                dict(good, witness=[W, dict(W, not_after=2000000000)]), dict(good, witness=[W, R]),
                dict(good, witness=[dict(W, name='x')]), dict(good, witness=[{}]),
                dict(good, witness=[dict(key=self.hpub[:-4])]), dict(good, witness=[dict(key=1)]),
                dict(good, witness=[dict(key=noncanon(self.hpub))]),
                dict(good, witness=[dict(key=b64(b'\0'*44))]), dict(good, witness=[dict(key=b64(b'\0'*32))]),
                dict(good, witness=[dict(key=b64(g['DER']+bytes(33)))]),
                dict(good, witness=[dict(key=fake()) for _ in range(17)])]
        for until in (None, True, 0, -1, '2000000000', 2000000000.0):
            bads.append(dict(good, witness=[dict(W, not_after=until)]))
        for bad in bads:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                g['trusted_keys'](enc(bad))
        for raw in (b'', b'null', b'[]', b'{}', enc(good)[:-1],
                    b'{"reviewer":[],"schema":"lts/hf-trusted-keys/1","witness":[],"witness":[]}'):
            with self.subTest(raw=raw), self.assertRaises(ValueError):
                g['trusted_keys'](raw)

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
                  'root/data/catalog.json','root/proofs/A.lean','root/tools/hf_campaign.json',
                  'root/tools/hf_trusted_keys.json'):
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

    def test_selected_imports_are_exact(self):
        path = 'statements/mo-486000.lean'
        file = self.repo / path
        file.parent.mkdir()
        source = b'import Mathlib.Data.ZMod.Defs\nimport Mathlib.Data.Nat.Prime.Defs\n'
        file.write_bytes(source)
        base = self.commit()
        lint = dict(prerequisite=path, imports='OMAStatements.S_mo_486000')
        def check():
            g['import_matches'](lint, {path:None}, self.repo, base, self.repo)
        # The right header with different bytes must not match the real pin.
        with self.assertRaises(ValueError):
            check()
        _, modules = g['_SELECTED'][path]
        with mock.patch.dict(g['_SELECTED'], {path:(sha(source), modules)}):
            check()
            file.write_bytes(source+b'\n')
            with self.assertRaises(ValueError):
                check()
        for bad in (b'import Mathlib\n', source+b'import Other\n', source.replace(b'Defs', b'Other')):
            file.write_bytes(bad)
            with mock.patch.dict(g['_SELECTED'], {path:(sha(bad), modules)}), self.assertRaises(ValueError):
                check()

    def test_worker_end_to_end(self):
        self.init()
        shutil.copyfile(GATE, self.root/'tools/hf_gate.py')
        shell = (TOOLS/'batch_check.sh').read_text()
        functions = []
        for name in ('land_audit_on','land_stopped','hf_audit_ready','hf_audit_accept','judged_commit', 'hf_route'):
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

    def test_committed_trusted_keys(self):
        # Keys are added only by a reviewed change to main. The file always parses.
        roles = g['trusted_keys']((TOOLS/'hf_trusted_keys.json').read_bytes())
        self.assertEqual(set(roles), {'witness', 'reviewer'})
        self.assertEqual(g['TRUSTED_KEYS'], TOOLS/'hf_trusted_keys.json')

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
