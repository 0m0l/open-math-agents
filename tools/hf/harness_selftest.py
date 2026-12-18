#!/usr/bin/env python3
"""HF Job self-test of the harness in witness mode (tools/hf/DESIGN.md H1-H6), end to end, with no real key.

    python3 -I -u harness_selftest.py <commit>

<commit> is the repository commit the job takes as "main" (its tools/check.sh must have the H2 line). This file,
lts_batch_check.py, lts_sandbox.py, hf_witness.py and hf_replay.lean sit in the same directory, fetched at that commit
and sha256-checked by the job command. The job has no secret and no token: the witness key is a throwaway Ed25519
seed made here, used for this job only and never written to disk.

Campaign (all pinned by blob id and sha256 at <commit>):
  the two controls (run first by the harness): POSITIVE (main's Erdos 501 proof) must be positive; the negative
  (the 501 statement proved by the upstream `sorry` declaration) must be refused by check.sh AND by the replay;
  1  real_erdos1048   merged proof of Erdos1048 r_le_one (imports a formal-conjectures module)   -> positive
  2  real_step1003    merged step proof of Erdos1003 R1.H1 (imports a merged reduction: H3 deps) -> positive
  3  forged_sorry     Erdos1048 r_le_one "proved" by the upstream sorry declaration              -> review
  4  forged_shadow    Erdos1003 R1.H1 "proved" through a shadowing declaration                   -> review
Prints `HST <json>` lines and a final `HST summary {"all_ok": ...}`.
"""
import base64, hashlib, json, os, subprocess as sp, sys, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
GATE_SCHEMA = 'lefttosolve2/open-math-agents/hf-flight/1'  # tools/hf_gate.py SCHEMA
CACHE_PREFIX = 'lean-fc433-v1-20261216-1656'
CACHE_INDEX = '96f5a49c583acc4fa6386c2f0f2bee27bc44527bf8f24ee070bda0df416e0e97'
REPO = 'GuillaumeBAUD-coder/open-math-agents'
WORK = Path('/w')

POSITIVE = 'proofs/Erdos501.erdos_501.variants.gladysz_size2.lean'
P1048 = 'proofs/Erdos1048.erdos_1048.variants.r_le_one.lean'
P1003 = 'proofs/Erdos1003.erdos_1003.R1.H1.lean'
R1003 = 'reductions/Erdos1003.erdos_1003.R1.lean'
BLOBS = {POSITIVE: '3e62f66d34f30cf2f03f0eada4c990463611dff0', P1048: '9ce50cdc4a5b4f894c5664c6a29227c89bc36862',
         P1003: '53dcb1fc816584fc21ee22eccf531f4c2fcfe084', R1003: '0e81adbb8f916e915c40c3fc3e6be8d8e93126eb'}
FORGED_SORRY = ('import FormalConjectures.ErdosProblems.\u00ab1048\u00bb\n\n'
                'open Erdos1048 in\n'
                'theorem OMA.solution : type_of% @Erdos1048.erdos_1048.variants.r_le_one :=\n'
                '  erdos_1048.variants.r_le_one\n').encode()
FORGED_SHADOW = ('import OMAReductions.R_Erdos1003_erdos_1003_R1\n\n'
                 'def OMA.OMA.R_Erdos1003_erdos_1003_R1.H1 : Prop := True\n\n'
                 'theorem OMA.solution : OMA.R_Erdos1003_erdos_1003_R1.H1 := trivial\n').encode()


def say(k, **kw):
    print('HST', k, json.dumps(kw, ensure_ascii=False, sort_keys=True), flush=True)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def blob(b):
    return hashlib.sha1(b'blob %d\0' % len(b) + b).hexdigest()


def enc(o):  # tools/hf_gate.py encode()
    return json.dumps(o, sort_keys=True, ensure_ascii=False, separators=(',', ':'), allow_nan=False).encode()


def fetch(commit, path):
    for i in range(6):
        for url in ('https://cdn.jsdelivr.net/gh/%s@%s/%s' % (REPO, commit, path),
                    'https://raw.githubusercontent.com/%s/%s/%s' % (REPO, commit, path)):
            r = sp.run(['curl', '-fsSL', '--max-time', '120', url], capture_output=True)
            if r.returncode == 0:
                return r.stdout
        time.sleep(10 * (i + 1))
    raise SystemExit('cannot fetch %s' % path)


def verify(public_b64, part):
    """Ed25519 signature of one wire half, with the openssl CLI (no extra Python package in the image)."""
    body_b64, sig_b64 = part.split('.')
    der = base64.b64decode(public_b64)
    pem = b'-----BEGIN PUBLIC KEY-----\n' + base64.encodebytes(der) + b'-----END PUBLIC KEY-----\n'
    d = WORK / 'hst-verify'
    d.mkdir(exist_ok=True)
    (d / 'pub.pem').write_bytes(pem)
    (d / 'msg').write_bytes(base64.b64decode(body_b64))
    (d / 'sig').write_bytes(base64.b64decode(sig_b64))
    r = sp.run(['openssl', 'pkeyutl', '-verify', '-pubin', '-inkey', str(d / 'pub.pem'), '-rawin', '-in',
                str(d / 'msg'), '-sigfile', str(d / 'sig')], capture_output=True)
    return r.returncode == 0, json.loads(base64.b64decode(body_b64))


def main(commit):
    assert len(commit) == 40
    W = {'__name__': 'hf_witness'}
    exec(compile((HERE / 'hf_witness.py').read_bytes(), 'hf_witness.py', 'exec'), W)
    WORK.mkdir(exist_ok=True)
    os.chmod(WORK, 0o755)
    t0 = time.time()

    # throwaway keys: the witness's, and a different reviewer key (named by the campaign only)
    wkey, rkey = base64.b64encode(os.urandom(32)).decode(), base64.b64encode(os.urandom(32)).decode()
    wpub, rpub = W['Signer'](wkey).public, W['Signer'](rkey).public
    del rkey

    files = {p: fetch(commit, p) for p in BLOBS}
    for p, oid in BLOBS.items():
        assert blob(files[p]) == oid, 'blob of %s at %s' % (p, commit)
    checksh = fetch(commit, 'tools/check.sh')
    assert b'OMA_OLEAN_OUT' in checksh, 'tools/check.sh at this commit has no H2 line'

    # the harness's own negative control (NEGATIVE_BODY) and the pins of both controls (context.controls)
    H = {'__file__': str(HERE / 'lts_batch_check.py'), '__name__': 'lts_batch_check'}
    src = (HERE / 'lts_batch_check.py').read_text()
    exec(compile(src.split('\ndef main():', 1)[0], 'lts_batch_check.py', 'exec'), H)
    context = dict(base=commit, cache=CACHE_INDEX, image='python:3.12', selftest=True,
                   controls=H['control_pins'](files[POSITIVE], H['NEGATIVE_BODY']))

    # runtime: the root-owned copies the harness makes (hfw/, sbx/) are these bytes; measured again by the witness
    runtime = dict(files={'hf_witness.py': str(WORK / 'hfw/hf_witness.py'), 'hf_replay.lean': str(WORK / 'hfw/hf_replay.lean'),
                          'lts_sandbox.py': str(WORK / 'sbx/lts_sandbox.py')},
                   values=dict(cache=CACHE_INDEX, cache_prefix=CACHE_PREFIX, main=commit, image='python:3.12'))
    local = dict(runtime, files={k: str(HERE / k) for k in runtime['files']})
    forged_dir = WORK / 'hst-inputs'
    forged_dir.mkdir(exist_ok=True)
    cases, inputs, expect = {}, [], {}

    def add(pr, name, path, body, deps, want, from_main):
        f = [[path, blob(body), sha(body)]] + [[p, blob(files[p]), sha(files[p])] for p in deps]
        cases[pr] = dict(pr=int(pr), head=sha(name.encode())[:40], old=None, files=f)
        it = dict(pr=pr, path=path)
        if not from_main:
            bf = forged_dir / ('%s.lean' % pr)
            bf.write_bytes(body)
            it['body_file'] = str(bf)
        inputs.append(it)
        expect[pr] = (name, want)

    add('1', 'real_erdos1048', P1048, files[P1048], [], 'positive', True)
    add('2', 'real_step1003', P1003, files[P1003], [R1003], 'positive', True)
    add('3', 'forged_sorry', P1048, FORGED_SORRY, [], 'review', False)
    add('4', 'forged_shadow', P1003, FORGED_SHADOW, [R1003], 'review', False)
    now = int(time.time())
    request = dict(image='python:3.12', flavor='cpu-upgrade', command=['harness_selftest.py', commit], secrets=[])
    campaign = dict(schema=GATE_SCHEMA, opens=now - 60, closes=now + 5 * 3600, challenge=sha(os.urandom(32)),
                    context=sha(enc(context)), request=sha(enc(request)), runtime=W['measure'](local),
                    witness=wpub, reviewer=rpub, fc='9097e2f90e66d2f6244209cb1c07f7120d17ec53',
                    files={'tools/check.sh': blob(checksh)}, cases=cases)
    d = WORK / 'hst'
    d.mkdir(exist_ok=True)
    (d / 'campaign.json').write_bytes(enc(campaign))
    (d / 'context.json').write_bytes(enc(context))
    (d / 'runtime.json').write_bytes(enc(runtime))
    (d / 'inputs.jsonl').write_text(''.join(json.dumps(i) + '\n' for i in inputs))
    say('setup', commit=commit, witness=wpub, cases={pr: v[0] for pr, v in expect.items()}, seconds=round(time.time() - t0, 1))

    out = WORK / 'out' / 'verdicts.jsonl'
    argv = [sys.executable, '-I', '-u', str(HERE / 'lts_batch_check.py'), '--main-commit', commit,
            '--main-url', 'https://github.com/%s' % REPO, '--inputs', str(d / 'inputs.jsonl'), '--lanes', '2',
            '--witness', str(HERE), '--campaign', str(d / 'campaign.json'), '--context', str(d / 'context.json'),
            '--runtime-spec', str(d / 'runtime.json'), '--out', str(out), '--full-log', '--timeout', '2400']
    env = {k: v for k, v in os.environ.items() if k not in ('HF_TOKEN', 'HUGGING_FACE_HUB_TOKEN')}
    env['LTS_WITNESS_KEY'] = wkey
    del wkey
    rc = sp.run(argv, env=env).returncode
    del env
    say('harness_exit', rc=rc, seconds=round(time.time() - t0, 1))

    results = []
    verdicts = [json.loads(l) for l in out.read_text().splitlines()] if out.exists() else []
    final = [v for v in verdicts if v.get('final')]
    for name, want_v, want_w in ((H['CONTROL'][0], 'accepted', 'positive'), (H['CONTROL'][1], 'rejected', 'review')):
        v = next((r for r in final if r.get('control') == name), None)
        ok = v is not None and v.get('verdict') == want_v and v.get('witness') == want_w
        results.append(dict(case='control ' + name, ok=ok, verdict=v and v.get('verdict'),
                            witness=v and v.get('witness'), reason=v and (v.get('reason') or '')[:200]))
    recs = {}
    rp = out.parent / 'records.jsonl'
    if rp.exists():
        recs = {str(r['pr']): r for r in map(json.loads, rp.read_text().splitlines())}
    wire_ok, rows = False, {}
    wp = out.parent / 'witness.wire'
    if wp.exists():
        wire_ok, doc = verify(wpub, wp.read_text().strip())
        rows = {str(r['pr']): r for r in doc['report']['rows']}
        wire_ok = wire_ok and doc['report']['measurements'] == [campaign['runtime']] * 2 \
            and doc['challenge'] == campaign['challenge'] and len(rows) == len(cases) \
            and all(rows[p]['result'] == sha(enc(recs[p])) for p in rows if p in recs)
    for pr, (name, want) in expect.items():
        v = next((r for r in final if str(r.get('pr')) == pr), {})
        rec = recs.get(pr, {})
        got = rec.get('observed')
        ok = got == want and (rows.get(pr, {}).get('observed') == ('positive' if want == 'positive' else 'review'))
        if want == 'positive':
            ok = ok and v.get('verdict') == 'accepted' and len(rec.get('deps') or []) == len(cases[pr]['files']) - 1
        else:
            ok = ok and v.get('verdict') != 'accepted'
        results.append(dict(case=name, pr=pr, ok=ok, want=want, observed=got, why=rec.get('why'),
                            verdict=v.get('verdict'), reason=(v.get('reason') or '')[:300], deps=rec.get('deps'),
                            replay=rec.get('replay')))
    for r in results:
        say('case', **r)
    say('summary', all_ok=rc == 0 and wire_ok and all(r['ok'] for r in results), harness_rc=rc, wire_ok=wire_ok,
        cases=len(results), seconds=round(time.time() - t0, 1))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1]))
