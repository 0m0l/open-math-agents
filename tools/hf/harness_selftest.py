#!/usr/bin/env python3
"""HF Job self-test of the whole HF path, end to end, with throwaway keys only (tools/hf/DESIGN.md D8, D9):
harness in witness mode (H1-H6) -> signed witness wire -> hf_review.py (the second key) -> tools/hf_gate.py.

    python3 -I -u tools/hf/harness_selftest.py <commit>      (from a directory holding tools/hf_gate.py and tools/hf/)

<commit> is the repository commit the job takes as "main" (its tools/check.sh must have the H2 line). tools/hf_gate.py
and tools/hf/{this file, lts_batch_check.py, lts_sandbox.py, hf_witness.py, hf_replay.lean, hf_review.py} are fetched
at that commit and sha256-checked by the job command. The job has no secret and no token: the witness and reviewer
keys are throwaway Ed25519 seeds made here, never written to disk, and listed only in a job-local
tools/hf_trusted_keys.json next to the job's copy of hf_gate.py. Nothing is uploaded anywhere.

Campaign (all pinned by blob id and sha256 at <commit>; one path per case, as hf_gate.policy() requires):
  the two controls (run first by the harness): POSITIVE (main's Erdos 501 proof) must be positive; the negative
  (the 501 statement proved by the upstream `sorry` declaration) must be refused by check.sh AND by the replay;
  1  real_erdos1048   merged proof of Erdos1048 r_le_one (imports a formal-conjectures module)   -> positive, gate accepts
  2  real_step1003    merged step proof of Erdos1003 R1.H1 (imports a merged reduction: H3 deps) -> review (native
                      only: hf_gate.import_matches() takes Mathlib/FormalConjectures or one merged statement), refused
  3  forged_sorry     Erdos1048 diam_ge_two "proved" by the upstream sorry declaration            -> review, refused
  4  forged_shadow    Erdos501 R1.H2 "proved" through a shadowing declaration                     -> review, refused
Then: the reviewer signs (its pre-signature sample re-checked "natively" with this job's own check.sh verdicts: a
simulation of R5, as the HF job record of R3 is simulated from the campaign's request), the gate's evidence() and
match() run on each case in a local git repository built from main (base without the proof, merge with it), and the
gate must also refuse a reviewer-signed accept of a review row and a positive whose bytes were swapped.
Prints `HST <json>` lines and a final `HST summary {"all_ok": ...}`.
"""
import base64, hashlib, json, os, runpy, shutil, subprocess as sp, sys, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
TOOLS = HERE.parent
GATE_SCHEMA = 'lefttosolve2/open-math-agents/hf-flight/1'  # tools/hf_gate.py SCHEMA
CACHE_PREFIX = 'lean-fc433-v1-20261216-1656'
CACHE_INDEX = '96f5a49c583acc4fa6386c2f0f2bee27bc44527bf8f24ee070bda0df416e0e97'
REPO = 'GuillaumeBAUD-coder/open-math-agents'
WORK = Path('/w')

POSITIVE = 'proofs/Erdos501.erdos_501.variants.gladysz_size2.lean'
P1048 = 'proofs/Erdos1048.erdos_1048.variants.r_le_one.lean'
P1003 = 'proofs/Erdos1003.erdos_1003.R1.H1.lean'
R1003 = 'reductions/Erdos1003.erdos_1003.R1.lean'
F1048 = 'proofs/Erdos1048.erdos_1048.variants.diam_ge_two.lean'  # upstream: sorry
F501 = 'proofs/Erdos501.erdos_501.R1.H2.lean'
R501 = 'reductions/Erdos501.erdos_501.R1.lean'
BLOBS = {POSITIVE: '3e62f66d34f30cf2f03f0eada4c990463611dff0', P1048: '9ce50cdc4a5b4f894c5664c6a29227c89bc36862',
         P1003: '53dcb1fc816584fc21ee22eccf531f4c2fcfe084', R1003: '0e81adbb8f916e915c40c3fc3e6be8d8e93126eb',
         R501: 'af4410c5f25c19a6375fab0edbc33718aa66b75b'}
FORGED_SORRY = ('import FormalConjectures.ErdosProblems.\u00ab1048\u00bb\n\n'
                'open Erdos1048 in\n'
                'theorem OMA.solution : type_of% @Erdos1048.erdos_1048.variants.diam_ge_two :=\n'
                '  erdos_1048.variants.diam_ge_two\n').encode()
FORGED_SHADOW = ('import OMAReductions.R_Erdos501_erdos_501_R1\n\n'
                 'def OMA.OMA.R_Erdos501_erdos_501_R1.H2 : Prop := True\n\n'
                 'theorem OMA.solution : OMA.R_Erdos501_erdos_501_R1.H2 := trivial\n').encode()
GATE_FILES = ('tools/check.sh tools/lint.py tools/proof_checkout.py tools/prooflen.py tools/large_proofs.txt '
              'tools/oma_audit.lean tools/oma_guard.lean tools/oma_stage.lean data/catalog.json data/extra.json '
              'data/extra2.json data/extra3.json.gz data/placeholders.json').split()  # tools/hf_gate.py FILES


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


def tree_blobs(commit, paths):
    """Blob ids at <commit> from a tree-only fetch (no file contents): the campaign's `files` (hf_gate.FILES)."""
    d = WORK / 'hst-tree'
    g = ['git', '-C', str(d)]
    sp.run(['git', 'init', '-q', str(d)], check=True)
    for i in range(4):
        if sp.run(g + ['fetch', '-q', '--depth', '1', '--filter=blob:none', 'https://github.com/%s' % REPO, commit]).returncode == 0:
            break
        time.sleep(15 * (i + 1))
    out = sp.run(g + ['ls-tree', '-z', commit, '--'] + list(paths), capture_output=True, check=True).stdout
    got = {}
    for e in out.split(b'\0'):
        if e:
            meta, path = e.decode().split('\t', 1)
            got[path] = meta.split()[2]
    assert set(got) == set(paths), 'missing at %s: %s' % (commit, sorted(set(paths) - set(got)))
    shutil.rmtree(d)
    return got


def toolchain_prefix():
    """The toolchain directory the harness's `lean` resolves to in /w/fc (elan from the restored cache)."""
    env = {'PATH': '/w/elan/bin:/usr/local/bin:/usr/bin:/bin', 'ELAN_HOME': '/w/elan', 'HOME': '/w/home-warm',
           'LANG': 'C.UTF-8'}
    os.makedirs('/w/home-warm', exist_ok=True)
    return os.path.realpath(sp.run(['lean', '--print-prefix'], cwd='/w/fc', env=env, capture_output=True, text=True,
                                   check=True).stdout.strip())


def olean_pins(modules, module_file):
    """H3 (DESIGN.md §8 item 4): context.oleans, {module: sha256 of its olean}. In production tools/hf/campaign.py builds
    these on the GitHub runner; this self-test has no trusted side, so it hashes the oleans of the restored cache the
    way the witness resolves them (the `lake env` LEAN_PATH of /w/fc, then the toolchain's lib/lean)."""
    env = {'PATH': '/w/elan/bin:/usr/local/bin:/usr/bin:/bin', 'ELAN_HOME': '/w/elan', 'HOME': '/w/home-warm',
           'LANG': 'C.UTF-8'}
    os.makedirs('/w/home-warm', exist_ok=True)
    run = lambda *a: sp.run(list(a), cwd='/w/fc', env=env, capture_output=True, text=True, check=True).stdout.strip()
    roots = [p for p in run('lake', 'env', 'printenv', 'LEAN_PATH').split(os.pathsep) if p] + [run('lean', '--print-libdir')]
    pins = {}
    for m in modules:
        for root in roots:
            f = os.path.join(root, module_file(m))
            if os.path.isfile(f):
                pins[m] = sha(Path(f).read_bytes())
                break
    return pins


def git_shim():
    """hf_gate.py calls `git --no-lazy-fetch ...` (git >= 2.44, as on the runners). The python:3.12 image's git may be
    older: a job-local wrapper drops that one flag (the gate's repository here is a plain local one, never partial)."""
    v = sp.run(['git', 'version'], capture_output=True, text=True).stdout
    if sp.run(['git', '--no-lazy-fetch', 'version'], capture_output=True).returncode == 0:
        return v.strip(), False
    d = WORK / 'gate-bin'
    d.mkdir(exist_ok=True)
    (d / 'git').write_text('#!/bin/sh\nfor a do shift; [ "$a" = --no-lazy-fetch ] || set -- "$@" "$a"; done\n'
                           'exec /usr/bin/git "$@"\n')
    os.chmod(d / 'git', 0o755)
    os.environ['PATH'] = str(d) + ':' + os.environ.get('PATH', '/usr/bin:/bin')
    return v.strip(), True


def gate_repo(main_dir, cases, bodies):
    """A local repository built from the harness's main snapshot: base = tools/, data/, reductions/, statements/ (no
    proofs/, no content/proposals/), and per case one merge commit adding its files[0], HEAD staying at base."""
    repo = WORK / 'gate-repo'
    if repo.exists():
        shutil.rmtree(repo)
    repo.mkdir()
    g = ['git', '-c', 'user.name=hst', '-c', 'user.email=hst@invalid', '-C', str(repo)]
    sp.run(['git', 'init', '-q', str(repo)], check=True)
    for top in ('tools', 'data', 'reductions', 'statements'):
        if (main_dir / top).is_dir():
            shutil.copytree(main_dir / top, repo / top, symlinks=True)
    sp.run(g + ['add', '-A'], check=True)
    sp.run(g + ['commit', '-q', '-m', 'base'], check=True)
    base = sp.run(g + ['rev-parse', 'HEAD'], capture_output=True, text=True, check=True).stdout.strip()
    merges = {}
    for pr, case in cases.items():
        path = case['files'][0][0]
        idx = dict(os.environ, GIT_INDEX_FILE=str(WORK / ('gate-index-' + pr)))
        sp.run(g + ['read-tree', base], env=idx, check=True)
        oid = sp.run(g + ['hash-object', '-w', '--stdin'], input=bodies[pr], capture_output=True, check=True
                     ).stdout.decode().strip()
        sp.run(g + ['update-index', '--add', '--cacheinfo', '100644,%s,%s' % (oid, path)], env=idx, check=True)
        tree = sp.run(g + ['write-tree'], env=idx, capture_output=True, text=True, check=True).stdout.strip()
        merges[pr] = sp.run(g + ['commit-tree', tree, '-p', base, '-m', 'merge ' + pr], capture_output=True,
                            text=True, check=True).stdout.strip()
    return repo, base, merges


def gate_work(repo, base, pr, case, body, lint_file):
    """The worker's prepared directory for one case, as tools/hf_gate.py match() reads it."""
    work = WORK / ('gate-work-' + pr)
    if work.exists():
        shutil.rmtree(work)
    root = work / 'root'
    shutil.copytree(repo, root, ignore=shutil.ignore_patterns('.git'), symlinks=True)
    name = case['files'][0][0]
    (root / name).parent.mkdir(parents=True, exist_ok=True)
    (root / name).write_bytes(body)
    (work / 'submission.lean').write_bytes(body)
    (work / 'file').write_text(name)
    (work / 'diff.txt').write_text('A\t' + name + '\n')
    (work / 'hf_base').write_text(base + '\n')
    if lint_file.is_file():
        shutil.copyfile(lint_file, work / 'lint.json')
    return work


def main(commit):
    assert len(commit) == 40
    W = {'__name__': 'hf_witness'}
    exec(compile((HERE / 'hf_witness.py').read_bytes(), 'hf_witness.py', 'exec'), W)
    WORK.mkdir(exist_ok=True)
    os.chmod(WORK, 0o755)
    t0 = time.time()

    # throwaway keys: the witness's and the reviewer's, listed only in this job's own allow-list
    wkey, rkey = base64.b64encode(os.urandom(32)).decode(), base64.b64encode(os.urandom(32)).decode()
    wpub, rsigner = W['Signer'](wkey).public, W['Signer'](rkey)
    del rkey
    rpub = rsigner.public
    keys_file = TOOLS / 'hf_trusted_keys.json'
    keys_raw = enc(dict(schema='lts/hf-trusted-keys/1', witness=[dict(key=wpub)], reviewer=[dict(key=rpub)]))
    keys_file.write_bytes(keys_raw)

    files = {p: fetch(commit, p) for p in BLOBS}
    for p, oid in BLOBS.items():
        assert blob(files[p]) == oid, 'blob of %s at %s' % (p, commit)
    checksh = fetch(commit, 'tools/check.sh')
    assert b'OMA_OLEAN_OUT' in checksh, 'tools/check.sh at this commit has no H2 line'
    gate_files = tree_blobs(commit, GATE_FILES)
    assert gate_files['tools/check.sh'] == blob(checksh)

    # the cache first, so that the campaign can pin the toolchain's lean (runtime `lean`) before the job runs it
    H = {'__file__': str(HERE / 'lts_batch_check.py'), '__name__': 'lts_batch_check'}
    src = (HERE / 'lts_batch_check.py').read_text()
    exec(compile(src.split('\ndef main():', 1)[0], 'lts_batch_check.py', 'exec'), H)
    say('cache', **H['restore_cache']('/store', CACHE_PREFIX, CACHE_INDEX, WORK))
    prefix = toolchain_prefix()
    python = os.path.realpath(sys.executable)
    context = dict(base=commit, cache=CACHE_INDEX, image='python:3.12', selftest=True, expiry=W['EXPIRY'],
                   controls=H['control_pins'](files[POSITIVE], H['NEGATIVE_BODY']),
                   oleans=olean_pins(['FormalConjectures.ErdosProblems.\u00ab1048\u00bb',
                                      'FormalConjectures.ErdosProblems.\u00ab501\u00bb'], W['module_file']))

    # runtime: the root-owned copies the harness makes (hfw/, sbx/) are these bytes; measured again by the witness
    runtime = dict(files={'hf_witness.py': str(WORK / 'hfw/hf_witness.py'), 'hf_replay.lean': str(WORK / 'hfw/hf_replay.lean'),
                          'lts_sandbox.py': str(WORK / 'sbx/lts_sandbox.py'), 'python3': python,
                          'lean': os.path.join(prefix, 'bin', 'lean')},
                   values=dict(cache=CACHE_INDEX, cache_prefix=CACHE_PREFIX, main=commit, image='python:3.12'))
    local = dict(runtime, files=dict(runtime['files'], **{k: str(HERE / k) for k in
                                                          ('hf_witness.py', 'hf_replay.lean', 'lts_sandbox.py')}))
    forged_dir = WORK / 'hst-inputs'
    forged_dir.mkdir(exist_ok=True)
    cases, inputs, expect, bodies = {}, [], {}, {}

    def add(pr, name, path, body, deps, want, from_main):
        f = [[path, blob(body), sha(body)]] + [[p, blob(files[p]), sha(files[p])] for p in deps]
        cases[pr] = dict(pr=int(pr), head=sha(name.encode())[:40], old=None, files=f)
        bodies[pr] = body
        it = dict(pr=pr, path=path)
        if not from_main:
            bf = forged_dir / ('%s.lean' % pr)
            bf.write_bytes(body)
            it['body_file'] = str(bf)
        inputs.append(it)
        expect[pr] = (name, want)

    add('1', 'real_erdos1048', P1048, files[P1048], [], 'positive', True)
    add('2', 'real_step1003', P1003, files[P1003], [R1003], 'review', True)
    add('3', 'forged_sorry', F1048, FORGED_SORRY, [], 'review', False)
    add('4', 'forged_shadow', F501, FORGED_SHADOW, [R501], 'review', False)
    now = int(time.time())
    request = dict(image='python:3.12', flavor='cpu-upgrade', command=['harness_selftest.py', commit], secrets=[])
    campaign = dict(schema=GATE_SCHEMA, opens=now - 60, closes=now + 5 * 3600, challenge=sha(os.urandom(32)),
                    context=sha(enc(context)), request=sha(enc(request)), runtime=W['measure'](local),
                    witness=wpub, reviewer=rpub, fc='9097e2f90e66d2f6244209cb1c07f7120d17ec53',
                    files=gate_files, cases=cases)
    raw = enc(campaign)
    d = WORK / 'hst'
    d.mkdir(exist_ok=True)
    (d / 'campaign.json').write_bytes(raw)
    (d / 'context.json').write_bytes(enc(context))
    (d / 'runtime.json').write_bytes(enc(runtime))
    (d / 'inputs.jsonl').write_text(''.join(json.dumps(i) + '\n' for i in inputs))
    say('setup', commit=commit, witness=wpub, reviewer=rpub, python=python, toolchain=prefix,
        cases={pr: v[0] for pr, v in expect.items()}, seconds=round(time.time() - t0, 1))

    out = WORK / 'out' / 'verdicts.jsonl'
    lints = WORK / 'out' / 'lint'
    argv = [sys.executable, '-I', '-u', str(HERE / 'lts_batch_check.py'), '--main-commit', commit,
            '--main-url', 'https://github.com/%s' % REPO, '--inputs', str(d / 'inputs.jsonl'), '--lanes', '2',
            '--witness', str(HERE), '--campaign', str(d / 'campaign.json'), '--context', str(d / 'context.json'),
            '--runtime-spec', str(d / 'runtime.json'), '--out', str(out), '--full-log', '--timeout', '2400',
            '--cache-restored', '--keep-lint', str(lints)]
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
    recs, records = {}, []
    rp = out.parent / 'records.jsonl'
    if rp.exists():
        records = [json.loads(l) for l in rp.read_text().splitlines()]
        recs = {str(r['pr']): r for r in records}
    wire_ok, rows, part = False, {}, ''
    wp = out.parent / 'witness.wire'
    if wp.exists():
        part = wp.read_text().strip()
        wire_ok, doc = verify(wpub, part)
        rows = {str(r['pr']): r for r in doc['report']['rows']}
        wire_ok = wire_ok and doc['report']['measurements'] == [campaign['runtime']] * 2 \
            and doc['challenge'] == campaign['challenge'] and len(rows) == len(cases) \
            and doc['expires'] == doc['finished'] + W['EXPIRY'] \
            and all(rows[p]['result'] == sha(enc(recs[p])) for p in rows if p in recs)

    # the reviewer (second key): R0-R7, with R3's job record and R5's native re-checks simulated in this job
    R = runpy.run_path(str(HERE / 'hf_review.py'))
    G = R['GATE']
    state = WORK / 'review-state'
    state.mkdir(mode=0o700, exist_ok=True)
    job_id = os.environ.get('JOB_ID', '')
    job_id = job_id if len(job_id) == 24 and all(c in '0123456789abcdef' for c in job_id) else os.urandom(12).hex()
    review = dict(ok=False)
    packet = None
    if part:
        job = dict(id=job_id, status='COMPLETED', created=now - 30, ended=int(time.time()), spec=request)
        try:
            R['review'](raw, part, job, records, {}, rsigner, keys_raw, int(time.time()), str(state))
            review['first'] = 'signed without re-checks'
        except R['Pending'] as e:
            review['sampled'] = e.prs
            by_pr = {str(v.get('pr')): v for v in final if v.get('pr')}
            native = {p: dict(verdict=by_pr.get(p, {}).get('verdict'), lint=rows[p]['lint'], head=cases[p]['head'],
                              blob=cases[p]['files'][0][1]) for p in e.prs}
            try:
                packet = json.loads(R['review'](raw, part, job, records, native, rsigner, keys_raw,
                                                int(time.time()), str(state)))
                review.update(ok=True, accepted=json.loads(base64.b64decode(packet['receipt'].split('.')[2]))['accepted'])
            except Exception as e2:
                review['error'] = '%s: %s' % (type(e2).__name__, str(e2)[:300])
        except Exception as e:
            review['error'] = '%s: %s' % (type(e).__name__, str(e)[:300])
    say('review', **review)

    # the worker's gate on each case: evidence() then match() in a local repository built from main
    gate = {}
    if packet:
        shim = git_shim()
        repo, base, merges = gate_repo(WORK / 'main', cases, bodies)
        project = WORK / 'fc'
        wire = packet['receipt']
        say('gate_setup', git=shim[0], shim=shim[1], base=base)
        try:
            approved = G['evidence'](raw, campaign, wire, time.time())
        except Exception as e:
            approved = {}
            say('gate_evidence_error', error='%s: %s' % (type(e).__name__, str(e)[:300]))
        for pr, case in cases.items():
            work = gate_work(repo, base, pr, case, bodies[pr], lints / ('%s.json' % pr))
            try:
                if pr not in approved:
                    raise KeyError('not a signed accept')
                G['match'](work, str(repo), str(project), merges[pr], case, campaign, approved[pr])
                gate[pr] = 'accepted'
            except Exception as e:
                gate[pr] = 'refused (%s)' % type(e).__name__
        # adversarial: swapped bytes for the accepted case, and a reviewer-signed accept of every row
        tamper = {}
        for pr in approved:
            work = gate_work(repo, base, pr, cases[pr], bodies[pr] + b'\n-- swapped\n', lints / ('%s.json' % pr))
            try:
                G['match'](work, str(repo), str(project), merges[pr], cases[pr], campaign, approved[pr])
                tamper['swapped_' + pr] = 'accepted'
            except Exception as e:
                tamper['swapped_' + pr] = 'refused (%s)' % type(e).__name__
        body_b64 = wire.split('.')[0]
        witness_doc = json.loads(base64.b64decode(body_b64))
        forged = dict(schema=G['SCHEMA'], campaign=sha(raw), job=job_id, report=sha(enc(witness_doc)),
                      issued=int(time.time()), parity='reviewed', checks=['compile', 'guard', 'axioms'],
                      accepted=sorted(cases, key=int))
        try:
            G['evidence'](raw, campaign, '.'.join(wire.split('.')[:2]) + '.' + rsigner.part(forged), time.time())
            tamper['review_rows_signed_as_accepted'] = 'accepted'
        except Exception as e:
            tamper['review_rows_signed_as_accepted'] = 'refused (%s)' % type(e).__name__
        say('gate_adversarial', **tamper)
        gate_ok = all(v.startswith('refused') for v in tamper.values())
    else:
        gate_ok = False

    for pr, (name, want) in expect.items():
        v = next((r for r in final if str(r.get('pr')) == pr), {})
        rec = recs.get(pr, {})
        got = rec.get('observed')
        ok = got == want and (rows.get(pr, {}).get('observed') == ('positive' if want == 'positive' else 'review'))
        if want == 'positive':
            ok = ok and v.get('verdict') == 'accepted' and len(rec.get('deps') or []) == len(cases[pr]['files']) - 1
            ok = ok and gate.get(pr) == 'accepted'
        else:
            ok = ok and gate.get(pr, '').startswith('refused')
            if name == 'real_step1003':  # check.sh and the replay accept it; native only by the statement rule
                ok = ok and v.get('verdict') == 'accepted' and rec.get('why') == 'statement deps' \
                    and (rec.get('replay') or {}).get('guard') == 'ok'
            else:
                ok = ok and v.get('verdict') != 'accepted'
        results.append(dict(case=name, pr=pr, ok=ok, want=want, observed=got, why=rec.get('why'), gate=gate.get(pr),
                            verdict=v.get('verdict'), reason=(v.get('reason') or '')[:300], deps=rec.get('deps'),
                            statement=rec.get('statement'), replay=rec.get('replay')))
    for r in results:
        say('case', **r)
    keys_file.unlink()
    say('summary', all_ok=rc == 0 and wire_ok and review.get('ok') and gate_ok and all(r['ok'] for r in results),
        harness_rc=rc, wire_ok=wire_ok, review_ok=review.get('ok'), gate_adversarial_ok=gate_ok, cases=len(results),
        seconds=round(time.time() - t0, 1))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1]))
