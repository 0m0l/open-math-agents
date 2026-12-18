#!/usr/bin/env python3
"""HF campaign: the trusted (GitHub) side that builds, launches and collects one witness job (tools/hf/DESIGN.md §13).

Inert until .github/workflows/hf-campaign.yml runs it: that workflow runs only on main of lefttosolve2/open-math-agents,
with the repository variable BATCH_HF_MODE == 'reuse' and keys listed in tools/hf_trusted_keys.json. Every subcommand
fails closed (exit != 0, nothing written outside --out).

  campaign.py list     --repo O/N --scan N --out prs.json                       (GH_TOKEN: pull requests, read only)
      the oldest open pull requests (GraphQL): number, head, draft, title, changed files
  campaign.py build    --main DIR --fc DIR --prs prs.json --image REF --python-path P --python-sha256 H --out DIR
                       [--max-cases 24] [--witness-key B64] [--reviewer-key B64]   (no token, no secret)
      selects the pending cases hf_gate.match() can accept (one new proofs/ file, no `old`, no value problem
      (skipAxiomsOf), no step, no proposal, the problem's own statement module), builds every statement olean they
      import from main (H3, §8 item 4) and pins its sha256 in the context, pins the whole runtime (the toolchain's lean,
      python3 of the image, check.sh, lts_sandbox.py, hf_replay.lean, hf_witness.py, the harness, this file, the
      toolchain id, Mathlib rev, cache) and writes campaign.json (canonical; its sha256 is the pin), bundle.json (what
      the job reads: campaign, context, runtime spec, the case bodies) and launch.json (the HF job spec).
  campaign.py stage    --dir DIR                                                 (GH_TOKEN: contents write)
      checks bundle.json as the job will, then writes it as jobs/<ticket>.json on hf-receipts; prints the commit
  campaign.py push     --src DIR --dest PREFIX [--branch hf-receipts]            (GH_TOKEN: contents write)
      write-once files on the hf-receipts branch (never main); prints the commit
  campaign.py launch   --dir DIR --out DIR                                       (HF_TOKEN, LTS_WITNESS_KEY)
      re-checks the campaign (hf_gate.policy) and the job spec hash (campaign.request), checks that the secret is the
      campaign's witness key, starts the HF job (image by digest, the key only as an HF job secret, no env), waits
  campaign.py collect  --dir DIR --job ID --out DIR                              (HF_TOKEN, read only; no key)
      after the job: witness.wire and records.jsonl from the job's log (framed, sha256-checked), the witness
      signature, request, challenge and every row's record checked; writes campaign.json, context.json, witness.wire,
      records.jsonl, job_id, job.json (the HF job record, R3) and hold.txt (the hf-witness artifact)
  campaign.py job REPO COMMIT HASHES TICKET   (inside the HF job only: exec'd by the bootstrap command of launch.json)
      pops LTS_WITNESS_KEY, fetches jobs/<TICKET>.json from hf-receipts and accepts it only if its campaign pins this
      very command (campaign.request) and COMMIT as context.base, restores the cache, runs lts_batch_check.py --witness with the key
      in its environment only, and after the harness exits prints witness.wire and records.jsonl as framed lines.
      The job holds no token: nothing is uploaded from it; the workflow's collect step reads the log.
"""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import secrets as _secrets
import shutil
import subprocess as sp
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
GATE_SCHEMA = 'lefttosolve2/open-math-agents/hf-flight/1'  # tools/hf_gate.py SCHEMA
BUNDLE_SCHEMA = 'lts/hf-campaign-bundle/1'
REPO = 'lefttosolve2/open-math-agents'
RECEIPTS_BRANCH = 'hf-receipts'
NAMESPACE = 'Left-To-Solve'
BUCKET = 'Left-To-Solve/lean-audit-staging'
FLAVOR = 'cpu-upgrade'
SECRET = 'LTS_WITNESS_KEY'
TOKENS = ('HF_TOKEN', 'GH_TOKEN', 'GITHUB_TOKEN', 'HUGGING_FACE_HUB_TOKEN')
CACHE_PREFIX = 'lean-fc433-v1-20261216-1656'  # tools/hf/lts_batch_check.py defaults
CACHE_INDEX = '96f5a49c583acc4fa6386c2f0f2bee27bc44527bf8f24ee070bda0df416e0e97'
# cost cap: one cpu-upgrade job, at most MAX_CASES cases (hf_gate.policy() allows 48), a hard HF timeout
MAX_CASES, POLICY_CASES = 24, 48
JOB_TIMEOUT = 4 * 3600
CHECK_TIMEOUT = 2400          # per file (production: 3400; the self-tests used 2400)
WINDOW = 21600                # campaign.closes - opens: hf_gate.policy() allows at most 6 h
EXPIRY = 3600                 # context.expiry: the reviewer's window after the witness finished (hf_witness.EXPIRY)
BODY_LIMIT = 1 << 20          # hf_gate.read() limit for submission.lean
BUNDLE_LIMIT = 16 << 20
WIRE_LIMIT, RECORDS_LIMIT = 48000, 8 << 20
WORK, BOOT = '/w', '/w/boot'
CODE = ('tools/hf/campaign.py', 'tools/hf/lts_batch_check.py', 'tools/hf/lts_sandbox.py', 'tools/hf/hf_witness.py',
        'tools/hf/hf_replay.lean')
POSITIVE = 'proofs/Erdos501.erdos_501.variants.gladysz_size2.lean'  # tools/hf_gate.py CONTROL[0]
FC_MODULE = re.compile(r'FormalConjectures(?:\.(?:[A-Za-z0-9_]+|«[A-Za-z0-9_]+»))+')  # hf_gate.import_matches()
PROOF = re.compile(r"proofs/([A-Za-z0-9_.'-]{1,204})\.lean")
STEP = re.compile(r'.+\.R[0-9]{1,2}\.H[1-4]')  # tools/proof_checkout.py: a step imports a merged reduction


class CampaignError(Exception):
    pass


def require(ok, why='campaign check failed'):
    if not ok:
        raise CampaignError(why)


def encode(obj):  # byte-identical to tools/hf_gate.py encode()
    return json.dumps(obj, sort_keys=True, ensure_ascii=False, separators=(',', ':'), allow_nan=False).encode()


def _unique(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), 'duplicate JSON key')
    return obj


def decode(raw):
    return json.loads(raw, object_pairs_hook=_unique)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b'blob %d\0' % len(raw) + raw).hexdigest()


def hx(v, width=64):
    require(type(v) is str and len(v) == width and re.fullmatch('[a-f0-9]+', v) is not None, 'bad hex')
    return v


def file_sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def gate():
    """tools/hf_gate.py (runner side only: the job does not fetch it)."""
    return runpy.run_path(str(HERE.parent / 'hf_gate.py'))


def witness_module():
    return runpy.run_path(str(HERE / 'hf_witness.py'))


def harness():
    """lts_batch_check.py up to main(): its constants and helpers, without running anything (as harness_selftest.py)."""
    src = (HERE / 'lts_batch_check.py').read_text()
    H = {'__file__': str(HERE / 'lts_batch_check.py'), '__name__': 'lts_batch_check'}
    exec(compile(src.split('\ndef main():', 1)[0], 'lts_batch_check.py', 'exec'), H)
    return H


# ---------------------------------------------------------------- the job spec (campaign.request, DESIGN.md R3)

# The job's whole command: fetch the pinned code files at the pinned commit (jsDelivr, then GitHub raw), check each
# sha256, then run this file's `job`. The only campaign-dependent argument is a random ticket (where the bundle is),
# so the campaign can pin the command's hash (R3) and the HF job needs no environment variable.
BOOT_SCRIPT = r'''import hashlib,json,os,sys,time,urllib.request as u
repo,commit,want,ticket=sys.argv[1],sys.argv[2],json.loads(sys.argv[3]),sys.argv[4]
for p,h in sorted(want.items()):
    assert p.startswith('tools/hf/') and '..' not in p and len(h)==64
    data=None
    for i in range(20):
        for url in ('https://cdn.jsdelivr.net/gh/%s@%s/%s'%(repo,commit,p),'https://raw.githubusercontent.com/%s/%s/%s'%(repo,commit,p)):
            try:
                b=u.urlopen(url,timeout=60).read()
            except Exception:
                continue
            if hashlib.sha256(b).hexdigest()==h:
                data=b
                break
        if data is not None:
            break
        time.sleep(min(60,5*(i+1)))
    if data is None:
        sys.exit('cannot fetch %s at %s'%(p,commit))
    f=os.path.join('/w/boot',p)
    os.makedirs(os.path.dirname(f),exist_ok=True)
    with open(f,'wb') as o:
        o.write(data)
    os.chmod(f,0o444)
os.execv(sys.executable,[sys.executable,'-I','-u','/w/boot/tools/hf/campaign.py','job',repo,commit,sys.argv[3],ticket])
'''


TICKET = re.compile(r'[0-9a-f]{32}')


def job_command(commit, code_hashes, ticket, repo=REPO):
    hx(commit, 40)
    require(set(code_hashes) == set(CODE) and all(len(hx(h)) == 64 for h in code_hashes.values()), 'code hashes')
    require(type(ticket) is str and TICKET.fullmatch(ticket) is not None, 'bad ticket')
    return ['python3', '-I', '-u', '-c', BOOT_SCRIPT, repo, commit, encode(code_hashes).decode(), ticket]


def request_spec(image, command):
    """The normalized HF job spec the reviewer compares with the HF API record (R3): image, command, flavor, and the
    secret names only. campaign.request = sha256(encode(this))."""
    require(re.fullmatch(r'[^\s@]+@sha256:[0-9a-f]{64}', image or '') is not None, 'the image is not pinned by digest')
    return dict(image=image, command=list(command), flavor=FLAVOR, secrets=sorted([SECRET]))


def job_record_spec(info):
    """The same normalization from an HF JobInfo (or its dict), for job.json."""
    get = (lambda k: info.get(k)) if isinstance(info, dict) else (lambda k: getattr(info, k, None))
    secrets = get('secrets') or {}
    names = sorted(secrets) if isinstance(secrets, (dict, list)) else []
    command = list(get('command') or []) + list(get('arguments') or [])  # the reviewer hashes command + arguments
    return dict(image=get('docker_image'), command=command, flavor=get('flavor'), secrets=names)


# ---------------------------------------------------------------- runtime (campaign.runtime = hf_witness.measure())

def runtime_spec(python_path, lean_path, values):
    """The paths the witness measures inside the job (DESIGN.md H6): the root-owned copies the harness makes (hfw/,
    sbx/), the bootstrap's code, main's check.sh, the image's python3 and the toolchain's own lean."""
    require(os.path.isabs(python_path) and os.path.isabs(lean_path), 'runtime paths must be absolute')
    files = {'hf_witness.py': WORK + '/hfw/hf_witness.py', 'hf_replay.lean': WORK + '/hfw/hf_replay.lean',
             'lts_sandbox.py': WORK + '/sbx/lts_sandbox.py', 'lts_batch_check.py': BOOT + '/tools/hf/lts_batch_check.py',
             'campaign.py': BOOT + '/tools/hf/campaign.py', 'check.sh': WORK + '/main/tools/check.sh',
             'python3': python_path, 'lean': lean_path}
    require(type(values) is dict and all(type(v) is str for v in values.values()), 'runtime values')
    return dict(files=files, values=dict(values))


def runtime_digest(spec, digests):
    """hf_witness.measure(spec) computed from known sha256 values instead of the files (which live in the job)."""
    require(set(digests) == set(spec['files']), 'runtime digests do not match the spec')
    return sha(encode({'files': {k: hx(digests[k]) for k in sorted(spec['files'])}, 'values': spec['values']}))


# ---------------------------------------------------------------- main, read through git (tree-only is enough)

class GitTree:
    """One commit of a repository: existence and blob ids from the tree, bytes on demand (a blob-less partial clone
    fetches them lazily)."""

    def __init__(self, repo, commit='HEAD'):
        self.repo = str(repo)
        self._names = {}
        self.commit = self.git('rev-parse', '--verify', commit + '^{commit}').decode().strip()
        hx(self.commit, 40)

    def git(self, *args, check=True):
        r = sp.run(['git', '-C', self.repo, *args], capture_output=True, timeout=600)
        if check and r.returncode != 0:
            raise CampaignError('git %s: %s' % (args[0], r.stderr.decode(errors='replace')[-300:]))
        return r.stdout if check else r

    def oid(self, path):
        r = self.git('ls-tree', '-z', self.commit, '--', path, check=False)
        out = r.stdout.decode()
        if r.returncode or not out:
            return None
        meta, name = out.rstrip('\0').split('\t', 1)
        mode, kind, oid = meta.split()
        return oid if kind == 'blob' and mode == '100644' and name == path else None

    def has(self, path):
        return bool(self.git('ls-tree', '-z', '--name-only', self.commit, '--', path, check=False).stdout)

    def read(self, path):
        oid = self.oid(path)
        require(oid is not None, 'not a file on main: %s' % path)
        data = self.git('cat-file', 'blob', oid)
        require(blob(data) == oid, 'blob id mismatch: %s' % path)
        return data

    def names(self, directory):
        if directory not in self._names:
            out = self.git('ls-tree', '-z', '--name-only', self.commit, '--', directory + '/').decode()
            self._names[directory] = [p for p in out.split('\0') if p]
        return self._names[directory]


class Heads:
    """Pull request heads, fetched by commit id into a blob-less scratch repository (GitHub serves any commit
    reachable from refs/pull/*/head). Only bytes: nothing is checked out or run."""

    def __init__(self, directory, url):
        self.d = str(directory)
        os.makedirs(self.d, exist_ok=True)
        g = ['git', '-C', self.d]
        sp.run(['git', 'init', '-q', self.d], check=True)
        for k, v in (('remote.origin.url', url), ('core.repositoryformatversion', '1'),
                     ('extensions.partialClone', 'origin'), ('remote.origin.promisor', 'true'),
                     ('remote.origin.partialclonefilter', 'blob:none')):
            sp.run(g + ['config', k, v], check=True)

    def fetch(self, heads):
        heads = [hx(h, 40) for h in heads]
        for attempt in range(4):
            r = sp.run(['git', '-C', self.d, 'fetch', '-q', '--depth', '1', '--filter=blob:none', 'origin', *heads],
                       capture_output=True, timeout=900)
            if r.returncode == 0:
                return True
            time.sleep(10 * (attempt + 1))
        return False

    def read(self, head, path, limit=BODY_LIMIT):
        r = sp.run(['git', '-C', self.d, 'ls-tree', '-z', head, '--', path], capture_output=True, timeout=120)
        out = r.stdout.decode(errors='replace')
        if r.returncode or not out:
            return None
        meta, name = out.rstrip('\0').split('\t', 1)
        mode, kind, oid = meta.split()
        if kind != 'blob' or mode != '100644' or name != path:
            return None
        size = sp.run(['git', '-C', self.d, 'cat-file', '-s', oid], capture_output=True, timeout=300)
        if size.returncode or int(size.stdout or 0) > limit:
            return None
        data = sp.run(['git', '-C', self.d, 'cat-file', 'blob', oid], capture_output=True, timeout=300).stdout
        return data if blob(data) == oid else None


# ---------------------------------------------------------------- which pull requests (what hf_gate.match() accepts)

PR_QUERY = '''query($owner: String!, $name: String!, $cursor: String) {
  repository(owner: $owner, name: $name) {
    pullRequests(states: OPEN, first: 100, after: $cursor, orderBy: {field: CREATED_AT, direction: ASC}) {
      pageInfo { hasNextPage endCursor }
      nodes { number headRefOid isDraft title changedFiles files(first: 2) { nodes { path changeType } } }
    }
  }
}'''


def list_prs(repo, scan, gh='gh'):
    owner, name = repo.split('/')
    rows, cursor = [], None
    while len(rows) < scan:
        args = [gh, 'api', 'graphql', '-f', 'query=' + PR_QUERY, '-F', 'owner=' + owner, '-F', 'name=' + name]
        if cursor:
            args += ['-f', 'cursor=' + cursor]
        for attempt in range(4):
            r = sp.run(args, capture_output=True, timeout=120)
            if r.returncode == 0:
                break
            time.sleep(15 * (attempt + 1))
        else:
            raise CampaignError('GitHub GraphQL: %s' % r.stderr.decode(errors='replace')[-300:])
        page = json.loads(r.stdout)['data']['repository']['pullRequests']
        for n in page['nodes']:
            rows.append(dict(number=n['number'], head=n['headRefOid'], draft=n['isDraft'], title=n['title'] or '',
                             changed=n['changedFiles'],
                             files=[[f['path'], f['changeType']] for f in (n['files'] or {}).get('nodes') or []]))
        if not page['pageInfo']['hasNextPage']:
            break
        cursor = page['pageInfo']['endCursor']
    return rows[:scan]


def first_import(body):
    """The module of the file's first import (lint.py: the target's module), or None. Data only: nothing is run."""
    try:
        text = body.decode('utf-8')
    except UnicodeDecodeError:
        return None
    for line in text.splitlines():
        s = line.strip()
        if not s or s.startswith('--'):
            continue
        m = re.fullmatch(r'import\s+(\S+)', s)
        return m.group(1) if m else None
    return None


def statement_module(path):  # tools/hf_gate.py import_matches() module_name()
    return 'OMAStatements.S_' + re.sub('[^A-Za-z0-9]', '_', path[len('statements/'):-len('.lean')])


def statement_ok(main, path, selected):
    """hf_gate.import_matches() for a merged statement: a lowercase name, the only statements/ file of its module,
    and the exact Mathlib header (or one of the pinned selected-import statements)."""
    if not re.fullmatch(r'statements/[a-z0-9-]+\.lean', path):
        return False
    module = statement_module(path)
    if [p for p in main.names('statements') if p.endswith('.lean') and statement_module(p) == module] != [path]:
        return False
    payload = main.read(path)
    if path in selected:
        digest, modules = selected[path]
        if sha(payload) != digest:
            return False
        header = ''.join('import Mathlib.' + m + '\n' for m in modules)
    else:
        header = 'import Mathlib\n'
    try:
        source = payload.decode()
    except UnicodeDecodeError:
        return False
    return source.startswith(header) and not re.search(r'\bimport\b', source[len(header):])


def fc_module_file(fc, module):
    parts = [p[1:-1] if p.startswith('«') else p for p in module.split('.')]
    return Path(fc, *parts).with_suffix('.lean')


def select_cases(rows, main, heads, fc, placeholders, selected, max_cases):
    """The oldest pending pull requests that hf_gate.match() could accept, at most max_cases:
    one file changed, added, under proofs/, not on main (no `old`), not a step (merged reduction), not a value problem
    (skipAxiomsOf: data/placeholders.json), no content/proposals/ prerequisite, and the file's first import is its
    problem's statement module (a formal-conjectures module, or the one merged statements/<id>.lean).
    Returns (cases, bodies, modules, skipped): cases as campaign.cases, modules {pr: module}."""
    cases, bodies, modules, skipped = {}, {}, {}, {}
    seen = set()

    def skip(why):
        skipped[why] = skipped.get(why, 0) + 1

    pending = []
    for row in rows:
        n, head, path = row.get('number'), row.get('head'), None
        if type(n) is not int or n <= 0 or type(head) is not str or not re.fullmatch('[a-f0-9]{40}', head):
            skip('malformed')
            continue
        if row.get('draft') or str(row.get('title', '')).startswith(('[infra]', '[batch]')):
            skip('draft or infra')
            continue
        files = row.get('files') or []
        if row.get('changed') != 1 or len(files) != 1 or files[0][1] != 'ADDED':
            skip('not one added file')
            continue
        path = files[0][0]
        m = PROOF.fullmatch(path) if type(path) is str else None
        if not m:
            skip('not proofs/')
            continue
        stem = m.group(1)
        if STEP.fullmatch(stem):
            skip('step (merged reduction)')
            continue
        if stem in placeholders:
            skip('value problem')
            continue
        if main.has(path):
            skip('replacement (old)')
            continue
        if main.has('content/proposals/%s.json' % stem):
            skip('proposal')
            continue
        if path in seen or head in seen:
            skip('duplicate')
            continue
        pending.append((n, head, path, stem))
    i = 0
    while i < len(pending) and len(cases) < max_cases:
        batch = pending[i:i + 50]
        i += 50
        if not heads.fetch([h for _, h, _, _ in batch]):
            skip('head fetch failed')
            continue
        for n, head, path, stem in batch:
            if len(cases) >= max_cases:
                break
            if path in seen or head in seen:
                skip('duplicate')
                continue
            data = heads.read(head, path)
            if data is None:
                skip('unreadable body')
                continue
            if sha(data) in seen:
                skip('duplicate')
                continue
            module = first_import(data)
            statement = 'statements/%s.lean' % stem
            files = [[path, blob(data), sha(data)]]
            if main.has(statement):
                if module != statement_module(statement) or not statement_ok(main, statement, selected):
                    skip('statement import')
                    continue
                src = main.read(statement)
                files.append([statement, blob(src), sha(src)])
            elif not (type(module) is str and FC_MODULE.fullmatch(module) and fc_module_file(fc, module).is_file()):
                skip('statement import')
                continue
            seen.update([path, head, sha(data)])
            cases[str(n)] = dict(pr=n, head=head, old=None, files=files)
            bodies[str(n)] = data
            modules[str(n)] = module
    return cases, bodies, modules, skipped


# ---------------------------------------------------------------- H3: the statement oleans, built from main here

def lean_env(elan, home):
    return {'PATH': '%s/bin:/usr/local/bin:/usr/bin:/bin' % elan, 'ELAN_HOME': str(elan), 'HOME': str(home),
            'LANG': 'C.UTF-8', 'TMPDIR': str(home)}


def toolchain(fc, env):
    """(the toolchain directory `lean` resolves to in fc, the elan toolchain id of fc/lean-toolchain)."""
    prefix = sp.run(['lean', '--print-prefix'], cwd=fc, env=env, capture_output=True, text=True, check=True,
                    timeout=300).stdout.strip()
    return os.path.realpath(prefix), Path(fc, 'lean-toolchain').read_text().strip()


def build_pins(fc, main_dir, modules, env, configure_lakefile, module_file, timeout=1800):
    """DESIGN.md H3 on the trusted side: build every statement module the cases import, from main and the pinned
    formal-conjectures only, exactly as the job's deps phase does (tools/hf/lts_batch_check.py deps_phase: the
    merged libraries configured as check.sh does, tools/oma_stage.lean stages the merged statement, `lake build`),
    then hash the olean Lean resolves for it (the `lake env` search path, then the toolchain's lib/lean).
    No pull request file is read here. Returns ({module: sha256}, {module: why})."""
    fc = Path(fc)
    pins, failed = {}, {}
    merged = sorted(m for m in modules if m.startswith(('OMAStatements.', 'OMAReductions.')))
    if merged:
        lakefile = fc / 'lakefile.toml'
        for d, lib in (('reductions', 'OMAReductions'), ('statements', 'OMAStatements')):
            if Path(main_dir, d).is_dir():
                lakefile.write_text(configure_lakefile(lakefile.read_text(encoding='utf-8'), lib), encoding='utf-8')
                (fc / lib).mkdir(exist_ok=True)
        for m in merged:
            r = sp.run(['lean', '--run', str(Path(main_dir, 'tools/oma_stage.lean')), str(main_dir), m], cwd=fc,
                       env=dict(env, OMA_MAIN=str(main_dir)), capture_output=True, timeout=300)
            if r.returncode:
                failed[m] = 'stage: ' + r.stderr.decode(errors='replace')[-300:]
    for m in sorted(set(modules)):
        if m in failed:
            continue
        r = sp.run(['lake', 'build', m], cwd=fc, env=env, capture_output=True, timeout=timeout)
        if r.returncode:
            failed[m] = 'build: ' + (r.stdout + r.stderr).decode(errors='replace')[-300:]
    lean_path = sp.run(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=fc, env=env, capture_output=True, text=True,
                       check=True, timeout=300).stdout.strip()
    libdir = sp.run(['lean', '--print-libdir'], cwd=fc, env=env, capture_output=True, text=True, check=True,
                    timeout=300).stdout.strip()
    search = []
    for p in [x for x in lean_path.split(os.pathsep) if x] + [libdir]:
        r = os.path.realpath(p)
        if os.path.isdir(r) and r not in search:
            search.append(r)
    for m in sorted(set(modules)):
        if m in failed:
            continue
        rel = module_file(m)
        for root in search:
            p = os.path.join(root, rel)
            if os.path.lexists(p):
                if os.path.isfile(p) and not os.path.islink(p):
                    pins[m] = file_sha256(p)
                else:
                    failed[m] = 'not a regular file: ' + p
                break
        else:
            failed[m] = 'no olean'
    return pins, failed


# ---------------------------------------------------------------- the campaign

def pick_keys(keys_raw, trusted_keys, public_key, now, witness=None, reviewer=None):
    """The campaign's two keys: listed for their role in tools/hf_trusted_keys.json, valid for the whole window. Given
    explicitly, or the only listed key of the role."""
    roles = trusted_keys(keys_raw)
    out = {}
    for role, want in (('witness', witness), ('reviewer', reviewer)):
        live = {base64.b64encode(k).decode(): until for k, until in roles[role].items()
                if until is None or until > now + WINDOW}
        if want:
            public_key(want)
            require(want in live, '%s key is not listed (or expires within the window)' % role)
            out[role] = want
        else:
            require(len(live) == 1, 'no single listed %s key: name one' % role)
            out[role] = next(iter(live))
    require(out['witness'] != out['reviewer'], 'one key for both roles')
    return out['witness'], out['reviewer']


def make_campaign(*, cases, keys, request, context, runtime, fc_commit, files, now, challenge=None):
    cfg = dict(schema=GATE_SCHEMA, opens=int(now), closes=int(now) + WINDOW,
               challenge=challenge or _secrets.token_hex(32), witness=keys[0], reviewer=keys[1],
               request=sha(encode(request)), context=sha(encode(context)), runtime=runtime, fc=fc_commit,
               files=files, cases=cases)
    return encode(cfg)


def hold_of(cases):
    """BATCH_HF_HOLD for this campaign (hf_gate.delivery()): |pr@head|... in PR order."""
    return '|' + '|'.join(n + '@' + cases[n]['head'] for n in sorted(cases, key=int)) + '|'


def build(a):
    G, H, Wm = gate(), harness(), witness_module()
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    now = int(a.now or time.time())
    main = GitTree(a.main)
    require(b'OMA_OLEAN_OUT' in main.read('tools/check.sh'), "main's tools/check.sh has no H2 line (OMA_OLEAN_OUT)")
    keys = pick_keys(main.read('tools/hf_trusted_keys.json'), G['trusted_keys'], G['public_key'], now,
                     a.witness_key, a.reviewer_key)
    files = {p: main.oid(p) for p in sorted(G['FILES'])}
    require(all(files.values()), 'main lacks a checker file: %s' % sorted(p for p, o in files.items() if not o))
    catalog = json.loads(main.read('data/catalog.json'))
    fc_commit = hx(catalog['meta']['upstreamCommit'], 40)
    fc_head = sp.run(['git', '-C', a.fc, 'rev-parse', 'HEAD'], capture_output=True, text=True).stdout.strip()
    require(fc_head == fc_commit, 'formal-conjectures checkout %s, main pins %s' % (fc_head, fc_commit))
    placeholders = json.loads(main.read('data/placeholders.json'))
    rows = decode(Path(a.prs).read_bytes())
    require(type(rows) is list, 'prs.json')
    max_cases = max(1, min(int(a.max_cases), POLICY_CASES))
    heads = Heads(out / 'heads', 'https://github.com/' + a.repo)
    cases, bodies, modules, skipped = select_cases(rows, main, heads, a.fc, placeholders, G['_SELECTED'], max_cases)
    shutil.rmtree(out / 'heads', ignore_errors=True)
    home = out / 'lean-home'
    home.mkdir(exist_ok=True)
    env = lean_env(a.elan, home)
    prefix, toolchain_id = toolchain(a.fc, env)
    require(os.path.basename(os.path.dirname(prefix)) == 'toolchains', 'the toolchain is not an elan toolchain')
    pins, failed = build_pins(a.fc, a.main, set(modules.values()), env, H['configure_lakefile'], Wm['module_file']) \
        if cases else ({}, {})
    for pr in [p for p in cases if modules[p] not in pins]:
        skipped['statement olean not built'] = skipped.get('statement olean not built', 0) + 1
        del cases[pr], bodies[pr]
    summary = dict(cases=len(cases), skipped=skipped, failed=failed, scanned=len(rows))
    if not cases:
        (out / 'summary.json').write_text(json.dumps(summary, indent=1, sort_keys=True))
        print(json.dumps(summary, sort_keys=True))
        return 0
    lean_job = '%s/elan/toolchains/%s/bin/lean' % (WORK, os.path.basename(prefix))
    manifest = json.loads(Path(a.fc, 'lake-manifest.json').read_text())
    mathlib = next((p.get('rev') for p in manifest.get('packages', []) if p.get('name') == 'mathlib'), None)
    require(type(mathlib) is str, 'no Mathlib rev in the lake manifest')
    values = dict(image=a.image, main=main.commit, fc=fc_commit, toolchain=toolchain_id, mathlib=mathlib,
                  cache=a.cache_index, cache_prefix=a.cache_prefix, flavor=FLAVOR)
    spec = runtime_spec(a.python_path, lean_job, values)
    code = {p: sha(main.read(p)) for p in CODE}
    for p in CODE:  # the code this run is, is the code the job runs: main at the campaign's commit
        require(file_sha256(HERE.parent.parent / p) == code[p], '%s differs from main at %s' % (p, main.commit))
    digests = {'hf_witness.py': code['tools/hf/hf_witness.py'], 'hf_replay.lean': code['tools/hf/hf_replay.lean'],
               'lts_sandbox.py': code['tools/hf/lts_sandbox.py'], 'lts_batch_check.py': code['tools/hf/lts_batch_check.py'],
               'campaign.py': code['tools/hf/campaign.py'], 'check.sh': sha(main.read('tools/check.sh')),
               'python3': hx(a.python_sha256), 'lean': file_sha256(os.path.join(prefix, 'bin', 'lean'))}
    context = dict(base=main.commit, cache=a.cache_index, cache_prefix=a.cache_prefix, image=a.image, expiry=EXPIRY,
                   controls=H['control_pins'](main.read(POSITIVE), H['NEGATIVE_BODY']),
                   oleans={m: pins[m] for m in sorted(set(modules[p] for p in cases))})
    ticket = _secrets.token_hex(16)
    command = job_command(main.commit, code, ticket)
    request = request_spec(a.image, command)
    raw = make_campaign(cases=cases, keys=keys, request=request, context=context,
                        runtime=runtime_digest(spec, digests), fc_commit=fc_commit, files=files, now=now)
    G['policy'](raw, list(cases))  # the worker's own campaign rules
    pin = sha(raw)
    bundle = encode(dict(schema=BUNDLE_SCHEMA, campaign=decode(raw), context=context, runtime=spec,
                         bodies={p: base64.b64encode(bodies[p]).decode() for p in sorted(cases, key=int)}))
    require(len(bundle) <= BUNDLE_LIMIT, 'bundle too large: lower --max-cases')
    open_bundle(bundle, pin)  # what the job will accept
    launch = dict(pin=pin, ticket=ticket, image=a.image, command=command, flavor=FLAVOR, secrets=[SECRET], namespace=NAMESPACE,
                  timeout=JOB_TIMEOUT, bucket=BUCKET, hold=hold_of(cases))
    (out / 'campaign.json').write_bytes(raw)
    (out / 'bundle.json').write_bytes(bundle)
    (out / 'launch.json').write_text(json.dumps(launch, indent=1, sort_keys=True))
    summary.update(pin=pin, hold=launch['hold'], oleans=context['oleans'], runtime=decode(raw)['runtime'])
    (out / 'summary.json').write_text(json.dumps(summary, indent=1, sort_keys=True))
    print(json.dumps(summary, sort_keys=True))
    return 0


def open_bundle(raw, pin):
    """The job's (and stage's) check of bundle.json: the campaign hashes to the pin, the context and runtime spec are
    the ones the campaign pins, every body is its case's bytes. Returns (campaign raw, context, runtime spec, bodies)."""
    require(0 < len(raw) <= BUNDLE_LIMIT, 'bundle size')
    doc = decode(raw)
    require(type(doc) is dict and encode(doc) == raw and set(doc) == {'schema', 'campaign', 'context', 'runtime',
                                                                      'bodies'}, 'bundle shape')
    require(doc['schema'] == BUNDLE_SCHEMA, 'bundle schema')
    camp = encode(doc['campaign'])
    require(sha(camp) == hx(pin), 'the bundle is not this campaign')
    cfg = doc['campaign']
    require(sha(encode(doc['context'])) == cfg['context'], 'context differs from the campaign')
    ctx, spec = doc['context'], doc['runtime']
    require(type(ctx) is dict and type(ctx.get('oleans')) is dict and type(ctx.get('controls')) is dict, 'context')
    require(type(spec) is dict and set(spec) == {'files', 'values'}, 'runtime spec')
    bodies = doc['bodies']
    require(type(bodies) is dict and set(bodies) == set(cfg['cases']), 'bodies do not match the cases')
    out = {}
    for pr, b64 in bodies.items():
        data = base64.b64decode(b64, validate=True)
        _, oid, digest = cfg['cases'][pr]['files'][0]
        require(len(data) <= BODY_LIMIT and blob(data) == oid and sha(data) == digest, 'body of %s' % pr)
        out[pr] = data
    return camp, ctx, spec, out


# ---------------------------------------------------------------- hf-receipts (never main)

def push(src, dest, branch=RECEIPTS_BRANCH, url=None, message='hf campaign', env=None, attempts=4):
    """Write the files of `src` under `dest/` on `branch`, once: a path already there with the same bytes is kept, with
    other bytes is refused. The token (GH_TOKEN) goes in a git config environment variable, never in an argv.
    Returns the commit that holds them."""
    require(branch != 'main' and re.fullmatch(r'[a-z0-9][a-z0-9-]*', branch) is not None, 'branch')
    require(re.fullmatch(r"[A-Za-z0-9_.-]+(/[A-Za-z0-9_.-]+)*", dest) is not None and '..' not in dest, 'dest')
    files = {}
    for f in sorted(Path(src).iterdir()):
        require(f.is_file() and not f.is_symlink(), 'not a regular file: %s' % f)
        files[dest + '/' + f.name] = f.read_bytes()
    require(files, 'nothing to publish')
    url = url or 'https://github.com/' + os.environ.get('GITHUB_REPOSITORY', REPO)
    genv = dict(env if env is not None else os.environ, GIT_TERMINAL_PROMPT='0')
    token = genv.pop('GH_TOKEN', None)
    if token:
        auth = base64.b64encode(('x-access-token:' + token).encode()).decode()
        genv.update(GIT_CONFIG_COUNT='1', GIT_CONFIG_KEY_0='http.https://github.com/.extraheader',
                    GIT_CONFIG_VALUE_0='AUTHORIZATION: basic ' + auth)
    for attempt in range(attempts):
        with tempfile.TemporaryDirectory() as d:
            def git(*args, check=True):
                return sp.run(['git', '-C', d, '-c', 'user.name=github-actions[bot]', '-c',
                               'user.email=41898282+github-actions[bot]@users.noreply.github.com', *args],
                              env=genv, capture_output=True, timeout=300, check=check)
            git('init', '-q')
            rc = sp.run(['git', 'ls-remote', '--exit-code', '--heads', url, 'refs/heads/' + branch], env=genv,
                        capture_output=True, timeout=120).returncode
            if rc == 0:
                if git('fetch', '-q', '--depth', '1', url, branch, check=False).returncode:
                    time.sleep(5 * (attempt + 1))
                    continue
                git('checkout', '-q', '-B', 'r', 'FETCH_HEAD')
            elif rc == 2:
                git('checkout', '-q', '--orphan', 'r')
            else:
                time.sleep(5 * (attempt + 1))
                continue
            new = False
            for rel, data in files.items():
                p = Path(d, rel)
                if p.exists():
                    require(p.read_bytes() == data, 'already published with other bytes: %s' % rel)
                    continue
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_bytes(data)
                git('add', '--', rel)
                new = True
            if not new:
                return git('rev-parse', 'HEAD').stdout.decode().strip()
            git('commit', '-q', '-m', message)
            commit = git('rev-parse', 'HEAD').stdout.decode().strip()
            if git('push', '-q', url, 'HEAD:refs/heads/' + branch, check=False).returncode == 0:
                return commit
        time.sleep(5 * (attempt + 1))
    raise CampaignError('could not push to %s' % branch)


def stage(d, url=None, env=None):
    """Put bundle.json where the job reads it: jobs/<ticket>.json on hf-receipts (write-once), after the job's own
    check of it. Returns the commit."""
    launch = decode(Path(d, 'launch.json').read_bytes())
    pin, ticket = hx(launch['pin']), launch['ticket']
    require(type(ticket) is str and TICKET.fullmatch(ticket) is not None and launch['command'][-1] == ticket, 'ticket')
    raw = Path(d, 'bundle.json').read_bytes()
    open_bundle(raw, pin)
    require(Path(d, 'campaign.json').read_bytes() == encode(decode(raw)['campaign']), 'campaign.json')
    with tempfile.TemporaryDirectory() as t:
        Path(t, ticket + '.json').write_bytes(raw)
        return push(t, 'jobs', url=url, message='hf campaign %s: bundle' % pin, env=env)


# ---------------------------------------------------------------- launch and collect (GitHub runner)

def check_launch(d, witness_public):
    """Before any HF compute: the campaign passes hf_gate.policy(), the job spec is the one it pins (R3), and the
    secret the workflow holds is the campaign's witness key."""
    G = gate()
    raw = Path(d, 'campaign.json').read_bytes()
    cfg = G['policy'](raw, list(decode(raw)['cases']))
    launch = decode(Path(d, 'launch.json').read_bytes())
    require(launch['pin'] == sha(raw), 'launch.json is for another campaign')
    require(sha(encode(request_spec(launch['image'], launch['command']))) == cfg['request'], 'job spec != request')
    _, context, _, _ = open_bundle(Path(d, 'bundle.json').read_bytes(), launch['pin'])
    require(launch['command'][-1] == launch['ticket'] and launch['command'][-3] == context['base'],
            'the command is not this campaign\'s (ticket, base)')
    require(launch['flavor'] == FLAVOR and launch['secrets'] == [SECRET] and launch['namespace'] == NAMESPACE,
            'job spec')
    require(type(launch['timeout']) is int and 0 < launch['timeout'] <= JOB_TIMEOUT, 'job timeout (cost cap)')
    require(len(cfg['cases']) <= POLICY_CASES, 'too many cases')
    require(witness_public == cfg['witness'], 'LTS_WITNESS_KEY is not the campaign witness key')
    require(time.time() < cfg['closes'] - 2 * CHECK_TIMEOUT, 'the campaign window is (nearly) over')
    return raw, cfg, launch


def launch_job(a, environ=os.environ):
    from huggingface_hub import HfApi, Volume  # pinned in the workflow
    key = environ.pop(SECRET, None)
    require(bool(key), SECRET + ' is not set')
    signer = witness_module()['Signer'](key)
    raw, cfg, launch = check_launch(a.dir, signer.public)
    del signer
    api = HfApi(token=environ.get('HF_TOKEN') or None)
    # no env: the reviewer requires a job with secrets only (by name) and the image pinned by digest
    job = api.run_job(image=launch['image'], command=launch['command'], flavor=launch['flavor'],
                      secrets={SECRET: key}, timeout=launch['timeout'], namespace=launch['namespace'],
                      labels={'app': 'lts-hf-campaign', 'campaign': launch['pin'][:16]},
                      volumes=[Volume(type='bucket', source=launch['bucket'], mount_path='/store', read_only=True)])
    del key
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    (out / 'job_id').write_text(job.id + '\n')
    print('hf job %s started for campaign %s (%d cases): %s' % (job.id, launch['pin'], len(cfg['cases']), job.url))
    info = api.wait_for_job(job.id, timeout=a.wait, poll_interval=60, namespace=launch['namespace'])
    stage = stage_name(info.status.stage)
    print('hf job %s ended: %s' % (job.id, stage))
    return 0 if stage == 'COMPLETED' else 4


def stage_name(stage):
    return str(getattr(stage, 'value', stage))


def frames(lines):
    """The job's framed outputs: LTSOUT-BEGIN <name> <sha256> <size> <n>, LTSOUT <name> <i> <base64>, LTSOUT-END <name>,
    each at the start of a log line. Two different copies of a name are refused (a forged frame cannot win)."""
    got, parts, heads = {}, {}, {}
    for line in lines:
        line = line.rstrip('\r\n')
        m = re.fullmatch(r'LTSOUT-BEGIN (witness\.wire|records\.jsonl) ([0-9a-f]{64}) ([0-9]{1,9}) ([0-9]{1,6})', line)
        if m:
            require(heads.get(m.group(1), m.groups()[1:]) == m.groups()[1:], 'two different %s' % m.group(1))
            heads[m.group(1)] = m.groups()[1:]
            parts.setdefault(m.group(1), {})
            continue
        m = re.fullmatch(r'LTSOUT (witness\.wire|records\.jsonl) ([0-9]{1,6}) ([A-Za-z0-9+/=]{1,4096})', line)
        if m and m.group(1) in parts:
            i = int(m.group(2))
            require(parts[m.group(1)].get(i, m.group(3)) == m.group(3), 'two different chunks of %s' % m.group(1))
            parts[m.group(1)][i] = m.group(3)
    for name, (digest, size, n) in heads.items():
        chunks = parts[name]
        require(sorted(chunks) == list(range(int(n))), 'incomplete %s' % name)
        data = base64.b64decode(''.join(chunks[i] for i in range(int(n))), validate=True)
        require(len(data) == int(size) and sha(data) == digest, '%s does not match its sha256' % name)
        got[name] = data
    return got


def emit(name, data, out=None, width=3000):
    out = out or sys.stdout
    b = base64.b64encode(data).decode()
    chunks = [b[i:i + width] for i in range(0, len(b), width)] or ['']
    out.write('LTSOUT-BEGIN %s %s %d %d\n' % (name, sha(data), len(data), len(chunks)))
    for i, c in enumerate(chunks):
        out.write('LTSOUT %s %d %s\n' % (name, i, c))
    out.write('LTSOUT-END %s\n' % name)
    out.flush()


def check_outputs(raw, wire, records_raw):
    """The witness half and its records, as hf_review.py will read them: the listed signature, this campaign's
    request and challenge, one row per case, and a record hashing to every row."""
    G = gate()
    cfg = decode(raw)
    part = wire.decode('ascii').strip()
    require(len(part) <= WIRE_LIMIT and part.count('.') == 1, 'not a witness part')
    body, signature = part.split('.')
    doc = G['verify'](cfg['witness'], body, signature)
    G['exact'](doc, 'schema request challenge started finished expires reusable report')
    require(doc['request'] == cfg['request'] and doc['challenge'] == cfg['challenge'], 'another campaign')
    report = doc['report']
    require(report['context'] == cfg['context'] and report['measurements'] == [cfg['runtime']] * 2, 'runtime')
    rows = {str(r['pr']): r for r in report['rows']}
    require(set(rows) == set(cfg['cases']), 'rows do not match the cases')
    records = [decode(line) for line in records_raw.splitlines() if line.strip()]
    hashes = {sha(encode(r)) for r in records}
    require(all(r['result'] in hashes for r in rows.values()), 'a row without its record')
    return part, doc, sum(1 for r in rows.values() if r['observed'] == 'positive')


def collect(a, environ=os.environ):
    from huggingface_hub import HfApi
    raw = Path(a.dir, 'campaign.json').read_bytes()
    launch = decode(Path(a.dir, 'launch.json').read_bytes())
    hx(a.job, 24)
    api = HfApi(token=environ.get('HF_TOKEN') or None)
    info = api.inspect_job(job_id=a.job, namespace=launch['namespace'])
    stage = stage_name(info.status.stage)
    require(stage == 'COMPLETED', 'the job ended %s: nothing to collect' % stage)
    lines = []
    for attempt in range(4):
        lines = list(api.fetch_job_logs(job_id=a.job, namespace=launch['namespace'], follow=False))
        if any(l.startswith('LTSOUT-END records.jsonl') for l in lines):
            break
        time.sleep(20 * (attempt + 1))
    got = frames(lines)
    require({'witness.wire', 'records.jsonl'} <= set(got), 'the job printed no witness output')
    part, doc, positive = check_outputs(raw, got['witness.wire'], got['records.jsonl'])
    created = int(info.created_at.timestamp())
    # R3: ended = the API's finish time; if the API gave none, the time it was read (later, never earlier)
    ended = int(info.finished_at.timestamp()) if getattr(info, 'finished_at', None) else int(time.time())
    job = dict(id=info.id, status=stage, created=created, ended=ended, spec=job_record_spec(info))
    require(sha(encode(job['spec'])) == decode(raw)['request'], 'the HF job record is not the pinned request')
    _, context, _, _ = open_bundle(Path(a.dir, 'bundle.json').read_bytes(), launch['pin'])
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    (out / 'campaign.json').write_bytes(raw)
    (out / 'context.json').write_bytes(encode(context))
    (out / 'job_id').write_text(info.id + '\n')
    (out / 'witness.wire').write_text(part + '\n')
    (out / 'records.jsonl').write_bytes(got['records.jsonl'])
    (out / 'job.json').write_bytes(encode(job))
    (out / 'hold.txt').write_text(launch['hold'] + '\n')
    print(json.dumps(dict(job=info.id, rows=len(doc['report']['rows']), positive=positive, expires=doc['expires'],
                          pin=launch['pin']), sort_keys=True))
    return 0


# ---------------------------------------------------------------- inside the HF job

def fetch(path, branch, limit, repo=REPO):
    """A file of the receipts branch (write-once paths): GitHub raw first (short cache), then jsDelivr."""
    for i in range(20):
        for url in ('https://raw.githubusercontent.com/%s/refs/heads/%s/%s' % (repo, branch, path),
                    'https://cdn.jsdelivr.net/gh/%s@%s/%s' % (repo, branch, path)):
            r = sp.run(['curl', '-fsSL', '--max-time', '300', '--max-filesize', str(limit), url], capture_output=True,
                       env={'PATH': '/usr/local/bin:/usr/bin:/bin'})
            if r.returncode == 0 and r.stdout:
                return r.stdout
        time.sleep(min(60, 10 * (i + 1)))
    raise CampaignError('cannot fetch %s' % path)


def job(args, environ=os.environ, run=sp.run, out=None):
    """The HF job (DESIGN.md H1, H4): the key is taken out of this process's environment first and handed to the
    harness's environment only (the harness pops it again and gives it to the witness over a pipe). The harness's own
    files go out as framed log lines after it exits; the job holds no token and uploads nothing."""
    started = time.time()
    key = environ.pop(SECRET, None)
    require(bool(key), SECRET + ' is not set')
    require(not any(environ.get(k) for k in TOKENS), 'refusing to run with a token in the environment')
    require(len(args) == 4, 'usage: campaign.py job REPO COMMIT HASHES TICKET')
    repo, commit, hashes, ticket = args
    command = job_command(commit, decode(hashes.encode()), ticket, repo)  # this job's own command (R3)
    bundle = fetch('jobs/%s.json' % ticket, RECEIPTS_BRANCH, BUNDLE_LIMIT, repo)
    doc = decode(bundle)
    require(type(doc) is dict and type(doc.get('campaign')) is dict, 'bundle shape')
    raw, context, spec, bodies = open_bundle(bundle, sha(encode(doc['campaign'])))
    cfg = decode(raw)
    require(cfg['request'] == sha(encode(request_spec(context['image'], command))), 'the campaign pins another job')
    require(context['base'] == commit, 'the campaign is for another main commit')
    W = Path(WORK)
    d = W / 'campaign'
    d.mkdir(parents=True, exist_ok=True)
    for name, data in (('campaign.json', raw), ('context.json', encode(context)), ('runtime.json', encode(spec))):
        (d / name).write_bytes(data)
    inputs = []
    for pr in sorted(bodies, key=int):
        f = d / ('%s.lean' % pr)
        f.write_bytes(bodies[pr])
        inputs.append(dict(pr=pr, path=cfg['cases'][pr]['files'][0][0], body_file=str(f)))
    (d / 'inputs.jsonl').write_text(''.join(json.dumps(i) + '\n' for i in inputs))
    H = harness()
    print('LTSCAMP cache %s' % json.dumps(H['restore_cache']('/store', context['cache_prefix'], context['cache'], W)),
          flush=True)
    lean, python = spec['files']['lean'], spec['files']['python3']
    require(os.path.isfile(lean) and os.path.realpath(lean) == lean, 'the cache has another toolchain than %s' % lean)
    require(os.path.realpath(sys.executable) == python, 'the image has another python3 than %s' % python)
    # no new check after `deadline` (seconds after the harness starts): a started check still ends, and the witness
    # must finish before the campaign closes and before the HF timeout
    left = min(cfg['closes'] - time.time(), JOB_TIMEOUT - (time.time() - started)) - CHECK_TIMEOUT - 900
    require(left > 600, 'too little time left in the campaign window')
    out_dir = W / 'out'
    argv = [sys.executable, '-I', '-u', str(HERE / 'lts_batch_check.py'), '--main-commit', context['base'],
            '--inputs', str(d / 'inputs.jsonl'), '--witness', str(HERE), '--campaign', str(d / 'campaign.json'),
            '--context', str(d / 'context.json'), '--runtime-spec', str(d / 'runtime.json'),
            '--out', str(out_dir / 'verdicts.jsonl'), '--timeout', str(CHECK_TIMEOUT), '--deadline', str(int(left)),
            '--cache-restored', '--cache-prefix', context['cache_prefix'], '--cache-index-sha256', context['cache']]
    env = {k: v for k, v in environ.items() if k not in TOKENS}
    env[SECRET] = key
    del key
    rc = run(argv, env=env).returncode
    env.pop(SECRET, None)
    del env
    wire, records = out_dir / 'witness.wire', out_dir / 'records.jsonl'
    if rc != 0 or not wire.is_file() or not records.is_file():
        print('LTSCAMP failed harness_rc=%s: nothing signed, nothing to publish' % rc, flush=True)
        return rc or 3
    emit('witness.wire', wire.read_bytes(), out)
    emit('records.jsonl', records.read_bytes(), out)
    return 0


# ---------------------------------------------------------------- CLI

def main(argv):
    ap = argparse.ArgumentParser(prog='campaign.py')
    sub = ap.add_subparsers(dest='cmd', required=True)
    s = sub.add_parser('list')
    s.add_argument('--repo', default=REPO)
    s.add_argument('--scan', type=int, default=1000)
    s.add_argument('--out', required=True)
    b = sub.add_parser('build')
    for k in ('main', 'fc', 'prs', 'image', 'python-path', 'python-sha256', 'out'):
        b.add_argument('--' + k, required=True)
    b.add_argument('--elan', default=os.environ.get('ELAN_HOME', os.path.expanduser('~/.elan')))
    b.add_argument('--repo', default=REPO)
    b.add_argument('--max-cases', type=int, default=MAX_CASES)
    b.add_argument('--witness-key', default='')
    b.add_argument('--reviewer-key', default='')
    b.add_argument('--cache-prefix', default=CACHE_PREFIX)
    b.add_argument('--cache-index', default=CACHE_INDEX)
    b.add_argument('--now', type=int, default=0)
    st = sub.add_parser('stage')
    st.add_argument('--dir', required=True)
    st.add_argument('--url')
    p = sub.add_parser('push')
    p.add_argument('--src', required=True)
    p.add_argument('--dest', required=True)
    p.add_argument('--branch', default=RECEIPTS_BRANCH)
    p.add_argument('--message', default='hf campaign')
    p.add_argument('--url')
    la = sub.add_parser('launch')
    la.add_argument('--dir', required=True)
    la.add_argument('--out', required=True)
    la.add_argument('--wait', type=int, default=JOB_TIMEOUT + 1800)
    c = sub.add_parser('collect')
    for k in ('dir', 'job', 'out'):
        c.add_argument('--' + k, required=True)
    jb = sub.add_parser('job')
    jb.add_argument('args', nargs='*')
    a = ap.parse_args(argv)
    if a.cmd == 'list':
        Path(a.out).write_text(json.dumps(list_prs(a.repo, a.scan)))
        return 0
    if a.cmd == 'build':
        return build(a)
    if a.cmd == 'stage':
        print(stage(a.dir, a.url))
        return 0
    if a.cmd == 'push':
        print(push(a.src, a.dest, a.branch, a.url, a.message))
        return 0
    if a.cmd == 'launch':
        return launch_job(a)
    if a.cmd == 'collect':
        return collect(a)
    return job(a.args)


if __name__ == '__main__':
    try:
        sys.exit(main(sys.argv[1:]))
    except SystemExit:
        raise
    except Exception as e:  # fail closed
        sys.stderr.write('campaign: %s: %s\n' % (type(e).__name__, str(e)[:500]))
        sys.exit(3)
