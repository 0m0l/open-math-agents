"""Independently check public inputs of a provisional HF result against GitHub.

This is NOT a reusable receipt. The signature authenticates the exported bytes
only when the public key fingerprint is checked against the trusted Actions run.
No PR code or artifact is executed. No key is saved or accepted by hf_gate.
"""
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess as sp
import tempfile

REPO = 'lefttosolve2/open-math-agents'
WORKFLOW = '.github/workflows/hf-public-audit.yml'
SCHEMA = 'lts/github-crosscheck-only/1'


def require(ok):
    if not ok:
        raise ValueError('incomplete or inconsistent audit')


def sha(data):
    return hashlib.sha256(data).hexdigest()


def encode(data):
    return json.dumps(data, sort_keys=True, separators=(',', ':'), allow_nan=False).encode()


def parse(text):
    rows = text.splitlines()
    require(1 <= len(rows) <= 48)
    seen = set()
    for row in rows:
        require(re.fullmatch(r'[1-9][0-9]{0,9} [a-f0-9]{40} [1-9][0-9]{0,17} [1-9][0-9]{0,5} [a-f0-9]{64}', row))
        pr, head, run, attempt, source = row.split()
        ids = {'pr/' + pr, head, 'run/' + run, source}
        require(not seen.intersection(ids))
        seen.update(ids)
    return [r.split() for r in rows]


def github(path):
    # All request paths are fixed or built from validated numeric/hex fields.
    raw = sp.check_output(['gh', 'api', 'repos/' + REPO + '/' + path], timeout=20)
    return json.loads(raw)


def crosscheck(row, read=github):
    n, head, run, att, digest = row
    pr = read('pulls/' + n)
    require(pr['number'] == int(n) and pr['state'] == 'open' and pr['draft'] is False
            and not pr['merged_at'] and pr['head']['sha'] == head and pr['changed_files'] == 1
            and pr['base']['ref'] == 'main' and pr['base']['repo']['full_name'] == REPO)
    change, = read(f'pulls/{n}/files?per_page=2')
    name, oid = change['filename'], change['sha']
    require(re.fullmatch(r"(?:proofs|reductions)/[A-Za-z0-9_.'-]{1,204}\.lean", name))
    require(change['status'] in ('added', 'modified') and re.fullmatch('[a-f0-9]{40}', oid))
    blob = read('git/blobs/' + oid)
    require(blob['encoding'] == 'base64' and blob['sha'] == oid and 0 < blob['size'] <= 1048576)
    buf = base64.b64decode(blob['content'].replace('\n', ''), validate=True)
    require(len(buf) == blob['size'] and sha(buf) == digest)
    require(hashlib.sha1(b'blob %d\0' % len(buf) + buf).hexdigest() == oid)
    path = 'actions/runs/' + run
    r = read(path)
    require(r['id'] == int(run) and r['run_attempt'] == int(att) and r['head_sha'] == head
            and r['event'] == 'pull_request' and r['display_title'] == f'check-proof #{n}'
            and r['repository']['full_name'] == REPO and r['path'] == '.github/workflows/check-proof.yml'
            and r['status'] == 'completed' and r['conclusion'] == 'success')
    result = read(f'{path}/attempts/{att}/jobs')
    job, = result['jobs']
    require(result['total_count'] == 1 and job['name'] == 'check' and job['head_sha'] == head
            and job['run_id'] == int(run) and job['run_attempt'] == int(att)
            and job['status'] == 'completed' and job['conclusion'] == 'success')
    for step in ['Lint (before anything compiles)', 'Compile and audit axioms', 'Fail unless accepted']:
        match, = [s for s in job['steps'] if s['name'] == step]
        require(match['status'] == 'completed' and match['conclusion'] == 'success')
    latest = read('pulls/' + n)
    require(latest['state'] == 'open' and latest['head']['sha'] == head
            and latest['base']['ref'] == 'main' and not latest['draft'] and not latest['merged_at'])
    return dict(pr=int(n), head=head, file=name, source_sha256=digest, run=int(run),
                attempt=int(att), job=job['id'], checked_at=job['completed_at'])


def sign(body):
    key = sp.check_output(['openssl', 'genpkey', '-algorithm', 'Ed25519'])
    der = sp.check_output(['openssl', 'pkey', '-pubout', '-outform', 'DER'], input=key)
    with tempfile.TemporaryDirectory() as folder:
        msg = Path(folder) / 'report'
        msg.write_bytes(encode(body))
        sig = sp.check_output(['openssl', 'pkeyutl', '-sign', '-rawin', '-inkey', '/dev/stdin',
                               '-in', msg], input=key)
    return dict(report=body, key=base64.b64encode(der).decode(),
                signature=base64.b64encode(sig).decode()), sha(der)


def main():
    e = os.environ
    require(e['GITHUB_REPOSITORY'] == REPO and e['GITHUB_REF'] == 'refs/heads/main'
            and e['GITHUB_EVENT_NAME'] == 'workflow_dispatch' and e['GITHUB_RUN_ATTEMPT'] == '1'
            and e['GITHUB_WORKFLOW_REF'] == f'{REPO}/{WORKFLOW}@refs/heads/main')
    rows = parse(e['PUBLIC_REVISIONS'])
    checked = [crosscheck(row) for row in rows]
    require(len({x['file'] for x in checked}) == len(checked))
    del e['GH_TOKEN']
    body = dict(schema=SCHEMA, reusable=False, repository=REPO, commit=e['GITHUB_SHA'],
                audit_run=int(e['GITHUB_RUN_ID']), rows=checked)
    report, fingerprint = sign(body)
    with Path('crosscheck.json').open('xb') as f:
        f.write(encode(report))
    with open(e['GITHUB_STEP_SUMMARY'], 'a') as f:
        print(f'{len(checked)} revisions cross-checked. No approval, merge or credit issued.', file=f)
        print(f'Public key SHA-256 `{fingerprint}`', file=f)
        print(f'Artifact file SHA-256 `{sha(encode(report))}`', file=f)


if __name__ == '__main__':
    main()
