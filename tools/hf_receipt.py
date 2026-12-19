"""Check an offline, reviewed HF batch against the worker's own inputs.

The Hub and its jobs have no signing key. Never interpret a job log, a PR
file or an unsigned result as an acceptance. Any error is a cache miss.
"""
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

SCHEMA = 'lefttosolve2/open-math-agents/hf-lean/v1'
FIELDS = {'schema', 'issued', 'expires', 'job', 'runner', 'parity', 'checks', 'accepted'}
SHA = r'[0-9a-f]{40}'


def require(condition):
    if not condition:
        raise ValueError('receipt mismatch')


def unique(pairs):
    result = dict(pairs)
    require(len(pairs) == len(result))
    return result


def git(repo, *args):
    return subprocess.check_output(
        ['git', '--no-lazy-fetch', '-C', repo, 'rev-parse', *args],
        stderr=subprocess.DEVNULL, timeout=1).decode('ascii').splitlines()


def input_key(work, pr, head, repo, project):
    """Fingerprint every submitted byte and the four trusted trees, ignoring unrelated proof merges."""
    require(re.fullmatch(r'[1-9][0-9]*', pr) and re.fullmatch(SHA, head))
    base = (work / 'main_commit').read_text().strip()
    require(re.fullmatch(SHA, base))
    name = (work / 'file').read_text()
    require(re.fullmatch(r"(?:proofs|reductions)/[A-Za-z0-9_.'-]+\.lean", name))
    lint = json.loads((work / 'lint.json').read_bytes(), object_pairs_hook=unique)
    require(lint.get('ok') is True and lint.get('file') == name and lint.get('errors') == [])
    require(lint.get('type') == ('proof' if name.startswith('proofs/') else 'reduction'))
    require('verdict' not in lint and 'checker' not in lint)
    trees = git(repo, *[base + ':' + d for d in ('tools', 'data', 'statements', 'reductions')])
    fc = git(project, 'HEAD')
    require(len(trees) == 4 and len(fc) == 1 and all(re.fullmatch(SHA, s) for s in trees + fc))
    digest = hashlib.sha256((work / 'submission.lean').read_bytes()).hexdigest()
    fields = [SCHEMA, pr, head, name, digest, *trees, *fc]
    return hashlib.sha256(('\n'.join(fields) + '\n').encode()).hexdigest(), lint


def verify(envelope, public_key, now):
    require(0 < len(envelope) <= 48000)
    encoded, signature = envelope.split('.')
    raw = base64.b64decode(encoded, validate=True)
    sig = base64.b64decode(signature, validate=True)
    require(len(sig) == 64 and len(public_key) == 32)
    with tempfile.TemporaryDirectory() as tmp:
        # Fixed Ed25519 SubjectPublicKeyInfo header. No algorithm from the message.
        key, message, detached = [Path(tmp) / s for s in ('key', 'message', 'sig')]
        key.write_bytes(bytes.fromhex('302a300506032b6570032100') + public_key)
        message.write_bytes(raw)
        detached.write_bytes(sig)
        subprocess.run(['openssl', 'pkeyutl', '-verify', '-pubin', '-keyform', 'DER',
                        '-inkey', key, '-rawin', '-in', message, '-sigfile', detached],
                       timeout=1, check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    obj = json.loads(raw, object_pairs_hook=unique)
    require(set(obj) == FIELDS and obj['schema'] == SCHEMA)
    require(type(obj['issued']) is int and type(obj['expires']) is int)
    require(obj['issued'] <= now < obj['expires'] <= obj['issued'] + 21600)
    require(re.fullmatch('[a-f0-9]{24}', obj['job']) and re.fullmatch(SHA, obj['runner']))
    require(obj['parity'] == 'reviewed' and obj['checks'] == ['compile', 'guard', 'axioms'])
    keys = obj['accepted']
    require(type(keys) is list and 0 < len(keys) <= 500 and len(keys) == len(set(keys)))
    require(all(re.fullmatch('[a-f0-9]{64}', k) for k in keys))
    return obj


def lookup(work, pr, head, repo, project):
    anchor = Path(__file__).with_name('hf_reviewer.pub')
    require(anchor.is_file() and not anchor.is_symlink())
    key = bytes.fromhex(anchor.read_text().strip())
    obj = verify(os.environ['BATCH_HF_RECEIPT'], key, time.time())
    digest, lint = input_key(work, pr, head, repo, project)
    require(digest in obj['accepted'])
    lint.update(verdict='accepted', reason='', checker='remote')
    return lint


if __name__ == '__main__':
    try:
        print(json.dumps(lookup(Path(sys.argv[1]), *sys.argv[2:])))
    except Exception:
        sys.exit(1)
