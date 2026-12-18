#!/usr/bin/env python3
"""HF reviewer: the second, independent key, and the stock re-check (tools/hf/DESIGN.md, steps R1-R7 and section 7).

Inert: nothing runs it yet, and tools/hf_gate.py accepts nothing while tools/hf_trusted_keys.json is empty.
It must run OFF the HF account that ran the job (where exactly is a decision for the maintainers, see DESIGN.md).

  hf_review.py review  --campaign C.json --witness W.txt --job J.json --records R.jsonl --rechecks N.json
                       --keys tools/hf_trusted_keys.json [--rate 0.05] [--revoked-out K.json]   (key: stdin line)
      exit 0: the packet {campaign, receipt} on stdout, already verified with tools/hf_gate.py evidence()
      exit 2: re-checks missing: the sampled PR numbers on stdout (run them natively, then call again)
      exit 4: a sampled re-check disagrees: alert JSON on stdout, nothing signed, --revoked-out gets the key list
              without the witness key (commit it, and set BATCH_HF_MODE=off at once)
  hf_review.py recheck --records R.jsonl --native N.json --keys K.json --witness-key B64 [--rate 0.10] [--seed S]
      the stock re-check after acceptance: same exits 0/2/4. Without --seed the seed is fresh urandom; exit 2 prints
      it with the sampled PRs ({"pending": [...], "seed": S}): pass it back with --seed once they are re-checked.
The reviewer signs only what it verified itself: the witness signature by a LISTED witness key, the HF job record
(id, final status, the request hash the campaign pinned, timestamps), every published result record behind each
row, and a sample of positives re-checked natively on GitHub with the same verdict and lint. The sample is drawn
with a secret only the reviewer holds (sample_seed), so the job cannot grind its witness body to avoid it.
"""
import argparse
import hashlib
import hmac
import json
import math
import os
from pathlib import Path
import runpy
import sys
import time

HERE = Path(__file__).resolve().parent
GATE = runpy.run_path(str(HERE.parent / 'hf_gate.py'))
W = runpy.run_path(str(HERE / 'hf_witness.py'))
encode, decode, sha, require = GATE['encode'], GATE['decode'], GATE['sha'], GATE['require']
ALLOWED = W['ALLOWED_AXIOMS']
CHECKS = ['compile', 'guard', 'axioms']


class Mismatch(Exception):
    def __init__(self, alert):
        super().__init__('re-check mismatch')
        self.alert = alert


class Pending(Exception):
    def __init__(self, prs, seed=None):
        super().__init__('re-checks missing')
        self.prs = prs
        self.seed = seed


SAMPLE_DOMAIN = b'lts/hf-sample-key/1\0'  # not JSON: this signature can never pass as a receipt half


def sample_seed(signer, witness_part):
    """HMAC(reviewer secret, witness_part). The secret is the reviewer's Ed25519 signature over a fixed domain string:
    deterministic (RFC 8032), so a second call after the native re-checks samples the same PRs, and unknown to anyone
    without the reviewer key, so the HF job cannot try witness bodies (timestamps, free record fields) until no
    forged row is sampled."""
    return hmac.new(signer.sign(SAMPLE_DOMAIN), witness_part.encode(), hashlib.sha256).hexdigest()


def sample(prs, seed, rate, minimum=1):
    """Deterministic for one seed: ranked by sha256(seed:pr). Unpredictable only if the seed is (sample_seed)."""
    prs = sorted(set(prs), key=lambda p: sha((seed + ':' + p).encode()))
    if not prs:
        return []
    n = min(len(prs), max(minimum, math.ceil(rate * len(prs))))
    return sorted(prs[:n], key=int)


def listed(keys_raw, role, public, now):
    roles = GATE['trusted_keys'](keys_raw)
    key = GATE['public_key'](public)
    require(key in roles[role])
    until = roles[role][key]
    require(until is None or now < until)


POSITIVE_RECORD = ('schema campaign pr path blob sha256 item lint verdict reason olean replay observed why runtime '
                   'checker kind deps')


def check_record(rec, row, case, cfg, campaign_sha):
    require(type(rec) is dict and rec.get('schema') == W['RESULT_SCHEMA'] and rec.get('campaign') == campaign_sha)
    require(rec.get('pr') == row['pr'] and rec.get('item') == row['item'] == sha(encode(case)))
    if row['observed'] != 'positive':
        return
    GATE['exact'](rec, POSITIVE_RECORD)
    # the replay cannot vouch for reductions, value problems or replacements (the olean is not bound to the source)
    require(rec['kind'] in ('proof', 'disproof') and case['old'] is None)
    deps = rec['deps']
    require(type(deps) is list and len(deps) == len(case['files']) - 1)
    for (dpath, _, _), dep in zip(case['files'][1:], deps):
        require(type(dep) is list and len(dep) == 2 and dep[0] == dpath)
        GATE['hx'](dep[1])
    path, oid, digest = case['files'][0]
    require(rec.get('observed') == 'positive' and rec.get('why') == '')
    require((rec.get('path'), rec.get('blob'), rec.get('sha256')) == (path, oid, digest))
    require(rec.get('lint') == row['lint'] and rec.get('verdict') == 'accepted')
    require(rec.get('runtime') == cfg['runtime'] and rec.get('checker') == cfg['files']['tools/check.sh'])
    rep = rec.get('replay')
    require(type(rep) is dict and set(rep) == W['REPLAY_KEYS'] and rep['replayed'] is True and rep['guard'] == 'ok')
    require(type(rep['axioms']) is list and not set(rep['axioms']) - ALLOWED)
    require(type(rep['imports']) is list and rep['imports'] and all(type(m) is str for m in rep['imports']))
    GATE['hx'](rec.get('olean'))


def compare(chosen, by_pr, native):
    missing = [p for p in chosen if p not in native]
    bad = []
    for p in chosen:
        if p in native:
            n = native[p]
            if type(n) is not dict or n.get('verdict') != 'accepted' or n.get('lint') != by_pr[p]['lint']:
                bad.append(p)
    return missing, bad


def review(campaign_raw, witness_part, job, records, native, signer, keys_raw, now, rate=0.05):
    obj = decode(campaign_raw)
    require(encode(obj) == campaign_raw)
    cfg = GATE['policy'](campaign_raw, list(obj['cases']))
    campaign_sha = sha(campaign_raw)
    require(signer.public == cfg['reviewer'])
    listed(keys_raw, 'witness', cfg['witness'], now)
    listed(keys_raw, 'reviewer', cfg['reviewer'], now)
    body, signature = witness_part.split('.')
    witness = GATE['verify'](cfg['witness'], body, signature)
    GATE['exact'](witness, 'schema request challenge started finished expires reusable report')
    require(witness['schema'] == W['OBS_SCHEMA'] and witness['reusable'] is False)
    require(witness['request'] == cfg['request'] and witness['challenge'] == cfg['challenge'])
    start, end, expiry = witness['started'], witness['finished'], witness['expires']
    require(all(type(t) is int for t in (start, end, expiry)) and expiry == end + 900)
    require(cfg['opens'] <= start <= end <= now < min(expiry, cfg['closes']))
    report = witness['report']
    require(report['context'] == cfg['context'] and report['measurements'] == [cfg['runtime']] * 2)
    require(report['controls'] == GATE['CONTROL'])
    # R3: the HF job record, read by the caller from the HF API with a read-only token, normalized.
    GATE['exact'](job, 'id status created ended spec')
    GATE['hx'](job['id'], 24)
    require(job['status'] == 'COMPLETED' and sha(encode(job['spec'])) == cfg['request'])
    require(type(job['created']) is int and type(job['ended']) is int)
    require(job['created'] <= start and end <= job['ended'] <= now)
    # R4: every row is backed by a published record with exactly that hash.
    by_hash = {sha(encode(r)): r for r in records}
    rows = {}
    for row in report['rows']:
        pr = str(row['pr'])
        require(pr in cfg['cases'] and pr not in rows and row['result'] in by_hash)
        check_record(by_hash[row['result']], row, cfg['cases'][pr], cfg, campaign_sha)
        rows[pr] = row
    require(rows.keys() == cfg['cases'].keys())
    positives = sorted((p for p, r in rows.items() if r['observed'] == 'positive'), key=int)
    require(positives)
    # R5: the pre-signature sample, seeded by a reviewer secret over the signed witness part (sample_seed).
    chosen = sample(positives, sample_seed(signer, witness_part), rate)
    missing, bad = compare(chosen, rows, native)
    if bad:
        raise Mismatch(dict(alert='hf-recheck-mismatch', campaign=campaign_sha, job=job['id'],
                            witness=cfg['witness'], prs=bad, action='revoke witness key; BATCH_HF_MODE=off'))
    if missing:
        raise Pending(missing)
    endorsement = dict(schema=GATE['SCHEMA'], campaign=campaign_sha, job=job['id'], report=sha(encode(witness)),
                       issued=int(now), parity='reviewed', checks=CHECKS, accepted=positives)
    wire = witness_part + '.' + signer.part(endorsement)
    # R7: the worker's own verifier must accept exactly these rows, or nothing is published.
    require(sorted(GATE['evidence'](campaign_raw, cfg, wire, now + 1), key=int) == positives)
    return encode(dict(campaign=cfg, receipt=wire))


def revoke(keys_raw, public):
    """The allow-list without `public` in either role. A removed key verifies nothing from the next main snapshot."""
    doc = decode(keys_raw)
    GATE['trusted_keys'](keys_raw)
    for role in ('witness', 'reviewer'):
        doc[role] = [e for e in doc[role] if e['key'] != public]
    out = (json.dumps(doc, indent=2) + '\n').encode()
    GATE['trusted_keys'](out)
    return out


def stock_recheck(records, native, keys_raw, witness_key, rate=0.10, seed=''):
    """Section 7, after acceptance. records: published result records of accepted rows (any number of jobs).
    The seed is fresh urandom unless given (never derived from the records, which the job wrote)."""
    by_pr = {str(r['pr']): r for r in records if r.get('observed') == 'positive'}
    seed = seed or os.urandom(32).hex()
    chosen = sample(list(by_pr), seed, rate)
    missing, bad = compare(chosen, by_pr, native)
    if bad:
        raise Mismatch(dict(alert='hf-stock-recheck-mismatch', prs=bad, witness=witness_key,
                            action='revoke witness key; BATCH_HF_MODE=off; re-check every accept it signed',
                            revoked=revoke(keys_raw, witness_key).decode()))
    if missing:
        raise Pending(missing, seed)
    return chosen


def _jsonl(path):
    return [decode(line) for line in Path(path).read_bytes().splitlines() if line.strip()]


def main(argv):
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest='cmd', required=True)
    r = sub.add_parser('review')
    for k in ('campaign', 'witness', 'job', 'records', 'rechecks', 'keys'):
        r.add_argument('--' + k, required=True)
    r.add_argument('--rate', type=float, default=0.05)
    r.add_argument('--revoked-out')
    s = sub.add_parser('recheck')
    for k in ('records', 'native', 'keys', 'witness-key'):
        s.add_argument('--' + k, required=True)
    s.add_argument('--rate', type=float, default=0.10)
    s.add_argument('--seed', default='')
    a = ap.parse_args(argv)
    try:
        if a.cmd == 'review':
            signer = W['Signer'](sys.stdin.readline())
            keys = Path(a.keys).read_bytes()
            packet = review(Path(a.campaign).read_bytes(), Path(a.witness).read_text().strip(),
                            decode(Path(a.job).read_bytes()), _jsonl(a.records), decode(Path(a.rechecks).read_bytes()),
                            signer, keys, int(time.time()), a.rate)
            sys.stdout.buffer.write(packet + b'\n')
        else:
            chosen = stock_recheck(_jsonl(a.records), decode(Path(a.native).read_bytes()), Path(a.keys).read_bytes(),
                                   a.witness_key, a.rate, a.seed)
            print(json.dumps(dict(ok=True, rechecked=chosen)))
        return 0
    except Pending as e:
        print(json.dumps(dict(pending=e.prs, seed=e.seed) if e.seed else dict(pending=e.prs)))
        return 2
    except Mismatch as e:
        if a.cmd == 'review' and a.revoked_out:
            Path(a.revoked_out).write_bytes(revoke(Path(a.keys).read_bytes(), e.alert['witness']))
        print(json.dumps(e.alert))
        return 4


if __name__ == '__main__':
    try:
        sys.exit(main(sys.argv[1:]))
    except SystemExit:
        raise
    except Exception as e:  # fail closed: nothing signed
        sys.stderr.write('hf_review: refusing to sign: %s: %s\n' % (type(e).__name__, str(e)[:300]))
        sys.exit(3)
