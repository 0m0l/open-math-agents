#!/usr/bin/env python3
"""HF reviewer: the second, independent key, and the stock re-check (tools/hf/DESIGN.md, steps R1-R7 and section 7).

Inert: nothing runs it yet, and tools/hf_gate.py accepts nothing while tools/hf_trusted_keys.json is empty.
It must run OFF the HF account that ran the job (where exactly is a decision for the maintainers, see DESIGN.md).

  hf_review.py review  --campaign C.json --witness W.txt --job J.json --records R.jsonl --rechecks N.json
                       --keys tools/hf_trusted_keys.json --state DIR [--full-campaigns 5] [--rate 0.10]
                       [--minimum 2] [--revoked-out K.json]   (key: stdin line)
      exit 0: the packet {campaign, receipt} on stdout, already verified with tools/hf_gate.py evidence()
      exit 2: re-checks missing: the sampled PR numbers on stdout (run them natively, then call again)
      exit 4: a sampled re-check disagrees, or the campaign was already seen with another witness part (a re-rolled
              job): alert JSON on stdout, nothing signed, --revoked-out gets the key list without the witness key
              (commit it, and set BATCH_HF_MODE=off at once)
  hf_review.py recheck --records R.jsonl --native N.json --keys K.json --witness-key B64 [--rate 0.10] [--seed S]
      the stock re-check after acceptance: same exits 0/2/4. Without --seed the seed is fresh urandom; exit 2 prints
      it with the sampled PRs ({"pending": [...], "seed": S}): pass it back with --seed once they are re-checked.
The reviewer signs only what it verified itself: the witness signature by a LISTED witness key, the HF job record
(id, final status, the request hash the campaign pinned, timestamps), every published result record behind each
row, and a sample of positives re-checked natively on GitHub with the same verdict and lint. The sample is drawn
with a secret only the reviewer holds (sample_seed), so the job cannot grind its witness body to avoid it, and the
reviewer answers for ONE witness part per campaign: the first one it verifies is bound to the campaign in its state
directory (--state: owned by the reviewer, writable by no one else), with the HF job id and the sample rate, before
any sampled PR is printed. A second witness part for the same campaign (the job re-signed with another `finished`
until no forged row is sampled) is refused with an alert. The first --full-campaigns campaigns signed from one state
directory are re-checked in full (DESIGN.md D4), then --rate of the positives, at least --minimum.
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
import tempfile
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


def sample(prs, seed, rate, minimum=2):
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
                   'checker kind deps statement')
FULL_CAMPAIGNS, RATE, MINIMUM = 5, 0.10, 2  # DESIGN.md D4: 100 % at the start, then 10 %, at least 2
STATE_SCHEMA = 'lts/hf-review-state/1'


def _state_dir(state):
    """The reviewer's own state: a directory owned by it (root), writable by no one else, nor are its ancestors."""
    return W['trusted_dir'](str(state))


def _fsync_dir(d):
    fd = os.open(d, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def _create_once(d, name, raw):
    """Write `d/name` atomically and durably, only if it does not exist yet: fsync'd temp file, link(2) (which never
    replaces), fsync of the directory. Returns False if another call created it first."""
    fd, tmp = tempfile.mkstemp(dir=d, prefix='.tmp-')
    os.fchmod(fd, 0o600)
    try:
        with os.fdopen(fd, 'wb') as f:
            f.write(raw)
            f.flush()
            os.fsync(f.fileno())
        try:
            os.link(tmp, os.path.join(d, name))
        except FileExistsError:
            return False
        _fsync_dir(d)
        return True
    finally:
        os.unlink(tmp)


def bind(state, campaign_sha, witness_part, job_id, witness_key, full=FULL_CAMPAIGNS, rate=RATE, minimum=MINIMUM):
    """The first witness part this reviewer verifies for a campaign is the only one it will ever answer for: the
    binding {campaign, witness: sha(witness part), job, rate, minimum} is stored before any sampled PR is printed, so
    the job cannot learn the sample (exit 2) and re-sign another witness part until no forged row is drawn. The rate
    is fixed at binding time: 1.0 while fewer than `full` campaigns were signed from this state, then `rate`."""
    d = _state_dir(state)
    GATE['hx'](campaign_sha)
    name = campaign_sha + '.json'
    want = dict(schema=STATE_SCHEMA, campaign=campaign_sha, witness=sha(witness_part.encode()), job=job_id)
    for _ in range(2):
        path = os.path.join(d, name)
        if os.path.lexists(path):
            got = decode(W['safe_read'](path, 4096, False))
            GATE['exact'](got, 'schema campaign witness job rate minimum')
            require(got['schema'] == STATE_SCHEMA and got['campaign'] == campaign_sha)
            if got['witness'] != want['witness'] or got['job'] != job_id:
                raise Mismatch(dict(alert='hf-witness-reroll', campaign=campaign_sha, job=job_id, bound_job=got['job'],
                                    witness=witness_key, action='another signed witness part or job for a campaign '
                                    'already seen: revoke witness key; BATCH_HF_MODE=off; investigate the HF account'))
            require(type(got['rate']) in (int, float) and 0 < got['rate'] <= 1 and type(got['minimum']) is int)
            return got
        require(type(rate) in (int, float) and 0 < rate <= 1 and type(minimum) is int and minimum >= 1)
        signed = sum(1 for n in os.listdir(d) if n.endswith('.signed'))
        doc = dict(want, rate=1.0 if signed < full else rate, minimum=minimum)
        _create_once(d, name, encode(doc))
    raise ValueError('state not readable')


def mark_signed(state, campaign_sha):
    _create_once(_state_dir(state), campaign_sha + '.signed', b'')


def path_kinds(path):
    """The guard kinds a file at `path` can have, as hf_witness.judge() ties lint types to the path: proofs/ holds
    proofs and steps (guard kinds proof, disproof, value), anything else reductions."""
    return ('proof', 'disproof', 'value') if path.startswith('proofs/') else ('reduction',)


def check_record(rec, row, case, cfg, campaign_sha):
    require(type(rec) is dict and rec.get('schema') == W['RESULT_SCHEMA'] and rec.get('campaign') == campaign_sha)
    require(rec.get('pr') == row['pr'] and rec.get('item') == row['item'] == sha(encode(case)))
    if row['observed'] != 'positive':
        return
    GATE['exact'](rec, POSITIVE_RECORD)
    path, oid, digest = case['files'][0]
    # the record's kind is the witness's word: it must be one the pinned path allows, and one the replay can vouch
    # for (not reductions, value problems or replacements: the olean is not bound to the source)
    require(rec['kind'] in path_kinds(path))
    require(rec['kind'] in ('proof', 'disproof') and case['old'] is None)
    deps = rec['deps']
    require(type(deps) is list and len(deps) == len(case['files']) - 1)
    for (dpath, _, _), dep in zip(case['files'][1:], deps):
        require(type(dep) is list and len(dep) == 2 and dep[0] == dpath)
        GATE['hx'](dep[1])
    # the statement olean the replay imported: lint's module; a merged statement is the one prebuilt dependency
    stmt = rec['statement']
    require(type(stmt) is list and len(stmt) == 2 and type(stmt[0]) is str and stmt[0])
    GATE['hx'](stmt[1])
    require(len(deps) <= 1 and all(dep[1] == stmt[1] for dep in deps))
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


def review(campaign_raw, witness_part, job, records, native, signer, keys_raw, now, state, full=FULL_CAMPAIGNS,
           rate=RATE, minimum=MINIMUM):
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
    GATE['exact'](job, 'id status created ended spec')
    GATE['hx'](job['id'], 24)
    # one signed witness part per campaign, bound before anything about the sample is printed
    bound = bind(state, campaign_sha, witness_part, job['id'], cfg['witness'], full, rate, minimum)
    require(witness['schema'] == W['OBS_SCHEMA'] and witness['reusable'] is False)
    require(witness['request'] == cfg['request'] and witness['challenge'] == cfg['challenge'])
    start, end, expiry = witness['started'], witness['finished'], witness['expires']
    require(all(type(t) is int for t in (start, end, expiry)) and expiry == end + 900)
    require(cfg['opens'] <= start <= end <= now < min(expiry, cfg['closes']))
    report = witness['report']
    require(report['context'] == cfg['context'] and report['measurements'] == [cfg['runtime']] * 2)
    require(report['controls'] == GATE['CONTROL'])
    # R3: the HF job record, read by the caller from the HF API with a read-only token, normalized.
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
    chosen = sample(positives, sample_seed(signer, witness_part), bound['rate'], bound['minimum'])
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
    mark_signed(state, campaign_sha)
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


def stock_recheck(records, native, keys_raw, witness_key, rate=RATE, seed='', minimum=MINIMUM):
    """Section 7, after acceptance. records: published result records of accepted rows (any number of jobs).
    The seed is fresh urandom unless given (never derived from the records, which the job wrote)."""
    by_pr = {str(r['pr']): r for r in records if r.get('observed') == 'positive'}
    seed = seed or os.urandom(32).hex()
    chosen = sample(list(by_pr), seed, rate, minimum)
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
    r.add_argument('--state', required=True)
    r.add_argument('--full-campaigns', type=int, default=FULL_CAMPAIGNS)
    r.add_argument('--rate', type=float, default=RATE)
    r.add_argument('--minimum', type=int, default=MINIMUM)
    r.add_argument('--revoked-out')
    s = sub.add_parser('recheck')
    for k in ('records', 'native', 'keys', 'witness-key'):
        s.add_argument('--' + k, required=True)
    s.add_argument('--rate', type=float, default=RATE)
    s.add_argument('--seed', default='')
    a = ap.parse_args(argv)
    try:
        if a.cmd == 'review':
            signer = W['Signer'](sys.stdin.readline())
            keys = Path(a.keys).read_bytes()
            packet = review(Path(a.campaign).read_bytes(), Path(a.witness).read_text().strip(),
                            decode(Path(a.job).read_bytes()), _jsonl(a.records), decode(Path(a.rechecks).read_bytes()),
                            signer, keys, int(time.time()), a.state, a.full_campaigns, a.rate, a.minimum)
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
