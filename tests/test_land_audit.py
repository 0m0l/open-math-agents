#!/usr/bin/env python3
"""tools/land_audit.py (Phase C, C1a) against scratch git repositories, a fake tools/check.sh and a fake gh:
plan (the [site] Land-audit lines, the [batch] remote accepts from the census matched to their landings, late accepts,
the cursor, the caps), audit (the stock check at the landing commit: accepted, rejected, a timeout, no verdict, a marker
naming a file its commit did not change), record (MISMATCH -> mismatch.json; a timeout retried once, then reported,
never a MISMATCH; the cursor kept), stop (one commit on main, idempotent, a race tried again), save-state (an orphan
first, then a child), and the workflow's wiring (the switch, permissions, no secret on a command line).
Run: python3 tests/test_land_audit.py"""
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
TOOL = ROOT / 'tools/land_audit.py'
spec = importlib.util.spec_from_file_location('land_audit', TOOL)
la = importlib.util.module_from_spec(spec)
spec.loader.exec_module(la)
FAILS = []
BOT = la.BOT_EMAIL


def check(cond, msg):
    if not cond:
        FAILS.append(msg)
        print('FAIL:', msg, file=sys.stderr)


def sh(*args, cwd=None, env=None, data=None, ok=True):
    r = subprocess.run(args, cwd=cwd, env=env, input=data, capture_output=True, text=True, timeout=300)
    if ok and r.returncode:
        raise RuntimeError(f'{args}: {r.stderr}')
    return r


def read(path):
    try:
        return Path(path).read_text()
    except OSError:
        return ''


def run_tool(*args, env=None):
    return subprocess.run([sys.executable, '-I', str(TOOL), *args], capture_output=True, text=True, timeout=600,
                          env=env or os.environ.copy())


fx = Path(tempfile.mkdtemp())
try:
    base_env = dict(os.environ, GIT_AUTHOR_NAME='t', GIT_AUTHOR_EMAIL='t@t', GIT_COMMITTER_NAME='t',
                    GIT_COMMITTER_EMAIL='t@t', GIT_CONFIG_NOSYSTEM='1', LAND_AUDIT_STOP_SLEEP='0')
    # the sandbox, stubbed: bubblewrap's options logged and skipped (the test binds every path to itself), the command
    # run with the environment it sets (and CHECK_LOG, for the fake check.sh)
    bwrap = fx / 'bwrap'
    bwrap.write_text('''#!/usr/bin/env bash
printf '%s\\n' "$*" >> "$BWRAP_LOG"
e=(); d=.
while (( $# )); do
  case $1 in
    --unshare-all|--die-with-parent|--new-session|--clearenv) shift ;;
    --bind|--ro-bind|--symlink) shift 3 ;;
    --proc|--dev|--tmpfs) shift 2 ;;
    --chdir) d=$2; shift 2 ;;
    --setenv) e+=("$2=$3"); shift 3 ;;
    *) break ;;
  esac
done
cd "$d" && exec env -i "${e[@]}" CHECK_LOG="$CHECK_LOG" "$@"
''')
    os.chmod(bwrap, 0o755)
    os.environ.update(base_env)
    origin = fx / 'origin.git'
    sh('git', 'init', '-q', '--bare', '-b', 'main', str(origin))
    for k, v in (('uploadpack.allowFilter', 'true'), ('uploadpack.allowAnySHA1InWant', 'true')):
        sh('git', '-C', str(origin), 'config', k, v)
    seed = fx / 'seed'
    sh('git', 'init', '-q', '-b', 'main', str(seed))
    (seed / 'tools').mkdir()
    (seed / 'data').mkdir()
    (seed / 'statements').mkdir()
    (seed / 'proofs').mkdir()
    shutil.copy(ROOT / 'tools/proof_checkout.py', seed / 'tools/proof_checkout.py')
    (seed / 'data/catalog.json').write_text(json.dumps({'meta': {'upstreamCommit': 'a' * 40}}))
    # the fake stock checker: the verdict from the file's own words (ACCEPT, REJECT, SLOW: sleeps, NOVERDICT: none,
    # TIMEOUT: check.sh's own "timeout: over 30 minutes"); the prerequisite must be there (lint prerequisites written)
    (seed / 'tools/check.sh').write_text('''#!/usr/bin/env bash
f=$1; out=$2; echo "$f ${OMA_CHECK_GIT_SOURCE:-} $PWD" >> "$CHECK_LOG"
[ -f "$f" ] || { echo '{"verdict":"fault","reason":"no file"}' > "$out"; exit 2; }
case "$f" in proofs/*) s=statements/$(basename "$f"); [ -f "$s" ] || { echo '{"verdict":"rejected","reason":"lint: no statement"}' > "$out"; exit 1; } ;; esac
if grep -q SLOW "$f"; then sleep 30; fi
if grep -q NOVERDICT "$f"; then echo "sandbox: boom" >&2; exit 2; fi
if grep -q NEEDORIG "$f"; then s=statements/$(basename "$f"); grep -q changed "$s" && { echo '{"verdict":"rejected","reason":"does not compile"}' > "$out"; exit 1; }; fi
if grep -q TIMEOUT "$f"; then echo '{"verdict":"rejected","reason":"timeout: over 30 minutes"}' > "$out"; exit 1; fi
if grep -q REJECT "$f"; then echo '{"verdict":"rejected","reason":"does not compile"}' > "$out"; exit 1; fi
echo '{"verdict":"accepted","reason":"kernel accepted"}' > "$out"
''')
    os.chmod(seed / 'tools/check.sh', 0o755)
    (seed / 'statements/s1.lean').write_text('s1\n')
    (seed / '.github').mkdir()
    (seed / '.github/land-audit').write_text('on\n')   # (round 5: stop reads the switch on main right before writing)
    sh('git', 'add', '-A', cwd=seed)
    sh('git', 'commit', '-qm', 'main', cwd=seed)
    sh('git', 'push', '-q', f'file://{origin}', 'main', cwd=seed)
    c0 = sh('git', 'rev-parse', 'HEAD', cwd=seed).stdout.strip()
    bot = dict(base_env, GIT_COMMITTER_NAME='github-actions[bot]', GIT_COMMITTER_EMAIL=BOT,
               GIT_AUTHOR_NAME='github-actions[bot]', GIT_AUTHOR_EMAIL=BOT)

    def land(files, message, env=bot, second=None):
        for p, text in files.items():
            (seed / p).parent.mkdir(parents=True, exist_ok=True)
            (seed / p).write_text(text)
        sh('git', 'add', '-A', cwd=seed)
        tree = sh('git', 'write-tree', cwd=seed).stdout.strip()
        parents = ['-p', 'HEAD'] + (['-p', second] if second else [])
        c = sh('git', 'commit-tree', tree, *parents, '-m', message, cwd=seed, env=env).stdout.strip()
        sh('git', 'reset', '-q', '--soft', c, cwd=seed)
        sh('git', 'push', '-q', f'file://{origin}', 'main', cwd=seed)
        return c

    def head_commit(text):   # a pull request's head: a commit off main
        h = sh('git', 'commit-tree', sh('git', 'write-tree', cwd=seed).stdout.strip(), '-p', 'HEAD', '-m', text,
               cwd=seed).stdout.strip()
        sh('git', 'push', '-q', f'file://{origin}', f'{h}:refs/heads/pr-{text}', cwd=seed)
        return h

    # landings: [site] with two marked files (one marked file not in the commit: a forged line), a [site] landing by
    # another committer (not believed), a check-mode [site] landing (no line), and [batch] landings
    c1 = land({'statements/s2.lean': 's2 ACCEPT\n', 'proofs/s1.lean': 'p1 REJECT\n', 'statements/s3.lean': 's3\n'},
              '[site] 3 files (claim c1)\n\nReceipt: 1 statements/s2.lean a\nReceipt: 2 proofs/s1.lean b\n'
              'Receipt: 3 statements/s3.lean c\nLand-audit: leanfast statements/s2.lean\n'
              'Land-audit: leanfast proofs/s1.lean\nLand-audit: leanfast statements/zz.lean\nSubmitted-by: a\n')
    c2 = land({'statements/s4.lean': 's4\n'}, '[site] 1 files (claim c2)\n\nReceipt: 4 statements/s4.lean x\n'
              'Land-audit: leanfast statements/s4.lean\n', env=base_env)
    c3 = land({'statements/s5.lean': 's5\n'}, '[site] 1 files (claim c3)\n\nReceipt: 5 statements/s5.lean y\n')
    h7 = head_commit('h7')
    c4 = land({'statements/s7.lean': 's7 TIMEOUT\n'}, 'statements/s7.lean (#7)', second=h7)
    h8 = head_commit('h8')
    c5 = land({'statements/s8.lean': 's8 ACCEPT\n'}, 'statements/s8.lean (#8)', second=h8)   # (checked by check-proof)
    c6 = land({'statements/s9.lean': 's9 NOVERDICT\n'}, 'statements/s9.lean (#9)')            # (one parent: the API)
    main1 = c6
    hx = head_commit('hx')   # (never merged: off main)

    mirror = fx / 'mirror.git'
    sh('git', 'clone', '-q', '--bare', f'file://{origin}', str(mirror))
    census = fx / 'census.jsonl'
    census.write_text(''.join(json.dumps(r) + '\n' for r in [
        dict(pr=7, head=h7, verdict='accepted', checker='remote', t=1000),
        dict(pr=8, head=h8, verdict='accepted', t=1000),                         # (stock: not audited)
        dict(pr=9, head='b' * 40, verdict='accepted', checker='remote', t=1000),  # (one-parent landing: by number)
        dict(pr=10, head='c' * 40, verdict='rejected', checker='remote', t=1000),
        'junk']))

    # ---- plan ----
    st0, p1 = fx / 'st0', fx / 'p1'
    st0.mkdir()
    r = run_tool('plan', '--repo', str(mirror), '--state', str(st0), '--out', str(p1), '--main', main1,
                 '--census', str(census), '--start-at', c0, '--max-items', '10', '--per-job', '2', '--now', '2000')
    check(r.returncode == 0, f'plan: {r.stderr}')
    plan1 = la.jsonl(p1 / 'plan.jsonl')
    got = sorted((x['source'], x['commit'], x.get('path') or '', x.get('pr') or 0) for x in plan1)
    want = sorted([('site', c1, 'statements/s2.lean', 0), ('site', c1, 'proofs/s1.lean', 0),
                   ('site', c1, 'statements/zz.lean', 0), ('batch-remote', c4, '', 7), ('batch-remote', c6, '', 9)])
    check(got == want, f'plan items: {got}')
    check((p1 / 'cursor').read_text().strip() == main1, 'plan: the cursor moves to main')
    check(json.loads((p1 / 'shards.json').read_text()) == [0, 1, 2], f"shards: {(p1 / 'shards.json').read_text()}")
    check(not any(x['commit'] in (c2, c3, c5) for x in plan1), 'plan: another committer, a check-mode landing or a stock PR audited')
    # (the cap: 2 items planned, 3 left: backlog)
    p1b = fx / 'p1b'
    run_tool('plan', '--repo', str(mirror), '--state', str(st0), '--out', str(p1b), '--main', main1, '--census',
             str(census), '--start-at', c0, '--max-items', '2', '--per-job', '4', '--now', '2000')
    check(len(la.jsonl(p1b / 'plan.jsonl')) == 2 and (p1b / 'backlog').read_text().strip() == '3', 'plan: the cap')
    # (the scan cap: the OLDEST commits first, the cursor at the last one read; the next plan reads on from there)
    p1s, p1t = fx / 'p1s', fx / 'p1t'
    run_tool('plan', '--repo', str(mirror), '--state', str(st0), '--out', str(p1s), '--main', main1, '--census',
             str(census), '--start-at', c0, '--scan-max', '1', '--now', '2000')
    check((p1s / 'cursor').read_text().strip() == c1 and len(la.jsonl(p1s / 'queue.jsonl')) == 3, 'plan: the scan cap reads the oldest first')
    run_tool('plan', '--repo', str(mirror), '--state', str(p1s), '--out', str(p1t), '--main', main1, '--census',
             str(census), '--now', '2000')
    check((p1t / 'cursor').read_text().strip() == main1 and len(la.jsonl(p1t / 'queue.jsonl')) == 5, 'plan: the scan resumes at the cursor')
    # (round 3: a first run with no start_at never begins at main, which would skip what landed since the audit's own
    # landing: FATAL, nothing scanned, no cursor; the workflow gives the commit that added land-audit.yml)
    p1c = fx / 'p1c'
    run_tool('plan', '--repo', str(mirror), '--state', str(st0), '--out', str(p1c), '--main', main1, '--now', '2000')
    check(la.jsonl(p1c / 'plan.jsonl') == [] and (p1c / 'FATAL').exists() and 'first run needs start_at' in read(p1c / 'FATAL')
          and not (p1c / 'cursor').exists(), f"plan: a first run without start_at: {read(p1c / 'FATAL')!r}")
    # (a cursor not on main: FATAL, nothing scanned, the state kept)
    stx, pxx = fx / 'stx', fx / 'pxx'
    stx.mkdir()
    (stx / 'cursor').write_text(hx + '\n')
    run_tool('plan', '--repo', str(mirror), '--state', str(stx), '--out', str(pxx), '--main', main1, '--now', '2000')
    check((pxx / 'FATAL').exists() and (pxx / 'cursor').read_text().strip() == hx and la.jsonl(pxx / 'plan.jsonl') == [],
          'plan: a cursor off main is FATAL and kept')

    # ---- audit ----
    ws = fx / 'ws'
    sh('git', 'clone', '-q', '--filter=blob:none', '--no-checkout', f'file://{origin}', str(ws))
    sh('git', '-C', str(ws), 'sparse-checkout', 'set', 'tools', 'data', 'statements', 'reductions')
    sh('git', '-C', str(ws), 'checkout', '-q', 'main')
    (fx / 'pin').write_text('a' * 40 + '\n')
    (fx / 'work').mkdir()
    env = dict(base_env, CHECK_LOG=str(fx / 'check.log'), BWRAP_LOG=str(fx / 'bwrap.log'))
    rej_shard = str(next(x['shard'] for x in plan1 if x.get('path') == 'proofs/s1.lean'))
    for shard in ('0', '1', '2'):
        r = run_tool('audit', '--ws', str(ws), '--plan', str(p1 / 'plan.jsonl'), '--shard', shard, '--results',
                     str(fx / f'results-{shard}.jsonl'), '--work', str(fx / 'work'), '--pin', str(fx / 'pin'),
                     '--check-timeout', '20', '--bwrap', str(bwrap), env=env)
        # (the shard with the rejection ends there, exit 3, so the matrix stops; its file after it is not run)
        check(r.returncode == (3 if shard == rej_shard else 0), f'audit {shard}: {r.returncode} {r.stderr}')
    res = {}
    for shard in ('0', '1', '2'):
        for x in la.jsonl(fx / f'results-{shard}.jsonl'):
            res[(x['commit'], x.get('path'))] = x
    # (the file after the rejection in its job is not run; elsewhere it is checked)
    order = [(x['shard'], k) for k, x in enumerate(plan1)]
    s1k = next(k for k, x in enumerate(plan1) if x.get('path') == 'proofs/s1.lean')
    s2k = next(k for k, x in enumerate(plan1) if x.get('path') == 'statements/s2.lean')
    s2_notrun = plan1[s2k]['shard'] == plan1[s1k]['shard'] and s2k > s1k
    check(res.get((c1, 'statements/s2.lean'), {}).get('cls') == ('notrun' if s2_notrun else 'accepted'),
          f"audit after a rejection: {res.get((c1, 'statements/s2.lean'))} {order}")
    check(res.get((c1, 'proofs/s1.lean'), {}).get('cls') == 'rejected', f"audit reject: {res.get((c1, 'proofs/s1.lean'))}")
    check(res.get((c1, 'statements/zz.lean'), {}).get('cls') == 'skip', f"audit forged line: {res.get((c1, 'statements/zz.lean'))}")
    check(res.get((c4, 'statements/s7.lean'), {}).get('cls') == 'timeout', f"audit timeout: {res}")
    check(res.get((c6, 'statements/s9.lean'), {}).get('cls') == 'fault', f"audit no verdict: {res}")
    log = (fx / 'check.log').read_text().split('\n')
    check(f'proofs/s1.lean  {ws}' in log, f'check.sh run in the checkout, in the sandbox: {log}')
    bw = (fx / 'bwrap.log').read_text()
    check('--unshare-all' in bw and '--clearenv' in bw and f'--ro-bind {ws} {ws}' in bw and f'--bind {ws} ' not in bw
          and str(fx / 'results-') not in bw, f'audit: bubblewrap, the checkout read-only, the results outside: {bw[:600]}')
    leftover = sh('git', '-C', str(ws), 'status', '--porcelain', '--untracked-files=all').stdout.strip()
    check(not leftover and not (ws / 'proofs/s1.lean').exists(), f'audit: files left in the checkout: {leftover}')
    # (a pin that differs: a fault, no check)
    (fx / 'pin2').write_text('d' * 40 + '\n')
    run_tool('audit', '--ws', str(ws), '--plan', str(p1 / 'plan.jsonl'), '--shard', '0', '--results',
             str(fx / 'res-pin.jsonl'), '--work', str(fx / 'work'), '--pin', str(fx / 'pin2'), '--bwrap', str(bwrap), env=env)
    check(all(x['cls'] in ('fault', 'skip') for x in la.jsonl(fx / 'res-pin.jsonl')), 'audit: a different pin is a fault')
    # (the classification)
    check(la.classify({'verdict': 'rejected', 'reason': 'does not compile (exit 137: killed)'}, 1) == 'timeout', 'kill')
    check(la.classify(None, 124) == 'timeout' and la.classify(None, 2) == 'fault', 'no verdict')
    check(la.classify({'verdict': 'fault'}, 2) == 'fault' and la.classify({'verdict': 'rejected', 'reason': 'lint: x'}, 1) == 'rejected', 'cls')

    # ---- record ----
    o1 = fx / 'o1'
    results = [str(fx / f'results-{s}.jsonl') for s in '012']
    r = run_tool('record', '--state', str(p1), '--plan', str(p1 / 'plan.jsonl'), '--out', str(o1), '--run-url', 'R1',
                 '--now', '3000', *results)
    check(r.returncode == 0, f'record: {r.stderr}')
    mm = json.loads((o1 / 'mismatch.json').read_text()) if (o1 / 'mismatch.json').exists() else {}
    check(mm.get('path') == 'proofs/s1.lean' and mm.get('commit') == c1 and mm.get('leanfast') == 'accepted'
          and mm.get('stock') == 'rejected', f'record: the MISMATCH {mm}')
    q = la.jsonl(o1 / 'queue.jsonl')
    check(sorted((x['commit'], x['tries']) for x in q) == sorted([(c4, 1), (c6, 1)] + ([(c1, 0)] if s2_notrun else [])),
          f'record: retries, not run {q}')
    check(json.loads((o1 / 'stop-pending.json').read_text()).get('path') == 'proofs/s1.lean', 'record: the stop pending')
    check((o1 / 'cursor').read_text().strip() == main1, 'record: the cursor kept')
    logt = (o1 / 'log.tsv').read_text()
    check('\tMISMATCH\tsite\t' + c1 + '\tproofs/s1.lean' in logt and 'notrun' not in logt and 'retry-timeout' in logt
          and 'retry-fault' in logt and '\tskip\t' in logt, f'record: log {logt}')
    check(len((o1 / 'mismatch.tsv').read_text().splitlines()) == 1, 'record: mismatch.tsv')
    # (second run: the timeout and the fault tried once more, still bad: reported, dropped, never a MISMATCH)
    p2 = fx / 'p2'
    run_tool('plan', '--repo', str(mirror), '--state', str(o1), '--out', str(p2), '--main', main1, '--census',
             str(census), '--now', '4000')
    plan2 = [x for x in la.jsonl(p2 / 'plan.jsonl') if x['commit'] != c1]
    check(sorted(x['commit'] for x in plan2) == sorted([c4, c6]), f'plan 2: the retries {plan2}')
    for x in plan2:
        x.pop('shard')
    (fx / 'r2').mkdir()
    write = fx / 'r2' / 'results-0.jsonl'
    write.write_text(''.join(json.dumps(dict(id=x['id'], cls='timeout', reason='timeout: over 30 minutes')) + '\n' for x in plan2))
    o2 = fx / 'o2'
    for f in ('log.tsv', 'mismatch.tsv'):
        shutil.copy(o1 / f, p2 / f)
    run_tool('record', '--state', str(p2), '--plan', str(p2 / 'plan.jsonl'), '--out', str(o2), '--now', '5000', str(write))
    q2 = la.jsonl(o2 / 'queue.jsonl')
    check(not (o2 / 'mismatch.json').exists() and sorted(x['commit'] for x in q2 if x.get('unresolved') == 'timeout') == sorted([c4, c6])
          and all(x['not_before'] == 5000 + la.UNRESOLVED_RETRY_S for x in q2 if x.get('unresolved')),
          f'record 2: no trip; kept unresolved until the stock check accepts: {q2}')
    check((o2 / 'log.tsv').read_text().count('unresolved-timeout') == 2, 'record 2: reported unresolved')
    al = (o2 / 'alerts.md').read_text() if (o2 / 'alerts.md').exists() else ''
    check(al.count('timed out again') == 2, f'record 2: a double timeout alerts: {al}')
    check(len((o2 / 'mismatch.tsv').read_text().splitlines()) == 1, 'record 2: mismatch.tsv kept')
    # (an audit job lost: no result is a fault, retried)
    o3 = fx / 'o3'
    run_tool('record', '--state', str(p1), '--plan', str(p1 / 'plan.jsonl'), '--out', str(o3), '--now', '3000')
    check(len(la.jsonl(o3 / 'queue.jsonl')) == 5 and not (o3 / 'mismatch.json').exists(), 'record: no results, all retried')

    # ---- an accept learnt late, a landing scanned before: still matched (and once only) ----
    h11 = head_commit('h11')
    c11 = land({'statements/s11.lean': 's11\n'}, 'statements/s11.lean (#11)', second=h11)
    sh('git', '-C', str(mirror), 'fetch', '-q', 'origin', '+main:main')
    p3 = fx / 'p3'
    run_tool('plan', '--repo', str(mirror), '--state', str(o2), '--out', str(p3), '--main', c11, '--now', '6000')
    check(not [x for x in la.jsonl(p3 / 'plan.jsonl') if x['commit'] == c11], 'late: nothing before the accept is known')
    census2 = fx / 'census2.jsonl'
    census2.write_text(json.dumps(dict(pr=11, head=h11, verdict='accepted', checker='remote', t=5900)) + '\n')
    p4 = fx / 'p4'
    run_tool('plan', '--repo', str(mirror), '--state', str(p3), '--out', str(p4), '--main', c11, '--census', str(census2), '--now', '6100')
    check([(x['commit'], x['pr']) for x in la.jsonl(p4 / 'plan.jsonl') if x['commit'] == c11] == [(c11, 11)], f"late accept: {la.jsonl(p4 / 'plan.jsonl')}")
    p5 = fx / 'p5'
    run_tool('plan', '--repo', str(mirror), '--state', str(p4), '--out', str(p5), '--main', c11, '--census', str(census2), '--now', '6200')
    check(len([x for x in la.jsonl(p5 / 'queue.jsonl') if x['commit'] == c11]) == 1, 'late accept: queued once')
    # (72 hours on: the indexes forget)
    p6 = fx / 'p6'
    import time
    run_tool('plan', '--repo', str(mirror), '--state', str(p5), '--out', str(p6), '--main', c11, '--now', str(int(time.time()) + 73 * 3600))
    check(la.jsonl(p6 / 'remote.jsonl') == [] and la.jsonl(p6 / 'prs.jsonl') == [], 'the indexes expire')

    # ---- stop ----
    rec = fx / 'rec'
    sh('git', 'clone', '-q', '--filter=blob:none', '--depth', '1', '--no-checkout', f'file://{origin}', str(rec))
    (fx / 'stop.txt').write_text(la.stop_text(mm, 'R1'))
    (fx / 'sw').mkdir()
    r = run_tool('stop', '--repo', str(rec), '--text', str(fx / 'stop.txt'), '--work', str(fx / 'sw'))
    check(r.returncode == 0 and 'written on main' in r.stdout, f'stop: {r.stdout} {r.stderr}')
    top = sh('git', '--git-dir', str(origin), 'rev-parse', 'main').stdout.strip()
    stop_txt = sh('git', '--git-dir', str(origin), 'show', f'{top}:.github/land-audit-stop').stdout
    check(stop_txt.startswith('stop ') and 'proofs/s1.lean' in stop_txt and c1 in stop_txt, f'stop text: {stop_txt}')
    changed = sh('git', '--git-dir', str(origin), 'diff-tree', '--no-commit-id', '-r', '--name-only', top).stdout.split()
    check(changed == ['.github/land-audit-stop'] and sh('git', '--git-dir', str(origin), 'rev-parse', f'{top}^').stdout.strip() == c11,
          f'stop: one commit, one file: {changed}')
    check(sh('git', '--git-dir', str(origin), 'log', '-1', '--format=%ce', top).stdout.strip() == BOT, 'stop: the bot identity')
    r = run_tool('stop', '--repo', str(rec), '--text', str(fx / 'stop.txt'), '--work', str(fx / 'sw'))
    check(r.returncode == 0 and 'already on main' in r.stdout and
          sh('git', '--git-dir', str(origin), 'rev-parse', 'main').stdout.strip() == top, 'stop: idempotent')
    # (a race: main moves between the fetch and the push once; tried again on the new main)
    sh('git', '--git-dir', str(origin), 'update-ref', 'refs/heads/main', c11)
    hook = origin / 'hooks/pre-receive'
    hook.write_text(f'''#!/usr/bin/env bash
[ -e "{fx}/raced" ] && exit 0
touch "{fx}/raced"; echo "! [rejected] main -> main (fetch first)" >&2; exit 1
''')
    os.chmod(hook, 0o755)
    # (another date: not the very commit written above, which this shallow clone holds with no parent)
    later = dict(os.environ, GIT_COMMITTER_DATE='@2000000000 +0000')
    r = run_tool('stop', '--repo', str(rec), '--text', str(fx / 'stop.txt'), '--work', str(fx / 'sw'), env=later)
    check(r.returncode == 0 and 'try 1' in r.stderr, f'stop: a race tried again: {r.stdout} {r.stderr}')
    hook.write_text('#!/usr/bin/env bash\necho "protected branch hook declined" >&2; exit 1\n')
    sh('git', '--git-dir', str(origin), 'update-ref', 'refs/heads/main', c11)
    r = run_tool('stop', '--repo', str(rec), '--text', str(fx / 'stop.txt'), '--work', str(fx / 'sw'), env=later)
    check(r.returncode == 3, f'stop: a refusal (not a race) is exit 3 (another token): {r.returncode}')
    hook.unlink()

    # ---- save-state ----
    r = run_tool('save-state', '--repo', str(rec), '--dir', str(o2), '--message', 'land audit (run 1)')
    check(r.returncode == 0, f'save-state: {r.stderr}')
    s1 = sh('git', '--git-dir', str(origin), 'rev-parse', 'land-audit-state').stdout.strip()
    check(sh('git', '--git-dir', str(origin), 'show', f'{s1}:cursor').stdout.strip() == main1, 'save-state: the cursor')
    r = run_tool('save-state', '--repo', str(rec), '--dir', str(p5), '--message', 'land audit (run 2)')
    s2 = sh('git', '--git-dir', str(origin), 'rev-parse', 'land-audit-state').stdout.strip()
    check(r.returncode == 0 and sh('git', '--git-dir', str(origin), 'rev-parse', f'{s2}^').stdout.strip() == s1,
          'save-state: a child of the last state')
    check(sh('git', '--git-dir', str(origin), 'rev-parse', 'main').stdout.strip() == c11, 'save-state: main untouched')

    # ==== round 1 (review blockers) =================================================================================
    later2 = dict(os.environ, GIT_COMMITTER_DATE='@2000000100 +0000')
    # (3) a stop push that fails for a reason that may pass (a 5xx) is tried again, with pauses; still failing: exit 1
    # (kept pending, the run red), never 3 (which is for a refusal for good)
    hook.write_text(f'#!/usr/bin/env bash\n[ -e "{fx}/fivexx" ] && exit 0\ntouch "{fx}/fivexx"\n'
                    'echo "error: RPC failed; HTTP 500 curl 22 The requested URL returned error: 500" >&2; exit 1\n')
    os.chmod(hook, 0o755)
    r = run_tool('stop', '--repo', str(rec), '--text', str(fx / 'stop.txt'), '--work', str(fx / 'sw'), env=later2)
    check(r.returncode == 0 and 'try 1' in r.stderr, f'stop: a 5xx tried again: {r.returncode} {r.stderr[-300:]}')
    sh('git', '--git-dir', str(origin), 'update-ref', 'refs/heads/main', c11)
    hook.write_text('#!/usr/bin/env bash\necho "remote: Internal Server Error (HTTP 502)" >&2; exit 1\n')
    r = run_tool('stop', '--repo', str(rec), '--text', str(fx / 'stop.txt'), '--work', str(fx / 'sw'),
                 env=dict(later2, LAND_AUDIT_STOP_TRIES='3'))
    check(r.returncode == 1 and 'try 3' in r.stderr, f'stop: 5xx every time: pending (1), not 3: {r.returncode}')
    hook.unlink()
    # (a stop pending in the state is carried by every record until the workflow has it on main; shadow: none owed)
    stp, outp = fx / 'stp', fx / 'outp'
    stp.mkdir()
    (stp / 'stop-pending.json').write_text(json.dumps(mm) + '\n')
    write_jsonl_ = la.write_jsonl
    write_jsonl_(stp / 'plan.jsonl', [])
    r = run_tool('record', '--state', str(stp), '--plan', str(stp / 'plan.jsonl'), '--out', str(outp), '--now', '1')
    check(r.returncode == 0 and json.loads((outp / 'stop-pending.json').read_text()).get('commit') == c1, 'record: a pending stop is kept')
    osh = fx / 'osh'
    run_tool('record', '--state', str(p1), '--plan', str(p1 / 'plan.jsonl'), '--out', str(osh), '--now', '3000',
             '--mode', 'shadow', *results)
    check((osh / 'mismatch.json').exists() and not (osh / 'stop-pending.json').exists(), 'record: shadow owes no stop')

    # (4) the merger's own landing of a checking server's accept names it on a "Land-audit: leanfast <path> <env>" line:
    # queued from the commit alone, with no census; a line in a landing by anyone but the bot is not believed. The census
    # (several artifacts' files) still covers the landings that cannot carry the line.
    e12 = sh('git', 'rev-parse', 'HEAD', cwd=seed).stdout.strip()
    h12, h13 = head_commit('h12'), head_commit('h13')
    c12 = land({'statements/s12.lean': 's12\n'}, f'statements/s12.lean (#12)\n\nLand-audit: leanfast statements/s12.lean {e12}', second=h12)
    c13 = land({'statements/s13.lean': 's13\n'}, 'statements/s13.lean (#13)\n\nLand-audit: leanfast statements/s13.lean',
               env=base_env, second=h13)
    h14, h15 = head_commit('h14'), head_commit('h15')
    c14 = land({'statements/s14.lean': 's14\n'}, 'statements/s14.lean (#14)', second=h14)
    c15 = land({'statements/s15.lean': 's15\n'}, 'statements/s15.lean (#15)')
    sh('git', '-C', str(mirror), 'fetch', '-q', 'origin', '+main:main')
    st4 = fx / 'st4'
    st4.mkdir()
    (st4 / 'cursor').write_text(c11 + '\n')
    cz1, cz2 = fx / 'census-1.jsonl', fx / 'census-2.jsonl'
    cz1.write_text(json.dumps(dict(pr=14, head=h14, verdict='accepted', checker='remote', t=9000, env_commit=e12)) + '\n')
    cz2.write_text(json.dumps(dict(pr=15, head='e' * 40, verdict='accepted', checker='remote', t=9000)) + '\n')
    p40 = fx / 'p40'
    r = run_tool('plan', '--repo', str(mirror), '--state', str(st4), '--out', str(p40), '--main', c15, '--now', '9100',
                 '--census', str(cz1), str(cz2))
    got = sorted((x['commit'], x['pr'], x.get('env', '')) for x in la.jsonl(p40 / 'plan.jsonl'))
    check(r.returncode == 0 and got == sorted([(c12, 12, e12), (c14, 14, e12), (c15, 15, '')]),
          f'plan: the commit line, and every census file: {got} {r.stderr}')
    check(not any(x['commit'] == c13 for x in la.jsonl(p40 / 'queue.jsonl')), 'plan: a line not by the bot is not believed')
    # (git_merge.sh writes that line: tools/git_merge.sh's message, set by tools/verdict_one.sh from the verdict)
    gm = (ROOT / 'tools/git_merge.sh').read_text()
    check('Land-audit: leanfast $FPATH $LAND_AUDIT_REMOTE' in gm, 'git_merge.sh names a remote accept')
    # (the census artifacts: every one not read yet, oldest first, from a trusted batch-check run on main only; a fork's
    # newer artifact does not hide them; read once)
    ghd = fx / 'gh'
    ghd.mkdir()
    (ghd / 'gh').write_text('''#!/usr/bin/env python3
import io, json, os, sys, zipfile
d = os.path.dirname(os.path.abspath(sys.argv[0])); a = sys.argv[1:]
open(os.path.join(d, 'log'), 'a').write(' '.join(a) + '\\n')
url = a[2] if a[1] == '--paginate' else a[1]
if 'artifacts?name=bcensus' in url:
    sys.stdout.write(open(os.path.join(d, 'list.tsv')).read())
elif '/actions/runs/' in url:
    rid = url.rsplit('/', 1)[1]
    if rid in open(os.path.join(d, 'trusted')).read().split():
        print(rid)
elif url.endswith('/zip'):
    aid = url.split('/')[-2]
    p = os.path.join(d, aid + '.jsonl')
    if not os.path.exists(p):
        sys.exit(1)
    b = io.BytesIO()
    with zipfile.ZipFile(b, 'w') as z:
        z.writestr('verdicts.jsonl', open(p).read())
    sys.stdout.buffer.write(b.getvalue())
''')
    os.chmod(ghd / 'gh', 0o755)
    (ghd / 'trusted').write_text('101\n')
    (ghd / 'list.tsv').write_text('1\t2026-01-01T00:00:00Z\t101\tmain\n2\t2026-01-01T00:30:00Z\t102\tmain\n'
                                  '3\t2026-01-01T00:40:00Z\t103\tfeature\n4\t2026-01-01T01:00:00Z\t101\tmain\n'
                                  '5\t2026-01-01T01:10:00Z\t102\tmain\n')
    for aid in ('1', '2', '4', '5'):
        (ghd / f'{aid}.jsonl').write_text(json.dumps(dict(pr=int(aid), head='f' * 40, verdict='accepted', checker='remote', t=1)) + '\n')
    stc, cso = fx / 'stc', fx / 'cso'
    stc.mkdir()
    (stc / 'census-seen.json').write_text('{}\n')
    r = run_tool('census-fetch', '--repo-name', 'o/r', '--state', str(stc), '--out', str(cso), '--gh', str(ghd / 'gh'),
                 '--now', '100000')
    check(r.returncode == 0 and sorted(f.name for f in cso.iterdir()) == ['census-1.jsonl', 'census-4.jsonl'],
          f'census: every trusted artifact since the last read, not just the newest: {sorted(f.name for f in cso.iterdir())} {r.stdout}')
    (stc / 'census-seen.json').write_text((stc / 'census-seen.next.json').read_text())
    cso2 = fx / 'cso2'
    run_tool('census-fetch', '--repo-name', 'o/r', '--state', str(stc), '--out', str(cso2), '--gh', str(ghd / 'gh'), '--now', '100000')
    check(not cso2.exists() or not list(cso2.iterdir()), 'census: read once')
    stc1, cso3 = fx / 'stc1', fx / 'cso3'
    stc1.mkdir()
    run_tool('census-fetch', '--repo-name', 'o/r', '--state', str(stc1), '--out', str(cso3), '--gh', str(ghd / 'gh'), '--now', '100000')
    # (round 2: a first run reads every trusted artifact too, each one's run checked before it is chosen)
    check(sorted(f.name for f in cso3.iterdir()) == ['census-1.jsonl', 'census-4.jsonl'] and 'census-seen.next.json' in os.listdir(stc1),
          f'census: a first run reads every trusted artifact: {sorted(f.name for f in cso3.iterdir())}')

    # (5) results: a line is believed only in its own shard's file; two lines for one file are a fault; any other file
    # name is ignored
    st5, o5 = fx / 'st5', fx / 'o5'
    st5.mkdir()
    ia = dict(id='site:a:proofs/a.lean::', source='site', commit='a' * 40, path='proofs/a.lean', tries=0)
    ib = dict(id='site:b:proofs/b.lean::', source='site', commit='b' * 40, path='proofs/b.lean', tries=0)
    la.write_jsonl(st5 / 'queue.jsonl', [ia, ib])
    la.write_jsonl(st5 / 'plan.jsonl', [dict(ia, shard=0), dict(ib, shard=1)])
    rs = fx / 'rs5'
    rs.mkdir()
    la.write_jsonl(rs / 'results-0.jsonl', [dict(id=ia['id'], cls='accepted', verdict='accepted')])
    la.write_jsonl(rs / 'results-1.jsonl', [dict(id=ia['id'], cls='rejected', verdict='rejected'),
                                            dict(id=ib['id'], cls='accepted'), dict(id=ib['id'], cls='accepted')])
    la.write_jsonl(rs / 'other.jsonl', [dict(id=ib['id'], cls='rejected')])
    run_tool('record', '--state', str(st5), '--plan', str(st5 / 'plan.jsonl'), '--out', str(o5), '--now', '1',
             *sorted(str(f) for f in rs.iterdir()))
    lg = (o5 / 'log.tsv').read_text()
    check(not (o5 / 'mismatch.json').exists() and '\tok\tsite\t' + 'a' * 40 in lg and '\tretry-fault\tsite\t' + 'b' * 40 in lg,
          f'record: a line from another shard, duplicates, another file: {lg}')

    # (6) recovery: a cursor off main resumes at start_at; a lost state (its birth tag there) is FATAL (and LOST: the
    # workflow saves nothing over it) unless start_at is given
    p6a = fx / 'p6a'
    r = run_tool('plan', '--repo', str(mirror), '--state', str(stx), '--out', str(p6a), '--main', main1, '--start-at', c0, '--now', '2000')
    check(not (p6a / 'FATAL').exists() and (p6a / 'cursor').read_text().strip() == main1 and len(la.jsonl(p6a / 'queue.jsonl')) == 3,
          f'plan: a cursor off main resumes at start_at: {r.stdout}')
    st6, p6b, p6c = fx / 'st6', fx / 'p6b', fx / 'p6c'
    st6.mkdir()
    run_tool('plan', '--repo', str(mirror), '--state', str(st6), '--out', str(p6b), '--main', main1, '--state-lost', '--now', '2000')
    check((p6b / 'FATAL').exists() and (p6b / 'LOST').exists() and la.jsonl(p6b / 'plan.jsonl') == [] and not (p6b / 'cursor').exists(),
          'plan: a lost state is FATAL, not a new start at main')
    run_tool('plan', '--repo', str(mirror), '--state', str(st6), '--out', str(p6c), '--main', main1, '--state-lost',
             '--start-at', c0, '--now', '2000')
    check(not (p6c / 'FATAL').exists() and (p6c / 'cursor').read_text().strip() == main1, 'plan: a lost state resumes at start_at')
    check(sh('git', '--git-dir', str(origin), 'rev-parse', '-q', '--verify', la.BORN_TAG, ok=False).returncode == 0,
          'save-state: the birth tag')

    # (7) false mismatches: an exit check.sh does not give with its verdict is a fault; a prerequisite lookup that
    # fails is a fault (not a missing statement); rejected at the landing's own prerequisites when one changed on main
    # since the server's check: "prereq changed", no MISMATCH
    check(la.classify({'verdict': 'rejected', 'reason': 'does not compile'}, 2) == 'fault'
          and la.classify({'verdict': 'rejected', 'reason': 'does not compile'}, 127) == 'fault'
          and la.classify({'verdict': 'rejected', 'reason': 'does not compile'}, 126) == 'fault'
          and la.classify({'verdict': 'accepted'}, 1) == 'fault'
          and la.classify({'verdict': 'rejected', 'reason': 'does not compile'}, 1) == 'rejected', 'classify: exits')
    land({'statements/q0.lean': 'q0\n', 'statements/q1.lean': 'q1\n', 'statements/q2.lean': 'q2\n'}, 'statements q (test)', env=base_env)
    eq = sh('git', 'rev-parse', 'HEAD', cwd=seed).stdout.strip()
    land({'statements/q0.lean': 'q0 changed\n', 'statements/q1.lean': 'q1 changed\n'}, 'statements q0 q1 changed (test)', env=base_env)
    hq0, hq1, hq2 = head_commit('hq0'), head_commit('hq1'), head_commit('hq2')
    cq0 = land({'proofs/q0.lean': 'NEEDORIG\n'}, f'proofs/q0.lean (#20)\n\nLand-audit: leanfast proofs/q0.lean {eq}', second=hq0)
    cq1 = land({'proofs/q1.lean': 'REJECT\n'}, f'proofs/q1.lean (#21)\n\nLand-audit: leanfast proofs/q1.lean {eq}', second=hq1)
    cq2 = land({'proofs/q2.lean': 'REJECT\n'}, f'proofs/q2.lean (#22)\n\nLand-audit: leanfast proofs/q2.lean {eq}', second=hq2)
    pc_src = (seed / 'tools/proof_checkout.py').read_text()
    (seed / 'tools/proof_checkout.py').write_text('import sys\nsys.exit(1)\n')
    hq3 = head_commit('hq3')
    cq3 = land({'proofs/q2b.lean': 'REJECT\n'}, 'proofs/q2b.lean (#23)\n\nLand-audit: leanfast proofs/q2b.lean', second=hq3)
    (seed / 'tools/proof_checkout.py').write_text(pc_src)
    land({}, 'tools back (test)', env=base_env)
    sh('git', '-C', str(mirror), 'fetch', '-q', 'origin', '+main:main')
    st7, p7 = fx / 'st7', fx / 'p7'
    st7.mkdir()
    (st7 / 'cursor').write_text(eq + '\n')
    run_tool('plan', '--repo', str(mirror), '--state', str(st7), '--out', str(p7), '--main',
             sh('git', 'rev-parse', 'HEAD', cwd=seed).stdout.strip(), '--per-job', '1', '--now', '9000')
    res7 = {}
    for x in la.jsonl(p7 / 'plan.jsonl'):
        run_tool('audit', '--ws', str(ws), '--plan', str(p7 / 'plan.jsonl'), '--shard', str(x['shard']), '--results',
                 str(fx / f"r7-{x['shard']}.jsonl"), '--work', str(fx / 'work'), '--bwrap', str(bwrap), env=env)
        for y in la.jsonl(fx / f"r7-{x['shard']}.jsonl"):
            res7[y['commit']] = y
    # (round 2: rejected at the landing's prerequisites, then checked again at the server's (env_commit): accepted
    # there, "prereq-changed" (alerted, unresolved); rejected there too, a real MISMATCH)
    check(res7.get(cq0, {}).get('cls') == 'prereq-changed', f'audit: a prerequisite changed since the check: {res7.get(cq0)}')
    check(res7.get(cq1, {}).get('cls') == 'rejected' and 'changed: statements/q1.lean' in res7.get(cq1, {}).get('reason', ''),
          f'audit: a prerequisite changed, rejected at the server\'s too: a MISMATCH: {res7.get(cq1)}')
    check(res7.get(cq2, {}).get('cls') == 'rejected', f'audit: the same, its prerequisite unchanged: {res7.get(cq2)}')
    check(res7.get(cq3, {}).get('cls') == 'fault' and 'prerequisites could not be listed' in res7.get(cq3, {}).get('reason', ''),
          f'audit: a failed prerequisite lookup: {res7.get(cq3)}')

    st7r, o7r = fx / 'st7r', fx / 'o7r'
    st7r.mkdir()
    i7 = next(x for x in la.jsonl(p7 / 'plan.jsonl') if x['commit'] == cq0)
    la.write_jsonl(st7r / 'queue.jsonl', [{k: v for k, v in i7.items() if k != 'shard'}])
    la.write_jsonl(st7r / 'plan.jsonl', [i7])
    (fx / 'r7rd').mkdir()
    la.write_jsonl(fx / 'r7rd' / f"results-{i7['shard']}.jsonl", [dict(res7.get(cq0, {}), id=i7['id'])])
    run_tool('record', '--state', str(st7r), '--plan', str(st7r / 'plan.jsonl'), '--out', str(o7r), '--now', '9100',
             str(fx / 'r7rd' / f"results-{i7['shard']}.jsonl"))
    q7r = la.jsonl(o7r / 'queue.jsonl')
    check(not (o7r / 'mismatch.json').exists() and [x.get('unresolved') for x in q7r] == ['prereq-changed']
          and 'prerequisites' in read(o7r / 'alerts.md'), f'record: prereq-changed alerted and kept unresolved: {q7r}')
    p7r = fx / 'p7r'
    run_tool('plan', '--repo', str(mirror), '--state', str(o7r), '--out', str(p7r), '--main',
             sh('git', 'rev-parse', 'HEAD', cwd=seed).stdout.strip(), '--now', '999999999')
    check(not any(x['commit'] == cq0 for x in la.jsonl(p7r / 'plan.jsonl')), 'plan: a prereq-changed file is left to an operator')

    # (8) a MISMATCH ends its job at once (exit 3, above) and the matrix stops (fail-fast); the files of the jobs that
    # were cancelled cost no try
    st8, o8 = fx / 'st8', fx / 'o8'
    st8.mkdir()
    la.write_jsonl(st8 / 'queue.jsonl', [ia, ib])
    la.write_jsonl(st8 / 'plan.jsonl', [dict(ia, shard=0), dict(ib, shard=1)])
    (fx / 'r8').mkdir()
    la.write_jsonl(fx / 'r8' / 'results-0.jsonl', [dict(id=ia['id'], cls='rejected', verdict='rejected', reason='does not compile')])
    run_tool('record', '--state', str(st8), '--plan', str(st8 / 'plan.jsonl'), '--out', str(o8), '--now', '1', str(fx / 'r8' / 'results-0.jsonl'))
    q8 = la.jsonl(o8 / 'queue.jsonl')
    check((o8 / 'mismatch.json').exists() and [(x['id'], x['tries']) for x in q8] == [(ib['id'], 0)], f'record: cancelled, no try: {q8}')

    # (10) an unresolved timeout is checked again after UNRESOLVED_RETRY_S, and leaves the list once the stock check
    # accepts it
    p10 = fx / 'p10'
    run_tool('plan', '--repo', str(mirror), '--state', str(o2), '--out', str(p10), '--main', main1,
             '--now', str(5000 + la.UNRESOLVED_RETRY_S + 1))
    plan10 = [x for x in la.jsonl(p10 / 'plan.jsonl') if x['commit'] in (c4, c6)]
    check(len(plan10) == 2, f'plan: unresolved files due again: {plan10}')
    (fx / 'r10').mkdir()
    la.write_jsonl(fx / 'r10' / 'results-0.jsonl', [dict(id=x['id'], cls='accepted', verdict='accepted') for x in la.jsonl(p10 / 'plan.jsonl')])
    o10 = fx / 'o10'
    run_tool('record', '--state', str(p10), '--plan', str(p10 / 'plan.jsonl'), '--out', str(o10), '--now', '99999', str(fx / 'r10' / 'results-0.jsonl'))
    check((o10 / 'log.tsv').read_text().count('ok-resolved') == 2 and la.jsonl(o10 / 'unresolved.jsonl') == [],
          'record: an unresolved file accepted leaves the list')

    # ==== round 2 ====================================================================================================
    # (a) check.sh's exits read closely: "does not compile (exit N)" (not a kill) is a tool failure; "does not compile"
    # with no compiler error in its log is too; with one, the file's own rejection
    check(la.classify({'verdict': 'rejected', 'reason': 'does not compile (exit 3)'}, 1) == 'fault'
          and la.classify({'verdict': 'rejected', 'reason': 'does not compile (exit 127)'}, 1) == 'fault'
          and la.classify({'verdict': 'rejected', 'reason': 'does not compile (exit 137: killed)'}, 1) == 'timeout'
          and la.classify({'verdict': 'rejected', 'reason': 'does not compile', 'log': 'error: lake: unknown package'}, 1) == 'fault'
          and la.classify({'verdict': 'rejected', 'reason': 'does not compile', 'log': 'S.lean:3:4: error: type mismatch'}, 1) == 'rejected'
          and la.classify({'verdict': 'rejected', 'reason': 'compiler reported errors', 'log': 'x'}, 1) == 'rejected',
          'classify: tool failures are faults')
    # (b) a fault keeps the tail of the check's output, and alerts with it
    check('sandbox: boom' in res.get((c6, 'statements/s9.lean'), {}).get('tail', ''), f"audit: the fault's output kept: {res.get((c6, 'statements/s9.lean'))}")
    check('sandbox: boom' in read(o1 / 'alerts.md') and 'retry-fault' in (o1 / 'log.tsv').read_text(),
          f"record: a fault alerted with its output: {read(o1 / 'alerts.md')[:400]}")
    # (c) every file a run checked faulted: ALL-FAULT (the workflow turns the run red), alerted; one good check: not
    st9, o9, o9b = fx / 'st9', fx / 'o9', fx / 'o9b'
    st9.mkdir()
    la.write_jsonl(st9 / 'queue.jsonl', [ia, ib])
    la.write_jsonl(st9 / 'plan.jsonl', [dict(ia, shard=0), dict(ib, shard=0)])
    (fx / 'r9').mkdir()
    la.write_jsonl(fx / 'r9' / 'results-0.jsonl', [dict(id=ia['id'], cls='fault', reason='bwrap: x', tail='no ns'),
                                                   dict(id=ib['id'], cls='fault', reason='bwrap: x')])
    run_tool('record', '--state', str(st9), '--plan', str(st9 / 'plan.jsonl'), '--out', str(o9), '--now', '1', str(fx / 'r9' / 'results-0.jsonl'))
    check((o9 / 'ALL-FAULT').exists() and 'every file this run checked (2) faulted' in read(o9 / 'alerts.md'),
          f"record: every file faulted: red and alerted: {read(o9 / 'alerts.md')[:300]}")
    la.write_jsonl(fx / 'r9' / 'results-0.jsonl', [dict(id=ia['id'], cls='fault', reason='x'), dict(id=ib['id'], cls='accepted')])
    run_tool('record', '--state', str(st9), '--plan', str(st9 / 'plan.jsonl'), '--out', str(o9b), '--now', '1', str(fx / 'r9' / 'results-0.jsonl'))
    check(not (o9b / 'ALL-FAULT').exists(), 'record: one file checked: not all-fault')
    # (d) a fault is never dropped: past its tries it stays on the unresolved list, checked again, alerted every time
    st10, o10b = fx / 'st10', fx / 'o10b'
    st10.mkdir()
    old = dict(ia, tries=10)
    la.write_jsonl(st10 / 'queue.jsonl', [old])
    la.write_jsonl(st10 / 'plan.jsonl', [dict(old, shard=0)])
    la.write_jsonl(fx / 'r9' / 'results-0.jsonl', [dict(id=ia['id'], cls='fault', reason='x')])
    run_tool('record', '--state', str(st10), '--plan', str(st10 / 'plan.jsonl'), '--out', str(o10b), '--now', '1', str(fx / 'r9' / 'results-0.jsonl'))
    q10 = la.jsonl(o10b / 'queue.jsonl')
    check([x.get('unresolved') for x in q10] == ['fault'] and 'could not give its word again' in read(o10b / 'alerts.md'),
          f'record: a fault past its tries kept and alerted: {q10}')
    # (e) a damaged state: the branch there, its cursor missing or not a commit: FATAL (not LOST), never a new start at
    # main; start_at must be on main and not newer than the last cursor known (unless forced)
    for k, bad in enumerate((None, 'garbage\n', hx + '\n')):
        stb, pb = fx / f'stb{k}', fx / f'pb{k}'
        stb.mkdir()
        if bad is not None:
            (stb / 'cursor').write_text(bad)
        r = run_tool('plan', '--repo', str(mirror), '--state', str(stb), '--out', str(pb), '--main', main1, '--state-present', '--now', '2000')
        check(r.returncode == 0 and (pb / 'FATAL').exists() and not (pb / 'LOST').exists() and la.jsonl(pb / 'plan.jsonl') == [],
              f'plan: a damaged cursor ({bad!r}) is FATAL: {r.stdout} {r.stderr[-300:]}')
    stg, pg1, pg2, pg3, pg4 = fx / 'stg', fx / 'pg1', fx / 'pg2', fx / 'pg3', fx / 'pg4'
    stg.mkdir()
    (stg / 'cursor').write_text('garbage\n')
    run_tool('plan', '--repo', str(mirror), '--state', str(stg), '--out', str(pg1), '--main', main1, '--state-present',
             '--last-cursor', c1, '--start-at', c0, '--now', '2000')
    check(not (pg1 / 'FATAL').exists() and read(pg1 / 'cursor').strip() == main1, 'plan: a damaged cursor resumes at an older start_at')
    run_tool('plan', '--repo', str(mirror), '--state', str(stg), '--out', str(pg2), '--main', main1, '--state-present',
             '--last-cursor', c1, '--start-at', c3, '--now', '2000')
    check((pg2 / 'FATAL').exists() and 'last known cursor' in read(pg2 / 'FATAL'), f"plan: a start_at newer than the last cursor: {read(pg2 / 'FATAL')}")
    run_tool('plan', '--repo', str(mirror), '--state', str(stg), '--out', str(pg3), '--main', main1, '--state-present',
             '--last-cursor', c1, '--start-at', c3, '--force-start-at', '--now', '2000')
    check(read(pg3 / 'cursor').strip() == main1 and not (pg3 / 'FATAL').exists(), 'plan: a newer start_at, forced')
    run_tool('plan', '--repo', str(mirror), '--state', str(stg), '--out', str(pg4), '--main', main1, '--state-present',
             '--start-at', hx, '--force-start-at', '--now', '2000')
    check((pg4 / 'FATAL').exists() and 'not on main' in read(pg4 / 'FATAL'), 'plan: a start_at off main, even forced')
    pg5 = fx / 'pg5'
    run_tool('plan', '--repo', str(mirror), '--state', str(st6), '--out', str(pg5), '--main', main1, '--state-lost',
             '--last-cursor', c1, '--start-at', c3, '--now', '2000')
    check((pg5 / 'FATAL').exists() and (pg5 / 'LOST').exists(), 'plan: a lost state, start_at newer than the last cursor')
    # (f) the census: a download that fails is tried again; one that keeps failing is never passed over (not marked
    # read; census-problem.txt, the run red and alerted); a listing that fails is a problem too
    ghd2 = fx / 'gh2'
    shutil.copytree(ghd, ghd2)
    g2 = (ghd2 / 'gh').read_text()
    g2 = g2.replace("elif url.endswith('/zip'):\n    aid = url.split('/')[-2]\n",
        "elif url.endswith('/zip'):\n    aid = url.split('/')[-2]\n"
        "    if aid in open(os.path.join(d, 'broken')).read().split():\n        sys.exit(1)\n"
        "    fl = os.path.join(d, 'flaky.' + aid)\n"
        "    if aid in open(os.path.join(d, 'flaky')).read().split() and not os.path.exists(fl):\n"
        "        open(fl, 'w').close(); sys.exit(1)\n")
    g2 = g2.replace("if 'artifacts?name=bcensus' in url:\n", "if 'artifacts?name=bcensus' in url:\n"
                    "    if os.path.exists(os.path.join(d, 'nolist')):\n        sys.exit(1)\n")
    check('flaky' in g2 and 'nolist' in g2, 'census: the test gh stub patched')
    (ghd2 / 'gh').write_text(g2)
    (ghd2 / 'broken').write_text('4\n')
    (ghd2 / 'flaky').write_text('1\n')
    stf, csf = fx / 'stf', fx / 'csf'
    stf.mkdir()
    cenv = dict(os.environ, LAND_AUDIT_CENSUS_SLEEP='0')
    r = run_tool('census-fetch', '--repo-name', 'o/r', '--state', str(stf), '--out', str(csf), '--gh', str(ghd2 / 'gh'),
                 '--tries', '2', '--now', '100000', env=cenv)
    seen_f = json.loads(read(stf / 'census-seen.next.json') or '{}')
    got_f = sorted(f.name for f in csf.iterdir()) if csf.is_dir() else []
    check(r.returncode == 0 and got_f == ['census-1.jsonl'] and '4' not in seen_f
          and 'fail-4' in seen_f and 'census 4 could not be read' in read(stf / 'census-problem.txt')
          and seen_f.get('2', {}).get('skip') == 'untrusted run',
          f"census: retried, a lasting failure kept unread and said: {got_f} {seen_f} {r.stdout} {r.stderr[-300:]}")
    stn, csn = fx / 'stn', fx / 'csn'
    stn.mkdir()
    (ghd2 / 'nolist').write_text('')
    run_tool('census-fetch', '--repo-name', 'o/r', '--state', str(stn), '--out', str(csn), '--gh', str(ghd2 / 'gh'),
             '--tries', '2', '--now', '100000', env=cenv)
    check('could not be listed' in read(stn / 'census-problem.txt'), 'census: a listing that fails is a problem')
    pcp, ocp = fx / 'pcp', fx / 'ocp'
    run_tool('plan', '--repo', str(mirror), '--state', str(stf), '--out', str(pcp), '--main', main1, '--state-present',
             '--start-at', c0, '--now', '2000')
    check((pcp / 'census-problem.txt').exists(), 'plan: the census problem carried to the record job')
    run_tool('record', '--state', str(pcp), '--plan', str(pcp / 'plan.jsonl'), '--out', str(ocp), '--now', '2000')
    check('census of the batch checker could not be read in full' in read(ocp / 'alerts.md'), 'record: the census problem alerted')
    # (g) a merge-API squash (committer GitHub, one parent) names the file; the main on its line is not believed (the
    # census's is taken); a two-parent one by GitHub is not believed at all
    webflow = dict(base_env, GIT_COMMITTER_NAME='GitHub', GIT_COMMITTER_EMAIL=getattr(la, 'WEBFLOW_EMAIL', 'noreply@github.com'))
    cw1 = land({'statements/w1.lean': 'w1\n'}, f'statements/w1.lean (#31)\n\nLand-audit: leanfast statements/w1.lean {"9" * 40}', env=webflow)
    hw2 = head_commit('hw2')
    cw2 = land({'statements/w2.lean': 'w2\n'}, 'statements/w2.lean (#32)\n\nLand-audit: leanfast statements/w2.lean', env=webflow, second=hw2)
    sh('git', '-C', str(mirror), 'fetch', '-q', 'origin', '+main:main')
    stw, pw = fx / 'stw', fx / 'pw'
    stw.mkdir()
    (stw / 'cursor').write_text(sh('git', 'rev-parse', f'{cw1}^', cwd=seed).stdout.strip() + '\n')
    czw = fx / 'census-w.jsonl'
    czw.write_text(json.dumps(dict(pr=31, head='a' * 40, verdict='accepted', checker='remote', t=9000, env_commit=e12)) + '\n')
    r = run_tool('plan', '--repo', str(mirror), '--state', str(stw), '--out', str(pw), '--main', cw2, '--now', '9100', '--census', str(czw))
    qw = {x['commit']: x for x in la.jsonl(pw / 'queue.jsonl')}
    check(qw.get(cw1, {}).get('env') == e12 and cw2 not in qw, f'plan: a merge-API landing: its file, the census\'s main: {qw} {r.stderr[-300:]}')

    # ---- the switch and the workflow ----
    check(la.mode_of('on\n# x') == 'on' and la.mode_of('shadow') == 'shadow' and la.mode_of('') == 'off'
          and la.mode_of('yes') == 'off' and la.mode_of(' off\n') == 'off', 'mode_of')
    check(la.mode_of((ROOT / '.github/land-audit').read_text()) in ('on', 'shadow', 'off'), 'the switch file reads')
    wf = (ROOT / '.github/workflows/land-audit.yml').read_text()
    check("github.repository == 'lefttosolve2/open-math-agents'" in wf, 'workflow: upstream only')
    check('runs-on: ubuntu-latest' in wf and 'self-hosted' not in wf, 'workflow: hosted runners only')
    check('x-access-token:${' not in wf and 'Bearer $J"' not in wf, 'workflow: no token on a command line')
    audit_job = wf.split('\n  audit:')[1].split('\n  record:')[0]
    check('secrets.' not in audit_job and 'contents: read' in audit_job and 'contents: write' not in audit_job,
          'workflow: the Lean job has no secret and a read-only token')
    check('cancel-in-progress: false' in wf and 'group: land-audit' in wf, 'workflow: one run at a time')
    check('tools/check.sh' in (ROOT / 'tools/land_audit.py').read_text(), 'the stock check.sh is what runs')
    check('$(ls' not in wf and 'results-${{ matrix.shard }}.jsonl' in audit_job and 'fail-fast: true' in audit_job,
          'workflow: the results file only, the list quoted, the matrix stops at a MISMATCH')
    rec_job = wf.split('\n  record:')[1]
    check('stop-pending.json' in rec_job and 'Red while a stop is pending' in rec_job and 'plan/LOST' in rec_job,
          'workflow: a pending stop retried and red; a lost state not saved over')
    check("LAND_AUDIT_PER_JOB || '5'" in wf, 'workflow: 5 files a job')
    check('force_start_at' in wf and '--last-cursor' in wf and '--state-present' in wf and 'out/ALL-FAULT' in rec_job
          and 'plan/census-problem.txt' in rec_job, 'workflow: a damaged state, all-fault and the census problem red')

    # ---- round 3 ----
    # (B) a long Lean log whose error comes early: check.sh keeps only its last 6,000 characters, so the error line is
    # cut off the verdict's log; the auditor's own copy of Lean's messages (the lake wrapper in the sandbox) still sees
    # the error: a rejection (a MISMATCH), not a fault. A long log with no error at all stays a fault.
    import types
    ws3, elan3, work3 = fx / 'ws3', fx / 'elan3', fx / 'work3'
    for d in (ws3 / 'tools', ws3 / 'proofs', elan3 / 'bin', work3):
        d.mkdir(parents=True, exist_ok=True)
    (ws3 / 'tools/check.sh').write_text(r"""#!/usr/bin/env bash
f=$1; out=$2
MSGS="$(timeout 60 lake env lean --json "$f" 2>/dev/null)"; RC=$?
LOG="$(printf '%s\n' "$MSGS" | python3 -I -c '
import json, sys
for line in sys.stdin.read().split("\n"):
    try:
        m = json.loads(line)
        line = m["data"] if m["severity"] == "information" else "%s:%d:%d: %s: %s" % (m["fileName"], m["pos"]["line"], m["pos"]["column"], m["severity"], m["data"])
    except (ValueError, KeyError):
        pass
    print(line)')"
L="$LOG"; [ "${#L}" -le 6000 ] || L="${L: -6000}"
[ $RC -eq 1 ] || { echo "{\"verdict\":\"fault\",\"reason\":\"exit $RC\"}" > "$out"; exit 2; }
python3 -I -c 'import json,sys; print(json.dumps(dict(verdict="rejected", reason="does not compile", log=sys.argv[1])))' "$L" > "$out"
exit 1
""")
    (elan3 / 'bin/lake').write_text(r"""#!/usr/bin/env bash
[[ $1 == env && $2 == lean && $3 == --json ]] || exit 3
grep -q NOERR "$4" || printf '{"severity":"error","pos":{"line":3,"column":4},"fileName":"%s","data":"type mismatch"}\n' "$4"
for i in $(seq 300); do printf '{"severity":"information","pos":{"line":5,"column":0},"fileName":"%s","data":"trace %s ...................."}\n' "$4" "$i"; done
exit 1
""")
    os.chmod(ws3 / 'tools/check.sh', 0o755)
    os.chmod(elan3 / 'bin/lake', 0o755)
    (ws3 / 'proofs/long.lean').write_text('theorem x : False := by simp\n')
    (ws3 / 'proofs/noerr.lean').write_text('NOERR\n')
    a3 = types.SimpleNamespace(oma_fc='', elan_home=str(elan3), bwrap=str(bwrap), check_timeout=60)
    os.environ['BWRAP_LOG'] = str(fx / 'bwrap3.log')
    os.environ['CHECK_LOG'] = str(fx / 'check3.log')
    try:
        got = la.run_check(a3, ws3, work3, 'long', 'proofs/long.lean', __import__('time').time() + 300)
        rc, verdict, tail, errors = got
        check(rc == 1 and isinstance(verdict, dict) and verdict.get('reason') == 'does not compile'
              and not la.ERROR_LINE.search(verdict.get('log', '')) and len(verdict.get('log', '')) <= 6000,
              f'run_check: the long log cut, the error line gone from it (as check.sh keeps it): rc {rc} {str(verdict)[:200]}')
        check(errors == 1, f'run_check: the error counted from Lean\'s own messages, in full: {errors}')
        check(la.classify(verdict, rc) == 'fault' and la.classify(verdict, rc, errors) == 'rejected',
              'classify: a Lean error cut off the log is a rejection, not a fault')
        rc, verdict, tail, errors = la.run_check(a3, ws3, work3, 'noerr', 'proofs/noerr.lean', __import__('time').time() + 300)
        check(rc == 1 and errors == 0 and la.classify(verdict, rc, errors) == 'fault', f'run_check: no error at all is a fault: {errors}')
        bw3 = read(fx / 'bwrap3.log')
        check(f'--ro-bind {work3 / "lake-shim"} {work3 / "lake-shim"}' in bw3 and 'LAND_AUDIT_LEAN_LOG' in bw3,
              f'sandbox: the lake wrapper bound read-only, its copy in the results directory: {bw3[-300:]}')
    except Exception as error:   # (an auditor that does not count Lean's errors)
        check(False, f'run_check: Lean\'s errors not counted: {error!r}')

    # (F) a damaged state (the branch there): a queue file with a bad line, or no queue.jsonl, is red as a damaged
    # cursor is (FATAL, nothing scanned, the state kept), never a queue silently shorter; a start_at resumes
    good_item = dict(id=f'site:{c1}:statements/s2.lean:', source='site', commit=c1, path='statements/s2.lean', tries=0, queued=1)
    for k, files in enumerate(({'queue.jsonl': json.dumps(good_item) + '\n{"id": "x", "sou\n'},
                               {},
                               {'queue.jsonl': json.dumps(good_item) + '\n["not", "an", "object"]\n'},
                               {'queue.jsonl': json.dumps(good_item) + '\n', 'prs.jsonl': 'garbage\n'},
                               {'queue.jsonl': json.dumps(good_item) + '\n', 'remote.jsonl': '{"pr": 1}\n{\n'})):
        stq, pq = fx / f'stq{k}', fx / f'pq{k}'
        stq.mkdir()
        (stq / 'cursor').write_text(c1 + '\n')
        for name, text in files.items():
            (stq / name).write_text(text)
        r = run_tool('plan', '--repo', str(mirror), '--state', str(stq), '--out', str(pq), '--main', main1, '--state-present', '--now', '2000')
        check(r.returncode == 0 and (pq / 'FATAL').exists() and 'damaged' in read(pq / 'FATAL') and la.jsonl(pq / 'plan.jsonl') == []
              and read(pq / 'cursor').strip() == c1 and read(pq / 'queue.jsonl') == files.get('queue.jsonl', ''),
              f'plan: a damaged queue file ({sorted(files) or "no queue.jsonl"}) is FATAL, the state kept: {read(pq / "FATAL")!r}')
    pq0r = fx / 'pq0r'
    run_tool('plan', '--repo', str(mirror), '--state', str(fx / 'stq0'), '--out', str(pq0r), '--main', main1, '--state-present',
             '--start-at', c0, '--now', '2000')
    q0r = la.jsonl(pq0r / 'queue.jsonl')
    check(not (pq0r / 'FATAL').exists() and read(pq0r / 'cursor').strip() == main1 and len(q0r) == 3
          and 'damaged' in read(pq0r / 'summary.txt'), f'plan: a damaged queue resumes at start_at: {len(q0r)} {read(pq0r / "summary.txt")!r}')
    stok, pok = fx / 'stok', fx / 'pok'
    stok.mkdir()
    (stok / 'cursor').write_text(c1 + '\n')
    (stok / 'queue.jsonl').write_text('')
    run_tool('plan', '--repo', str(mirror), '--state', str(stok), '--out', str(pok), '--main', main1, '--state-present', '--now', '2000')
    check(not (pok / 'FATAL').exists(), f"plan: an empty queue is no damage: {read(pok / 'FATAL')!r}")

    # (H) the dedicated writer's line for a row whose verdict file was not on its runner names no main: the census's
    # main for that head is taken (the env, for the prerequisite check)
    hh = head_commit('hh41')
    ch = land({'statements/h41.lean': 'h41\n'}, 'statements/h41.lean (#41)\n\nLand-audit: leanfast statements/h41.lean', second=hh)
    sh('git', '-C', str(mirror), 'fetch', '-q', 'origin', '+main:main')
    sth, ph = fx / 'sth', fx / 'ph'
    sth.mkdir()
    (sth / 'cursor').write_text(sh('git', 'rev-parse', f'{ch}^', cwd=seed).stdout.strip() + '\n')
    czh = fx / 'census-h.jsonl'
    czh.write_text(json.dumps(dict(pr=41, head=hh, verdict='accepted', checker='remote', t=9000, env_commit=e12)) + '\n')
    run_tool('plan', '--repo', str(mirror), '--state', str(sth), '--out', str(ph), '--main', ch, '--now', '9100', '--census', str(czh))
    qh = {x['commit']: x for x in la.jsonl(ph / 'queue.jsonl')}
    check(qh.get(ch, {}).get('env') == e12, f'plan: a line with no main takes the census\'s: {qh.get(ch)}')

    # (G, ship state) the workflow's first run starts at the commit that added it; the switch ships as shadow
    check('path=.github/workflows/land-audit.yml' in wf and 'first-start' in wf, 'workflow: a first run from the commit that added it')
    save_step = wf.split('- name: Save the state (land-audit-state)')[1].split('- name:')[0]
    check('plan/FATAL' in save_step and 'exit 0' in save_step, 'workflow: a stopped scan (FATAL) saves nothing over the state')
    check(la.mode_of((ROOT / '.github/land-audit').read_text()) == 'shadow', 'the switch ships as shadow')

    # ==== round 4 ====================================================================================================
    import re as _re
    import time as _t
    OID_RE = _re.compile('[0-9a-f]{40}')
    R4 = []   # (the round-4 checks that failed: each names its item)

    def check4(cond, msg):
        check(cond, msg)
        if not cond:
            R4.append(msg)

    main_now = lambda: sh('git', 'rev-parse', 'HEAD', cwd=seed).stdout.strip()
    # (1) every row of every state file checked against its schema: valid JSON that is not a row of ours is damage
    # (FATAL, the state kept, a message naming the file), a start_at resumes without a crash
    good_q = json.dumps(good_item) + '\n'
    cases = [('prs {}', {'queue.jsonl': good_q, 'prs.jsonl': '{}\n'}, 'prs.jsonl'),
             ('remote with no head', {'queue.jsonl': good_q, 'remote.jsonl': json.dumps(dict(pr=5, t=1, env='')) + '\n'}, 'remote.jsonl'),
             ('queue commit not an id', {'queue.jsonl': good_q + json.dumps(dict(id='x', source='site', commit='zz', path='proofs/a.lean')) + '\n'}, 'queue.jsonl'),
             ('queue unknown source', {'queue.jsonl': good_q + json.dumps(dict(id='y', source='other', commit=c1)) + '\n'}, 'queue.jsonl'),
             ('prs commit missing', {'queue.jsonl': good_q, 'prs.jsonl': json.dumps(dict(pr=3, head='', t=1)) + '\n'}, 'prs.jsonl'),
             ('stop-pending garbage', {'queue.jsonl': good_q, 'stop-pending.json': '{"x": 1}\n'}, 'stop-pending.json')]
    for k, (what, files, name) in enumerate(cases):
        st, po, pr_ = fx / f'r4s{k}', fx / f'r4p{k}', fx / f'r4r{k}'
        st.mkdir()
        (st / 'cursor').write_text(c1 + '\n')
        for n_, text in files.items():
            (st / n_).write_text(text)
        r = run_tool('plan', '--repo', str(mirror), '--state', str(st), '--out', str(po), '--main', main1, '--state-present', '--now', '2000')
        check4(r.returncode == 0 and (po / 'FATAL').exists() and name in read(po / 'FATAL') and la.jsonl(po / 'plan.jsonl') == []
               and read(po / 'cursor').strip() == c1 and all(read(po / n_) == t_ for n_, t_ in files.items() if n_ != 'stop-pending.json'),
               f'(1) plan: an invalid row ({what}) is FATAL, named, the state kept: {r.returncode} {read(po / "FATAL")!r} {r.stderr[-300:]}')
        r = run_tool('plan', '--repo', str(mirror), '--state', str(st), '--out', str(pr_), '--main', main1, '--state-present',
                     '--start-at', c0, '--now', '2000')
        check4(r.returncode == 0 and not (pr_ / 'FATAL').exists() and read(pr_ / 'cursor').strip() == main1,
               f'(1) plan: an invalid row ({what}) resumes at start_at, no crash: {r.returncode} {r.stderr[-300:]}')

    # (2a) record: a queue row with no id is kept, never a crash before the stop step; a stop done by the first step
    # (--stop-done) leaves the state, its record kept
    st2, o2a, o2b = fx / 'r4st2', fx / 'r4o2a', fx / 'r4o2b'
    st2.mkdir()
    (st2 / 'queue.jsonl').write_text(json.dumps(dict(source='site', commit=c1)) + '\n' + good_q)
    (st2 / 'stop-pending.json').write_text(json.dumps(mm) + '\n')
    la.write_jsonl(st2 / 'plan.jsonl', [])
    r = run_tool('record', '--state', str(st2), '--plan', str(st2 / 'plan.jsonl'), '--out', str(o2a), '--now', '1')
    check4(r.returncode == 0 and len(la.jsonl(o2a / 'queue.jsonl')) == 2 and (o2a / 'stop-pending.json').exists(),
           f'(2) record: a queue row with no id: no crash, kept, the stop still pending: {r.returncode} {r.stderr[-300:]}')
    (fx / 'r4done.json').write_text(json.dumps(dict(mm, stop_commit='f' * 40)) + '\n')
    r = run_tool('record', '--state', str(st2), '--plan', str(st2 / 'plan.jsonl'), '--out', str(o2b), '--now', '1',
                 '--stop-done', str(fx / 'r4done.json'))
    check4(r.returncode == 0 and not (o2b / 'stop-pending.json').exists()
           and json.loads(read(o2b / 'stop-done.json') or '{}').get('stop_commit') == 'f' * 40,
           f'(2) record: the pending stop done first leaves the state, its commit kept: {r.returncode} {r.stderr[-300:]}')
    # (2b) the workflow: the pending stop is the record job's first step, read from the state branch itself, and the
    # job runs when the plan failed
    import yaml
    wfy = yaml.safe_load(wf if 'Pending stop' in wf else (ROOT / '.github/workflows/land-audit.yml').read_text())
    steps = wfy['jobs']['record']['steps']
    names = [x.get('name') or x.get('uses') for x in steps]
    ip = next((k for k, x in enumerate(steps) if 'Pending stop' in str(x.get('name'))), None)
    ir = next((k for k, x in enumerate(steps) if x.get('name') == 'Record'), None)
    check4(ip is not None and ir is not None and ip < ir and 'refs/heads/land-audit-state' in steps[ip]['run']
           and 'land_audit_stop.sh' in steps[ip]['run'] and 'needs.plan.result' not in str(steps[ip].get('if'))
           and "needs.plan.result == 'success'" not in str(wfy['jobs']['record'].get('if')),
           f'(2) workflow: the pending stop first, from the state branch, whatever the plan: {names}')
    stop_sh = read(ROOT / 'tools/land_audit_stop.sh')
    check4('--pending "$P"' in stop_sh and 'x-access-token:${' not in stop_sh and 'Bearer $J"' not in stop_sh,
           '(2) tools/land_audit_stop.sh: the pending record passed; no token on a command line')

    # (3) a row whose landing names no main (the dedicated writer's, its verdict file not on the runner): a rejection is
    # "prereq-unknown" until checked at the prerequisites of the landing's parents: accepted at the pull request's head
    # (a statement changed on main since): unresolved, alerted, no MISMATCH; rejected there too: a MISMATCH
    land({'statements/z4.lean': 'z4\n', 'statements/z5.lean': 'z5\n'}, 'statements z4 z5 (test)', env=base_env)
    cur4 = main_now()
    hz4, hz5 = head_commit('hz4'), head_commit('hz5')
    land({'statements/z4.lean': 'z4 changed\n', 'statements/z5.lean': 'z5 changed\n'}, 'statements z4 z5 changed (test)', env=base_env)
    cz4 = land({'proofs/z4.lean': 'NEEDORIG\n'}, 'proofs/z4.lean (#60)\n\nLand-audit: leanfast proofs/z4.lean', second=hz4)
    cz5 = land({'proofs/z5.lean': 'NEEDORIG REJECT\n'}, 'proofs/z5.lean (#61)\n\nLand-audit: leanfast proofs/z5.lean', second=hz5)
    sh('git', '-C', str(mirror), 'fetch', '-q', 'origin', '+main:main')
    st3, p3_ = fx / 'r4st3', fx / 'r4p3'
    st3.mkdir()
    (st3 / 'cursor').write_text(cur4 + '\n')
    run_tool('plan', '--repo', str(mirror), '--state', str(st3), '--out', str(p3_), '--main', main_now(), '--per-job', '1', '--now', '9000')
    plan3 = la.jsonl(p3_ / 'plan.jsonl')
    check4(sorted((x['commit'], x.get('env')) for x in plan3) == sorted([(cz4, ''), (cz5, '')]), f'(3) plan: no main named: {plan3}')
    res3 = {}
    (fx / 'r4res').mkdir()
    for x in plan3:
        run_tool('audit', '--ws', str(ws), '--plan', str(p3_ / 'plan.jsonl'), '--shard', str(x['shard']), '--results',
                 str(fx / 'r4res' / f"results-{x['shard']}.jsonl"), '--work', str(fx / 'work'), '--bwrap', str(bwrap), env=env)
        for y in la.jsonl(fx / 'r4res' / f"results-{x['shard']}.jsonl"):
            res3[y['commit']] = y
    check4(res3.get(cz4, {}).get('cls') == 'prereq-unknown',
           f'(3) audit: no main named: prereq-unknown, not a MISMATCH: {res3.get(cz4)}')
    # (round 5: unknown provenance is never a stop, rejected at its parents' prerequisites too: prereq-unknown)
    check4(res3.get(cz5, {}).get('cls') == 'prereq-unknown', f'(3) audit: no main named, rejected everywhere: still prereq-unknown: {res3.get(cz5)}')
    leftover = sh('git', '-C', str(ws), 'status', '--porcelain', '--untracked-files=all').stdout.strip()
    check4(not leftover, f'(3) audit: the prerequisites put back: {leftover}')
    o3_ = fx / 'r4o3'
    run_tool('record', '--state', str(p3_), '--plan', str(p3_ / 'plan.jsonl'), '--out', str(o3_), '--now', '9100',
             *[str(fx / 'r4res' / f"results-{x['shard']}.jsonl") for x in plan3])
    q3 = {x['commit']: x for x in la.jsonl(o3_ / 'queue.jsonl')}
    check4(q3.get(cz4, {}).get('unresolved') == 'prereq-unknown' and q3[cz4].get('parked') and 'prereq-unknown' in read(o3_ / 'alerts.md')
           and q3.get(cz5, {}).get('unresolved') == 'prereq-unknown' and not (o3_ / 'mismatch.json').exists(),
           f'(3) record: prereq-unknown unresolved and alerted, never a MISMATCH: {q3.get(cz4)} {read(o3_ / "mismatch.json")}')

    # (6) the lake wrapper's copy is capped (LEAN_LOG_MAX) while check.sh still gets every byte; its reading stops at
    # the first error and reads no more than the cap
    ws6, elan6, work6 = fx / 'ws6', fx / 'elan6', fx / 'work6'
    for d in (ws6 / 'tools', ws6 / 'proofs', elan6 / 'bin', work6):
        d.mkdir(parents=True, exist_ok=True)
    (ws6 / 'tools/check.sh').write_text('#!/usr/bin/env bash\nn=$(lake env lean --json "$1" | wc -c)\n'
                                        'printf \'{"verdict":"rejected","reason":"does not compile","log":"bytes %s"}\\n\' "$n" > "$2"; exit 1\n')
    (elan6 / 'bin/lake').write_text('#!/usr/bin/env bash\nexec python3 -I -c \'import sys\nline = b\'"\'"\'{"severity":"information","data":"\'"\'"\' + b"x" * 1000 + b\'"\'"\'"}\\n\'"\'"\'\n'
                                    'for _ in range(18000): sys.stdout.buffer.write(line)\n\'\n')
    os.chmod(ws6 / 'tools/check.sh', 0o755)
    os.chmod(elan6 / 'bin/lake', 0o755)
    (ws6 / 'proofs/big.lean').write_text('x\n')
    a6 = types.SimpleNamespace(oma_fc='', elan_home=str(elan6), bwrap=str(bwrap), check_timeout=120)
    try:
        rc6, v6, _, e6 = la.run_check(a6, ws6, work6, 'big', 'proofs/big.lean', _t.time() + 300)
        full = 18000 * len(b'{"severity":"information","data":""}\n' + b'x' * 1000)
        size = (work6 / 'out-big' / 'lean.jsonl').stat().st_size if (work6 / 'out-big' / 'lean.jsonl').exists() else -1
        check4(rc6 == 1 and isinstance(v6, dict) and v6.get('log') == f'bytes {full}' and 0 < size <= (16 << 20),
               f'(6) the wrapper: its copy capped at 16 MB ({size}), check.sh got every byte: {str(v6)[:200]}')
    except Exception as error:
        check4(False, f'(6) the wrapper: {error!r}')
    errs = fx / 'errs.jsonl'
    errs.write_text(''.join(json.dumps(dict(severity='error', data=f'e{i}')) + '\n' for i in range(3)))
    check4(la.lean_error_count(errs) == 1, f'(6) lean_error_count stops at the first error: {la.lean_error_count(errs)}')
    late = fx / 'late.jsonl'
    with late.open('w') as f_:
        info = json.dumps(dict(severity='information', data='y' * 1000)) + '\n'
        for _ in range((17 << 20) // len(info)):
            f_.write(info)
        f_.write(json.dumps(dict(severity='error', data='late')) + '\n')
    check4(la.lean_error_count(late) == 0, '(6) lean_error_count reads no more than the cap')
    late.unlink()

    # (5) main's commits fetched with no depth cap: a cursor 25,000 commits back is reached (deepened until it is); one
    # not on main is said (fetch-problem) and named by the plan's FATAL
    big = fx / 'big.git'
    sh('git', 'init', '-q', '--bare', '-b', 'main', str(big))
    sh('git', '-C', str(big), 'config', 'uploadpack.allowFilter', 'true')
    empty_tree = '4b825dc642cb6eb9a060e54bf8d69288fbee4904'
    fi = ['reset refs/heads/main\n']
    for i in range(1, 25002):
        fi.append(f'commit refs/heads/main\nmark :{i}\ncommitter t <t@t> {1700000000 + i} +0000\ndata 2\nc\n'
                  + (f'from :{i - 1}\n' if i > 1 else '') + f'M 644 inline f\ndata {len(str(i))}\n{i}\n\n')
    fi.append('reset refs/heads/side\nfrom :5\n\ncommit refs/heads/side\nmark :99999\ncommitter t <t@t> 1700000001 +0000\ndata 2\ns\nfrom :5\n\n')
    sh('git', '-C', str(big), 'fast-import', '--quiet', data=''.join(fi))
    oldest = sh('git', '-C', str(big), 'rev-list', '--max-parents=0', 'main').stdout.strip()
    side = sh('git', '-C', str(big), 'rev-parse', 'side').stdout.strip()
    for k, want in enumerate(([oldest], [oldest, side])):
        mg = fx / f'mg{k}.git'
        sh('git', 'init', '-q', '--bare', str(mg))
        r = run_tool('fetch-main', '--repo', str(mg), '--url', f'file://{big}', '--problem', str(fx / f'fp{k}'), '--want', *want)
        reached = sh('git', '-C', str(mg), 'merge-base', '--is-ancestor', oldest, 'main', ok=False).returncode == 0
        check4(r.returncode == 0 and reached and (bool(read(fx / f'fp{k}')) == (k == 1)) and (k == 0 or side[:12] in read(fx / 'fp1')),
               f'(5) fetch-main: a cursor 25,000 commits back reached; one off main said: {r.returncode} {reached} {read(fx / f"fp{k}")!r} {r.stdout} {r.stderr[-300:]}')
    stf5, pf5 = fx / 'r4st5', fx / 'r4p5'
    stf5.mkdir()
    (stf5 / 'cursor').write_text(hx + '\n')
    (fx / 'fp5').write_text('abc not reached in main\'s whole history\n')
    run_tool('plan', '--repo', str(mirror), '--state', str(stf5), '--out', str(pf5), '--main', main1, '--state-present',
             '--fetch-problem', str(fx / 'fp5'), '--now', '2000')
    check4((pf5 / 'FATAL').exists() and 'whole history' in read(pf5 / 'FATAL'), f"(5) plan: the fetch problem named in its FATAL: {read(pf5 / 'FATAL')!r}")
    wf4 = (ROOT / '.github/workflows/land-audit.yml').read_text()
    plan_job = wf4.split('\n  audit:')[0]
    check4('20000' not in plan_job and '--depth "$d"' not in plan_job and 'land_audit.py fetch-main' in plan_job
           and '--fetch-problem' in plan_job, '(5) workflow: main fetched with no depth cap, a commit not reached is FATAL')

    # (0) the alert: LAND_AUDIT_ISSUE unset, one open "land-audit alerts" issue, opened only when there is none; one
    # comment a run at most; an item said in the last 6 hours not said again
    gha = fx / 'gha'
    gha.mkdir()
    (gha / 'store.json').write_text(json.dumps(dict(issues=[], comments=[])))
    (gha / 'gh').write_text(r'''#!/usr/bin/env python3
import json, os, re, sys, time
d = os.path.dirname(os.path.abspath(sys.argv[0])); a = sys.argv[1:]
open(os.path.join(d, 'log'), 'a').write(json.dumps(a) + '\n')
st = json.load(open(os.path.join(d, 'store.json')))
now = int(os.environ.get('FAKE_NOW', '0'))
iso = lambda t: time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime(t))
if os.path.exists(os.path.join(d, 'fail')):
    sys.exit(1)
if a[:2] == ['api', 'search/issues']:
    for i in st['issues']:
        if i['title'] == 'land-audit alerts' and i['open'] and 'q=repo:o/r is:issue is:open in:title "land-audit alerts"' in a:
            print(i['number'], i.get('user', 'github-actions[bot]'))
elif a[0] == 'api' and re.fullmatch(r'repos/o/r/collaborators/([^/]+)/permission', a[1]):
    print(st.get('roles', {}).get(a[1].split('/')[4], 'read'))
elif a[0] == 'api':
    url = next((x for x in a[1:] if x.startswith('repos/')), '')
    since = (re.search(r'since=([^&]+)', url) or [None, ''])[1]
    m = re.fullmatch(r'repos/o/r/issues/([0-9]+)/comments.*', url)
    if m:
        for c in st['comments']:
            if c['issue'] == int(m.group(1)) and iso(c['t']) >= since:
                print(c['body'])
    elif re.fullmatch(r'repos/o/r/issues/([0-9]+)', url):
        n = int(url.rsplit('/', 1)[1])
        for i in st['issues']:
            if i['number'] == n and iso(i['t']) >= (re.search(r'"(\d{4}-[^"]+)"', ' '.join(a)) or [None, ''])[1]:
                print(i['body'])
    elif url.startswith('repos/o/r/issues?') and 'creator=github-actions%5Bbot%5D' in url and 'state=open' in url:
        for i in st['issues']:
            if (i['title'] == 'land-audit alerts' and i['open'] and not os.path.exists(os.path.join(d, 'by-search'))
                    and i.get('user', 'github-actions[bot]') == 'github-actions[bot]'):
                print(i['number'], i.get('user', 'github-actions[bot]'))

elif a[:2] == ['issue', 'create']:
    title = a[a.index('--title') + 1]; body = open(a[a.index('--body-file') + 1]).read()
    st['issues'].append(dict(number=100 + len(st['issues']), title=title, body=body, open=True, t=now))
    print(f"https://github.com/o/r/issues/{st['issues'][-1]['number']}")
elif a[:2] == ['issue', 'comment']:
    if os.path.exists(os.path.join(d, 'post-fails')):
        sys.exit(1)
    st['comments'].append(dict(issue=int(a[2]), body=open(a[a.index('--body-file') + 1]).read(), t=now))
json.dump(st, open(os.path.join(d, 'store.json'), 'w'))
''')
    os.chmod(gha / 'gh', 0o755)
    key = lambda k_: la.alert_key(k_) if hasattr(la, 'alert_key') else ''
    body1 = ('**Land audit: needs attention**\n\n- unresolved one' + key('u1') + '\n- unresolved two' + key('u2') + '\n')
    body2 = body1 + '- unresolved three' + key('u3') + '\n'

    def post(body, t, issue=''):
        (fx / 'alert.md').write_text(body)
        return run_tool('alert', '--repo-name', 'o/r', '--issue', issue, '--body', str(fx / 'alert.md'), '--run-url', 'RUN',
                        '--gh', str(gha / 'gh'), '--now', str(t), env=dict(os.environ, FAKE_NOW=str(t)))

    store = lambda: json.loads((gha / 'store.json').read_text())
    T0 = 1800000000
    r = post(body1, T0)
    s_ = store()
    check4(r.returncode == 0 and len(s_['issues']) == 1 and s_['issues'][0]['title'] == 'land-audit alerts' and not s_['comments'],
           f'(0) alert: the first opens the one alerts issue: {s_} {r.stdout} {r.stderr[-300:]}')
    r = post(body1, T0 + 600)
    s_ = store()
    check4(len(s_['issues']) == 1 and not s_['comments'], f'(0) alert: the same items 10 minutes later: nothing posted, no new issue: {s_}')
    r = post(body2, T0 + 1200)
    s_ = store()
    check4(len(s_['issues']) == 1 and len(s_['comments']) == 1 and 'unresolved three' in s_['comments'][0]['body']
           and 'unresolved one' not in s_['comments'][0]['body'] and s_['comments'][0]['issue'] == 100,
           f'(0) alert: one comment, on the open issue, with the new item only: {s_["comments"]}')
    r = post(body2, T0 + 6 * 3600 + 700)
    s_ = store()
    check4(len(s_['comments']) == 2 and 'unresolved one' in s_['comments'][1]['body'] and 'unresolved three' not in s_['comments'][1]['body'],
           f'(0) alert: an item repeated after 6 hours, not before: {s_["comments"][1:]}')
    r = post('**Land audit stopped scanning**: x' + key('fatal') + '\n', T0 + 7 * 3600, issue='7')
    s_ = store()
    check4(len(s_['comments']) == 3 and s_['comments'][2]['issue'] == 7, '(0) alert: LAND_AUDIT_ISSUE named: commented there')
    # (the bot's login not matched by the issues list: found by its exact title (search), never a second issue)
    (gha / 'by-search').write_text('')
    r = post(body2 + '- five' + key('u5') + '\n', T0 + 7 * 3600 + 60)
    (gha / 'by-search').unlink()
    s_ = store()
    check4(len(s_['issues']) == 1 and len(s_['comments']) == 4 and s_['comments'][3]['issue'] == 100 and 'five' in s_['comments'][3]['body'],
           f'(0) alert: the issue found by its title when the login is not matched: {s_["comments"][3:]} {r.stderr[-300:]}')
    (gha / 'fail').write_text('')
    r = post(body2 + '- four' + key('u4') + '\n', T0 + 8 * 3600)
    (gha / 'fail').unlink()
    s_ = store()
    check4(len(s_['issues']) == 1 and len(s_['comments']) == 4, '(0) alert: the lookup failing opens no issue')
    alert_step = [x for x in steps if 'alert' in str(x.get('name', '')).lower()]
    check4(bool(alert_step) and 'land_audit.py alert ' in alert_step[0]['run'] and 'gh issue create' not in wf4
           and 'gh issue comment' not in wf4, '(0) workflow: the alert goes through land_audit.py alert (no issue a run)')
    rec_text = (ROOT / 'tools/land_audit.py').read_text()
    check4('la-key' in read(o3_ / 'alerts.md'), '(0) record: each alert line carries its key')

    # (2c) a stop written on main and removed since by an operator is never added again: found by its trailer, or by
    # the commit recorded in the pending record (stop_commit); a stop for another MISMATCH is written
    sh('git', '--git-dir', str(origin), 'update-ref', 'refs/heads/main', main_now())
    mm4 = dict(mm, commit=cz5, path='proofs/z5.lean', t=int(_t.time()))
    (fx / 'pend4.json').write_text(json.dumps(mm4) + '\n')
    (fx / 'stop4.txt').write_text(la.stop_text(mm4, 'R4'))
    (fx / 'sw4').mkdir()
    r = run_tool('stop', '--repo', str(rec), '--text', str(fx / 'stop4.txt'), '--work', str(fx / 'sw4'))
    top4 = sh('git', '--git-dir', str(origin), 'rev-parse', 'main').stdout.strip()
    check4(r.returncode == 0 and 'written on main' in r.stdout
           and f'Land-audit-stop: {cz5} proofs/z5.lean' in sh('git', '--git-dir', str(origin), 'log', '-1', '--format=%B', top4).stdout,
           f'(2) stop: written, with its trailer: {r.returncode} {r.stdout} {r.stderr[-300:]}')
    op = fx / 'op'
    sh('git', 'clone', '-q', f'file://{origin}', str(op))
    sh('git', '-C', str(op), 'rm', '-q', '.github/land-audit-stop')
    sh('git', '-C', str(op), 'commit', '-qm', 'operator: the stop understood, removed')
    sh('git', '-C', str(op), 'push', '-q', 'origin', 'HEAD:main')
    removed = sh('git', '--git-dir', str(origin), 'rev-parse', 'main').stdout.strip()
    r = run_tool('stop', '--repo', str(rec), '--text', str(fx / 'stop4.txt'), '--work', str(fx / 'sw4'),
                 env=dict(os.environ, GIT_COMMITTER_DATE='@2000000300 +0000'))
    check4(r.returncode == 0 and sh('git', '--git-dir', str(origin), 'rev-parse', 'main').stdout.strip() == removed
           and 'before' in r.stdout and read(fx / 'sw4' / 'stop-earlier').strip() == top4,
           f'(2) stop: written before, removed by an operator: not added again: {r.returncode} {r.stdout} {r.stderr[-300:]}')
    # (by its recorded commit only: a stop commit with no trailer (an older one), removed since)
    sh('git', '-C', str(op), 'fetch', '-q', 'origin')
    sh('git', '-C', str(op), 'reset', '-q', '--hard', 'origin/main')
    (op / '.github').mkdir(exist_ok=True)
    (op / '.github/land-audit-stop').write_text('stop by hand\n')
    sh('git', '-C', str(op), 'add', '.github/land-audit-stop')
    sh('git', '-C', str(op), 'commit', '-qm', 'Land audit stop (no trailer)')
    old_stop = sh('git', '-C', str(op), 'rev-parse', 'HEAD').stdout.strip()
    sh('git', '-C', str(op), 'rm', '-q', '.github/land-audit-stop')
    sh('git', '-C', str(op), 'commit', '-qm', 'operator: removed')
    sh('git', '-C', str(op), 'push', '-q', 'origin', 'HEAD:main')
    removed2 = sh('git', '--git-dir', str(origin), 'rev-parse', 'main').stdout.strip()
    mm5 = dict(mm, commit=cz4, path='proofs/z4.lean', t=int(_t.time()), stop_commit=old_stop)
    (fx / 'pend5.json').write_text(json.dumps(mm5) + '\n')
    (fx / 'stop5.txt').write_text(la.stop_text(mm5, 'R4'))
    (fx / 'sw5').mkdir()
    r = run_tool('stop', '--repo', str(rec), '--text', str(fx / 'stop5.txt'), '--work', str(fx / 'sw5'), '--pending', str(fx / 'pend5.json'))
    # (round 5: only the bot's own stop commit with the exact trailer counts; a recorded commit written by hand with
    # no trailer no longer makes the MISMATCH look handled: the stop is written)
    check4(r.returncode == 0 and sh('git', '--git-dir', str(origin), 'rev-parse', 'main^').stdout.strip() == removed2
           and 'written on main' in r.stdout,
           f'(2) stop: a recorded commit that is not the bot\'s own stop with its trailer: written: {r.returncode} {r.stdout} {r.stderr[-300:]}')
    sh('git', '-C', str(op), 'fetch', '-q', 'origin')
    sh('git', '-C', str(op), 'reset', '-q', '--hard', 'origin/main')
    if (op / '.github/land-audit-stop').exists():
        sh('git', '-C', str(op), 'rm', '-q', '.github/land-audit-stop')
        sh('git', '-C', str(op), 'commit', '-qm', 'operator: removed again')
        sh('git', '-C', str(op), 'push', '-q', 'origin', 'HEAD:main')
    removed2 = sh('git', '--git-dir', str(origin), 'rev-parse', 'main').stdout.strip()
    mm6 = dict(mm, commit=c4, path='statements/s7.lean', t=int(_t.time()))
    (fx / 'pend6.json').write_text(json.dumps(mm6) + '\n')
    (fx / 'stop6.txt').write_text(la.stop_text(mm6, 'R4'))
    (fx / 'sw6').mkdir()
    r = run_tool('stop', '--repo', str(rec), '--text', str(fx / 'stop6.txt'), '--work', str(fx / 'sw6'), '--pending', str(fx / 'pend6.json'))
    top6 = sh('git', '--git-dir', str(origin), 'rev-parse', 'main').stdout.strip()
    check4(r.returncode == 0 and sh('git', '--git-dir', str(origin), 'rev-parse', 'main^').stdout.strip() == removed2
           and json.loads(read(fx / 'pend6.json') or '{}').get('stop_commit') == top6,
           f'(2) stop: another MISMATCH is written, its commit recorded in the pending record: {r.returncode} {r.stdout} {r.stderr[-300:]}')
    # (a pending record that cannot be read whole still gives a stop text)
    try:
        ok_text = la.stop_text({}, 'R').startswith('stop ') and la.stop_text(None, 'R').startswith('stop ')
    except Exception:
        ok_text = False
    check4(ok_text, '(2) stop-text: a damaged pending record still gives a stop')
    # (2, 0: the record job's own steps, run as the workflow runs them) a stop pending in a state whose queue is
    # damaged: the first step writes it from the state branch, before anything reads the rest; the alert step posts on
    # the one alerts issue
    try:
        sh('git', '--git-dir', str(origin), 'update-ref', 'refs/heads/main', removed2)
        stw2 = fx / 'stw2'
        stw2.mkdir()
        mm7 = dict(mm, commit=c6, path='statements/s9.lean', t=int(_t.time()))
        (stw2 / 'stop-pending.json').write_text(json.dumps(mm7) + '\n')
        (stw2 / 'queue.jsonl').write_text('{"source": "site"}\n{\n')
        (stw2 / 'cursor').write_text(c1 + '\n')
        r = run_tool('save-state', '--repo', str(rec), '--dir', str(stw2), '--message', 'damaged state with a stop pending')
        check4(r.returncode == 0, f'(2) e2e: the state saved: {r.stderr}')
        ws7 = fx / 'ws7'
        sh('git', 'clone', '-q', '--depth', '1', f'file://{origin}', str(ws7))
        (ws7 / 'tools').mkdir(exist_ok=True)
        for f_ in ('land_audit.py', 'land_audit_stop.sh'):
            if (ROOT / 'tools' / f_).exists():
                shutil.copy(ROOT / 'tools' / f_, ws7 / 'tools' / f_)
        rt = fx / 'rt'
        (rt / 'plan').mkdir(parents=True)
        step = lambda name: next((x for x in steps if name in str(x.get('name'))), {}).get('run', 'exit 9')
        ghpath = dict(os.environ, RUNNER_TEMP=str(rt), GITHUB_WORKSPACE=str(ws7), REPO='o/r', RUN_URL='RUN7', MODE='on',
                      ISSUE='', GITHUB_STEP_SUMMARY=str(fx / 'summary.md'), PATH=f"{gha}:{os.environ['PATH']}",
                      FAKE_NOW=str(T0 + 30 * 3600), OMA_APP_ID='', OMA_APP_KEY='')
        r = sh('bash', '-c', step('Pending stop'), cwd=ws7, env=ghpath, ok=False)
        on_main = sh('git', '--git-dir', str(origin), 'ls-tree', '--name-only', 'main', '.github/land-audit-stop').stdout.strip()
        done7 = json.loads(read(rt / 'pend' / 'stop-done.json') or '{}')
        check4(r.returncode == 0 and on_main and done7.get('commit') == c6 and OID_RE.fullmatch(str(done7.get('stop_commit')))
               and not (rt / 'pend' / 'failed').exists(),
               f'(2) e2e: the pending stop written first, from the damaged state branch: {r.returncode} {r.stdout[-300:]} {r.stderr[-300:]}')
        r = sh('bash', '-c', step('and alert'), cwd=ws7, env=ghpath, ok=False)
        s_ = store()
        check4(r.returncode == 0 and len(s_['issues']) == 1 and len(s_['comments']) == 5 and 'pending stop' in s_['comments'][4]['body'],
               f'(0) e2e: the alert step comments on the one alerts issue: {r.stdout[-300:]} {r.stderr[-300:]} {s_["comments"][4:]}')
    except Exception as error:
        check4(False, f'(2) e2e: the record job steps: {error!r}')
    print(f'round 4: {len(R4)} failed')
    # ==== round 5 ====================================================================================================
    R5 = []

    def check5(cond, msg):
        check(cond, msg)
        if not cond:
            R5.append(msg)

    def run5(*args, env=None, timeout=120):
        try:
            return subprocess.run([sys.executable, '-I', str(TOOL), *args], capture_output=True, text=True,
                                  timeout=timeout, env=env or os.environ.copy())
        except subprocess.TimeoutExpired as e:
            return subprocess.CompletedProcess(args, 124, str(e.stdout or ''), f'timed out after {timeout} s')

    def op_commit(msg, env=None, add=None, rm=None):
        sh('git', '-C', str(op), 'fetch', '-q', 'origin')
        sh('git', '-C', str(op), 'reset', '-q', '--hard', 'origin/main')
        for p_, t_ in (add or {}).items():
            (op / p_).parent.mkdir(parents=True, exist_ok=True)
            (op / p_).write_text(t_)
            sh('git', '-C', str(op), 'add', p_)
        for p_ in (rm or []):
            sh('git', '-C', str(op), 'rm', '-q', p_)
        sh('git', '-C', str(op), 'commit', '-q', '--allow-empty', '-m', msg, env=env)
        sh('git', '-C', str(op), 'push', '-q', 'origin', 'HEAD:main')
        return sh('git', '-C', str(op), 'rev-parse', 'HEAD').stdout.strip()

    origin_main = lambda: sh('git', '--git-dir', str(origin), 'rev-parse', 'main').stdout.strip()
    stop_on_main = lambda: bool(sh('git', '--git-dir', str(origin), 'ls-tree', '--name-only', 'main', '.github/land-audit-stop').stdout.strip())
    if stop_on_main():
        op_commit('operator: removed (round 5)', rm=['.github/land-audit-stop'])

    # (1) fetch-main: completeness is main's own (a shallow state branch in the same repository never counts), and the
    # whole fetch has a budget that ends in a FATAL
    sm = fx / 'r5small.git'
    sh('git', 'init', '-q', '--bare', '-b', 'main', str(sm))
    sh('git', '-C', str(sm), 'config', 'uploadpack.allowFilter', 'true')
    fi = ['reset refs/heads/main\n']
    for i in range(1, 61):
        fi.append(f'commit refs/heads/main\nmark :{i}\ncommitter t <t@t> {1700000000 + i} +0000\ndata 2\nc\n'
                  + (f'from :{i - 1}\n' if i > 1 else '') + f'M 644 inline f\ndata {len(str(i))}\n{i}\n\n')
    fi.append('reset refs/heads/side\nfrom :5\n\ncommit refs/heads/side\nmark :900\ncommitter t <t@t> 1700000001 +0000\ndata 2\ns\nfrom :5\n\n')
    for i in range(1, 6):
        fi.append(f'commit refs/heads/land-audit-state\nmark :{1000 + i}\ncommitter t <t@t> {1700000000 + i} +0000\ndata 2\nx\n'
                  + (f'from :{999 + i}\n' if i > 1 else '') + f'M 644 inline cursor\ndata 2\n{i}\n\n')
    sh('git', '-C', str(sm), 'fast-import', '--quiet', data=''.join(fi))
    sm_root = sh('git', '-C', str(sm), 'rev-list', '--max-parents=0', 'main').stdout.strip()
    sm_side = sh('git', '-C', str(sm), 'rev-parse', 'side').stdout.strip()
    mg5 = fx / 'r5mg.git'
    sh('git', 'init', '-q', '--bare', str(mg5))
    # (as the workflow does: the state branch first, shallow, into the same repository)
    sh('git', '-C', str(mg5), 'fetch', '-q', '--no-tags', '--depth', '2', f'file://{sm}', '+refs/heads/land-audit-state:refs/land-audit/state')
    # (its boundary out of the server's reach since (the state branch rewritten): a deepening of main never clears it)
    sh('git', '-C', str(sm), 'update-ref', 'refs/heads/land-audit-state', 'main~3')
    r = run5('fetch-main', '--repo', str(mg5), '--url', f'file://{sm}', '--problem', str(fx / 'r5fp1'), '--depth', '1',
             '--want', sm_root, sm_side, timeout=60)
    reached = sh('git', '-C', str(mg5), 'merge-base', '--is-ancestor', sm_root, 'main', ok=False).returncode == 0
    check5(r.returncode == 0 and reached and sm_side[:12] in read(fx / 'r5fp1') and 'whole history' in read(fx / 'r5fp1'),
           f'(1) fetch-main: main read whole although the state branch is shallow; the side commit said, not looped: '
           f'{r.returncode} {reached} {read(fx / "r5fp1")!r} {r.stdout[-200:]} {r.stderr[-300:]}')
    # (the budget: a deepening that does not end in time is a FATAL, named by the plan)
    slow = fx / 'r5slow'
    slow.mkdir()
    real_git = shutil.which('git')
    # (a deepening, or the catch-up's --shallow-since fetch, that does not end in time)
    (slow / 'git').write_text(f'#!/usr/bin/env bash\nfor a in "$@"; do [[ $a == --deepen || $a == --shallow-since=* ]] && sleep 20; done\nexec {real_git} "$@"\n')
    os.chmod(slow / 'git', 0o755)
    mg6 = fx / 'r5mg6.git'
    sh('git', 'init', '-q', '--bare', str(mg6))
    t0 = _t.time()
    r = run5('fetch-main', '--repo', str(mg6), '--url', f'file://{sm}', '--problem', str(fx / 'r5fp2'), '--depth', '1',
             '--budget', '4', '--want', sm_root, env=dict(os.environ, PATH=f"{slow}:{os.environ['PATH']}"), timeout=60)
    took = _t.time() - t0
    check5(r.returncode == 0 and read(fx / 'r5fp2').startswith("main's history could not be fetched in full within") and took < 15
           and 'FATAL' in r.stdout, f'(1) fetch-main: the budget spent: a FATAL problem: {r.returncode} {took:.1f}s {read(fx / "r5fp2")!r} {r.stderr[-300:]}')
    st51, p51 = fx / 'r5st1', fx / 'r5p1'
    st51.mkdir()
    (st51 / 'cursor').write_text(c1 + '\n')
    (st51 / 'queue.jsonl').write_text('')
    run5('plan', '--repo', str(mirror), '--state', str(st51), '--out', str(p51), '--main', main1, '--state-present',
         '--fetch-problem', str(fx / 'r5fp2'), '--now', '2000')
    check5((p51 / 'FATAL').exists() and 'could not be read in full' in read(p51 / 'FATAL') and la.jsonl(p51 / 'plan.jsonl') == [],
           f'(1) plan: the fetch budget spent is FATAL even with the cursor reached: {read(p51 / "FATAL")!r}')

    # (2) the alerts issue: one opened by someone else with the same title is never used; one by an admin is
    def gh_dir(name, issues, roles=None):
        d_ = fx / name
        d_.mkdir()
        shutil.copy(gha / 'gh', d_ / 'gh')
        (d_ / 'store.json').write_text(json.dumps(dict(issues=issues, comments=[], roles=roles or {})))
        return d_

    def post5(d_, body, t, extra=()):
        (fx / 'alert5.md').write_text(body)
        return run5('alert', '--repo-name', 'o/r', '--body', str(fx / 'alert5.md'), '--run-url', 'RUN', '--gh', str(d_ / 'gh'),
                    '--now', str(t), *extra, env=dict(os.environ, FAKE_NOW=str(t)))

    st5 = lambda d_: json.loads((d_ / 'store.json').read_text())
    mal = gh_dir('r5gh1', [dict(number=50, title='land-audit alerts', body='x', open=True, t=T0, user='mallory')],
                 roles={'mallory': 'write'})
    r = post5(mal, '**Land audit: needs attention**\n\n- item' + key('r5a') + '\n', T0 + 100)
    s_ = st5(mal)
    check5(not s_['comments'] and len(s_['issues']) == 2 and s_['issues'][1]['title'] == 'land-audit alerts',
           f'(2) alert: an issue of that title opened by a non-maintainer is never used (a new one opened): {s_} {r.stdout} {r.stderr[-300:]}')
    adm = gh_dir('r5gh2', [dict(number=60, title='land-audit alerts', body='x', open=True, t=T0, user='boss')],
                 roles={'boss': 'admin'})
    r = post5(adm, '**Land audit: needs attention**\n\n- item' + key('r5b') + '\n', T0 + 100)
    s_ = st5(adm)
    check5(len(s_['issues']) == 1 and len(s_['comments']) == 1 and s_['comments'][0]['issue'] == 60,
           f'(2) alert: an issue opened by an admin is used: {s_} {r.stderr[-300:]}')

    # (3) an alert that could not be posted is kept (--unsent, in the state) and said with the next run's
    uns = fx / 'r5unsent.md'
    (adm / 'post-fails').write_text('')
    r = post5(adm, '**Land audit: needs attention**\n\n- first item' + key('r5c') + '\n', T0 + 200, ('--unsent', str(uns)))
    (adm / 'post-fails').unlink()
    kept = read(uns)
    r2 = post5(adm, '**Land audit: needs attention**\n\n- second item' + key('r5d') + '\n', T0 + 800, ('--unsent', str(uns)))
    s_ = st5(adm)
    last = s_['comments'][-1]['body'] if s_['comments'] else ''
    check5('first item' in kept and len(s_['comments']) == 2 and 'first item' in last and 'second item' in last
           and last.count('first item') == 1 and not uns.exists(),
           f'(3) alert: a failed post kept and said with the next run, then cleared: {kept!r} {s_["comments"][1:]} {r.stderr[-200:]} {r2.stderr[-200:]}')

    # (4) a stop is suppressed only by the bot's own stop commit on main's first-parent line that added the stop, with
    # the exact trailer; a pull request's commit, a person's commit, a commit that does not add it, or a line that only
    # starts with the trailer never makes a new MISMATCH look handled
    bot_env = dict(os.environ, GIT_AUTHOR_NAME='github-actions[bot]', GIT_AUTHOR_EMAIL=BOT,
                   GIT_COMMITTER_NAME='github-actions[bot]', GIT_COMMITTER_EMAIL=BOT)
    pend_n = [0]

    def try_stop(path, env=None):
        pend_n[0] += 1
        m_ = dict(mm, commit=c1, path=path, t=int(_t.time()))
        pf, tf, wd = fx / f'r5pend{pend_n[0]}.json', fx / f'r5stop{pend_n[0]}.txt', fx / f'r5sw{pend_n[0]}'
        pf.write_text(json.dumps(m_) + '\n')
        tf.write_text(la.stop_text(m_, 'R5'))
        wd.mkdir()
        before = origin_main()
        r_ = run5('stop', '--repo', str(rec), '--text', str(tf), '--work', str(wd), '--pending', str(pf), env=env)
        return r_, before, wd, pf

    def trailer(path):
        return f'Land-audit-stop: {c1} {path}'

    # (a pull request's commit with the trailer, merged as a second parent)
    sh('git', '-C', str(op), 'fetch', '-q', 'origin')
    sh('git', '-C', str(op), 'reset', '-q', '--hard', 'origin/main')
    sh('git', '-C', str(op), 'checkout', '-q', '-b', 'r5pr')
    (op / '.github/land-audit-stop').write_text('pr\n')
    sh('git', '-C', str(op), 'add', '.github/land-audit-stop')
    sh('git', '-C', str(op), 'commit', '-qm', f'a pull request\n\n{trailer("proofs/q1.lean")}', env=bot_env)
    sh('git', '-C', str(op), 'checkout', '-q', '-')
    sh('git', '-C', str(op), 'merge', '-q', '--no-ff', '-m', 'Merge a pull request', 'r5pr')
    sh('git', '-C', str(op), 'push', '-q', 'origin', 'HEAD:main')
    op_commit('operator: no stop', rm=['.github/land-audit-stop'])
    # (a person's commit that adds the stop, with the exact trailer)
    op_commit(f'by hand\n\n{trailer("proofs/q2.lean")}', add={'.github/land-audit-stop': 'hand\n'})
    op_commit('operator: removed', rm=['.github/land-audit-stop'])
    # (the bot's commit with the trailer that does not add the stop)
    op_commit(f'no stop added\n\n{trailer("proofs/q3.lean")}', env=bot_env, add={'statements/r5.lean': 'x\n'})
    # (the bot's commit adding the stop, whose line only starts with the trailer)
    op_commit(f'prefix\n\n{trailer("proofs/q4.lean")}.bak', env=bot_env, add={'.github/land-audit-stop': 'p\n'})
    op_commit('operator: removed', rm=['.github/land-audit-stop'])
    for k_, (path, why) in enumerate((('proofs/q1.lean', "a pull request's commit (second parent)"),
                                       ('proofs/q2.lean', "a person's commit"),
                                       ('proofs/q3.lean', 'a commit that does not add the stop'),
                                       ('proofs/q4.lean', 'a line that only starts with the trailer'))):
        r, before, wd, pf = try_stop(path)
        written = stop_on_main() and sh('git', '--git-dir', str(origin), 'rev-parse', 'main^').stdout.strip() == before
        check5(r.returncode == 0 and written and not (wd / 'stop-earlier').exists(),
               f'(4) stop: {why} does not suppress a new stop: {r.returncode} {written} {r.stdout[-200:]} {r.stderr[-200:]}')
        if stop_on_main():
            op_commit('operator: removed', rm=['.github/land-audit-stop'])
    # (the bot's own stop, written above for q4 and removed since: found, not added again)
    r, before, wd, pf = try_stop('proofs/q4.lean')
    check5(r.returncode == 0 and origin_main() == before and (wd / 'stop-earlier').exists(),
           f'(4) stop: the bot\'s own stop, removed by an operator, is still found: {r.returncode} {r.stdout[-200:]} {r.stderr[-200:]}')

    # (5) a damaged stop-pending.json: never a stop (stop-text and stop refuse it: exit 4; the stop script too), red;
    # a dispatch with reset_pending drops it (round 10: start_at, forced or not, keeps it; tested in round 10)
    dmg = fx / 'r5dmg.json'
    dmg.write_text('{"x": 1}\n')
    r = run5('stop-text', '--mismatch', str(dmg))
    check5(r.returncode == 4 and not r.stdout, f'(5) stop-text: a damaged record gives no stop text (exit 4): {r.returncode} {r.stdout[:100]!r}')
    (fx / 'r5anytext.txt').write_text(la.stop_text(dict(mm, path='proofs/q9.lean'), 'R5'))
    (fx / 'r5swd').mkdir()
    before = origin_main()
    r = run5('stop', '--repo', str(rec), '--text', str(fx / 'r5anytext.txt'), '--work', str(fx / 'r5swd'), '--pending', str(dmg))
    check5(r.returncode == 4 and origin_main() == before, f'(5) stop: a damaged pending record is never a stop (exit 4): {r.returncode} {r.stderr[-200:]}')
    ws5 = fx / 'r5ws'
    sh('git', 'clone', '-q', '--depth', '1', f'file://{origin}', str(ws5))
    (ws5 / 'tools').mkdir(exist_ok=True)
    for f_ in ('land_audit.py', 'land_audit_stop.sh'):
        shutil.copy(ROOT / 'tools' / f_, ws5 / 'tools' / f_)
    r = sh('bash', str(ws5 / 'tools/land_audit_stop.sh'), str(dmg), str(fx / 'r5swd2'), cwd=ws5,
           env=dict(os.environ, GITHUB_WORKSPACE=str(ws5), OMA_APP_ID='', OMA_APP_KEY=''), ok=False)
    check5(r.returncode == 4 and origin_main() == before, f'(5) tools/land_audit_stop.sh: a damaged record: exit 4, nothing written: {r.returncode} {r.stderr[-200:]}')
    for k_, extra in enumerate((['--reset-pending'],)):
        st_, po_ = fx / f'r5dst{k_}', fx / f'r5dpo{k_}'
        st_.mkdir()
        (st_ / 'cursor').write_text(c1 + '\n')
        (st_ / 'queue.jsonl').write_text(good_q)
        (st_ / 'stop-pending.json').write_text('{"x": 1}\n')
        r = run5('plan', '--repo', str(mirror), '--state', str(st_), '--out', str(po_), '--main', main1, '--state-present',
                 '--now', '2000', *extra)
        check5(r.returncode == 0 and not (po_ / 'FATAL').exists() and not (po_ / 'stop-pending.json').exists()
               and (po_ / 'pending-dropped').exists(),
               f'(5) plan: {extra[0]} drops a damaged stop-pending.json: {r.returncode} {read(po_ / "FATAL")!r} {r.stderr[-300:]}')

    if stop_on_main():   # (each case starts with no stop on main)
        op_commit('operator: removed', rm=['.github/land-audit-stop'])
    # (6) the switch read on live main right before the stop: not "on", nothing written (exit 5, kept pending)
    op_commit('switch: shadow', add={'.github/land-audit': 'shadow\n'})
    before = origin_main()
    r, _, wd, pf = try_stop('proofs/q6.lean')
    check5(r.returncode == 5 and origin_main() == before and not stop_on_main(),
           f'(6) stop: the switch on main is shadow: not written (exit 5): {r.returncode} {r.stdout[-200:]} {r.stderr[-200:]}')
    op_commit('switch: on', add={'.github/land-audit': 'on\n'})

    # (7) the workflow: the pending stop runs before any download, never reading the plan's files
    wfy5 = yaml.safe_load((ROOT / '.github/workflows/land-audit.yml').read_text())
    steps5 = wfy5['jobs']['record']['steps']
    ip5 = next((k_ for k_, x in enumerate(steps5) if 'Pending stop' in str(x.get('name'))), 99)
    downloads = [k_ for k_, x in enumerate(steps5) if 'download-artifact' in str(x.get('uses'))]
    check5(downloads and ip5 < min(downloads) and '/plan' not in steps5[ip5].get('run', ''),
           f'(7) workflow: the pending stop before any download, independent of the plan: {ip5} {downloads}')

    if stop_on_main():   # (each case starts with no stop on main)
        op_commit('operator: removed', rm=['.github/land-audit-stop'])
    # (8, 0) the record job's own steps, twice, 10 minutes apart, with a pending stop that cannot be pushed: the second
    # run posts nothing (every line said has its key)
    try:
        mm8 = dict(mm, commit=c1, path='proofs/q8.lean', t=int(_t.time()))
        st8 = fx / 'r5st8'
        st8.mkdir()
        (st8 / 'stop-pending.json').write_text(json.dumps(mm8) + '\n')
        (st8 / 'cursor').write_text(c1 + '\n')
        r = run5('save-state', '--repo', str(rec), '--dir', str(st8), '--message', 'a stop pending (round 5)')
        hook = origin / 'hooks/pre-receive'
        hook.write_text('#!/usr/bin/env bash\nread o n r; [[ $r == refs/heads/main ]] && { echo "protected branch hook declined" >&2; exit 1; }; exit 0\n')
        os.chmod(hook, 0o755)
        step5 = lambda name: next((x for x in steps5 if name in str(x.get('name'))), {}).get('run', 'exit 9')
        g8 = gh_dir('r5gh8', [])
        counts = []
        for k_ in range(2):
            rt8 = fx / f'r5rt{k_}'
            rt8.mkdir()
            env8 = dict(os.environ, RUNNER_TEMP=str(rt8), GITHUB_WORKSPACE=str(ws5), REPO='o/r', RUN_URL=f'RUN8-{k_}', MODE='on',
                        ISSUE='', GITHUB_STEP_SUMMARY=str(fx / 'summary5.md'), PATH=f"{g8}:{os.environ['PATH']}",
                        FAKE_NOW=str(T0 + 40 * 3600 + 600 * k_), OMA_APP_ID='', OMA_APP_KEY='', LAND_AUDIT_STOP_TRIES='1')
            sh('bash', '-c', step5('Pending stop'), cwd=ws5, env=env8, ok=False)
            sh('bash', '-c', step5('and alert'), cwd=ws5, env=env8, ok=False)
            counts.append((len(st5(g8)['issues']), len(st5(g8)['comments']), (rt8 / 'pend' / 'failed').exists()))
        hook.unlink()
        check5(counts == [(1, 0, True), (1, 0, True)] and not stop_on_main(),
               f'(8) alert: a stop that cannot be pushed is said once, not every run: {counts} {st5(g8)}')
    except Exception as error:
        check5(False, f'(8) e2e: {error!r}')

    # (9) Lean's stream past the cap: its last part (the wrapper's rolling tail) read before "no error"
    capped = fx / 'r5cap.jsonl'
    info = (json.dumps(dict(severity='information', data='y' * 1000)) + '\n').encode()
    with capped.open('wb') as f_:
        n_ = 0
        while n_ < la.LEAN_LOG_MAX:
            f_.write(info[:la.LEAN_LOG_MAX - n_])
            n_ += min(len(info), la.LEAN_LOG_MAX - n_)
    Path(str(capped) + '.tail').write_bytes(info[300:] + info * 3 + (json.dumps(dict(severity='error', data='late')) + '\n').encode())
    check5(la.lean_error_count(capped) == 1, f'(9) lean_error_count: an error in the tail after the cap: {la.lean_error_count(capped)}')
    Path(str(capped) + '.tail').write_bytes(info * 3)
    check5(la.lean_error_count(capped) == 0, '(9) lean_error_count: no error in the head nor the tail')
    elan9, work9 = fx / 'r5elan', fx / 'r5work'
    (elan9 / 'bin').mkdir(parents=True)
    work9.mkdir()
    (elan9 / 'bin/lake').write_text('#!/usr/bin/env bash\nexec python3 -I -c \'import sys\nline = b\'"\'"\'{"severity":"information","data":"\'"\'"\' + b"x" * 1000 + b\'"\'"\'"}\\n\'"\'"\'\n'
                                    'for _ in range(18000): sys.stdout.buffer.write(line)\n'
                                    'sys.stdout.buffer.write(b\'"\'"\'{"severity":"error","data":"at the end"}\\n\'"\'"\')\n\'\n')
    os.chmod(elan9 / 'bin/lake', 0o755)
    a9 = types.SimpleNamespace(oma_fc='', elan_home=str(elan9), bwrap=str(bwrap), check_timeout=120)
    try:
        rc9, v9, _, e9 = la.run_check(a9, ws6, work9, 'late', 'proofs/big.lean', _t.time() + 300)
        check5(e9 == 1 and isinstance(v9, dict) and (work9 / 'out-late' / 'lean.jsonl').stat().st_size == la.LEAN_LOG_MAX,
               f'(9) run_check: an error after the 16 MB cap is seen (the tail): {e9} {str(v9)[:200]}')
    except Exception as error:
        check5(False, f'(9) run_check: {error!r}')
    shutil.rmtree(work9, ignore_errors=True)
    capped.unlink()

    # (10) a [batch] landing that names no main for the server's check (unknown provenance) is never a stop, its
    # prerequisites unchanged on main or not: prereq-unknown, unresolved and alerted
    cur10 = origin_main()
    sh('git', '-C', str(seed), 'fetch', '-q', f'file://{origin}', 'main')
    sh('git', '-C', str(seed), 'reset', '-q', '--hard', 'FETCH_HEAD')
    h10 = head_commit('h10')
    land({'statements/z10.lean': 'z10\n'}, 'statement z10 (test)', env=base_env)
    c10 = land({'proofs/z10.lean': 'REJECT\n'}, 'proofs/z10.lean (#70)\n\nLand-audit: leanfast proofs/z10.lean', second=h10)
    sh('git', '-C', str(mirror), 'fetch', '-q', 'origin', '+main:main')
    st10, p10, rs10 = fx / 'r5st10', fx / 'r5p10', fx / 'r5res10'
    st10.mkdir()
    rs10.mkdir()
    (st10 / 'cursor').write_text(cur10 + '\n')
    run5('plan', '--repo', str(mirror), '--state', str(st10), '--out', str(p10), '--main', main_now(), '--now', '9000')
    plan10 = [x for x in la.jsonl(p10 / 'plan.jsonl') if x['commit'] == c10]
    res10 = {}
    for x in plan10:
        run_tool('audit', '--ws', str(ws), '--plan', str(p10 / 'plan.jsonl'), '--shard', str(x['shard']), '--results',
                 str(rs10 / f"results-{x['shard']}.jsonl"), '--work', str(fx / 'work'), '--bwrap', str(bwrap), env=env)
        res10.update((y['commit'], y) for y in la.jsonl(rs10 / f"results-{x['shard']}.jsonl"))
    check5(len(plan10) == 1 and plan10[0].get('env') == '' and res10.get(c10, {}).get('cls') == 'prereq-unknown',
           f'(10) audit: no main named, prerequisites unchanged: prereq-unknown, never a MISMATCH: {plan10} {res10.get(c10)}')
    print(f'round 5: {len(R5)} failed')
    # ==== round 6 ====================================================================================================
    R6 = []

    def check6(cond, msg):
        check(cond, msg)
        if not cond:
            R6.append(msg)

    # (1) a MISMATCH alert that could not be posted for 3 runs, behind 30 other alerts a run, is never dropped from
    # alert-unsent.md (cut at whole items; the drop counted), and is posted when posting works again
    g6 = gh_dir('r6gh1', [dict(number=61, title='land-audit alerts', body='x', open=True, t=T0, user='boss')],
                roles={'boss': 'admin'})
    uns6 = fx / 'r6unsent.md'
    (g6 / 'post-fails').write_text('')
    mm6 = ('**Land audit MISMATCH**: leanfast accepted a file that the stock `tools/check.sh` rejects.'
           + key('mismatch:r6') + '\n\n- file: `proofs/r6.lean`\n- leanfast: accepted\n')
    for n6 in range(3):
        items6 = ''.join(f'- other {n6}.{i} ' + 'x' * 600 + key(f'r6o{n6}.{i}') + '\n' for i in range(30))
        post5(g6, (mm6 + '\n' if n6 == 0 else '') + '**Land audit: needs attention**\n\n' + items6, T0 + 1000 * (n6 + 1),
              ('--unsent', str(uns6)))
        u6 = read(uns6)
        check6('proofs/r6.lean' in u6 and 'leanfast: accepted' in u6 and len(u6) < 31000 and not st5(g6)['comments']
               and all(ln.endswith('-->') for ln in u6.splitlines() if ln.startswith('- other')),
               f'(1) alert: run {n6 + 1} unposted: the MISMATCH kept in alert-unsent.md, whole items only: {len(u6)} {u6[:300]!r}')
    check6('older alerts dropped' in u6 and 'other 2.0 ' in u6, f'(1) alert: the dropped items counted, the newest kept: {u6[-600:]!r}')
    (g6 / 'post-fails').unlink()
    post5(g6, '**Land audit: needs attention**\n\n- the fourth run' + key('r6four') + '\n', T0 + 5000, ('--unsent', str(uns6)))
    bodies6 = [c['body'] for c in st5(g6)['comments']]
    check6(any('proofs/r6.lean' in b for b in bodies6) and all(len(b) <= la.COMMENT_MAX for b in bodies6) and not uns6.exists(),
           f'(1) alert: the MISMATCH posted when posting works again: {[len(b) for b in bodies6]} {uns6.exists()}')
    # (2) a huge alert: posted in several comments, each within the cap; an item over the cap alone is cut, and says so
    g7 = gh_dir('r6gh2', [])
    big6 = ('**Land audit: needs attention**\n\n' + ''.join(f'- item {i} ' + 'y' * 600 + key(f'r6b{i}') + '\n' for i in range(300))
            + '- huge ' + 'z' * 100000 + key('r6huge') + '\n')
    r = post5(g7, big6, T0 + 100, ('--unsent', str(fx / 'r6unsent2.md')))
    s7 = st5(g7)
    bodies7 = [i['body'] for i in s7['issues']] + [c['body'] for c in s7['comments']]
    every = all(any(la.alert_key(f'r6b{i}').strip() in b for b in bodies7) for i in range(300))
    check6(len(s7['issues']) == 1 and len(bodies7) >= 4 and all(len(b) <= la.COMMENT_MAX for b in bodies7) and every
           and any('cut: this item is over' in b and '- huge zzz' in b for b in bodies7) and not (fx / 'r6unsent2.md').exists(),
           f'(2) alert: a huge alert split into comments within the cap: {[len(b) for b in bodies7]} {every} {r.stdout[-300:]} {r.stderr[-300:]}')

    # (3) a forced start_at (a recovery) fetches only start_at: an old cursor off main is not searched for, so the
    # fetch budget is not spent on it (without force it is: FATAL), and the plan resumes from start_at
    sm_tip = sh('git', '-C', str(sm), 'rev-parse', 'main').stdout.strip()
    slow_env = dict(os.environ, PATH=f"{slow}:{os.environ['PATH']}")
    fp6 = {}
    for name6, extra6 in (('plain', ()), ('forced', ('--force-start-at', sm_tip))):
        mg_ = fx / f'r6mg-{name6}.git'
        sh('git', 'init', '-q', '--bare', str(mg_))
        r = run5('fetch-main', '--repo', str(mg_), '--url', f'file://{sm}', '--problem', str(fx / f'r6fp-{name6}'), '--depth', '1',
                 '--budget', '4', '--want', sm_side, sm_side, sm_tip, *extra6, env=slow_env, timeout=60)
        fp6[name6] = (r.returncode, read(fx / f'r6fp-{name6}'))
    check6(fp6['plain'][1].startswith("main's history could not be fetched in full within") and fp6['forced'] == (0, ''),
           f'(3) fetch-main: a forced start_at is fetched alone, the old cursor not searched for: {fp6}')
    st6, p6 = fx / 'r6st', fx / 'r6p'
    st6.mkdir()
    (st6 / 'cursor').write_text(sm_side + '\n')
    (st6 / 'queue.jsonl').write_text('')
    r = run5('plan', '--repo', str(fx / 'r6mg-forced.git'), '--state', str(st6), '--out', str(p6), '--main', sm_tip,
             '--state-present', '--start-at', sm_tip, '--last-cursor', sm_side, '--force-start-at',
             '--fetch-problem', str(fx / 'r6fp-forced'), '--now', '2000')
    check6(not (p6 / 'FATAL').exists() and read(p6 / 'cursor').strip() == sm_tip and 'resumed from start_at' in r.stdout,
           f'(3) plan: the forced start_at resumes the scan: {read(p6 / "FATAL")!r} {r.stdout[-300:]} {r.stderr[-300:]}')

    # (4) the 'older alerts dropped' notice carries a fixed key: FATAL runs that each post the same saved
    # alert-unsent.md (their state is not saved) say it once, not once a run
    g8 = gh_dir('r6gh3', [dict(number=62, title='land-audit alerts', body='x', open=True, t=T0, user='boss')],
                roles={'boss': 'admin'})
    uns8 = fx / 'r6unsent3.md'
    saved8 = la.trim_unsent('**Land audit: needs attention**\n\n'
                            + ''.join(f'- old {i} ' + 'w' * 600 + key(f'r6d{i}') + '\n' for i in range(80)))
    check6('older alerts dropped' in saved8 and la.DROPPED.search(saved8) is not None,
           f'(4) trim_unsent: the notice made, its count still read: {saved8[-400:]!r}')
    for n8 in range(4):
        uns8.write_text(saved8 + '\n')   # (a FATAL run: the state, so alert-unsent.md, as before the run)
        post5(g8, '', T0 + 9000 + 600 * n8, ('--unsent', str(uns8)))
    notes8 = [c['body'] for c in st5(g8)['comments'] if 'older alerts dropped' in c['body']]
    check6(len(notes8) == 1, f'(4) alert: the dropped notice said once over 4 FATAL runs, not {len(notes8)} times')
    print(f'round 6: {len(R6)} failed')
    # ==== round 6, the on-items (3, 4, 5, 6a, 6b) ======================================================================
    R6B = []

    def check6b(cond, msg):
        check(cond, msg)
        if not cond:
            R6B.append(msg)

    # (3) a [batch] landing audited before the census that names the server's main: parked as prereq-unknown. When
    # the census comes (a later run), the main is filled in and the file planned again: a stock rejection is then a
    # MISMATCH (the stop). A census with no main for it leaves it parked (never a stop)
    o10 = fx / 'r6b-o10'
    run_tool('record', '--state', str(p10), '--plan', str(p10 / 'plan.jsonl'), '--out', str(o10), '--now', '9100',
             '--mode', 'on', *[str(rs10 / f"results-{x['shard']}.jsonl") for x in plan10])
    q10 = [x for x in la.jsonl(o10 / 'queue.jsonl') if x['commit'] == c10]
    env10 = sh('git', '-C', str(mirror), 'rev-parse', f'{c10}^1').stdout.strip()
    cen_none, cen_env = fx / 'r6b-census0.jsonl', fx / 'r6b-census1.jsonl'
    acc10 = dict(pr=70, head=h10, t=9500, checker='remote', verdict='accepted')
    cen_none.write_text(json.dumps(acc10) + '\n')
    cen_env.write_text(json.dumps(dict(acc10, env_commit=env10)) + '\n')
    p11a, p11 = fx / 'r6b-p11a', fx / 'r6b-p11'
    run5('plan', '--repo', str(mirror), '--state', str(o10), '--out', str(p11a), '--main', main_now(), '--now', '9600',
         '--state-present', '--census', str(cen_none))
    check6b(len(q10) == 1 and q10[0].get('parked') and not [x for x in la.jsonl(p11a / 'plan.jsonl') if x['commit'] == c10],
            f'(3) plan: a census with no main for it: still parked, not planned: {q10}')
    r = run5('plan', '--repo', str(mirror), '--state', str(o10), '--out', str(p11), '--main', main_now(), '--now', '9600',
             '--state-present', '--census', str(cen_env))
    plan11 = [x for x in la.jsonl(p11 / 'plan.jsonl') if x['commit'] == c10]
    check6b(len(plan11) == 1 and plan11[0].get('env') == env10 and not plan11[0].get('parked'),
            f'(3) plan: the census names the main later: filled in, planned again: {plan11} {r.stdout[-300:]} {r.stderr[-300:]}')
    rs11, o11 = fx / 'r6b-rs11', fx / 'r6b-o11'
    rs11.mkdir()
    for x in plan11:
        run_tool('audit', '--ws', str(ws), '--plan', str(p11 / 'plan.jsonl'), '--shard', str(x['shard']), '--results',
                 str(rs11 / f"results-{x['shard']}.jsonl"), '--work', str(fx / 'work'), '--bwrap', str(bwrap), env=env)
    run_tool('record', '--state', str(p11), '--plan', str(p11 / 'plan.jsonl'), '--out', str(o11), '--now', '9700',
             '--mode', 'on', *[str(rs11 / f"results-{x['shard']}.jsonl") for x in plan11])
    mm11 = json.loads(read(o11 / 'mismatch.json') or '{}')
    pend11 = json.loads(read(o11 / 'stop-pending.json') or '{}')
    check6b(mm11.get('commit') == c10 and pend11.get('commit') == c10 and la.stop_pending_ok(read(o11 / 'stop-pending.json')),
            f'(3) record: the stock rejection, its main now known: a MISMATCH and the stop pending: {mm11} {pend11}')

    # (4) Lean's stream: an error in the middle of a long stream (past the copy's 16 MB, before its last 4 MB) is seen
    # by the wrapper's scan of the whole stream; an error on the tail's first line is read (never skipped)
    gen = fx / 'r6b-gen.py'
    gen.write_text('import sys\nw = sys.stdout.buffer.write\nline = b\'{"severity":"information","data":"\' + b"x" * 987 + b\'"}\\n\'\n'
                   'err = b\'{"severity":"error","data":"here"}\\n\'\na, b = int(sys.argv[1]), int(sys.argv[2])\n'
                   'for _ in range(a): w(line)\nw(err)\nfor _ in range(b): w(line)\n')
    elan_b, work_b = fx / 'r6b-elan', fx / 'r6b-work'
    (elan_b / 'bin').mkdir(parents=True)
    for name_b, (n_a, n_b) in (('middle', (17000, 5000)), ('tailfirst', (16384, 10))):
        work_b.mkdir(exist_ok=True)
        (elan_b / 'bin/lake').write_text(f'#!/usr/bin/env bash\nexec python3 -I {gen} {n_a} {n_b}\n')
        os.chmod(elan_b / 'bin/lake', 0o755)
        ab = types.SimpleNamespace(oma_fc='', elan_home=str(elan_b), bwrap=str(bwrap), check_timeout=120)
        try:
            rcb, vb, _, eb = la.run_check(ab, ws6, work_b, name_b, 'proofs/big.lean', _t.time() + 300)
            full_b = (n_a + n_b) * 1024 + len(b'{"severity":"error","data":"here"}\n')
            check6b(eb == 1 and isinstance(vb, dict) and vb.get('log') == f'bytes {full_b}'
                    and (work_b / f'out-{name_b}' / 'lean.jsonl').stat().st_size == la.LEAN_LOG_MAX,
                    f'(4) run_check: an error {name_b} of a {full_b >> 20} MB stream is seen, check.sh gets every byte: {eb} {str(vb)[:200]}')
        except Exception as error:
            check6b(False, f'(4) run_check {name_b}: {error!r}')
        shutil.rmtree(work_b, ignore_errors=True)
    # (the copy alone, no scan: the tail's first line is the end of the copy's cut last line, or a whole line)
    info_b = b'{"severity":"information","data":"' + b'y' * 987 + b'"}\n'
    err_b = b'{"severity":"error","data":"first of the tail"}\n'
    capped_b = fx / 'r6b-cap.jsonl'
    for name_b, cut_b in (('cut line', 10), ('whole line', 0)):
        # (1,024-byte lines: the copy ends on a line's end, then err_b's first cut_b bytes)
        filler = b'{"severity":"information","data":"' + b'z' * (987 - cut_b) + b'"}\n'
        head_b = info_b * (la.LEAN_LOG_MAX // len(info_b) - 1) + filler + err_b[:cut_b]
        capped_b.write_bytes(head_b)
        Path(str(capped_b) + '.tail').write_bytes(err_b[cut_b:] + info_b * 3)
        check6b(len(head_b) == la.LEAN_LOG_MAX and la.lean_error_count(capped_b) == 1,
                f'(4) lean_error_count: an error on the tail\'s first line ({name_b}) is read: {len(head_b)} {la.lean_error_count(capped_b)}')
    Path(str(capped_b) + '.tail').write_bytes(info_b * 3)
    check6b(la.lean_error_count(capped_b) == 0, '(4) lean_error_count: no error anywhere: 0')
    capped_b.unlink()
    Path(str(capped_b) + '.tail').unlink()

    # (5) main's history that cannot be read (the old stop commit's diff) is unknown, never "no earlier stop": the
    # stop an operator removed is not written again; it stays pending (exit 1) and is said
    if stop_on_main():
        op_commit('operator: removed', rm=['.github/land-audit-stop'])
    nodiff = fx / 'r6b-nodiff'
    nodiff.mkdir()
    (nodiff / 'git').write_text(f'#!/usr/bin/env bash\nfor a in "$@"; do [[ $a == diff-tree ]] && {{ echo "fatal: could not '
                                f'read the tree (test)" >&2; exit 128; }}; done\nexec {real_git} "$@"\n')
    os.chmod(nodiff / 'git', 0o755)
    r, before, wd, pf = try_stop('proofs/q4.lean', env=dict(os.environ, PATH=f"{nodiff}:{os.environ['PATH']}",
                                                            LAND_AUDIT_STOP_TRIES='2'))
    check6b(r.returncode == 1 and origin_main() == before and not stop_on_main() and (wd / 'history-unread').exists()
            and 'stop_commit' not in read(pf),
            f'(5) stop: the old stop\'s diff cannot be read: not written, kept pending (exit 1): {r.returncode} {r.stdout[-200:]} {r.stderr[-300:]}')
    r, before, wd, pf = try_stop('proofs/q4.lean')
    check6b(r.returncode == 0 and origin_main() == before and (wd / 'stop-earlier').exists(),
            f'(5) stop: read again, the operator\'s removal is found: {r.returncode} {r.stdout[-200:]}')

    # (6a) the pending stop has its own early job, needing neither the plan nor the audit matrix: it writes a pending
    # stop at once when the switch is on, nothing when it is off, shadow or unreadable; one stop writer at a time
    wfy6 = yaml.safe_load((ROOT / '.github/workflows/land-audit.yml').read_text())
    jobs6 = wfy6['jobs']
    pj = jobs6.get('pending', {})
    prun = '\n'.join(x.get('run', '') for x in pj.get('steps', []))
    grp = lambda j_: (j_.get('concurrency') or {}).get('group')
    check6b(pj and 'needs' not in pj and 'land_audit_stop.sh' in prun and 'mode .github/land-audit' in prun
            and not any('download-artifact' in str(x.get('uses')) for x in pj.get('steps', []))
            and 'pending' in jobs6['record'].get('needs', []) and grp(pj) and grp(pj) == grp(jobs6['record'])
            and (pj.get('permissions') or {}).get('contents') == 'write',
            f'(6a) workflow: an early pending-stop job, independent of the audit, one writer at a time: {sorted(pj)} {jobs6["record"].get("needs")}')
    mm6a = dict(mm, commit=c1, path='proofs/e6.lean', t=int(_t.time()))
    st6a = fx / 'r6b-st6a'
    st6a.mkdir()
    (st6a / 'stop-pending.json').write_text(json.dumps(mm6a) + '\n')
    (st6a / 'cursor').write_text(c1 + '\n')
    run5('save-state', '--repo', str(rec), '--dir', str(st6a), '--message', 'a stop pending (round 6, 6a)')
    sh('git', '-C', str(ws5), 'fetch', '-q', 'origin', 'main')
    sh('git', '-C', str(ws5), 'reset', '-q', '--hard', 'FETCH_HEAD')
    for f_ in ('land_audit.py', 'land_audit_stop.sh'):
        shutil.copy(ROOT / 'tools' / f_, ws5 / 'tools' / f_)
    seen6a = []
    for k_, word in enumerate(('shadow', 'off', None, 'on')):
        sw6 = ws5 / '.github/land-audit'
        if word is None:
            sw6.unlink(missing_ok=True)
        else:
            sw6.write_text(word + '\n')
        rt6 = fx / f'r6b-rt{k_}'
        rt6.mkdir()
        before = origin_main()
        r = sh('bash', '-c', '\n'.join(x.get('run', '') for x in pj.get('steps', []) if x.get('run')) or 'exit 9', cwd=ws5,
               env=dict(os.environ, RUNNER_TEMP=str(rt6), GITHUB_WORKSPACE=str(ws5), REPO='o/r', RUN_URL='R6A',
                        OMA_APP_ID='', OMA_APP_KEY=''), ok=False)
        if r.returncode:
            # The scratch remote and pending record belong to this test. Only
            # report the failing stage and bounded diagnostics from the fixture.
            work6a = rt6 / 'early' / 'work'
            marks = [f for f in ('stop.txt', 'history-unread', 'stop-index.1', 'stop-commit')
                     if (work6a / f).is_file()]
            print(f'pending stop {word!r} rc={r.returncode} files={marks} '
                  f'output={r.stdout[-350:]!r} stderr={r.stderr[-650:]!r}', file=sys.stderr)
        seen6a.append((word, r.returncode, stop_on_main(), origin_main() != before))
    stop_txt6 = sh('git', '--git-dir', str(origin), 'show', 'main:.github/land-audit-stop', ok=False).stdout
    check6b(seen6a == [('shadow', 0, False, False), ('off', 0, False, False), (None, 0, False, False), ('on', 0, True, True)]
            and 'proofs/e6.lean' in stop_txt6,
            f'(6a) the early job: no stop unless the switch is on, then the pending stop written: {seen6a}')
    if stop_on_main():
        op_commit('operator: removed', rm=['.github/land-audit-stop'])

    # (round 9: a small main of known dates, read as main's history by stop_in_history: A (2020-01-01),
    # S the bot's stop (trailer h9), R an operator's removal of it)
    T_A, T_S, T_R = 1577836800, 1591700000, 1591800000
    o9, s9 = fx / 'r9-origin.git', fx / 'r9-seed'
    sh('git', 'init', '-q', '--bare', '-b', 'main', str(o9))
    for k, v in (('uploadpack.allowFilter', 'true'), ('uploadpack.allowAnySHA1InWant', 'true')):
        sh('git', '-C', str(o9), 'config', k, v)
    sh('git', 'init', '-q', '-b', 'main', str(s9))
    key9 = f'{c1} proofs/h9.lean'
    for when, who, msg, add9, rm9 in ((T_A, base_env, 'start', 'README', None),
                                      (T_S, bot, f'Land audit stop\n\nLand-audit-stop: {key9}', '.github/land-audit-stop', None),
                                      (T_R, base_env, 'operator: removed', None, '.github/land-audit-stop')):
        if add9:
            (s9 / add9).parent.mkdir(parents=True, exist_ok=True)
            (s9 / add9).write_text(msg + '\n')
        if rm9:
            (s9 / rm9).unlink()
        sh('git', 'add', '-A', cwd=s9)
        sh('git', 'commit', '-qm', msg, cwd=s9, env=dict(who, GIT_AUTHOR_DATE=f'@{when} +0000', GIT_COMMITTER_DATE=f'@{when} +0000'))
    sh('git', 'push', '-q', f'file://{o9}', 'main', cwd=s9)
    url9 = f'file://{o9}'

    print(f'round 6 on-items: {len(R6B)} failed')
    # ==== round 9 (items 1 to 4) =====================================================================================
    R9 = []

    def check9(cond, msg):
        check(cond, msg)
        if not cond:
            R9.append(msg)

    # (1) a one-parent landing whose pull request has two accepted heads naming different mains (B: the statement as it
    # is at the landing, first in the heads' order; A: as it was): rejected at B, accepted at A. Which head landed is
    # not known: prereq-unknown, never a MISMATCH. At enqueue (a merge-API squash) and at the late census (the bot's
    # line with no main, parked as prereq-unknown first)
    sh('git', '-C', str(seed), 'fetch', '-q', f'file://{origin}', 'main')
    sh('git', '-C', str(seed), 'reset', '-q', '--hard', 'FETCH_HEAD')
    cur9 = main_now()
    envA = land({'statements/z11.lean': 'z11\n', 'statements/z12.lean': 'z12\n'}, 'statements z11 z12 (test)', env=base_env)
    h80, h81 = sorted([head_commit('h80x'), head_commit('h80y')]), sorted([head_commit('h81x'), head_commit('h81y')])
    envB = land({'statements/z11.lean': 'z11 changed\n', 'statements/z12.lean': 'z12 changed\n'}, 'statements changed (test)',
                env=base_env)
    c11 = land({'proofs/z11.lean': 'NEEDORIG\n'}, 'proofs/z11.lean (#80)\n\nLand-audit: leanfast proofs/z11.lean', env=webflow)
    c12 = land({'proofs/z12.lean': 'NEEDORIG\n'}, 'proofs/z12.lean (#81)\n\nLand-audit: leanfast proofs/z12.lean')
    sh('git', '-C', str(mirror), 'fetch', '-q', 'origin', '+main:main')

    def cen9(pr, hs):
        return [dict(pr=pr, head=hs[0], t=9500, checker='remote', verdict='accepted', env_commit=envB),
                dict(pr=pr, head=hs[1], t=9500, checker='remote', verdict='accepted', env_commit=envA)]
    cen9a, cen9b = fx / 'r9-cen-a.jsonl', fx / 'r9-cen-b.jsonl'
    cen9a.write_text(''.join(json.dumps(x) + '\n' for x in cen9(80, h80)))
    cen9b.write_text(''.join(json.dumps(x) + '\n' for x in cen9(80, h80) + cen9(81, h81)))

    def audit9(pdir, tag):
        rs_ = fx / f'r9-rs{tag}'
        rs_.mkdir()
        res_ = {}
        for x in la.jsonl(pdir / 'plan.jsonl'):
            if x['commit'] in (c11, c12):
                run_tool('audit', '--ws', str(ws), '--plan', str(pdir / 'plan.jsonl'), '--shard', str(x['shard']), '--results',
                         str(rs_ / f"results-{x['shard']}.jsonl"), '--work', str(fx / 'work'), '--bwrap', str(bwrap), env=env)
        files = sorted(rs_.glob('results-*.jsonl'))
        for f_ in files:
            res_.update((y['commit'], y) for y in la.jsonl(f_))
        return res_, files
    st9, p9a, o9a, p9b, o9b = (fx / f'r9-{n_}' for n_ in ('st', 'pa', 'oa', 'pb', 'ob'))
    st9.mkdir()
    (st9 / 'cursor').write_text(cur9 + '\n')
    r = run5('plan', '--repo', str(mirror), '--state', str(st9), '--out', str(p9a), '--main', main_now(), '--now', '9600',
             '--per-job', '1', '--census', str(cen9a))
    q9 = {x['commit']: x for x in la.jsonl(p9a / 'queue.jsonl')}
    check9(q9.get(c11, {}).get('env') == envB and q9[c11].get('envs') == [envB, envA] and q9.get(c12, {}).get('env') == '',
           f'(1) plan: a squash of a pull request with two accepted heads: both mains kept: {q9.get(c11)} {r.stderr[-300:]}')
    res9, files9 = audit9(p9a, 'a')
    check9(res9.get(c11, {}).get('cls') == 'prereq-unknown' and res9.get(c12, {}).get('cls') == 'prereq-unknown',
           f'(1) audit: rejected at one main, accepted at the other: prereq-unknown, not a MISMATCH: {res9.get(c11)}')
    run_tool('record', '--state', str(p9a), '--plan', str(p9a / 'plan.jsonl'), '--out', str(o9a), '--now', '9700',
             '--mode', 'on', *map(str, files9))
    r = run5('plan', '--repo', str(mirror), '--state', str(o9a), '--out', str(p9b), '--main', main_now(), '--now', '9800',
             '--per-job', '1', '--state-present', '--census', str(cen9b))
    plan9 = {x['commit']: x for x in la.jsonl(p9b / 'plan.jsonl')}
    check9(plan9.get(c12, {}).get('env') == envB and plan9[c12].get('envs') == [envB, envA] and c11 not in plan9,
           f'(1) plan: the late census names two mains: both kept, unparked: {plan9.get(c12)} {r.stderr[-300:]}')
    res9, files9 = audit9(p9b, 'b')
    run_tool('record', '--state', str(p9b), '--plan', str(p9b / 'plan.jsonl'), '--out', str(o9b), '--now', '9900',
             '--mode', 'on', *map(str, files9))
    check9(res9.get(c12, {}).get('cls') == 'prereq-unknown' and not (o9b / 'mismatch.json').exists()
           and not (o9b / 'stop-pending.json').exists(),
           f'(1) audit and record: unparked, rejected at one main only: prereq-unknown, no stop: {res9.get(c12)}')
    leftover = sh('git', '-C', str(ws), 'status', '--porcelain', '--untracked-files=all').stdout.strip()
    check9(not leftover, f'(1) audit: the prerequisites put back: {leftover}')

    # (2) one message over 16 MB (a single line of 17 MB) whose error key is at its end: seen by the scan, whether it is
    # the last message (the copy's tail then joins it to the copy's cut line: seen before too) or 5 MB of other
    # messages follow it (the tail is then all theirs: only the scan sees it)
    gen9, elan9, work9 = fx / 'r9-gen.py', fx / 'r9-elan', fx / 'r9-work'
    gen9.write_text('import sys\nw = sys.stdout.buffer.write\nw(b\'{"pos":1,"data":"\' + b"x" * (17 << 20) + b\'","severity":"error"}\\n\')\n'
                    'for _ in range(int(sys.argv[1])): w(b\'{"severity":"information","data":"\' + b"y" * 987 + b\'"}\\n\')\n')
    (elan9 / 'bin').mkdir(parents=True)
    for after9 in (0, 5000):
        (elan9 / 'bin/lake').write_text(f'#!/usr/bin/env bash\nexec python3 -I {gen9} {after9}\n')
        os.chmod(elan9 / 'bin/lake', 0o755)
        work9.mkdir()
        try:
            a9 = types.SimpleNamespace(oma_fc='', elan_home=str(elan9), bwrap=str(bwrap), check_timeout=120)
            rc9, v9, _, e9 = la.run_check(a9, ws6, work9, 'long', 'proofs/big.lean', _t.time() + 300)
            check9(e9 == 1, f'(2) run_check: an error key at the end of a 17 MB message ({after9} messages after it) is '
                            f'seen: {e9} {str(v9)[:200]}')
        except Exception as error:
            check9(False, f'(2) run_check: {error!r}')
        shutil.rmtree(work9, ignore_errors=True)
    # (the scan alone, its bounds made small (MAX 1,000, pieces of 7 bytes, OVER 64): the key cut between two pieces at
    # every offset is still seen; no key: none)
    scan9 = fx / 'r9-scan.py'
    scan9.write_text(la.LEAN_SCAN.replace(f'MAX = {la.LEAN_LOG_MAX}', 'MAX = 1000').replace('OVER = 1 << 16', 'OVER = 64')
                     .replace('read1(1 << 20)', 'read1(7)'))
    got9 = []
    for n_ in list(range(980, 1060)) + [5000]:
        for tail_ in (b'","severity":"error"}\n', b'","severity":"information"}\n'):
            out_ = fx / 'r9-scan.out'
            subprocess.run([sys.executable, '-I', str(scan9), str(out_)], input=b'{"data":"' + b'x' * n_ + tail_, check=True)
            got9.append(read(out_).strip() == ('1' if b'error' in tail_ else '0'))
    check9(all(got9), f'(2) the scan: a key cut between pieces, at every offset: {got9.count(False)} wrong')

    # (3) stop_in_history: main's history read from a week before the MISMATCH, whose oldest commit is the bot's stop
    # (its parent not fetched): read one commit deeper, the stop found (an operator removed it: never added again)
    rep9 = fx / 'r9-rep'
    sh('git', 'clone', '-q', '--filter=blob:none', '--depth', '1', '--no-checkout', url9, str(rep9))
    s_commit = sh('git', '-C', str(s9), 'rev-parse', 'HEAD~1').stdout.strip()
    try:
        got3 = la.stop_in_history(rep9, key9, {'t': T_R + 3 * 86400})
    except Exception as error:
        got3 = repr(error)
    # A shallow checkout can share its boundary with an unrelated state ref.
    # The independent read must find a removed stop and reject a stale tip.
    tip9 = sh('git', '-C', str(s9), 'rev-parse', 'HEAD').stdout.strip()
    pending9 = {'t': T_R + 3 * 86400}
    check9(la.isolated_stop_history(rep9, tip9, key9, pending9) == s_commit,
           'isolated read finds the removed stop at the shallow boundary')
    check9(la.isolated_stop_history(rep9, s_commit, key9, pending9) is None,
           'isolated read refuses an answer from a different main')
    check9(la.isolated_stop_history(rep9, tip9, key9 + '-absent', pending9) == '',
           'isolated read distinguishes a missing stop from an unreadable history')
    check9(la.isolated_stop_history(fx / 'absent-repository', tip9, key9, pending9) is None,
           'missing repository is not a negative answer')
    shallow3 = read(rep9 / '.git/shallow')
    check9(got3 == s_commit, f'(3) stop_in_history: the stop commit at the shallow boundary is found: {got3!r} (want {s_commit})'
           f' shallow {shallow3.split()}')

    print(f'round 9: {len(R9)} failed')
    # ==== round 10 (A: a damaged stop-pending.json is kept until reset_pending; B: every accepted head's main) ========
    R10 = []

    def check10(cond, msg):
        check(cond, msg)
        if not cond:
            R10.append(msg)

    # (A) a damaged stop-pending.json on the state branch: the record job's first step says it every run, telling to
    # check mismatch.tsv and write the stop by hand; start_at (forced or not) keeps it and the run is red; only
    # reset_pending drops it (no rebuild: no stop-pending.json written from mismatch.tsv)
    try:
        wf10 = yaml.safe_load((ROOT / '.github/workflows/land-audit.yml').read_text())
        rp10 = wf10[True]['workflow_dispatch']['inputs']['reset_pending']['description'] if True in wf10 else \
            wf10['on']['workflow_dispatch']['inputs']['reset_pending']['description']
        plan_run10 = next(x.get('run', '') for x in wf10['jobs']['plan']['steps'] if 'land_audit.py plan --' in x.get('run', ''))
        plan_run10 = plan_run10[plan_run10.index('land_audit.py plan --'):].split(' | tee')[0]   # (the plan's own arguments)
        check10('first check mismatch.tsv' in rp10 and 'by hand' in rp10 and 'rebuilt from' not in rp10
                and '--url' not in plan_run10,
                f'(A) workflow: the reset_pending input tells to check mismatch.tsv first; plan has no --url: {rp10!r}')
        rsteps10 = wf10['jobs']['record']['steps']
        step10 = lambda name: next((x for x in rsteps10 if name in str(x.get('name'))), {}).get('run', 'exit 9')
        st10d = fx / 'r10-stdmg'
        st10d.mkdir()
        (st10d / 'cursor').write_text(c1 + '\n')
        (st10d / 'queue.jsonl').write_text(good_q)
        (st10d / 'stop-pending.json').write_text('{"x": 1}\n')
        (st10d / 'mismatch.tsv').write_text('1000\tMISMATCH\tsite\t' + c1 + '\tproofs/m0.lean\t\tacc\trej\tr\tR0\n')
        r = run5('save-state', '--repo', str(rec), '--dir', str(st10d), '--message', 'a damaged pending stop (round 10)')
        check10(r.returncode == 0, f'(A) save-state: {r.returncode} {r.stderr[-300:]}')
        for k_, extra in enumerate((['--start-at', c0], ['--start-at', c0, '--force-start-at'], ['--reset-pending'])):
            rt10 = fx / f'r10-rt{k_}'
            rt10.mkdir()
            env10 = dict(os.environ, RUNNER_TEMP=str(rt10), GITHUB_WORKSPACE=str(ws5), REPO='o/r', RUN_URL=f'R10-{k_}',
                         MODE='on', OMA_APP_ID='', OMA_APP_KEY='', LAND_AUDIT_STOP_TRIES='1')
            before = origin_main()
            sh('bash', '-c', step10('Pending stop'), cwd=ws5, env=env10, ok=False)
            said10 = read(rt10 / 'stop-first.md')
            alerted = ('damaged pending stop' in said10 and 'First check `mismatch.tsv`' in said10
                       and 'by hand' in said10 and (rt10 / 'pend/damaged').exists())
            r = run5('plan', '--repo', str(mirror), '--state', str(st10d), '--out', str(rt10 / 'plan'), '--main', main1,
                     '--state-present', '--now', '9000', *extra)
            red = sh('bash', '-c', step10('Red while'), cwd=ws5, env=env10, ok=False).returncode
            kept = read(rt10 / 'plan/stop-pending.json') == '{"x": 1}\n' and not (rt10 / 'plan/pending-dropped').exists()
            if extra[0] == '--reset-pending':
                ok10 = (not (rt10 / 'plan/stop-pending.json').exists() and (rt10 / 'plan/pending-dropped').exists()
                        and 'check mismatch.tsv on land-audit-state' in r.stdout and red == 0)
            else:
                ok10 = kept and red == 1
            check10(r.returncode == 0 and not (rt10 / 'plan/FATAL').exists() and alerted and ok10 and origin_main() == before,
                    f'(A) {" ".join(extra[::2])}: alerted {alerted}, red {red}, kept {kept}: {read(rt10 / "plan/FATAL")!r} '
                    f'{r.stdout[-300:]} {r.stderr[-300:]} {said10[-300:]!r}')
        # (no start_at: the damaged record still stops the scan (FATAL, as before), and says how to repair it)
        po10 = fx / 'r10-pfatal'
        r = run5('plan', '--repo', str(mirror), '--state', str(st10d), '--out', str(po10), '--main', main1,
                 '--state-present', '--now', '9000')
        check10('a start_at does not drop it' in read(po10 / 'FATAL') and 'mismatch.tsv' in read(po10 / 'FATAL')
                and read(po10 / 'stop-pending.json') == '{"x": 1}\n',
                f'(A) plan, no dispatch: FATAL, kept, the repair said: {read(po10 / "FATAL")!r}')
    except Exception as error:
        check10(False, f'(A) e2e: {error!r}')

    # (B) one-parent landings (no head) of pull requests with two accepted heads, h[0] on main B (the statement as
    # landed: rejected), h[1] on main A (the old statement: accepted).
    #  (B1) #82, a merge-API squash: the census first names h[0] only (B); before it is audited, a later census names
    #       h[1] (A): its mains become [B, A] and its rejection is prereq-unknown, never a MISMATCH.
    #  (B2) #83, the bot's line with no main: h[0] on B, h[1] accepted with no main known: prereq-unknown (h[1] may be
    #       the head that landed); once a census names h[1]'s main (B too), planned again: rejected at every main,
    #       a MISMATCH
    sh('git', '-C', str(seed), 'fetch', '-q', f'file://{origin}', 'main')
    sh('git', '-C', str(seed), 'reset', '-q', '--hard', 'FETCH_HEAD')
    cur10 = main_now()
    envA10 = land({'statements/z13.lean': 'z13\n', 'statements/z14.lean': 'z14\n'}, 'statements z13 z14 (test)', env=base_env)
    h82, h83 = sorted([head_commit('h82x'), head_commit('h82y')]), sorted([head_commit('h83x'), head_commit('h83y')])
    envB10 = land({'statements/z13.lean': 'z13 changed\n', 'statements/z14.lean': 'z14 changed\n'},
                  'statements changed (round 10)', env=base_env)
    c13 = land({'proofs/z13.lean': 'NEEDORIG\n'}, 'proofs/z13.lean (#82)\n\nLand-audit: leanfast proofs/z13.lean', env=webflow)
    c14 = land({'proofs/z14.lean': 'NEEDORIG\n'}, 'proofs/z14.lean (#83)\n\nLand-audit: leanfast proofs/z14.lean')
    sh('git', '-C', str(mirror), 'fetch', '-q', 'origin', '+main:main')

    def acc10(pr, head, env_):
        return dict(pr=pr, head=head, t=9500, checker='remote', verdict='accepted', **({'env_commit': env_} if env_ else {}))

    def cen10(name, rows):
        f_ = fx / f'r10-cen-{name}.jsonl'
        f_.write_text(''.join(json.dumps(x) + '\n' for x in rows))
        return str(f_)

    def audit10(pdir, tag):
        rs_ = fx / f'r10-rs{tag}'
        rs_.mkdir()
        res_ = {}
        for x in la.jsonl(pdir / 'plan.jsonl'):
            if x['commit'] in (c13, c14):
                run_tool('audit', '--ws', str(ws), '--plan', str(pdir / 'plan.jsonl'), '--shard', str(x['shard']), '--results',
                         str(rs_ / f"results-{x['shard']}.jsonl"), '--work', str(fx / 'work'), '--bwrap', str(bwrap), env=env)
        files = sorted(rs_.glob('results-*.jsonl'))
        for f_ in files:
            res_.update((y['commit'], y) for y in la.jsonl(f_))
        return res_, files
    st10, p10a, p10b, o10b, p10c, o10c = (fx / f'r10-{n_}' for n_ in ('st', 'pa', 'pb', 'ob', 'pc', 'oc'))
    st10.mkdir()
    (st10 / 'cursor').write_text(cur10 + '\n')
    # (run 1: #82 h[0] on B only; #83 h[0] on B, h[1] accepted with no main. Not audited in this run (max-items 0))
    r = run5('plan', '--repo', str(mirror), '--state', str(st10), '--out', str(p10a), '--main', main_now(), '--now', '9600',
             '--per-job', '1', '--max-items', '0',
             '--census', cen10('a', [acc10(82, h82[0], envB10), acc10(83, h83[0], envB10), acc10(83, h83[1], '')]))
    qa = {x['commit']: x for x in la.jsonl(p10a / 'queue.jsonl')}
    check10(r.returncode == 0 and qa.get(c13, {}).get('env') == envB10 and qa.get(c14, {}).get('env') == envB10,
            f'(B) plan, run 1: each has main B: {qa.get(c13)} {qa.get(c14)} {r.stderr[-300:]}')
    # (run 2: #82 h[1] on A learnt now: merged, B first; then audited)
    r = run5('plan', '--repo', str(mirror), '--state', str(p10a), '--out', str(p10b), '--main', main_now(), '--now', '9700',
             '--per-job', '1', '--state-present', '--census', cen10('b', [acc10(82, h82[1], envA10)]))
    pb = {x['commit']: x for x in la.jsonl(p10b / 'plan.jsonl')}
    check10(pb.get(c13, {}).get('env') == envB10 and pb[c13].get('envs') == [envB10, envA10],
            f'(B1) plan: a main learnt later from another accepted head is merged in: {pb.get(c13)} {r.stderr[-300:]}')
    res10, files10 = audit10(p10b, 'b')
    run_tool('record', '--state', str(p10b), '--plan', str(p10b / 'plan.jsonl'), '--out', str(o10b), '--now', '9800',
             '--mode', 'on', *map(str, files10))
    check10(res10.get(c13, {}).get('cls') == 'prereq-unknown',
            f'(B1) audit: rejected at B, accepted at the main learnt later: prereq-unknown: {res10.get(c13)}')
    check10(res10.get(c14, {}).get('cls') == 'prereq-unknown' and not (o10b / 'mismatch.json').exists()
            and not (o10b / 'stop-pending.json').exists(),
            f'(B2) audit and record: an accepted head with no main known: prereq-unknown, no stop: {res10.get(c14)}')
    # (run 3: #83 h[1]'s main learnt (B): every main known, the parked row planned again; rejected at B: a MISMATCH)
    r = run5('plan', '--repo', str(mirror), '--state', str(o10b), '--out', str(p10c), '--main', main_now(), '--now', '9900',
             '--per-job', '1', '--state-present', '--census', cen10('c', [acc10(83, h83[1], envB10)]))
    pc = {x['commit']: x for x in la.jsonl(p10c / 'plan.jsonl')}
    check10(pc.get(c14, {}).get('env') == envB10 and not pc[c14].get('unknown_heads') and c13 not in pc,
            f'(B2) plan: every accepted head\'s main known now: planned again: {pc.get(c14)} {r.stderr[-300:]}')
    res10, files10 = audit10(p10c, 'c')
    run_tool('record', '--state', str(p10c), '--plan', str(p10c / 'plan.jsonl'), '--out', str(o10c), '--now', '9950',
             '--mode', 'on', *map(str, files10))
    check10(res10.get(c14, {}).get('cls') == 'rejected' and json.loads(read(o10c / 'mismatch.json') or '{}').get('commit') == c14,
            f'(B2) audit: rejected at every main: a MISMATCH: {res10.get(c14)}')
    leftover = sh('git', '-C', str(ws), 'status', '--porcelain', '--untracked-files=all').stdout.strip()
    check10(not leftover, f'(B) audit: the prerequisites put back: {leftover}')

    # (round 11) a no-head row with an unresolved value that is not parked still gets a main learnt later:
    #  (i)  #84, in fault/timeout retry (unresolved 'timeout', due again): h[0] on B; a later census names h[1] on A;
    #  (ii) #85, parked prereq-unknown (h[1] with no main), released once h[1]'s main (B) is named, still waiting for its
    #       check; a later census names h[2] on A.
    # Both: mains [B, A], rejected at B, accepted at A: prereq-unknown, never a MISMATCH
    cur11 = main_now()
    envA11 = land({'statements/z15.lean': 'z15\n', 'statements/z16.lean': 'z16\n'}, 'statements z15 z16 (test)', env=base_env)
    h84 = sorted([head_commit('h84x'), head_commit('h84y')])
    h85 = sorted([head_commit('h85x'), head_commit('h85y'), head_commit('h85z')])
    envB11 = land({'statements/z15.lean': 'z15 changed\n', 'statements/z16.lean': 'z16 changed\n'},
                  'statements changed (round 11)', env=base_env)
    c15 = land({'proofs/z15.lean': 'NEEDORIG\n'}, 'proofs/z15.lean (#84)\n\nLand-audit: leanfast proofs/z15.lean', env=webflow)
    c16 = land({'proofs/z16.lean': 'NEEDORIG\n'}, 'proofs/z16.lean (#85)\n\nLand-audit: leanfast proofs/z16.lean', env=webflow)
    sh('git', '-C', str(mirror), 'fetch', '-q', 'origin', '+main:main')
    st11, p11a, p11b, p11c = (fx / f'r11-{n_}' for n_ in ('st', 'pa', 'pb', 'pc'))
    st11.mkdir()
    (st11 / 'cursor').write_text(cur11 + '\n')
    r = run5('plan', '--repo', str(mirror), '--state', str(st11), '--out', str(p11a), '--main', main_now(), '--now', '9600',
             '--per-job', '1', '--max-items', '0',
             '--census', cen10('11a', [acc10(84, h84[0], envB11), acc10(85, h85[0], envB11), acc10(85, h85[1], '')]))
    qa = [x for x in la.jsonl(p11a / 'queue.jsonl')]
    for x in qa:   # (#84: timed out twice, due again; #85: audited, parked prereq-unknown)
        if x['commit'] == c15:
            x.update(tries=2, unresolved='timeout', not_before=0)
        elif x['commit'] == c16:
            x.update(unresolved='prereq-unknown', parked=True)
    (p11a / 'queue.jsonl').write_text(''.join(json.dumps(x) + '\n' for x in qa))
    qa = {x['commit']: x for x in qa}
    check10(r.returncode == 0 and qa.get(c15, {}).get('env') == envB11 and qa.get(c16, {}).get('unknown_heads') == [h85[1]],
            f'(r11) plan, run 1: #84 on B, #85 with h[1] unknown: {qa.get(c15)} {qa.get(c16)} {r.stderr[-300:]}')
    r = run5('plan', '--repo', str(mirror), '--state', str(p11a), '--out', str(p11b), '--main', main_now(), '--now', '9700',
             '--per-job', '1', '--max-items', '0', '--state-present', '--census', cen10('11b', [acc10(85, h85[1], envB11)]))
    qb = {x['commit']: x for x in la.jsonl(p11b / 'queue.jsonl')}
    check10(r.returncode == 0 and not qb.get(c16, {}).get('parked') and qb[c16].get('unresolved') == 'prereq-unknown'
            and qb[c16].get('env') == envB11 and not qb[c16].get('unknown_heads'),
            f'(r11 ii) plan, run 2: released, still prereq-unknown, waiting: {qb.get(c16)} {r.stderr[-300:]}')
    r = run5('plan', '--repo', str(mirror), '--state', str(p11b), '--out', str(p11c), '--main', main_now(), '--now', '9800',
             '--per-job', '1', '--state-present',
             '--census', cen10('11c', [acc10(84, h84[1], envA11), acc10(85, h85[2], envA11)]))
    pc = {x['commit']: x for x in la.jsonl(p11c / 'plan.jsonl')}
    for c_, what in ((c15, 'i: in timeout retry'), (c16, 'ii: released prereq-unknown')):
        check10(pc.get(c_, {}).get('envs') == [envB11, envA11],
                f'(r11 {what}) plan: the main learnt later is merged in: {pc.get(c_)} {r.stderr[-300:]}')
    rs11 = fx / 'r11-rs'
    rs11.mkdir()
    res11 = {}
    for x in pc.values():
        if x['commit'] in (c15, c16):
            run_tool('audit', '--ws', str(ws), '--plan', str(p11c / 'plan.jsonl'), '--shard', str(x['shard']), '--results',
                     str(rs11 / f"results-{x['shard']}.jsonl"), '--work', str(fx / 'work'), '--bwrap', str(bwrap), env=env)
    for f_ in sorted(rs11.glob('results-*.jsonl')):
        res11.update((y['commit'], y) for y in la.jsonl(f_))
    for c_, what in ((c15, 'i: in timeout retry'), (c16, 'ii: released prereq-unknown')):
        check10(res11.get(c_, {}).get('cls') == 'prereq-unknown',
                f'(r11 {what}) audit: rejected at B, accepted at the main learnt later: prereq-unknown: {res11.get(c_)}')
    leftover = sh('git', '-C', str(ws), 'status', '--porcelain', '--untracked-files=all').stdout.strip()
    check10(not leftover, f'(r11) audit: the prerequisites put back: {leftover}')
    print(f'round 10: {len(R10)} failed')
    # ==== round 12 (#314435: the land audit catches up on its own while GitHub throttles its git reads) ================
    R12 = []

    def check12(cond, msg):
        check(cond, msg)
        if not cond:
            R12.append(msg)

    real_git12 = shutil.which('git')
    # a git that logs every fetch and can fail them as GitHub does when it throttles (FAIL12: a file holding how many
    # fetches fail still, and the text they print)
    g12 = fx / 'r12git'
    g12.mkdir()
    (g12 / 'git').write_text(f'''#!/usr/bin/env bash
for a in "$@"; do
  if [[ $a == fetch || $a == ls-remote ]]; then
    printf '%s\\n' "$*" >> "{fx}/r12-fetches.log"
    if [[ -s ${{FAIL12:-/nonexistent}} ]]; then
      read -r n msg < "$FAIL12"
      if (( n > 0 )); then echo "$((n - 1)) $msg" > "$FAIL12"; echo "$msg" >&2; exit 128; fi
    fi
    break
  fi
done
exec {real_git12} "$@"
''')
    os.chmod(g12 / 'git', 0o755)
    env12 = dict(os.environ, PATH=f"{g12}:{os.environ['PATH']}")
    fetches12 = lambda: read(fx / 'r12-fetches.log').splitlines()

    # (1) fetch-main: a backlog of 3,000 commits (beyond --depth) is caught up by id and by date, with no walk of
    # deepenings; main fetched by id (--tip), so no fetch names a ref
    cu = fx / 'r12big.git'
    sh('git', 'init', '-q', '--bare', '-b', 'main', str(cu))
    for k_, v_ in (('uploadpack.allowFilter', 'true'), ('uploadpack.allowAnySHA1InWant', 'true')):
        sh('git', '-C', str(cu), 'config', k_, v_)
    fi12 = ['reset refs/heads/main\n']
    for i in range(1, 5001):
        fi12.append(f'commit refs/heads/main\nmark :{i}\ncommitter t <t@t> {1700000000 + i * 60} +0000\ndata 2\nc\n'
                    + (f'from :{i - 1}\n' if i > 1 else '') + f'M 644 inline f\ndata {len(str(i))}\n{i}\n\n')
    sh('git', '-C', str(cu), 'fast-import', '--quiet', data=''.join(fi12))
    cu_tip = sh('git', '-C', str(cu), 'rev-parse', 'main').stdout.strip()
    cu_cur = sh('git', '-C', str(cu), 'rev-parse', 'main~3000').stdout.strip()
    mg12 = fx / 'r12mg.git'
    sh('git', 'init', '-q', '--bare', str(mg12))
    (fx / 'r12-fetches.log').write_text('')
    r = run_tool('fetch-main', '--repo', str(mg12), '--url', f'file://{cu}', '--problem', str(fx / 'r12fp'), '--depth', '300',
                 '--since-margin', '3600', '--tip', cu_tip, '--want', cu_cur, cu_cur, env=env12)
    reached = sh('git', '-C', str(mg12), 'merge-base', '--is-ancestor', cu_cur, 'main', ok=False).returncode == 0
    n_read = len(sh('git', '-C', str(mg12), 'rev-list', 'main').stdout.split())
    f12 = fetches12()
    check12(r.returncode == 0 and reached and not read(fx / 'r12fp')
            and sh('git', '-C', str(mg12), 'rev-parse', 'main').stdout.strip() == cu_tip
            and not any('--deepen' in x for x in f12) and any('--shallow-since=' in x for x in f12) and len(f12) == 3
            and not any('refs/heads/main' in x for x in f12) and n_read < 3200,
            f'(1) fetch-main: a 3,000-commit backlog caught up in 3 fetches, by id, no deepening: {r.returncode} {reached} '
            f'{n_read} {f12} {read(fx / "r12fp")!r} {r.stdout[-300:]} {r.stderr[-300:]}')
    # (the same with GitHub refusing the first two fetches (a 429): waited out, then the same result)
    mg12b = fx / 'r12mgb.git'
    sh('git', 'init', '-q', '--bare', str(mg12b))
    (fx / 'r12fail').write_text('2 error: RPC failed; HTTP 429 curl 22 The requested URL returned error: 429\n')
    r = run_tool('fetch-main', '--repo', str(mg12b), '--url', f'file://{cu}', '--problem', str(fx / 'r12fpb'), '--depth', '300',
                 '--since-margin', '3600', '--tip', cu_tip, '--want', cu_cur, env=dict(env12, FAIL12=str(fx / 'r12fail')))
    reached = sh('git', '-C', str(mg12b), 'merge-base', '--is-ancestor', cu_cur, 'main', ok=False).returncode == 0
    check12(r.returncode == 0 and reached and not read(fx / 'r12fpb') and '429' in r.stderr,
            f'(1) fetch-main: two 429s waited out: {r.returncode} {reached} {read(fx / "r12fpb")!r} {r.stderr[-300:]}')
    # (a refusal that is not the network's (no such ref): not tried again, the run red as before)
    mg12c = fx / 'r12mgc.git'
    sh('git', 'init', '-q', '--bare', str(mg12c))
    (fx / 'r12-fetches.log').write_text('')
    (fx / 'r12fail').write_text('5 fatal: could not read Username: terminal prompts disabled\n')
    r = run_tool('fetch-main', '--repo', str(mg12c), '--url', f'file://{cu}', '--problem', str(fx / 'r12fpc'),
                 '--want', cu_cur, env=dict(env12, FAIL12=str(fx / 'r12fail')))
    check12(r.returncode == 1 and len(fetches12()) == 1,
            f'(1) fetch-main: a failure not of the network: not tried again: {r.returncode} {fetches12()}')

    # (2) refs: the REST API first, a listing without main not believed (git then), protocol v0 first; a ref not there
    # gives no line; nothing read at all: 1 (never "absent")
    gh12 = fx / 'r12gh'
    gh12.mkdir()
    (gh12 / 'gh').write_text('#!/usr/bin/env bash\necho "$*" >> "$GH12_LOG"\n[[ -s ${GH12_OUT:-/nonexistent} ]] && cat "$GH12_OUT"\nexit 0\n')
    os.chmod(gh12 / 'gh', 0o755)
    o_main = sh('git', '--git-dir', str(origin), 'rev-parse', 'main').stdout.strip()
    (fx / 'r12-fetches.log').write_text('')
    r = run_tool('refs', '--url', f'file://{origin}', '--gh-repo', 'o/r', '--gh', str(gh12 / 'gh'), '--out', str(fx / 'r12refs'),
                 '--must', 'refs/heads/main', 'refs/heads/main', 'refs/heads/land-audit-state', 'refs/heads/nope',
                 env=dict(env12, GH12_LOG=str(fx / 'r12gh.log')))
    st_id = sh('git', '--git-dir', str(origin), 'rev-parse', '--verify', '-q', 'refs/heads/land-audit-state', ok=False).stdout.strip()
    want12 = f'{o_main}\trefs/heads/main\n' + (f'{st_id}\trefs/heads/land-audit-state\n' if st_id else '')
    check12(r.returncode == 0 and sorted(read(fx / 'r12refs').splitlines()) == sorted(want12.splitlines()) and 'matching-refs/heads/main' in read(fx / 'r12gh.log')
            and fetches12() and 'protocol.version=0' in fetches12()[0],
            f'(2) refs: an empty REST answer not believed; git (v0) lists them, exactly: {r.returncode} {read(fx / "r12refs")!r} '
            f'{fetches12()} {r.stderr[-300:]}')
    (fx / 'r12ghout').write_text(f'refs/heads/main\t{"b" * 40}\nrefs/heads/main-x\t{"c" * 40}\n')
    (fx / 'r12-fetches.log').write_text('')
    r = run_tool('refs', '--url', f'file://{origin}', '--gh-repo', 'o/r', '--gh', str(gh12 / 'gh'), '--out', str(fx / 'r12refs2'),
                 '--must', 'refs/heads/main', 'refs/heads/main',
                 env=dict(env12, GH12_LOG=str(fx / 'r12gh.log'), GH12_OUT=str(fx / 'r12ghout')))
    check12(r.returncode == 0 and read(fx / 'r12refs2') == f'{"b" * 40}\trefs/heads/main\n' and not fetches12(),
            f'(2) refs: the REST API answers, exact names only, no git fetch: {r.returncode} {read(fx / "r12refs2")!r} {fetches12()}')
    (fx / 'r12fail').write_text('99 error: RPC failed; HTTP 429\n')
    r = run_tool('refs', '--url', f'file://{origin}', '--out', str(fx / 'r12refs3'), '--budget', '20', '--tries', '2',
                 'refs/heads/main', env=dict(env12, FAIL12=str(fx / 'r12fail')))
    check12(r.returncode == 1 and not (fx / 'r12refs3').exists(), f'(2) refs: nothing read: 1, no listing: {r.returncode}')

    # (3) fetch-oid: one commit by id, its ref set; a 429 waited out
    fo12 = fx / 'r12fo.git'
    sh('git', 'init', '-q', '--bare', str(fo12))
    (fx / 'r12fail').write_text('1 remote: This request was rate-limited due to too many requests from your network\n')
    r = run_tool('fetch-oid', '--repo', str(fo12), '--url', f'file://{origin}', '--oid', o_main, '--depth', '1',
                 '--to', 'refs/land-audit/state', env=dict(env12, FAIL12=str(fx / 'r12fail')))
    check12(r.returncode == 0 and sh('git', '-C', str(fo12), 'rev-parse', 'refs/land-audit/state').stdout.strip() == o_main,
            f'(3) fetch-oid: fetched by id after a 429: {r.returncode} {r.stderr[-300:]}')

    # (4) audit: GitHub refusing the landing's fetch (still, after the pauses): "transport", and the rest of the job not
    # tried ("unattempted", round 13: nothing counted), exit 0 (the matrix is never stopped by it); a refusal that is
    # not the network's: a fault, as before
    items12 = [dict(x, shard=0) for x in plan1[:2]]
    write_plan12 = fx / 'r12plan.jsonl'
    la.write_jsonl(write_plan12, items12)
    for name12, msg12, want_cls in (('429', 'fatal: could not fetch 6554736197ba9c2a310ac6ec98809ed9bc3749ad from promisor '
                                     'remote (HTTP 429)', ['transport', 'unattempted']),
                                    ('gone', 'fatal: remote error: upload-pack: not our ref', ['fault', 'fault'])):
        (fx / 'r12fail').write_text(f'99 {msg12}\n')
        (fx / 'r12-fetches.log').write_text('')
        res12 = fx / f'r12res-{name12}' / 'results-0.jsonl'
        res12.parent.mkdir()
        r = run_tool('audit', '--ws', str(ws), '--plan', str(write_plan12), '--shard', '0', '--results', str(res12),
                     '--work', str(fx / 'work'), '--bwrap', str(bwrap), env=dict(env, PATH=env12['PATH'], FAIL12=str(fx / 'r12fail')))
        got12 = [x.get('cls') for x in la.jsonl(res12)]
        n_f = len(fetches12())
        check12(r.returncode == 0 and got12 == want_cls and (n_f == 6 if name12 == '429' else n_f == 2),
                f'(4) audit, {name12}: {got12} (fetches {n_f}) {r.returncode} {r.stderr[-300:]}')

    # (5) record: a transport result keeps the file with no try counted (held), says it once (keyed); held for
    # HELD_FAULT_S (wall clock, held_since: round 14): a fault after all (a try), still held; the queue row with "held"
    # is a valid row (round 13: both items refused on their own reads here, so each is held; a held one is backed off)
    st12, o12 = fx / 'r12st', fx / 'r12out'
    st12.mkdir()
    q12 = [{k_: v_ for k_, v_ in x.items() if k_ != 'shard'} for x in items12]
    q12[0]['tries'] = q12[1]['tries'] = 0
    q12[1]['held'], q12[1]['held_since'] = 3, 7000 - getattr(la, 'HELD_FAULT_S', 2700)
    la.write_jsonl(st12 / 'queue.jsonl', q12)
    (st12 / 'cursor').write_text(c1 + '\n')
    (fx / 'r12res-both').mkdir()
    la.write_jsonl(fx / 'r12res-both' / 'results-0.jsonl', [dict(id=x['id'], source=x['source'], commit=x['commit'],
                                                                 path=x.get('path'), cls='transport',
                                                                 reason='GitHub refused a read of the landing: HTTP 429')
                                                            for x in items12])
    r = run_tool('record', '--state', str(st12), '--plan', str(write_plan12), '--out', str(o12), '--now', '7000',
                 str(fx / 'r12res-both' / 'results-0.jsonl'))
    qo = {x['id']: x for x in la.jsonl(o12 / 'queue.jsonl')}
    a0, a1 = qo.get(q12[0]['id'], {}), qo.get(q12[1]['id'], {})
    check12(r.returncode == 0 and a0.get('held') == 1 and a0.get('tries', 0) == q12[0].get('tries', 0)
            and a0.get('not_before') == 7000 + getattr(la, 'held_backoff', lambda h_: -7001)(1)
            and a1.get('tries') == q12[1].get('tries', 0) + 1 and a1.get('held_since') == 7000 - getattr(la, 'HELD_FAULT_S', 2700)
            and all(la.queue_row_ok(x) for x in qo.values()) and '\theld-transport\t' in read(o12 / 'log.tsv')
            and 'retry-fault' in read(o12 / 'log.tsv') and 'left for the next run' in read(o12 / 'alerts.md')
            and la.alert_key('held-transport').strip() in read(o12 / 'alerts.md') and not (o12 / 'ALL-FAULT').exists(),
            f'(5) record: held, not tried; at HELD_FAULT_S a fault: {a0} {a1} {read(o12 / "log.tsv")[-400:]} {r.stderr[-300:]}')

    # (6) the workflow: the audit job never fails on GitHub's refusals (checkout and formal-conjectures tried again,
    # then its files left: "transport"), fail-fast kept for a MISMATCH; the plan reads the refs once and fetches by id
    wf12 = yaml.safe_load((ROOT / '.github/workflows/land-audit.yml').read_text())
    aj = wf12['jobs']['audit']
    st_ = aj['steps']
    co = next(x for x in st_ if 'actions/checkout' in str(x.get('uses')))
    again = next(x for x in st_ if "Main's checkout again" in str(x.get('name')))
    left = next(x for x in st_ if 'left for the next run' in str(x.get('name')))
    gated = [x for x in st_ if x is not co and x is not again and x is not left
             and 'upload-artifact' not in str(x.get('uses')) and 'download-artifact' not in str(x.get('uses'))]
    check12(aj['strategy']['fail-fast'] is True and co.get('continue-on-error') is True and co.get('id') == 'checkout'
            and again.get('if') == "steps.checkout.outcome == 'failure'" and 'LA_HELD=' in again['run']
            and all("env.LA_HELD == ''" in str(x.get('if')) for x in gated) and left.get('if') == "env.LA_HELD != ''"
            and 'LA_HELD=formal-conjectures' in next(x for x in st_ if x.get('id') == 'fc')['run']
            and st_.index(next(x for x in st_ if 'download-artifact' in str(x.get('uses')))) < st_.index(co),
            '(6) workflow: the audit job holds its files on GitHub\'s refusals, never fails on them')
    plan_run12 = next(x.get('run', '') for x in wf12['jobs']['plan']['steps'] if 'fetch-main' in x.get('run', ''))
    all_runs = '\n'.join(x.get('run', '') for j in wf12['jobs'].values() for x in j['steps'])
    check12('land_audit.py refs' in plan_run12 and 'fetch-oid' in plan_run12 and '--tip "$tip"' in plan_run12
            and '+refs/heads/land-audit-state:' not in all_runs and 'git ls-remote' not in all_runs
            and wf12['jobs']['plan']['outputs'].get('main') and all_runs.count('--must refs/heads/main') == 3,
            '(6) workflow: refs read once (REST, v0, v2), the state and main fetched by id')
    # (the left-for-next-run step, run as the workflow runs it: one transport line per file of its shard only)
    rt12 = fx / 'r12rt'
    (rt12 / 'plan').mkdir(parents=True)
    la.write_jsonl(rt12 / 'plan' / 'plan.jsonl', [dict(items12[0], shard=0), dict(items12[1], shard=1)])
    r = sh('bash', '-c', left['run'], env=dict(os.environ, RUNNER_TEMP=str(rt12), SHARD='1', LA_HELD="main's checkout"), ok=False)
    lines12 = la.jsonl(rt12 / 'res' / 'results-1.jsonl')
    # (round 14: written as "setup", with the setup's last error, which record classifies: TRANSIENT held, else red)
    check12(r.returncode == 0 and [(x['id'], x['cls']) for x in lines12] == [(items12[1]['id'], 'setup')]
            and all('err' in x for x in lines12)
            and la.read_results([str(rt12 / 'res' / 'results-1.jsonl')], {x['id']: dict(x, shard=k_) for k_, x in enumerate(items12)}),
            f'(6) workflow: the shard\'s files written as setup lines: {lines12} {r.stderr[-300:]}')
    print(f'round 12: {len(R12)} failed')
    # ==== round 13 (review of #314435: a held file never hides the files behind it; the stop owed is saved before it
    # is tried, within one deadline, never eaten by an older one; refs unread are red; main's first-parent line) ======
    R13 = []

    def check13(cond, msg):
        check(cond, msg)
        if not cond:
            R13.append(msg)

    def run13(*args, env=None, timeout=300):
        try:
            return subprocess.run([sys.executable, '-I', str(TOOL), *args], capture_output=True, text=True,
                                  timeout=timeout, env=env or os.environ.copy())
        except subprocess.TimeoutExpired as e:
            return subprocess.CompletedProcess(args, 124, str(e.stdout or ''), f'timed out after {timeout} s')

    wf13 = yaml.safe_load((ROOT / '.github/workflows/land-audit.yml').read_text())
    wf13_text = (ROOT / '.github/workflows/land-audit.yml').read_text()
    rsteps13 = wf13['jobs']['record']['steps']
    rstep13 = lambda name: next((x for x in rsteps13 if name in str(x.get('name'))), {}).get('run', 'exit 9')
    # (a git that fails the fetches naming one commit (FAIL13_OID) with FAIL13_MSG, as GitHub does for one landing)
    g13 = fx / 'r13git'
    g13.mkdir()
    (g13 / 'git').write_text(f'''#!/usr/bin/env bash
for a in "$@"; do
  if [[ $a == fetch ]]; then
    printf '%s\\n' "$*" >> "{fx}/r13-fetches.log"
    if [[ -n ${{FAIL13_OID:-}} && " $* " == *"$FAIL13_OID"* ]]; then printf '%b\\n' "$FAIL13_MSG" >&2; exit 128; fi
    break
  fi
done
exec {real_git12} "$@"
''')
    os.chmod(g13 / 'git', 0o755)
    fetches13 = lambda: read(fx / 'r13-fetches.log').splitlines()
    o13 = fx / 'r13-origin.git'
    sh('git', 'init', '-q', '--bare', '-b', 'main', str(o13))
    for k_, v_ in (('uploadpack.allowFilter', 'true'), ('uploadpack.allowAnySHA1InWant', 'true')):
        sh('git', '-C', str(o13), 'config', k_, v_)
    sh('git', '-C', str(seed), 'push', '-q', f'file://{o13}', f'{c0}:refs/heads/main')
    s13 = fx / 'r13-seed'
    sh('git', 'clone', '-q', f'file://{o13}', str(s13))

    def land13(files, message, when):
        for p_, t_ in files.items():
            (s13 / p_).parent.mkdir(parents=True, exist_ok=True)
            (s13 / p_).write_text(t_)
        sh('git', 'add', '-A', cwd=s13)
        tree = sh('git', 'write-tree', cwd=s13).stdout.strip()
        e_ = dict(bot, GIT_COMMITTER_DATE=f'{when} +0000', GIT_AUTHOR_DATE=f'{when} +0000')
        c_ = sh('git', 'commit-tree', tree, '-p', 'HEAD', '-m', message, cwd=s13, env=e_).stdout.strip()
        sh('git', 'reset', '-q', '--soft', c_, cwd=s13)
        sh('git', 'push', '-q', 'origin', 'HEAD:main', cwd=s13)
        return c_

    site13 = lambda name: f'[site] 1 files (claim {name})\n\nLand-audit: leanfast statements/{name}.lean\n'
    cA = land13({'statements/a13.lean': 'a13 ACCEPT\n'}, site13('a13'), 1800000000)
    cB = land13({'statements/b13.lean': 'b13 REJECT\n'}, site13('b13'), 1800000100)
    cC = land13({'statements/c13.lean': 'c13 ACCEPT\n'}, site13('c13'), 1800000200)
    tip13 = cC
    mirror13 = fx / 'r13-mirror.git'
    sh('git', 'clone', '-q', '--bare', f'file://{o13}', str(mirror13))
    ws13 = fx / 'r13-ws'
    sh('git', 'clone', '-q', '--filter=blob:none', '--no-checkout', f'file://{o13}', str(ws13))
    sh('git', '-C', str(ws13), 'sparse-checkout', 'set', 'tools', 'data', 'statements', 'reductions')
    sh('git', '-C', str(ws13), 'checkout', '-q', 'main')
    msg429 = f'error: RPC failed; HTTP 429 curl 22 The requested URL returned error: 429\\nfatal: could not fetch {cA} from promisor remote'
    env13 = dict(env, PATH=f"{g13}:{os.environ['PATH']}", FAIL13_OID=cA, FAIL13_MSG=msg429)

    # (P1-1) a file GitHub will not serve (its landing's fetch refused, run after run) never hides the files behind it:
    # they are "unattempted" (nothing counted: no try, no hold), the refused one alone is held and backed off and goes
    # after them in the next plan; within a few runs the readable MISMATCH behind it is fetched and found. (r1: every
    # file behind it marked transport and held in lockstep, the refused one first again every run: never fetched)
    now13 = 1800001000
    p13 = fx / 'r13-p0'
    st13 = fx / 'r13-st0'
    st13.mkdir()
    r = run13('plan', '--repo', str(mirror13), '--state', str(st13), '--out', str(p13), '--main', tip13, '--start-at', c0,
              '--max-items', '5', '--per-job', '5', '--now', str(now13))
    plan13 = la.jsonl(p13 / 'plan.jsonl')
    check13(r.returncode == 0 and [x['commit'] for x in plan13] == [cA, cB, cC],
            f'(P1-1) plan: the three landings, oldest first: {[x["commit"][:8] for x in plan13]} {r.stderr[-300:]}')
    state13, seen13, found13, after0 = p13, [], False, {}
    for cyc in range(4):
        if not la.jsonl(state13 / 'plan.jsonl'):
            break
        res13 = fx / f'r13-res{cyc}' / 'results-0.jsonl'
        res13.parent.mkdir()
        (fx / 'r13-fetches.log').write_text('')
        r = run13('audit', '--ws', str(ws13), '--plan', str(state13 / 'plan.jsonl'), '--shard', '0', '--results', str(res13),
                  '--work', str(fx / 'work'), '--bwrap', str(bwrap), env=env13)
        got13 = {x['commit']: x.get('cls') for x in la.jsonl(res13)}
        seen13.append((got13.get(cA), got13.get(cB), got13.get(cC), sum(cB in ln for ln in fetches13())))
        out13 = fx / f'r13-out{cyc}'
        run13('record', '--state', str(state13), '--plan', str(state13 / 'plan.jsonl'), '--out', str(out13),
              '--now', str(now13 + 600 * cyc), str(res13))
        if cyc == 0:
            after0 = {x['commit']: x for x in la.jsonl(out13 / 'queue.jsonl')}
        if json.loads(read(out13 / 'mismatch.json') or '{}').get('commit') == cB:
            found13 = True
            break
        nxt13 = fx / f'r13-p{cyc + 1}'
        run13('plan', '--repo', str(mirror13), '--state', str(out13), '--out', str(nxt13), '--main', tip13,
              '--now', str(now13 + 600 * (cyc + 1)))
        state13 = nxt13
    a0_, b0_, c0_ = after0.get(cA, {}), after0.get(cB, {}), after0.get(cC, {})
    check13(found13 and seen13 and seen13[0][:3] == ('transport', 'unattempted', 'unattempted'),
            f'(P1-1) a held file never hides a MISMATCH behind it: found in {len(seen13)} runs: {seen13}')
    check13(a0_.get('held') == 1 and a0_.get('not_before', 0) > now13 and 'held' not in b0_ and 'held' not in c0_
            and b0_.get('tries', 0) == 0 and c0_.get('tries', 0) == 0 and 'not_before' not in b0_,
            f'(P1-1) record: only the refused file held and backed off; the unattempted ones counted nothing: {a0_} {b0_} {c0_}')
    # (a "could not fetch ... from promisor remote" with no throttling in it (the server will never give the object):
    # a fault, never "transport" held forever)
    pc13 = fx / 'r13-planC.jsonl'
    la.write_jsonl(pc13, [dict(x, shard=0) for x in plan13 if x['commit'] == cC])
    rc13 = fx / 'r13-resC' / 'results-0.jsonl'
    rc13.parent.mkdir()
    r = run13('audit', '--ws', str(ws13), '--plan', str(pc13), '--shard', '0', '--results', str(rc13), '--work', str(fx / 'work'),
              '--bwrap', str(bwrap), env=dict(env13, FAIL13_OID=cC, FAIL13_MSG=f'fatal: remote error: upload-pack: not our ref {cC}\\n'
                                                                                 f'fatal: could not fetch {cC} from promisor remote'))
    check13([x.get('cls') for x in la.jsonl(rc13)] == ['fault'] and la.TRANSIENT.search(f'fatal: could not fetch {cC} from promisor remote') is None,
            f'(P1-1) audit: a permanent "from promisor remote" refusal is a fault: {la.jsonl(rc13)} {r.stderr[-300:]}')

    # (P1-2) the stop owed is saved in the state before it is tried, and every stop of the record job shares one deadline
    names13 = [x.get('name') or x.get('uses') for x in rsteps13]
    i_dl = next((k_ for k_, x in enumerate(rsteps13) if x.get('name') == 'Deadline'), 99)
    i_co = next((k_ for k_, x in enumerate(rsteps13) if 'actions/checkout' in str(x.get('uses'))), -1)
    i_rec = next((k_ for k_, x in enumerate(rsteps13) if x.get('name') == 'Record'), 99)
    i_cp = next((k_ for k_, x in enumerate(rsteps13) if 'Checkpoint' in str(x.get('name'))), 99)
    i_st = next((k_ for k_, x in enumerate(rsteps13) if 'and alert' in str(x.get('name'))), -1)
    i_pf = next((k_ for k_, x in enumerate(rsteps13) if 'Pending stop' in str(x.get('name'))), -1)
    cp13 = rsteps13[i_cp] if i_cp < 99 else {}
    check13(i_dl < i_co < i_pf and i_rec < i_cp < i_st and "steps.record.outcome == 'success'" in str(cp13.get('if'))
            and 'save-state' in cp13.get('run', '') and 'plan/FATAL' in cp13.get('run', '') and 'plan/LOST' in cp13.get('run', '')
            and 'LAND_AUDIT_DEADLINE' in rsteps13[i_dl].get('run', '') and 'LAND_AUDIT_DEADLINE' in rstep13('and alert')
            and 'LAND_AUDIT_DEADLINE' in '\n'.join(x.get('run', '') for x in wf13['jobs']['pending']['steps']),
            f'(P1-2) workflow: a deadline first, the state saved before the stop is tried: {names13}')
    # (the checkpoint, run as the workflow runs it: the new pending stop is on land-audit-state before any stop)
    rtc = fx / 'r13-rtc'
    (rtc / 'out').mkdir(parents=True)
    (rtc / 'plan').mkdir()
    pend13 = dict(mm, commit=cB, path='statements/b13.lean', t=int(_t.time()))
    (rtc / 'out' / 'stop-pending.json').write_text(json.dumps(pend13, sort_keys=True) + '\n')
    (rtc / 'out' / 'cursor').write_text(c1 + '\n')
    cp_run = cp13.get('run', 'exit 9').replace('${{ github.run_id }}', '13').replace('${{ github.run_attempt }}', '1')
    r = sh('bash', '-c', cp_run, env=dict(os.environ, RUNNER_TEMP=str(rtc), GITHUB_WORKSPACE=str(rec)), ok=False)
    saved13 = sh('git', '--git-dir', str(origin), 'show', 'refs/heads/land-audit-state:stop-pending.json', ok=False).stdout
    check13(r.returncode == 0 and json.loads(saved13 or '{}').get('commit') == cB,
            f'(P1-2) the checkpoint saves the pending stop before the stop step: {r.returncode} {saved13!r} {r.stdout[-200:]} {r.stderr[-300:]}')
    # (stop never runs past the job's deadline: a main that cannot be fetched, real pauses, 4 s left: out at once)
    rx13 = fx / 'r13-rx'
    sh('git', 'init', '-q', str(rx13))
    sh('git', '-C', str(rx13), 'remote', 'add', 'origin', 'file:///nonexistent-r13')
    (fx / 'r13-pend.json').write_text(json.dumps(pend13) + '\n')
    (fx / 'r13-stop.txt').write_text(la.stop_text(pend13, 'R13'))
    (fx / 'r13-sw').mkdir()
    t13 = _t.time()
    r = run13('stop', '--repo', str(rx13), '--text', str(fx / 'r13-stop.txt'), '--work', str(fx / 'r13-sw'), '--pending',
              str(fx / 'r13-pend.json'), env=dict(os.environ, LAND_AUDIT_STOP_SLEEP='1', LAND_AUDIT_DEADLINE=str(int(t13) + 4)),
              timeout=45)
    took13 = _t.time() - t13
    check13(r.returncode == 1 and took13 < 30 and (fx / 'r13-sw' / 'out-of-time').exists(),
            f'(P1-2) stop: the job\'s deadline is never passed: {r.returncode} {took13:.0f}s {r.stderr[-300:]}')

    # (P1-3) an older pending stop never eats a newer one: the new MISMATCH waits behind it (stop-pending-more.jsonl)
    # and becomes the pending stop once the older one is done (record --stop-done, or stop-done in the stop step)
    qB = next(x for x in la.jsonl(p13 / 'queue.jsonl') if x['commit'] == cB)
    pq = fx / 'r13-pq'
    pq.mkdir()
    old13 = dict(mm, commit=cA, path='statements/a13.lean', t=int(_t.time()))
    (pq / 'stop-pending.json').write_text(json.dumps(old13, sort_keys=True) + '\n')
    (pq / 'cursor').write_text(tip13 + '\n')
    la.write_jsonl(pq / 'queue.jsonl', [qB])
    la.write_jsonl(pq / 'plan.jsonl', [dict(qB, shard=0)])
    (fx / 'r13-resq').mkdir()
    la.write_jsonl(fx / 'r13-resq' / 'results-0.jsonl', [dict(id=qB['id'], source='site', commit=cB, path='statements/b13.lean',
                                                             cls='rejected', verdict='rejected', reason='does not compile')])
    r = run13('record', '--state', str(pq), '--plan', str(pq / 'plan.jsonl'), '--out', str(fx / 'r13-oq1'), '--now', '9000',
              '--mode', 'on', str(fx / 'r13-resq' / 'results-0.jsonl'))
    cur13 = json.loads(read(fx / 'r13-oq1' / 'stop-pending.json') or '{}')
    more13 = la.jsonl(fx / 'r13-oq1' / 'stop-pending-more.jsonl')
    check13(r.returncode == 0 and cur13.get('commit') == cA and [x.get('commit') for x in more13] == [cB],
            f'(P1-3) record: a new MISMATCH queued behind the older pending stop, not dropped: {cur13} {more13} {r.stderr[-300:]}')
    (fx / 'r13-done.json').write_text(json.dumps(dict(old13, stop_commit='e' * 40)) + '\n')
    la.write_jsonl(fx / 'r13-oq1' / 'plan.jsonl', [])
    r = run13('record', '--state', str(fx / 'r13-oq1'), '--plan', str(fx / 'r13-oq1' / 'plan.jsonl'), '--out', str(fx / 'r13-oq2'),
              '--now', '9100', '--stop-done', str(fx / 'r13-done.json'))
    cur13b = json.loads(read(fx / 'r13-oq2' / 'stop-pending.json') or '{}')
    check13(r.returncode == 0 and cur13b.get('commit') == cB and not (fx / 'r13-oq2' / 'stop-pending-more.jsonl').exists()
            and json.loads(read(fx / 'r13-oq2' / 'stop-done.json') or '{}').get('commit') == cA,
            f'(P1-3) record: the older stop done, the newer one is pending next: {cur13b} {r.stderr[-300:]}')
    r = run13('stop-done', '--dir', str(fx / 'r13-oq2'), '--record', str(fx / 'r13-oq2' / 'stop-pending.json'))
    check13(r.returncode == 0 and not (fx / 'r13-oq2' / 'stop-pending.json').exists()
            and json.loads(read(fx / 'r13-oq2' / 'stop-done.json') or '{}').get('commit') == cB,
            f'(P1-3) stop-done: the last pending stop leaves the state: {r.returncode} {r.stderr[-300:]}')
    # (plan reads the queue strictly: a damaged line is FATAL (named), reset_pending drops it and keeps the valid ones)
    pqd, pqo, pqr = fx / 'r13-pqd', fx / 'r13-pqo', fx / 'r13-pqr'
    pqd.mkdir()
    (pqd / 'cursor').write_text(c1 + '\n')
    (pqd / 'queue.jsonl').write_text('')
    (pqd / 'stop-pending-more.jsonl').write_text(json.dumps(old13) + '\n{"x": 1}\n')
    r = run13('plan', '--repo', str(mirror), '--state', str(pqd), '--out', str(pqo), '--main', main1, '--state-present', '--now', '2000')
    r2_ = run13('plan', '--repo', str(mirror), '--state', str(pqd), '--out', str(pqr), '--main', main1, '--state-present',
                '--now', '2000', '--reset-pending')
    check13('stop-pending-more.jsonl' in read(pqo / 'FATAL') and not (pqr / 'FATAL').exists()
            and la.jsonl(pqr / 'stop-pending-more.jsonl') == [json.loads(json.dumps(old13))],
            f'(P1-3) plan: a damaged pending queue is FATAL until reset_pending: {read(pqo / "FATAL")!r} {read(pqr / "FATAL")!r}')
    # (the stop step, run as the workflow runs it: the older pending stop was written before and removed by an operator
    # (done, not added again); the newer MISMATCH queued behind it is then written on main in the same step)
    try:
        if stop_on_main():
            op_commit('operator: removed (round 13)', rm=['.github/land-audit-stop'])
        if la.mode_of(sh('git', '--git-dir', str(origin), 'show', 'main:.github/land-audit', ok=False).stdout) != 'on':
            op_commit('switch: on (round 13)', add={'.github/land-audit': 'on\n'})
        r_, _, _, pf_ = try_stop('proofs/o13.lean')
        op_commit('operator: removed (round 13, o13)', rm=['.github/land-audit-stop'])
        oldp = {k_: v_ for k_, v_ in json.loads(read(pf_)).items() if k_ != 'stop_commit'}
        new13 = dict(mm, commit=c1, path='proofs/n13.lean', t=int(_t.time()))
        rts = fx / 'r13-rts'
        (rts / 'out').mkdir(parents=True)
        (rts / 'plan').mkdir()
        (rts / 'out' / 'stop-pending.json').write_text(json.dumps(oldp, sort_keys=True) + '\n')
        (rts / 'out' / 'stop-pending-more.jsonl').write_text(json.dumps(new13, sort_keys=True) + '\n')
        (rts / 'out' / 'mismatch.json').write_text(json.dumps(new13, sort_keys=True) + '\n')
        sh('git', '-C', str(ws5), 'fetch', '-q', 'origin', 'main')
        sh('git', '-C', str(ws5), 'reset', '-q', '--hard', 'FETCH_HEAD')
        for f_ in ('land_audit.py', 'land_audit_stop.sh'):
            shutil.copy(ROOT / 'tools' / f_, ws5 / 'tools' / f_)
        g13h = gh_dir('r13gh', [])
        before = origin_main()
        r = sh('bash', '-c', rstep13('and alert'), cwd=ws5, ok=False,
               env=dict(os.environ, RUNNER_TEMP=str(rts), GITHUB_WORKSPACE=str(ws5), REPO='o/r', RUN_URL='R13S', MODE='on',
                        ISSUE='', GITHUB_STEP_SUMMARY=str(fx / 'summary13.md'), PATH=f"{g13h}:{os.environ['PATH']}",
                        FAKE_NOW=str(int(_t.time())), OMA_APP_ID='', OMA_APP_KEY='', LAND_AUDIT_STOP_TRIES='2'))
        stop13 = sh('git', '--git-dir', str(origin), 'show', 'main:.github/land-audit-stop', ok=False).stdout
        check13(r.returncode == 0 and stop_on_main() and 'proofs/n13.lean' in stop13 and origin_main() != before
                and not (rts / 'out' / 'stop-pending.json').exists()
                and json.loads(read(rts / 'out' / 'stop-done.json') or '{}').get('path') == 'proofs/n13.lean',
                f'(P1-3) the stop step: the older stop done, the newer one written: {r.returncode} {stop13[:120]!r} '
                f'{r.stdout[-300:]} {r.stderr[-400:]}')
        if stop_on_main():
            op_commit('operator: removed (round 13, n13)', rm=['.github/land-audit-stop'])
    except Exception as error:
        check13(False, f'(P1-3) the stop step e2e: {error!r}')
    # (refs that cannot be read: the early job fails, the record job's first step says it and the run is red; never a
    # quiet no-op while a stop may be pending)
    wsx = fx / 'r13-wsx'
    sh('git', 'init', '-q', str(wsx))
    sh('git', '-C', str(wsx), 'remote', 'add', 'origin', 'file:///nonexistent-r13')
    (wsx / 'tools').mkdir()
    (wsx / '.github').mkdir()
    for f_ in ('land_audit.py', 'land_audit_stop.sh'):
        shutil.copy(ROOT / 'tools' / f_, wsx / 'tools' / f_)
    (wsx / '.github/land-audit').write_text('on\n')
    ghf = fx / 'r13ghfail'
    ghf.mkdir()
    (ghf / 'gh').write_text('#!/usr/bin/env bash\necho "HTTP 502: Bad Gateway" >&2\nexit 1\n')
    os.chmod(ghf / 'gh', 0o755)
    envx = lambda rt_: dict(os.environ, RUNNER_TEMP=str(rt_), GITHUB_WORKSPACE=str(wsx), REPO='o/r', RUN_URL='R13X', MODE='on',
                            OMA_APP_ID='', OMA_APP_KEY='', PATH=f"{ghf}:{os.environ['PATH']}")
    (fx / 'r13-rtx1').mkdir()
    early = '\n'.join(x.get('run', '') for x in wf13['jobs']['pending']['steps'] if x.get('run'))
    r = sh('bash', '-c', early, cwd=wsx, env=envx(fx / 'r13-rtx1'), ok=False)
    check13(r.returncode != 0 and 'could not be read' in r.stdout,
            f'(P1-3) the early job: refs unread is red, not a no-op: {r.returncode} {r.stdout[-300:]}')
    (fx / 'r13-rtx2').mkdir()
    r = sh('bash', '-c', rstep13('Pending stop'), cwd=wsx, env=envx(fx / 'r13-rtx2'), ok=False)
    r2_ = sh('bash', '-c', rstep13('Red while'), cwd=wsx, env=envx(fx / 'r13-rtx2'), ok=False)
    check13(r.returncode == 0 and (fx / 'r13-rtx2' / 'pend' / 'unread').exists() and 'not looked for' in read(fx / 'r13-rtx2' / 'stop-first.md')
            and r2_.returncode == 1,
            f'(P1-3) the record job: refs unread is said and red: {r.returncode} {r2_.returncode} {read(fx / "r13-rtx2" / "stop-first.md")!r}')
    # (a confirmed rejection at the server's prerequisites stays one when they cannot be put back afterwards; a check that
    # could not run raises its own error, never the putting back's)
    saved_rc, saved_sp = la.run_check, la.set_prereqs

    def fake_sp(ws_, source, changed_, written_, end_=None):
        if source == 'HEAD':
            raise subprocess.CalledProcessError(128, ['git', 'restore'], b'', b'fatal: could not restore')

    got_r = got_e = None
    try:
        la.set_prereqs = fake_sp
        la.run_check = lambda *a_, **k_: (1, {'verdict': 'rejected', 'reason': 'does not compile', 'log': 'f:1:1: error: x'},
                                          'tail', 1)
        try:
            got_r = la.recheck_at(None, ws13, fx / 'work', 't13', 'statements/b13.lean', _t.time() + 60, 'e' * 40,
                                  ['statements/x.lean'], [])[3]
        except Exception as error:
            got_r = repr(error)

        def broken(*a_, **k_):
            raise ValueError('the check could not run')
        la.run_check = broken
        try:
            la.recheck_at(None, ws13, fx / 'work', 't13', 'statements/b13.lean', _t.time() + 60, 'e' * 40, ['statements/x.lean'], [])
        except Exception as error:
            got_e = repr(error)
    finally:
        la.run_check, la.set_prereqs = saved_rc, saved_sp
    check13(got_r == 'rejected' and got_e and 'could not run' in got_e,
            f'(P1-3) recheck_at: the verdict stands when the prerequisites cannot be put back: {got_r!r} {got_e!r}')

    # (P1-4) "reached" is on main's first-parent line: a cursor fetched only through a merged branch (as a second
    # parent's ancestor) while main's own line is cut above it is not reached; main is read back to it, so plan's scan
    # (first-parent, cursor..main) misses nothing
    o14 = fx / 'r13-fp.git'
    sh('git', 'init', '-q', '--bare', '-b', 'main', str(o14))
    for k_, v_ in (('uploadpack.allowFilter', 'true'), ('uploadpack.allowAnySHA1InWant', 'true')):
        sh('git', '-C', str(o14), 'config', k_, v_)
    fi14 = ['reset refs/heads/main\n']
    for i in range(1, 601):
        fi14.append(f'commit refs/heads/main\nmark :{i}\ncommitter t <t@t> {1700000000 + i * 60} +0000\ndata 2\nc\n'
                    + (f'from :{i - 1}\n' if i > 1 else '') + (f'merge :702\n' if i == 590 else '')
                    + f'M 644 inline f\ndata {len(str(i))}\n{i}\n\n')
        if i == 100:
            fi14.append('commit refs/heads/side\nmark :701\ncommitter t <t@t> 1700006001 +0000\ndata 2\ns\nfrom :100\n'
                        'M 644 inline g\ndata 1\n1\n\ncommit refs/heads/side\nmark :702\ncommitter t <t@t> 1700006002 +0000\n'
                        'data 2\ns\nfrom :701\nM 644 inline g\ndata 1\n2\n\nreset refs/heads/main\nfrom :100\n\n')
    sh('git', '-C', str(o14), 'fast-import', '--quiet', data=''.join(fi14))
    tip14 = sh('git', '-C', str(o14), 'rev-parse', 'main').stdout.strip()
    cur14 = sh('git', '-C', str(o14), 'rev-parse', 'main~500').stdout.strip()
    want14 = sh('git', '-C', str(o14), 'rev-list', '--first-parent', '--count', f'{cur14}..main').stdout.strip()
    mg14 = fx / 'r13-mg14.git'
    sh('git', 'init', '-q', '--bare', str(mg14))
    r = run13('fetch-main', '--repo', str(mg14), '--url', f'file://{o14}', '--problem', str(fx / 'r13fp14'), '--depth', '300',
              '--since-margin', '3600', '--tip', tip14, '--want', cur14)
    got14 = sh('git', '-C', str(mg14), 'rev-list', '--first-parent', '--count', f'{cur14}..main', ok=False).stdout.strip()
    check13(r.returncode == 0 and want14 == '500' and got14 == want14 and not read(fx / 'r13fp14'),
            f'(P1-4) fetch-main: the cursor reached on main\'s first-parent line: {got14}/{want14} {r.stdout[-300:]} {r.stderr[-300:]}')

    # (P2) the TRANSIENT pattern: a status only as a status, never a bare number
    check13(all(la.TRANSIENT.search(t_) for t_ in ('error: RPC failed; HTTP 429 curl 22', 'The requested URL returned error: 503',
                                                   'HTTP/2 502', 'remote: rate limited')) and
            not any(la.TRANSIENT.search(t_) for t_ in ('fatal: bad object 0429', 'statements/p503.lean: 429 lines',
                                                       'error: pathspec 500 did not match')),
            '(P2) TRANSIENT: statuses, not bare numbers')
    # (P2) the pauses: four 429s span minutes, not 70 s; Retry-After honoured (net)
    old_sleep, old_scale = la.time.sleep, os.environ.get('LAND_AUDIT_STOP_SLEEP')
    pauses13 = []
    try:
        os.environ['LAND_AUDIT_STOP_SLEEP'] = '1'
        span = sum(la.backoff(k_) for k_ in (1, 2, 3))
        la.time.sleep = lambda s_: pauses13.append(s_)
        flag13 = fx / 'r13-flag'
        rc_, _, _ = la.net(['bash', '-c', f'[ -e {flag13} ] && exit 0; touch {flag13}; '
                                          'printf "error: RPC failed; HTTP 429\\nRetry-After: 200\\n" >&2; exit 1'], _t.time() + 3600)
    finally:
        la.time.sleep = old_sleep
        if old_scale is None:
            os.environ.pop('LAND_AUDIT_STOP_SLEEP', None)
        else:
            os.environ['LAND_AUDIT_STOP_SLEEP'] = old_scale
    check13(span >= 180 and rc_ == 0 and pauses13 == [200], f'(P2) backoff: {span} s for 3 pauses; Retry-After: {pauses13} {rc_}')
    # (P2) --shallow-since never drops commits already read (a commit dated before the date: clock skew)
    o15 = fx / 'r13-skew.git'
    sh('git', 'init', '-q', '--bare', '-b', 'main', str(o15))
    for k_, v_ in (('uploadpack.allowFilter', 'true'), ('uploadpack.allowAnySHA1InWant', 'true')):
        sh('git', '-C', str(o15), 'config', k_, v_)
    fi15 = ['reset refs/heads/main\n']
    for i in range(1, 1001):
        fi15.append(f'commit refs/heads/main\nmark :{i}\ncommitter t <t@t> {1600000000 if i == 950 else 1700000000 + i * 60} +0000\n'
                    f'data 2\nc\n' + (f'from :{i - 1}\n' if i > 1 else '') + f'M 644 inline f\ndata {len(str(i))}\n{i}\n\n')
    sh('git', '-C', str(o15), 'fast-import', '--quiet', data=''.join(fi15))
    tip15 = sh('git', '-C', str(o15), 'rev-parse', 'main').stdout.strip()
    cur15 = sh('git', '-C', str(o15), 'rev-parse', 'main~700').stdout.strip()
    mg15 = fx / 'r13-mg15.git'
    sh('git', 'init', '-q', '--bare', str(mg15))
    r = run13('fetch-main', '--repo', str(mg15), '--url', f'file://{o15}', '--problem', str(fx / 'r13fp15'), '--depth', '100',
              '--since-margin', '3600', '--tip', tip15, '--want', cur15)
    reached15 = sh('git', '-C', str(mg15), 'merge-base', '--is-ancestor', cur15, 'main', ok=False).returncode == 0
    check13(r.returncode == 0 and reached15 and 'cut 50 commits of main already read' in r.stdout and '(0 still cut)' in r.stdout,
            f'(P2) fetch-main: --shallow-since never drops what was read: {r.stdout[-400:]} {r.stderr[-300:]}')
    # (P2) the audit job's budget counts from its start (setup charged): a deadline passed leaves every file
    # unattempted (nothing counted), never a fault
    rd13 = fx / 'r13-resd' / 'results-0.jsonl'
    rd13.parent.mkdir()
    r = run13('audit', '--ws', str(ws13), '--plan', str(p13 / 'plan.jsonl'), '--shard', '0', '--results', str(rd13),
              '--work', str(fx / 'work'), '--bwrap', str(bwrap), '--deadline', str(int(_t.time()) - 1), env=env)
    aj13 = wf13['jobs']['audit']['steps']
    check13(r.returncode == 0 and [x.get('cls') for x in la.jsonl(rd13)] == ['unattempted'] * 3
            and 'LA_T0=' in aj13[0].get('run', '') and '--deadline $(( LA_T0 + 270 * 60 ))' in
            next(x for x in aj13 if 'Stock check.sh' in str(x.get('name')))['run'],
            f'(P2) audit: the job\'s deadline from its start; past it: unattempted: {la.jsonl(rd13)} {r.stderr[-300:]}')
    # (P2) every job's checkout tried again after a pause (GitHub refusing it), the pending stop and the state included;
    # the plan reads the pending queue from the state branch
    co_ok = []
    for jn in ('pending', 'plan', 'record'):
        cos = [x for x in wf13['jobs'][jn]['steps'] if 'actions/checkout' in str(x.get('uses'))]
        co_ok.append(len(cos) == 3 and cos[0].get('continue-on-error') is True and 'failure' in str(cos[1].get('if'))
                     and 'failure' in str(cos[2].get('if')) and not cos[2].get('continue-on-error')
                     and all(c_.get('with') == cos[0].get('with') for c_ in cos))
    check13(all(co_ok) and 'stop-pending-more.jsonl' in wf13_text.split('\n  audit:')[0],
            f'(P2) workflow: the checkouts tried again; the queue read: {co_ok}')
    print(f'round 13: {len(R13)} failed')
    # ==== round 14 (review of r2 ce7e11e: every blocking call of the record job within its deadline; a prerequisite
    # left from one main never mixed into the check at the next; setup failures escalate; held files bounded by the wall
    # clock and never starved; the pending queue read first; fetch-oid unread; --shallow-since clamped) ===============
    R14 = []

    def check14(cond, msg):
        check(cond, msg)
        if not cond:
            R14.append(msg)
    import argparse as _ap
    import types as _types
    wf14 = yaml.safe_load((ROOT / '.github/workflows/land-audit.yml').read_text())
    rsteps14 = wf14['jobs']['record']['steps']
    rstep14 = lambda name: next((x for x in rsteps14 if name in str(x.get('name'))), {}).get('run', 'exit 9')
    early14 = '\n'.join(x.get('run', '') for x in wf14['jobs']['pending']['steps'] if x.get('run'))
    o14 = fx / 'r14-origin.git'
    sh('git', 'init', '-q', '--bare', '-b', 'main', str(o14))
    for k_, v_ in (('uploadpack.allowFilter', 'true'), ('uploadpack.allowAnySHA1InWant', 'true')):
        sh('git', '-C', str(o14), 'config', k_, v_)
    sh('git', '-C', str(seed), 'push', '-q', f'file://{o14}', f'{c0}:refs/heads/main')   # (the switch on: .github/land-audit)
    rec14 = fx / 'r14-rec'
    sh('git', 'clone', '-q', '--filter=blob:none', '--depth', '1', '--no-checkout', f'file://{o14}', str(rec14))
    pend14 = dict(mm, commit=c1, path='proofs/v14.lean', t=int(_t.time()))
    (fx / 'r14-pend.json').write_text(json.dumps(pend14) + '\n')
    (fx / 'r14-stop.txt').write_text(la.stop_text(pend14, 'R14'))

    class VClock:
        """A virtual clock: time.time and time.sleep read and move it; every command costs cost(cmd) seconds of it, and
        one that costs more than its timeout raises TimeoutExpired once its timeout has passed (a hung git)."""
        def __init__(self, t, cost):
            self.t, self.cost, self.saved = t, cost, None

        def run(self, cmd, *a, timeout=None, **k):
            c = self.cost(' '.join(map(str, cmd)))
            if timeout is not None and c > timeout:
                self.t += timeout
                raise subprocess.TimeoutExpired(cmd, timeout)
            self.t += c
            # (the real command run with the real clock: subprocess's own waits sleep)
            fake_sleep, la.time.sleep = la.time.sleep, self.saved[1]
            try:
                return self.saved[2](cmd, *a, timeout=120, **k)
            finally:
                la.time.sleep = fake_sleep

        def __enter__(self):
            self.saved = (la.time.time, la.time.sleep, la.subprocess.run)
            la.time.time = lambda: self.t
            la.time.sleep = lambda s_: setattr(self, 't', self.t + s_)
            la.subprocess.run = self.run
            return self

        def __exit__(self, *exc):
            la.time.time, la.time.sleep, la.subprocess.run = self.saved
            return False

    # (1a) stop (Codex's virtual clock): started at minute 15 of the job, its deadline at minute 20; main's fetch takes
    # 4.5 minutes, then every local command of the commit is slow (250 s each). r2: each had its own 300 s timeout, and
    # the stop returned at minute 36. Now every command ends by the deadline: back by minute 20, out of time, pending
    J14 = int(_t.time())
    cost1a = lambda c_: (270 if ' fetch ' in c_ and 'refs/land-audit/main' in c_ else
                         250 if any(w_ in c_ for w_ in (' read-tree ', ' update-index ', ' write-tree', ' commit-tree ')) else 1)
    (fx / 'r14-sw1').mkdir()
    a1 = _ap.Namespace(repo=str(rec14), text=str(fx / 'r14-stop.txt'), work=str(fx / 'r14-sw1'),
                       pending=str(fx / 'r14-pend.json'), tries=8, deadline=J14 + 1200)
    got1a, err1a = None, None
    with VClock(J14 + 900, cost1a) as vc1a:
        try:
            got1a = la.stop(a1)
        except BaseException as error:
            err1a = repr(error)
    check14(got1a == 1 and err1a is None and vc1a.t <= J14 + 1200 and (fx / 'r14-sw1' / 'out-of-time').exists()
            and not sh('git', '--git-dir', str(o14), 'ls-tree', 'main', '.github/land-audit-stop').stdout.strip(),
            f'(1a) stop: started at min 15, deadline min 20: back at min {(vc1a.t - J14) / 60:.1f}, exit {got1a} {err1a}')
    # (1b) save-state: GitHub hangs (every network command); its deadline 2 minutes away. r2: its own 300 s timeouts,
    # an uncaught TimeoutExpired. Now: not saved (1), by the deadline, never killed halfway
    st14 = fx / 'r14-st'
    st14.mkdir()
    (st14 / 'cursor').write_text(c1 + '\n')
    a1b = _ap.Namespace(repo=str(rec14), dir=str(st14), branch='land-audit-state', message='r14', deadline=J14 + 120,
                        budget=600, tries=4)
    net_c = lambda c_: any(w_ in c_ for w_ in (' fetch ', ' ls-remote ', ' push '))
    got1b, err1b = None, None
    with VClock(J14, lambda c_: 10 ** 6 if net_c(c_) else 1) as vc1b:
        try:
            got1b = la.save_state(a1b)
        except BaseException as error:
            err1b = repr(error)
    check14(got1b == 1 and err1b is None and vc1b.t <= J14 + 121,
            f'(1b) save-state: GitHub hanging, back by its deadline: {(vc1b.t - J14):.0f} s, exit {got1b} {err1b}')
    # (1c) main_history: a slow local command (200 s) and a deadline 100 s away: back by it (None), never after
    with VClock(J14, lambda c_: 200 if 'rev-parse' in c_ else 1) as vc1c:
        try:
            got1c = la.main_history(str(rec14), 'origin', None, '--filter=tree:0', J14 + 100)
        except BaseException as error:
            got1c = repr(error)
    check14(got1c is None and vc1c.t <= J14 + 101, f'(1c) main_history: back by its deadline: {(vc1c.t - J14):.0f} s {got1c!r}')
    # (1d) save-state: a push refused once by GitHub (a 500) is tried again (bounded), not "not saved"
    g14 = fx / 'r14git'
    g14.mkdir()
    (g14 / 'git').write_text(f'''#!/usr/bin/env bash
for a in "$@"; do
  if [[ $a == push && -n ${{FAIL14_PUSH:-}} && ! -e $FAIL14_PUSH ]]; then
    touch "$FAIL14_PUSH"; echo "error: RPC failed; HTTP 500 curl 22 The requested URL returned error: 500" >&2; exit 1
  fi
  if [[ $a == fetch && -n ${{FAIL14_FETCH:-}} ]]; then printf '%b\\n' "$FAIL14_FETCH" >&2; exit 128; fi
  if [[ $a == fetch || $a == push ]]; then break; fi
done
exec {real_git12} "$@"
''')
    os.chmod(g14 / 'git', 0o755)
    r = run13('save-state', '--repo', str(rec14), '--dir', str(st14), '--message', 'r14 push retried',
              env=dict(os.environ, PATH=f"{g14}:{os.environ['PATH']}", FAIL14_PUSH=str(fx / 'r14-push-flag')))
    saved14 = sh('git', '--git-dir', str(o14), 'show', 'refs/heads/land-audit-state:cursor', ok=False).stdout.strip()
    check14(r.returncode == 0 and saved14 == c1 and (fx / 'r14-push-flag').exists(),
            f'(1d) save-state: a refused push tried again: {r.returncode} {saved14!r} {r.stdout[-200:]} {r.stderr[-300:]}')
    # (1e) refs and fetch-oid: never past the job's deadline (LAND_AUDIT_DEADLINE), whatever their own budget
    t14 = _t.time()
    r = run13('refs', '--url', 'file:///nonexistent-r14', '--out', str(fx / 'r14-refs'), '--budget', '240', '--must',
              'refs/heads/main', 'refs/heads/main', env=dict(os.environ, LAND_AUDIT_STOP_SLEEP='1',
                                                             LAND_AUDIT_DEADLINE=str(int(t14) + 3)), timeout=60)
    took_r = _t.time() - t14
    t14 = _t.time()
    r2_ = run13('fetch-oid', '--repo', str(rec14), '--url', 'origin', '--oid', c1, '--depth', '1',
                env=dict(os.environ, PATH=f"{g14}:{os.environ['PATH']}", LAND_AUDIT_STOP_SLEEP='1',
                         FAIL14_FETCH='error: RPC failed; HTTP 429 curl 22', LAND_AUDIT_DEADLINE=str(int(t14) + 3)), timeout=60)
    took_f = _t.time() - t14
    check14(r.returncode == 1 and took_r < 20 and r2_.returncode == 1 and took_f < 20,
            f'(1e) refs, fetch-oid: back by the job\'s deadline: {r.returncode} {took_r:.0f}s, {r2_.returncode} {took_f:.0f}s')
    # (1f) the workflow: the state's saves have their deadlines (the stops', then the job's end)
    cp14 = next((x for x in rsteps14 if 'Checkpoint' in str(x.get('name'))), {}).get('run', '')
    sv14 = next((x for x in rsteps14 if x.get('name') == 'Save the state (land-audit-state)'), {}).get('run', '')
    dl14 = next((x for x in rsteps14 if x.get('name') == 'Deadline'), {}).get('run', '')
    check14('--deadline "${LAND_AUDIT_DEADLINE:-0}"' in cp14 and '--deadline "${LAND_AUDIT_JOB_END:-0}"' in sv14
            and 'LAND_AUDIT_JOB_END=' in dl14 and '27 * 60' in dl14,
            '(1f) workflow: save-state within the job\'s deadlines')

    # (2) a prerequisite left from the check at one main is put back before the check at the next: X of the first main
    # and Y of the second never checked together (r2: the restore's failure swallowed, the mix accepted:
    # prereq-unknown, a MISMATCH hidden). Put back: a MISMATCH; never put back: a fault
    E1, E2 = '1' * 40, '2' * 40
    item14 = dict(id=f'batch-remote:{cB}::14', source='batch-remote', commit=cB, path=None, pr=14, head='', env=E1,
                  envs=[E1, E2], shard=0)
    la.write_jsonl(fx / 'r14-plan2.jsonl', [item14])
    saved2 = (la.run_check, la.prereq_changed, la.set_prereqs)
    outs2 = []
    for fails in (1, 9):
        wt, left_ = {'X': 'landing', 'Y': 'landing'}, [fails]

        def fake_check(*a_, **k_):
            if wt == {'X': E1, 'Y': E2}:
                return 0, {'verdict': 'accepted', 'reason': 'ok'}, '', None
            return 1, {'verdict': 'rejected', 'reason': 'does not compile', 'log': 'f:1:1: error: x'}, 'tail', 1

        def fake_sp(ws_, source, changed_, written_, end_=None):
            if source == 'HEAD' and left_[0] > 0:
                left_[0] -= 1
                raise subprocess.CalledProcessError(128, ['git', 'restore'], b'', b'fatal: could not restore')
            for p_ in changed_:
                wt[p_] = 'landing' if source == 'HEAD' else source
        res2 = fx / f'r14-res2-{fails}' / 'results-0.jsonl'
        res2.parent.mkdir()
        try:
            la.run_check = fake_check
            la.prereq_changed = lambda ws_, it_, *a_, **k_: ['X'] if it_['env'] == E1 else ['Y']
            la.set_prereqs = fake_sp
            la.audit(_ap.Namespace(ws=str(ws13), results=str(res2), pin='', plan=str(fx / 'r14-plan2.jsonl'), shard='0',
                                   budget=3600, deadline=0, work=str(fx / 'work14'), check_timeout=60, bwrap=str(bwrap),
                                   oma_fc='', elan_home=''))
        except Exception as error:
            outs2.append(repr(error))
        finally:
            la.run_check, la.prereq_changed, la.set_prereqs = saved2
        outs2.append([x.get('cls') for x in la.jsonl(res2)])
    check14(outs2 == [['rejected'], ['fault']],
            f'(2) audit: put back before the next main (a MISMATCH), or a fault; never a mix: {outs2}')
    # (2b) set_prereqs reads through net: GitHub refusing the restore once (a 429) is tried again, not a failure
    gr14 = fx / 'r14gitr'
    gr14.mkdir()
    (gr14 / 'git').write_text(f'''#!/usr/bin/env bash
for a in "$@"; do
  if [[ $a == restore && ! -e {fx}/r14-restore-flag ]]; then
    touch {fx}/r14-restore-flag; echo "error: RPC failed; HTTP 429 curl 22" >&2; exit 128
  fi
done
exec {real_git12} "$@"
''')
    os.chmod(gr14 / 'git', 0o755)
    old_path, got2b = os.environ['PATH'], None
    try:
        os.environ['PATH'] = f"{gr14}:{old_path}"
        la.set_prereqs(ws13, 'HEAD', ['statements/b13.lean'], [])
        got2b = 'ok'
    except Exception as error:
        got2b = repr(error)
    finally:
        os.environ['PATH'] = old_path
    check14(got2b == 'ok' and (fx / 'r14-restore-flag').exists(), f'(2b) set_prereqs: a 429 on the restore tried again: {got2b}')

    # (3) setup failures: a pin GitHub will never serve is red at once; a refusal that passes is held (nothing counted)
    # and red once it has lasted SETUP_HELD_S. r2: "unattempted" either way, green forever
    left14 = next((x for x in wf14['jobs']['audit']['steps'] if 'left for the next run' in str(x.get('name'))), {})
    fc14 = next((x for x in wf14['jobs']['audit']['steps'] if x.get('id') == 'fc'), {}).get('run', '')
    again14 = next((x for x in wf14['jobs']['audit']['steps'] if "Main's checkout again" in str(x.get('name'))), {}).get('run', '')
    plan_st14 = next(x.get('run', '') for x in wf14['jobs']['plan']['steps'] if 'fetch-main' in x.get('run', ''))
    outs3 = []
    for name3, err3, now3 in (('perm', f'fatal: remote error: upload-pack: not our ref {"9" * 40}', 1800005000),
                              ('429', 'error: RPC failed; HTTP 429 curl 22 The requested URL returned error: 429', 1800005000)):
        rt3 = fx / f'r14-rt3-{name3}'
        shutil.copytree(p13, rt3 / 'plan')
        (rt3 / 'setup-err').write_text(err3 + '\n')
        r = sh('bash', '-c', left14.get('run', 'exit 9'), env=dict(os.environ, RUNNER_TEMP=str(rt3), SHARD='0',
                                                                   LA_HELD='formal-conjectures'), ok=False)
        r2_ = run13('record', '--state', str(rt3 / 'plan'), '--plan', str(rt3 / 'plan' / 'plan.jsonl'), '--out', str(rt3 / 'out'),
                    '--now', str(now3), str(rt3 / 'res' / 'results-0.jsonl'))
        red = sh('bash', '-c', rstep14('Red while'), env=dict(os.environ, RUNNER_TEMP=str(rt3), MODE='on'), ok=False).returncode
        q3 = la.jsonl(rt3 / 'out' / 'queue.jsonl')
        outs3.append((name3, r.returncode, r2_.returncode, (rt3 / 'out' / 'SETUP-FAULT').exists(), red,
                      all(x.get('tries', 0) == 0 and 'held' not in x for x in q3) and len(q3) == 3))
    # (the refusal that passes, 46 minutes on: red)
    rt3b = fx / 'r14-rt3-429b'
    shutil.copytree(fx / 'r14-rt3-429' / 'plan', rt3b / 'plan')
    shutil.copy(fx / 'r14-rt3-429' / 'out' / 'setup-held.json', rt3b / 'plan' / 'setup-held.json') \
        if (fx / 'r14-rt3-429' / 'out' / 'setup-held.json').exists() else None
    r = run13('record', '--state', str(rt3b / 'plan'), '--plan', str(rt3b / 'plan' / 'plan.jsonl'), '--out', str(rt3b / 'out'),
              '--now', str(1800005000 + 46 * 60), str(fx / 'r14-rt3-429' / 'res' / 'results-0.jsonl'))
    red3b = sh('bash', '-c', rstep14('Red while'), env=dict(os.environ, RUNNER_TEMP=str(rt3b), MODE='on'), ok=False).returncode
    check14(outs3 == [('perm', 0, 0, True, 1, True), ('429', 0, 0, False, 0, True)]
            and (rt3b / 'out' / 'SETUP-FAULT').exists() and red3b == 1
            and 'setup-err' in fc14 and 'setup-err' in again14 and 'setup-held.json' in plan_st14,
            f'(3) setup: permanent red at once, a refusal that passes red after {la.__dict__.get("SETUP_HELD_S")} s: {outs3} '
            f'{(rt3b / "out" / "SETUP-FAULT").exists()} {red3b}')

    # (4) a held file: a fault within the hour and unresolved within two, by the wall clock (held_since), whatever the
    # count of runs (r2: HELD_MAX=24 runs with 9 to 30 min pauses: 11 h to the first fault). Every 10 minutes: plan,
    # GitHub refusing that landing, record
    qA14 = next(x for x in la.jsonl(p13 / 'queue.jsonl') if x['commit'] == cA)
    st4 = fx / 'r14-st4'
    st4.mkdir()
    (st4 / 'cursor').write_text(tip13 + '\n')
    la.write_jsonl(st4 / 'queue.jsonl', [dict(qA14, tries=0)])
    t4, first_fault, first_unres, seen4 = 1800010000, None, None, []
    for k_ in range(14):
        now4 = t4 + 600 * k_
        pk = fx / f'r14-p4-{k_}'
        run13('plan', '--repo', str(mirror13), '--state', str(st4), '--out', str(pk), '--main', tip13, '--now', str(now4),
              '--max-items', '5', '--per-job', '5')
        planned4 = la.jsonl(pk / 'plan.jsonl')
        rk = fx / f'r14-r4-{k_}'
        rk.mkdir()
        la.write_jsonl(rk / 'results-0.jsonl', [dict(id=x['id'], source=x['source'], commit=x['commit'], path=x.get('path'),
                                                     cls='transport', reason='GitHub refused: HTTP 429') for x in planned4])
        ok_ = fx / f'r14-o4-{k_}'
        run13('record', '--state', str(pk), '--plan', str(pk / 'plan.jsonl'), '--out', str(ok_), '--now', str(now4),
              str(rk / 'results-0.jsonl'))
        cls4 = [ln.split('\t')[1] for ln in read(ok_ / 'log.tsv').splitlines()[len(read(st4 / 'log.tsv').splitlines()):]]
        seen4.append(','.join(cls4) or '-')
        if first_fault is None and any('fault' in c_ for c_ in cls4):
            first_fault = now4 - t4
        if first_unres is None and any(c_.startswith('unresolved') for c_ in cls4):
            first_unres = now4 - t4
        st4 = ok_
    check14(first_fault is not None and first_fault <= 3600 and first_unres is not None and first_unres <= 7200
            and all(la.queue_row_ok(x) for x in la.jsonl(st4 / 'queue.jsonl')),
            f'(4) held: a fault after {first_fault} s, unresolved after {first_unres} s: {seen4}')
    # (4b) a held file not planned (never tried again) is unresolved all the same once held HELD_UNRESOLVED_S
    st4b = fx / 'r14-st4b'
    st4b.mkdir()
    la.write_jsonl(st4b / 'queue.jsonl', [dict(qA14, tries=0, held=5, held_since=1800000000, not_before=1800000000)])
    la.write_jsonl(st4b / 'plan.jsonl', [])
    r = run13('record', '--state', str(st4b), '--plan', str(st4b / 'plan.jsonl'), '--out', str(fx / 'r14-o4b'),
              '--now', str(1800000000 + 101 * 60))
    q4b = la.jsonl(fx / 'r14-o4b' / 'queue.jsonl')
    check14(r.returncode == 0 and len(q4b) == 1 and q4b[0].get('unresolved') == 'transport' and 'held' not in q4b[0]
            and 'unresolved-transport' in read(fx / 'r14-o4b' / 'log.tsv'),
            f'(4b) record: a held file not tried for 101 min is unresolved: {q4b} {r.stderr[-300:]}')

    # (5) a held file is never starved by fresh work: a backlog of 10 fresh files, 5 a run, still plans the held one
    # (last, so it never hides the others in its job). r2: every place to the fresh ones, the held one never planned
    st5_ = fx / 'r14-st5'
    st5_.mkdir()
    (st5_ / 'cursor').write_text(tip13 + '\n')
    fresh5 = [dict(id=f'site:{"%040x" % (0xabc000 + i)}:statements/f{i}.lean:', source='site', commit='%040x' % (0xabc000 + i),
                   path=f'statements/f{i}.lean', env='', landed=1000 + i, tries=0, queued=1) for i in range(10)]
    held5 = dict(qA14, tries=0, held=3, held_since=1800000000, not_before=1800000000, landed=5000)
    la.write_jsonl(st5_ / 'queue.jsonl', fresh5 + [held5])
    r = run13('plan', '--repo', str(mirror13), '--state', str(st5_), '--out', str(fx / 'r14-p5'), '--main', tip13,
              '--now', '1800000600', '--max-items', '5', '--per-job', '5')
    ids5 = [x['id'] for x in la.jsonl(fx / 'r14-p5' / 'plan.jsonl')]
    check14(r.returncode == 0 and len(ids5) == 5 and ids5[-1] == held5['id'] and ids5[:4] == [x['id'] for x in fresh5[:4]],
            f'(5) plan: the held file has its place, last: {[i_[:20] for i_ in ids5]} {r.stderr[-300:]}')

    # (6a) the pending queue (stop-pending-more.jsonl) read by the early job and by the record job's first step: the
    # older stop done (written before, removed by an operator), the newer one waiting behind it is written now, not
    # hours later. r2: only stop-pending.json was tried there
    try:
        if stop_on_main():
            op_commit('operator: removed (round 14)', rm=['.github/land-audit-stop'])
        if la.mode_of(sh('git', '--git-dir', str(origin), 'show', 'main:.github/land-audit', ok=False).stdout) != 'on':
            op_commit('switch: on (round 14)', add={'.github/land-audit': 'on\n'})
        r_, _, _, pf_ = try_stop('proofs/o14.lean')
        op_commit('operator: removed (round 14, o14)', rm=['.github/land-audit-stop'])
        old14 = {k_: v_ for k_, v_ in json.loads(read(pf_)).items() if k_ != 'stop_commit'}
        new14 = dict(mm, commit=c1, path='proofs/n14.lean', t=int(_t.time()))
        sd14 = fx / 'r14-sd'
        sd14.mkdir()
        (sd14 / 'cursor').write_text(c1 + '\n')
        (sd14 / 'stop-pending.json').write_text(json.dumps(old14, sort_keys=True) + '\n')
        (sd14 / 'stop-pending-more.jsonl').write_text(json.dumps(new14, sort_keys=True) + '\n')
        r = run13('save-state', '--repo', str(rec), '--dir', str(sd14), '--message', 'r14 pending queue')
        sh('git', '-C', str(ws5), 'fetch', '-q', 'origin', 'main')
        sh('git', '-C', str(ws5), 'reset', '-q', '--hard', 'FETCH_HEAD')
        for f_ in ('land_audit.py', 'land_audit_stop.sh'):
            shutil.copy(ROOT / 'tools' / f_, ws5 / 'tools' / f_)
        env6 = lambda rt_: dict(os.environ, RUNNER_TEMP=str(rt_), GITHUB_WORKSPACE=str(ws5), REPO='o/r', RUN_URL='R14',
                                MODE='on', OMA_APP_ID='', OMA_APP_KEY='', LAND_AUDIT_STOP_TRIES='2',
                                PATH=f"{fx / 'r13ghfail'}:{os.environ['PATH']}")
        (fx / 'r14-rt6').mkdir()
        r2_ = sh('bash', '-c', early14, cwd=ws5, env=env6(fx / 'r14-rt6'), ok=False)
        stop6 = sh('git', '--git-dir', str(origin), 'show', 'main:.github/land-audit-stop', ok=False).stdout
        check14(r.returncode == 0 and r2_.returncode == 0 and 'proofs/n14.lean' in stop6,
                f'(6a) the early job: the newer pending stop written after the older one is done: {r.returncode} '
                f'{r2_.returncode} {stop6[:100]!r} {r2_.stdout[-300:]} {r2_.stderr[-300:]}')
        (fx / 'r14-rt6b').mkdir()
        r3_ = sh('bash', '-c', rstep14('Pending stop'), cwd=ws5, env=env6(fx / 'r14-rt6b'), ok=False)
        d0 = json.loads(read(fx / 'r14-rt6b' / 'pend' / 'stop-done.json') or '{}')
        d1 = json.loads(read(fx / 'r14-rt6b' / 'pend' / 'stop-done-1.json') or '{}')
        rec6 = run13('record', '--state', str(sd14), '--plan', str(fx / 'r14-empty.jsonl'), '--out', str(fx / 'r14-o6'),
                     '--now', '9000', '--stop-done', str(fx / 'r14-rt6b' / 'pend' / 'stop-done.json'),
                     '--stop-done', str(fx / 'r14-rt6b' / 'pend' / 'stop-done-1.json'))
        check14(r3_.returncode == 0 and d0.get('path') == 'proofs/o14.lean' and d1.get('path') == 'proofs/n14.lean'
                and not (fx / 'r14-rt6b' / 'pend' / 'failed').exists() and rec6.returncode == 0
                and not (fx / 'r14-o6' / 'stop-pending.json').exists() and not (fx / 'r14-o6' / 'stop-pending-more.jsonl').exists(),
                f'(6a) the record job\'s first step: both pending stops done, both leave the state: {d0.get("path")} '
                f'{d1.get("path")} {rec6.returncode} {r3_.stdout[-300:]} {rec6.stderr[-300:]}')
        # (6b) the state branch's id read but the branch not fetched: unread (never tried; the stop step still tries the
        # plan's copy), red; never "failed"
        sid14 = sh('git', '--git-dir', str(origin), 'rev-parse', 'refs/heads/land-audit-state').stdout.strip()
        (fx / 'r14-rt6c').mkdir()
        r4_ = sh('bash', '-c', rstep14('Pending stop'), cwd=ws5, ok=False,
                 env=dict(env6(fx / 'r14-rt6c'), PATH=f"{fx / 'r13ghfail'}:{g13}:{os.environ['PATH']}", FAIL13_OID=sid14,
                          FAIL13_MSG='fatal: remote error: upload-pack: not our ref'))
        red6 = sh('bash', '-c', rstep14('Red while'), env=dict(os.environ, RUNNER_TEMP=str(fx / 'r14-rt6c'), MODE='on'),
                  ok=False).returncode
        check14(r4_.returncode == 0 and (fx / 'r14-rt6c' / 'pend' / 'unread').exists()
                and not (fx / 'r14-rt6c' / 'pend' / 'failed').exists() and red6 == 1,
                f'(6b) the record job: the state branch not fetched is unread, not failed: {r4_.returncode} {red6} '
                f'{sorted(p_.name for p_ in (fx / "r14-rt6c" / "pend").iterdir())}')
        if stop_on_main():
            op_commit('operator: removed (round 14, n14)', rm=['.github/land-audit-stop'])
    except Exception as error:
        check14(False, f'(6a) the pending queue e2e: {error!r}')

    # (6c) fetch-main: --shallow-since clamped (a wanted commit dated past main's tip, or at 0: git selects no commit and
    # says the remote hung up, which r2 tried again until the budget was spent: FATAL)
    outs6c = []
    for name6, odd in (('future', 1900000000), ('zero', 0)):
        o16 = fx / f'r14-{name6}.git'
        sh('git', 'init', '-q', '--bare', '-b', 'main', str(o16))
        for k_, v_ in (('uploadpack.allowFilter', 'true'), ('uploadpack.allowAnySHA1InWant', 'true')):
            sh('git', '-C', str(o16), 'config', k_, v_)
        fi16 = ['reset refs/heads/main\n']
        for i in range(1, 401):
            fi16.append(f'commit refs/heads/main\nmark :{i}\ncommitter t <t@t> {odd if i == 100 else 1700000000 + i * 60} '
                        f'+0000\ndata 2\nc\n' + (f'from :{i - 1}\n' if i > 1 else '') + f'M 644 inline f\ndata {len(str(i))}\n{i}\n\n')
        sh('git', '-C', str(o16), 'fast-import', '--quiet', data=''.join(fi16))
        tip16 = sh('git', '-C', str(o16), 'rev-parse', 'main').stdout.strip()
        cur16 = sh('git', '-C', str(o16), 'rev-parse', 'main~300').stdout.strip()
        mg16 = fx / f'r14-mg-{name6}.git'
        sh('git', 'init', '-q', '--bare', str(mg16))
        r = run13('fetch-main', '--repo', str(mg16), '--url', f'file://{o16}', '--problem', str(fx / f'r14fp-{name6}'),
                  '--depth', '100', '--since-margin', '3600', '--budget', '20', '--tip', tip16, '--want', cur16,
                  env=dict(os.environ, LAND_AUDIT_STOP_SLEEP='1'), timeout=120)
        reached = sh('git', '-C', str(mg16), 'merge-base', '--is-ancestor', cur16, 'main', ok=False).returncode == 0
        outs6c.append((name6, r.returncode, reached, read(fx / f'r14fp-{name6}').strip()[:80]))
    check14(outs6c == [('future', 0, True, ''), ('zero', 0, True, '')], f'(6c) fetch-main: --shallow-since clamped: {outs6c}')
    print(f'round 14: {len(R14)} failed')
finally:
    shutil.rmtree(fx, ignore_errors=True)

if FAILS:
    print(f'land audit: {len(FAILS)} FAILED')
    sys.exit(1)
print('land audit: all checks passed')
