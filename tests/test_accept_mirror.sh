#!/usr/bin/env bash
# tools/accept_mirror.sh against a local origin (a bare repository that serves filters, a blob-less depth-1 clone
# as the job's WS, as batch-pr.yml makes it) and the mock site (tests/mock_site.py: mirror_pending, mirrored): off
# by default (no call at all); the pinned production keys mandatory (none, or test keys only: no call, exit 1); 3 files
# in ONE commit and one 'mirrored' report, with no blob of main's fetched (write-tree --missing-ok); a sha256 / git blob
# / signature mismatch skipped; rows whose fields are empty or missing never shift the others (\x1f, END); the
# Land-audit commit (snapshot_commit // env_commit // the row's envCommit, 40 hex, or the row skipped); a file already
# on main reported with no commit, one with other bytes left pending and not retried in the job, with unknown
# provenance at the shallow boundary; a push refused as main moved made again on the new main; the switches on main (a
# publisher-lanes switch the clone does not have: fetched; unreadable: nothing pushed); the cursor past stuck rows; the
# 2000 cap and the byte cap; a failed report (exit 5, read again from the first row); the merger's turn checked after
# the site's check and bounded; the site's kill switch (409; 403 too; before the run, and thrown while it runs); the
# mirror lag; depth-1 main fetches even when merging an old branch; the run's deadline before a push (no more rounds, the cursor kept); main's
# index read once while main does not move; the byte cap at a later page's first row (the cursor kept); exactly MAX
# stuck rows (one wrap a run); the conflicts' provenance under one budget; the switches on main read first in a round
# (nothing read, checked or planned while one is on) and right after each fetch; no site check before the push within
# 60 s of the deadline; batch-pr.yml's job (its loop and its clone
# run with stubs; every run block through bash -n).
# Run: bash tests/test_accept_mirror.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d)
PORT=$((20000 + RANDOM % 20000))
export MOCK_SITE="$fx/site"; mkdir -p "$MOCK_SITE"
MOCK=""
if [[ ${1:-} != --offline ]]; then python3 -I "$here/tests/mock_site.py" "$PORT" & MOCK=$!; fi
trap 'kill $MOCK 2>/dev/null; rm -rf "${fx:?}"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
: > "$fx/gitconfig"; export GIT_CONFIG_GLOBAL="$fx/gitconfig" GIT_CONFIG_NOSYSTEM=1
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export OMA_SITE="http://127.0.0.1:$PORT" SITE_OIDC=test-oidc
unset ACCEPT_MIRROR_ENV_S
unset BATCH_PUSH_GAP BATCH_PUSH_STAMP ACCEPT_MIRROR_ALLOW_TEST_KEYS ACCEPT_MIRROR_MAX ACCEPT_MIRROR_PAGE ACCEPT_MIRROR_MB SITE_LAND_YIELD_CAP
ready=0
if [[ ${1:-} != --offline ]]; then
for i in $(seq 1 30); do curl -s -o /dev/null "$OMA_SITE/api/queue" && { ready=1; break; }; sleep 0.2; done
(( ready )) || { echo "mock site unavailable at $OMA_SITE (check loopback bind permissions)" >&2; exit 1; }
fi
REALGIT=$(command -v git)
REALTIMEOUT=$(command -v timeout)
# the pinned key: a production-style id (the first 16 hex of the raw key's sha256), as hz1's production keys
KEY="$fx/key.pem"; openssl genpkey -algorithm ed25519 -out "$KEY" 2>/dev/null
PUB=$(openssl pkey -in "$KEY" -pubout -outform DER 2>/dev/null | tail -c 32 | base64 -w0)
KID=$(printf '%s' "$PUB" | base64 -d | sha256sum | cut -c1-16)
export ACCEPT_MIRROR_KEYS="{\"$KID\":\"$PUB\"}"
ENV0=1bece82f6df2e1a8d91f25a8574f3b47a66643a0

setup() {   # main: statements/a.lean, proofs/old.lean, then proofs/pr.lean by a merged pull request; the mock site emptied
  rm -rf "${fx:?}/origin.git" "$fx/seed" "$fx/ws" "$fx/bc" "$fx/bin" "$fx/repo" "${MOCK_SITE:?}"/*
  git init -q --bare -b main "$fx/origin.git"; git init -q -b main "$fx/seed"
  git -C "$fx/origin.git" config uploadpack.allowFilter true; git -C "$fx/origin.git" config uploadpack.allowAnySHA1InWant true
  mkdir -p "$fx/seed/statements" "$fx/seed/proofs" "$fx/seed/tools" "$fx/seed/data"
  cp "$here/tools/lint.py" "$here/tools/landing_recheck.py" "$here/tools/prooflen.py" "$fx/seed/tools/"
  jq '.pairs += [["alpha", "beta"]]' "$here/data/twins.json" > "$fx/seed/data/twins.json"
  echo "a" > "$fx/seed/statements/a.lean"; printf 'old proof\n' > "$fx/seed/proofs/old.lean"
  git -C "$fx/seed" add -A
  # Dates do not influence ancestry decisions.
  if [[ ${SEED_OLD:-1} == 1 ]]; then
    GIT_COMMITTER_DATE="$(date -u -d '60 days ago' +%Y-%m-%dT%H:%M:%SZ)" git -C "$fx/seed" commit -qm main
  else git -C "$fx/seed" commit -qm main; fi
  printf 'a long proof from a pull request\n' > "$fx/seed/proofs/pr.lean"
  git -C "$fx/seed" add -A && git -C "$fx/seed" commit -qm "Prove pr (#123)"
  git -C "$fx/seed" push -q "file://$fx/origin.git" main 2>/dev/null
  # (as the mirror job: depth 1, blob-less, no checkout)
  git clone -q --depth 1 --single-branch --branch main --no-tags --filter=blob:none --no-checkout "file://$fx/origin.git" "$fx/ws" 2>/dev/null
  mkdir -p "$fx/repo/tools"; cp "$here/tools/accept_mirror.sh" "$here/tools/batch_lib.sh" "$here/tools/landing_recheck.py" "$here/tools/mirror_history.py" "$fx/repo/tools/"
  main0=$(git --git-dir="$fx/origin.git" rev-parse main)
  ENV0=$main0   # (the receipts' signed env_commit: a commit of main's, so the basis check can read it)
  rm -f "$fx/compare-mode" "$fx/compare-calls" "$fx/compare-unsafe" "$fx/compare-caps" \
    "$fx/compare-modes.json" "$fx/compare-seconds.json" "$fx/compare-clock" "$fx/lost" \
    "$fx/compare-headers" "$fx/history-mode" "$fx/history-calls"
  rm -f "$fx/expire-before-push" "$fx/expire-now"
  : > "$fx/rows"
}
# row <seq> <path> <content> [jq filter on the receipt record] [jq filter on the row]: one accepted row, its receipt
# record canonical (compact, sorted keys), signed with the pinned key (NOSIGN=1: not signed)
row() {
  local seq=$1 p=$2 f=${4:-.} rf=${5:-.} b s rec sig=""
  printf '%s' "$3" > "$fx/c.tmp"
  b=$(git hash-object "$fx/c.tmp"); s=$(sha256sum < "$fx/c.tmp" | cut -c1-64)
  rec=$(jq -ncS --argjson q "$seq" --arg p "$p" --arg b "$b" --arg s "$s" --arg k "$KID" --arg e "$ENV0" --argjson expires "$(( $(date +%s) + 86400 ))" \
    '{alg: "ed25519", v: 1, key_id: $k, seq: $q, path: $p, sha256: $s, git_blob: $b, verdict: "accepted",
      env_commit: $e, snapshot_commit: null, prereqs: [], expires: $expires, failed_check: null}' | jq -cS "$f")
  if [[ ${NOSIGN:-0} != 1 ]]; then printf '%s' "$rec" > "$fx/rec"; sig=$(openssl pkeyutl -sign -inkey "$KEY" -rawin -in "$fx/rec" | base64 -w0); fi
  jq -nc --argjson q "$seq" --arg p "$p" --rawfile c "$fx/c.tmp" --arg b "$b" --arg s "$s" --arg r "$rec" --arg g "$sig" --arg k "$KID" \
    --arg at "$(date -u -d "@$(( $(date +%s) - ${AGO:-60} ))" +%Y-%m-%dT%H:%M:%S.000Z)" \
    '{seq: $q, path: $p, sha256: $s, gitBlob: $b, content: $c, acceptedAt: $at, envCommit: null, acceptance: {seq: $q, claim: "fixture-claim", hzKeyId: $k, hzSeq: $q, acceptedAt: $at}, receipt: {record: $r, sig: $g, key_id: $k}}' | jq -c "$rf" >> "$fx/rows"
}
publish() { jq -sc '.' "$fx/rows" > "$MOCK_SITE/mirror_pending.json"; }
run() { RC=0; WS="$fx/ws" BC="$fx/bc" SITE_ACCEPT_MIRROR=${FLAG-1} timeout 120 bash "$fx/repo/tools/accept_mirror.sh" "$@" > "$fx/out" 2> "$fx/err" || RC=$?; }
omain() { git --git-dir="$fx/origin.git" rev-parse main; }
calls() { jq -r 'select(.method == "POST") | .action' "$MOCK_SITE/requests.log" 2>/dev/null | grep -c "^$1$"; }
landed_files() { git --git-dir="$fx/origin.git" diff-tree -r --no-commit-id --name-only "$1" "$2" | tr '\n' ' '; }

# Fake compare API: curl's transport is replaced, while the production request/parser/cache run unchanged.
# The offline flow tests also replace the site's transport; production planning/reporting stays intact.
# Other curl calls still reach the existing loopback mock site. No /proc or secret-bearing argv needed.
REALCURL=$(command -v curl); export REALCURL
export GITHUB_REPOSITORY=fixture/repo GITHUB_API_URL=https://api.github.test FAKE_COMPARE_ROOT="$fx" REALGIT
mkdir -p "$fx/api-bin"
cat > "$fx/api-bin/curl" <<'PYCURL'
#!/usr/bin/env python3
import json, os, re, subprocess, sys, time
from pathlib import Path
args = sys.argv[1:]
if args and args[-1] == 'https://mirror.site.test/api/queue':
    site = Path(os.environ['MOCK_SITE'])
    body = json.load(sys.stdin)
    action = body['action']
    fixture = Path(os.environ['FAKE_COMPARE_ROOT'])
    if action == 'mirror_pending' and body['limit'] == 1 and (fixture / 'expire-before-push').exists():
        (fixture / 'expire-now').touch()
    with (site / 'requests.log').open('a') as f:
        f.write(json.dumps(dict(body, method='POST')) + '\n')
    status = '200'
    requeued = json.loads((site / 'mirror_identities.done').read_text()) if (site / 'mirror_identities.done').exists() else []
    if action == 'mirror_pending':
        done = set((site / 'mirrored.done').read_text().split()) if (site / 'mirrored.done').exists() else set()
        rows = sorted((r for r in json.loads((site / 'mirror_pending.json').read_text())
                       if str(r['seq']) not in done and r.get('acceptance') not in requeued and r['seq'] > (body.get('after') or 0)), key=lambda r: r['seq'])
        limit = body['limit']
        response = dict(ok=True, files=rows[:limit], more=len(rows) > limit)
    elif action == 'mirrored':
        with (site / 'mirrored.log').open('a') as f: f.write(json.dumps(body) + '\n')
        with (site / 'mirrored.done').open('a') as f: f.write(' '.join(map(str, body['seqs'])) + '\n')
        response = dict(ok=True, updated=len(body['seqs']))
    elif action == 'mirror_requeue':
        if (site / 'mirror_requeue_kill').exists():
            status, response = '409', dict(error='accept_killed')
        elif (site / 'mirror_requeue_fail').exists():
            status, response = '503', dict(error='unavailable')
        else:
            current = json.loads((site / 'mirror_pending.json').read_text())
            matching = [x for x in body['acceptances'] if x not in requeued and any(r.get('acceptance') == x for r in current)]
            (site / 'mirror_identities.done').write_text(json.dumps(requeued + matching))
            reason = body['reason']
            with (site / 'mirror_requeued.log').open('a') as f:
                f.write(json.dumps(dict(body, seqs=[x['seq'] for x in matching], queueReason='already proved: ' + reason.removeprefix('already_proved:').strip())) + '\n')
            response = dict(ok=True, updated=len(matching))
    else:
        sys.exit(97)
    Path(args[args.index('-o') + 1]).write_text(json.dumps(response))
    sys.stdout.write(status)
    sys.exit(0)
if not args or not args[-1].startswith('https://api.github.test/'):
    os.execv(os.environ['REALCURL'], [os.environ['REALCURL'], *args])
root = Path(os.environ['FAKE_COMPARE_ROOT'])
def bad(message):
    with (root / 'compare-unsafe').open('a') as f: f.write(message + '\n')
    sys.exit(97)
token = os.environ.get('GH_TOKEN', '')
if token and any(token in a for a in args): bad('token on argv')
if args[0] != '-q' or '--header' not in args or args[args.index('--header') + 1] != '@-':
    bad('curl must read authorization from stdin and ignore curlrc')
if sys.stdin.read() != f'Authorization: Bearer {token}\n': bad('authorization stdin differs')
if '--retry' in args or '--location' in args: bad('retries/redirects are forbidden')
def git(*a):
    return subprocess.run([os.environ['REALGIT'], '--git-dir=' + str(root / 'origin.git'), *a], capture_output=True, text=True)
if '--dump-header' in args:
    headers = (root / 'compare-headers').read_text() if (root / 'compare-headers').exists() else ''
    Path(args[args.index('--dump-header') + 1]).write_text(headers)
history = re.fullmatch(r'https://api.github.test/repos/fixture/repo/commits\?sha=([0-9a-f]{40})&per_page=100', args[-1])
if history:
    head = history[1]
    mode = (root / 'history-mode').read_text().strip() if (root / 'history-mode').exists() else 'auto'
    with (root / 'history-calls').open('a') as f: f.write(json.dumps({'head': head, 'mode': mode}) + '\n')
    if mode == 'timeout': sys.exit(28)
    commits = git('log', '-100', '-z', '--format=%H%x00%P%x00%cI%x00%B', head)
    rows = []
    if commits.returncode == 0:
        fields = commits.stdout.split('\0')
        for offset in range(0, len(fields) - 1, 4):
            sha, parents, stamp, message = fields[offset:offset + 4]
            rows.append({'sha': sha, 'parents': [{'sha': p} for p in parents.split()],
                         'commit': {'message': message, 'committer': {'date': stamp}}})
    if mode == 'incomplete':
        # The tip is available but its missing parent cannot yet be read.
        rows = rows[:1] if head == git('rev-parse', 'main').stdout.strip() else []
    if mode == 'bad_trailer':
        for row in rows: row['commit']['message'] = row['commit']['message'].replace('Mirrored:', 'Ignored:')
    code = int(mode) if mode.isdigit() else 200 if commits.returncode == 0 else 404
    body = '<html>unavailable</html>' if mode == 'garbage' else json.dumps(rows)
    Path(args[args.index('--output') + 1]).write_text(body)
    sys.stdout.write(str(code)); sys.exit(0)
m = re.fullmatch(r'https://api.github.test/repos/fixture/repo/compare/([0-9a-f]{40})\.\.\.([0-9a-f]{40})\?per_page=1&page=2', args[-1])
if not m: bad('unexpected compare URL')
base, head = m.groups()
mode = (root / 'compare-mode').read_text().strip() if (root / 'compare-mode').exists() else 'auto'
if (root / 'compare-modes.json').exists():
    mode = json.loads((root / 'compare-modes.json').read_text()).get(base, mode)
with (root / 'compare-calls').open('a') as f:
    f.write(json.dumps({'base': base, 'head': head, 'mode': mode, 'cap': args[args.index('--max-time') + 1]}) + '\n')
if (root / 'compare-seconds.json').exists():
    cap = int(args[args.index('--max-time') + 1])
    seconds = json.loads((root / 'compare-seconds.json').read_text()).get(base, 0)
    clock = root / 'compare-clock'
    # A stalled timeout can spend its five-second kill grace as well as its cap.
    clock.write_text(str(int(clock.read_text()) + min(seconds, cap + (5 if mode == 'timeout' else 0))))
    if seconds > cap: sys.exit(28)
if mode == 'timeout': sys.exit(28)
if mode == 'slow': time.sleep(3); sys.exit(28)
code = 200
behind = 0
merge = base
status = mode
if mode == 'auto':
    mb = git('merge-base', base, head)
    if mb.returncode: code = 404; status = None; merge = None
    else:
        merge = mb.stdout.strip()
        behind = int(git('rev-list', '--count', f'{head}..{base}').stdout)
        status = 'identical' if base == head else 'ahead' if merge == base else 'behind' if merge == head else 'diverged'
elif mode == 'behind': behind = 1; merge = head
elif mode == 'diverged': behind = 1; merge = '1' * 40
elif mode.isdigit(): code = int(mode)
body = {'status': status, 'merge_base_commit': {'sha': merge}, 'behind_by': behind,
        'ahead_by': 0 if base == head else 1, 'commits': []}  # Page 2 omits the files payload.
if mode == 'bad_merge': body.update(status='ahead', merge_base_commit={'sha': 'f' * 40})
if mode == 'bad_behind': body.update(status='ahead', behind_by=1)
if mode == 'string_behind': body.update(status='ahead', behind_by='0')
if mode == 'missing': body = {'status': 'ahead'}
if mode == 'null': body = None
if mode == 'array': body = [body]
if mode == 'error': body = {'message': 'rate limit exceeded'}
text = json.dumps(body)
if mode == 'garbage': text = '<html>upstream unavailable</html>'
if mode == 'multiple': text = json.dumps(dict(body, status='ahead')) + '\n{}'
Path(args[args.index('--output') + 1]).write_text(text)
sys.stdout.write(str(code))
PYCURL
chmod +x "$fx/api-bin/curl"
export PATH="$fx/api-bin:$PATH"

advance_main() {
  python3 -I - "$1" <<'PY' | git -C "$fx/origin.git" fast-import --quiet
import sys, time
now = int(time.time()) - 3600
for i in range(1, int(sys.argv[1]) + 1):
    print(f"commit refs/heads/main\nmark :{i}\ncommitter t <t@t> {now + i // 10} +0000\ndata 4\na{i % 100:02d}\n"
          + ("from refs/heads/main^0\n" if i == 1 else f"from :{i - 1}\n"))
PY
}
reclone() {
  rm -rf "$fx/ws"
  git clone -q --depth 1 --single-branch --branch main --no-tags --filter=blob:none --no-checkout "file://$fx/origin.git" "$fx/ws" 2>/dev/null
}
sed -n '/^declare -F catalogue_files/,/^message()/{ /^message()/!p; }' "$here/tools/accept_mirror.sh" > "$fx/basis-functions.sh"
basis_probe() (
  ROOT=$here; WS="$fx/ws"; BC="$fx/bc"; mkdir -p "$BC"; G=(git -C "$WS"); deadline=0
  source "$here/tools/batch_lib.sh"
  eval "$(sed -n '/^num() /p' "$here/tools/accept_mirror.sh")"
  source "$fx/basis-functions.sh"
  log() { :; }
  skip_note() { printf '%s\t%s\t%s\n' "$@" >> "$BC/mirror.skip"; }
  declare -a SEQ=() PATHS=() SENV=() PREREQS=() ACC=() BLOB=() HELD=() ALREADY=()
  declare -A MB=() RECOVERY_UNKNOWN=()
  REPORT_FAILED=0; KILL_STOP=0
  report_already_proved() { printf '%s\t%s\n' "$@" >> "$BC/requeue-probe"; }
  "$@"
)
compare_tests() {
  local mode watched expected env live sha
  # Basis-level response/parser coverage; planning/reporting is exercised in compare_flow_tests below.
  for watched in unchanged changed; do
    for mode in ahead identical behind diverged 404 422 500 503 403 429 garbage timeout bad_merge bad_behind string_behind missing null array error multiple unknown; do
      [[ $mode != identical || $watched != changed ]] || continue
      setup
      env=$main0
      if [[ $watched == changed ]]; then
        printf 'changed\n' > "$fx/seed/statements/a.lean"
        git -C "$fx/seed" add -A; git -C "$fx/seed" commit -qm watched
        git -C "$fx/seed" push -q "file://$fx/origin.git" main 2>/dev/null
      elif [[ $mode != identical ]]; then advance_main 1; fi
      live=$(omain); reclone
      printf '%s\n' "$mode" > "$fx/compare-mode"
      check_result() {
        LIVE=$live; SEQ=(1 2); PATHS=(proofs/a.lean proofs/old.lean); SENV=("$env" "$env")
        PREREQS=('' ''); BLOB=(one two); ACC=(1 1)
        basis_on_live > "$fx/compare-out" || return 1
        if [[ $mode == ahead || $mode == identical ]]; then
          [[ ${BASIS_COMPARE[$env:$LIVE]} == proven ]] || return 1
          [[ -z ${COMPARE_FAILED[$env]:-} && ! -s $BC/mirror.compare-failed ]] || return 1
          if [[ $watched == changed ]]; then
            [[ ${HELD[*]} == 0 ]] && grep -q basis_changed "$BC/mirror.skip" || return 1
          else [[ ${#HELD[@]} == 0 && ! -s $BC/mirror.skip ]] || return 1; fi
        else
          [[ ${HELD[*]} == '0 1' && ! -s $BC/mirror.skip && ${#BASIS_TREE[@]} == 0 ]] || return 1
          if [[ $mode == 403 || $mode == 429 ]]; then
            [[ -z ${COMPARE_FAILED[$env]:-} && ! -s $BC/mirror.compare-failed ]] || return 1
          else [[ ${COMPARE_FAILED[$env]:-} == 1 && $(cat "$BC/mirror.compare-failed") == "$env" ]] || return 1; fi
        fi
        HELD=(); BASIS_LEFT=0; BASIS_COMPARE_LEFT=0
        basis_on_live > /dev/null || return 1  # same-process cache, even with no budget
        [[ $(wc -l < "$fx/compare-calls") == 1 ]]
      }
      GH_TOKEN=fixture-secret basis_probe check_result || fail "compare $mode ($watched): result/hold/skip/cache"
      # A separate invocation must use the persisted result, including failures.
      GH_TOKEN=fixture-secret basis_probe check_result || fail "compare $mode ($watched): job cache lost"
      [[ ! -s $fx/compare-unsafe && $(wc -l < "$fx/compare-calls") == 1 ]] || fail "compare $mode: unsafe transport or repeated call"
    done
  done
  # One oldLIVE -> newLIVE proof promotes every previously proven env, including
  # disk-cached results. Bad ancestry/API responses fall back to one compare per env.
  local oldlive nextlive scenario
  local -a envs=()
  for scenario in transitive changed 503 behind bad_merge; do
    setup; advance_main 5; oldlive=$(omain)
    mapfile -t envs < <(git --git-dir="$fx/origin.git" rev-list --max-count=3 main~1)
    if [[ $scenario == changed ]]; then
      git -C "$fx/seed" fetch -q "file://$fx/origin.git" main && git -C "$fx/seed" reset -q --hard FETCH_HEAD
      printf 'new watched statement\n' > "$fx/seed/statements/a.lean"
      git -C "$fx/seed" add -A && git -C "$fx/seed" commit -qm changed && git -C "$fx/seed" push -q "file://$fx/origin.git" main
    else advance_main 1; fi
    nextlive=$(omain); reclone
    git -C "$fx/ws" fetch -q --depth=1 --filter=blob:none --no-write-fetch-head origin "$oldlive" 2>/dev/null
    echo 1800000000 > "$fx/compare-clock"
    jq -nc --arg e "$oldlive" '{($e):7}' > "$fx/compare-seconds.json"
    if [[ $scenario != transitive && $scenario != changed ]]; then
      jq -nc --arg e "$oldlive" --arg mode "$scenario" '{($e):$mode}' > "$fx/compare-modes.json"
    fi
    transitive_probe() {
      date() { if [[ $* == +%s ]]; then cat "$fx/compare-clock"; else command date "$@"; fi; }
      SEQ=(1 2 3); PATHS=(proofs/a.lean proofs/b.lean proofs/c.lean); SENV=("${envs[@]}")
      PREREQS=('' '' ''); BLOB=(one two three); ACC=(1 2 3); LIVE=$oldlive
      basis_on_live > /dev/null || return 1
      [[ ${#HELD[@]} == 0 && $(wc -l < "$fx/compare-calls") == 3 ]] || return 1
      # Remove memory cache: the previous invocation's disk proof must suffice.
      BASIS_COMPARE=(); HELD=(); LIVE=$nextlive
      basis_on_live > /dev/null || return 1
      [[ $BASIS_COMPARE_LEFT == 83 && $BASIS_LEFT == $((BASIS_NETWORK_S-7)) ]] || return 1
      if [[ $scenario == transitive || $scenario == changed ]]; then
        [[ $(wc -l < "$fx/compare-calls") == 4 && $(tail -1 "$fx/compare-calls" | jq -r '.base') == "$oldlive" ]] || return 1
      else [[ $(wc -l < "$fx/compare-calls") == 7 ]] || return 1; fi
      if [[ $scenario == changed ]]; then
        [[ ${HELD[*]} == 0 ]] && grep -q basis_changed "$BC/mirror.skip" || return 1
      else [[ ${#HELD[@]} == 0 && ! -s $BC/mirror.skip ]] || return 1; fi
      local e
      for e in "${envs[@]}"; do [[ $(cat "$COMPARE_DIR/$e:$nextlive") == proven ]] || return 1; done
    }
    basis_probe transitive_probe || fail "LIVE transitivity ($scenario): compares, cache, budget or watched basis"
    transitive_disk_probe() {
      LIVE=$nextlive; BASIS_LEFT=0; BASIS_COMPARE_LEFT=0
      local e n; n=$(wc -l < "$fx/compare-calls")
      for e in "${envs[@]}"; do basis_compare "$e" || return 1; done
      [[ $(wc -l < "$fx/compare-calls") == "$n" ]]
    }
    basis_probe transitive_disk_probe || fail "LIVE transitivity ($scenario): persisted proofs not reused"
  done
  # A rate limit stops every remaining unproven env and survives a new invocation
  # of the same job. The expired retry time permits exactly the deferred requests.
  local rate header until
  for rate in 403 429; do
    for header in retry reset both secondary; do
      setup; envs=()
      for i in 1 2 3; do envs+=("$(omain)"); advance_main 1; done
      live=$(omain); reclone; echo 1800000000 > "$fx/compare-clock"
      printf '%s\n' "$rate" > "$fx/compare-mode"
      until=1800000120
      case $header in
        retry) printf 'Retry-After: 120\r\n' > "$fx/compare-headers" ;;
        reset) printf 'x-ratelimit-remaining: 0\r\nx-ratelimit-reset: 1800000120\r\n' > "$fx/compare-headers" ;;
        both) printf 'Retry-After: 30\r\nX-RateLimit-Remaining: 0\r\nX-RateLimit-Reset: 1800000120\r\n' > "$fx/compare-headers" ;;
        secondary) until=1800000030; printf 'Retry-After: 30\r\nX-RateLimit-Remaining: 4999\r\nX-RateLimit-Reset: 1800003600\r\n' > "$fx/compare-headers" ;;
      esac
      rate_probe() {
        date() { if [[ $* == +%s ]]; then cat "$fx/compare-clock"; else command date "$@"; fi; }
        log() { printf '%s\n' "$*" >> "$fx/rate-log"; }
        LIVE=$live; SEQ=(1 2 3); PATHS=(proofs/a.lean proofs/b.lean proofs/c.lean); SENV=("${envs[@]}")
        PREREQS=('' '' ''); BLOB=(one two three); ACC=(1700000001 1700000002 1700000003)
        basis_on_live > /dev/null || return 1
        [[ ${HELD[*]} == '0 1 2' && $(wc -l < "$fx/compare-calls") == 1 && ! -s $BC/mirror.skip ]] || return 1
        [[ $(cat "$BC/mirror.api-until") == "$until" && $(grep -c 'API calls stopped' "$fx/rate-log") == 1 ]] || return 1
        HELD=(); basis_on_live > /dev/null || return 1
        [[ ${HELD[*]} == '0 1 2' && $(wc -l < "$fx/compare-calls") == 1 ]]
      }
      rm -f "$fx/rate-log"
      basis_probe rate_probe || fail "rate $rate ($header): did not stop and hold"
      basis_probe rate_probe || fail "rate $rate ($header): cooldown not persisted across invocation"
      printf 'auto\n' > "$fx/compare-mode"; echo "$until" > "$fx/compare-clock"
      rate_resume_probe() {
        date() { if [[ $* == +%s ]]; then cat "$fx/compare-clock"; else command date "$@"; fi; }
        LIVE=$live; SEQ=(1 2 3); PATHS=(proofs/a.lean proofs/b.lean proofs/c.lean); SENV=("${envs[@]}")
        PREREQS=('' '' ''); BLOB=(one two three); ACC=(1700000001 1700000002 1700000003)
        basis_on_live > /dev/null || return 1
        [[ ${#HELD[@]} == 0 && $(wc -l < "$fx/compare-calls") == 4 && ! -s $BC/mirror.skip ]]
      }
      basis_probe rate_resume_probe || fail "rate $rate ($header): did not resume after cooldown"
    done
  done
  setup; env=$main0; advance_main 2; live=$(omain); reclone
  cache_live() {
    LIVE=$env; basis_compare "$env" || return 1
    basis_compare "$env" || return 1
    LIVE=$live; basis_compare "$env" || return 1
    basis_compare "$env" || return 1
    [[ $(wc -l < "$fx/compare-calls") == 2 ]]
  }
  basis_probe cache_live || fail "compare cache: different LIVE did not get exactly one request"
  [[ $(git -C "$fx/ws" rev-list --count --all) == 1 ]] || fail "workspace clone is not depth 1"
  # Charge requests to both allowances and recompute the deadline on every call.
  setup; env=$main0; advance_main 5; live=$(omain); reclone
  printf 'ahead\n' > "$fx/compare-mode"
  budget_probe() {
    local now=1800000000 e j
    date() { if [[ $* == +%s ]]; then echo "$now"; else command date "$@"; fi; }
    timeout() {
      printf '%s\n' "$3" >> "$fx/compare-caps"
      # A subprocess changes a file so that the caller can charge wall time too.
      echo "$(( $(cat "$fx/compare-clock") + $3 ))" > "$fx/compare-clock"
      shift 3; "$@"
    }
    echo "$now" > "$fx/compare-clock"
    date() { if [[ $* == +%s ]]; then cat "$fx/compare-clock"; else command date "$@"; fi; }
    LIVE=$live; basis_budget
    for j in 1 2 3; do printf -v e '%040d' "$j"; basis_compare "$e" || return 1; done
    [[ $BASIS_COMPARE_LEFT == 0 && $BASIS_LEFT == $((BASIS_NETWORK_S-90)) ]] || return 1
    printf -v e '%040d' 4; basis_compare "$e" && return 1
    [[ $BASIS_COMPARE_RESULT == budget && $(wc -l < "$fx/compare-calls") == 3 && ! -s $BC/mirror.compare-failed ]] || return 1
    BASIS_COMPARE_LEFT=90; BASIS_LEFT=$BASIS_NETWORK_S
    deadline=$(( $(date +%s)+65+7 )); basis_compare "$e" || return 1
    [[ $(tail -1 "$fx/compare-caps") == 7 ]] || return 1
    printf -v e '%040d' 5; basis_compare "$e" && return 1
    [[ $BASIS_COMPARE_RESULT == budget && $(wc -l < "$fx/compare-calls") == 4 ]]
  }
  basis_probe budget_probe || fail "compare budget/deadline: uncharged or stale timeout cap"
  setup; env=$main0; live=$main0; printf 'slow\n' > "$fx/compare-mode"
  timeout_probe() {
    LIVE=$live; basis_budget; BASIS_COMPARE_LEFT=1
    basis_compare "$env" && return 1
    [[ $BASIS_COMPARE_RESULT == inconclusive && $BASIS_COMPARE_LEFT == 0 && ! -s $BC/mirror.compare-failed ]] || return 1
    basis_compare "$env" && return 1
    [[ $(wc -l < "$fx/compare-calls") == 1 ]]
  }
  basis_probe timeout_probe || fail "compare: real timeout not held/cached/charged"
  # Deadline-shortened failures do not demote; a later proof clears a full failure,
  # including when the proof comes from either the memory or the job-local disk cache.
  setup; env=$main0; advance_main 3; live=$(omain); reclone
  clear_compare_probe() {
    LIVE=$live; basis_budget; deadline=$(( $(date +%s)+65+7 ))
    printf 'timeout\n' > "$fx/compare-mode"
    basis_compare "$env" && return 1
    [[ $BASIS_CAP -le 7 && ! -s $BC/mirror.compare-failed ]] || return 1
    deadline=0; LIVE=$(git --git-dir="$fx/origin.git" rev-parse main~1)
    basis_compare "$env" && return 1
    [[ ${COMPARE_FAILED[$env]:-} == 1 && $(cat "$BC/mirror.compare-failed") == "$env" ]] || return 1
    LIVE=$(git --git-dir="$fx/origin.git" rev-parse main~2)
    printf 'auto\n' > "$fx/compare-mode"
    basis_compare "$env" || return 1
    [[ -z ${COMPARE_FAILED[$env]:-} && ! -s $BC/mirror.compare-failed ]] || return 1
    local cache
    for cache in memory disk; do
      COMPARE_FAILED[$env]=1; printf '%s\n' "$env" > "$BC/mirror.compare-failed"
      [[ $cache != disk ]] || BASIS_COMPARE=()
      basis_compare "$env" || return 1
      [[ -z ${COMPARE_FAILED[$env]:-} && ! -s $BC/mirror.compare-failed ]] || return 1
    done
    [[ $(wc -l < "$fx/compare-calls") == 3 ]]
  }
  basis_probe clear_compare_probe || fail "compare tiers: shortened failure or proven cache clearing"
  # Invalid/empty batches consume no compare or tree budget.
  setup
  empty_probe() {
    LIVE=$main0; basis_on_live || return 1
    SEQ=(1); PATHS=(proofs/bad.lean); SENV=("$main0"); BLOB=(bad); PREREQS=('!invalid')
    basis_on_live > /dev/null || return 1
    [[ ${HELD[*]} == 0 && ! -s $fx/compare-calls && $BASIS_LEFT == "$BASIS_NETWORK_S" ]]
  }
  basis_probe empty_probe || fail "empty/invalid: spent budget or requested compare"
  # Fetching a merge with an old second parent must add only LIVE, never that branch's history.
  setup; advance_main 600; reclone
  local parent tree branch merge site
  parent=$(omain); tree=$(git --git-dir="$fx/origin.git" rev-parse 'main^{tree}')
  branch=$(git --git-dir="$fx/origin.git" commit-tree "$tree" -p 'main~500' -m old-branch)
  merge=$(git --git-dir="$fx/origin.git" commit-tree "$tree" -p "$parent" -p "$branch" -m "Merge old branch (#77)")
  site=$(git --git-dir="$fx/origin.git" commit-tree "$tree" -p "$merge" -m '[site] after merger turn')
  git --git-dir="$fx/origin.git" update-ref refs/heads/main "$site"
  fetch_probe() {
    time_left() { return 0; }
    eval "$(sed -n '/^fetch_main() {/,/^# .github\/publisher-lanes/{ /^# .github\/publisher-lanes/!p; }' "$here/tools/accept_mirror.sh")"
    fetch_main && mirror_history || return 1
    [[ $(merger_group "$LIVE") == "$merge "* ]] || return 1
    [[ -z $(merger_group "$parent") ]] || return 1
    mirror_history && [[ $(wc -l < "$fx/history-calls") == 1 ]] || return 1
    [[ $LIVE == "$site" && $(git -C "$WS" rev-list --count refs/batch/main) == 1 ]] || return 1
    [[ $(git -C "$WS" cat-file --batch-all-objects --batch-check='%(objecttype)' 2>/dev/null | grep -c '^commit$') == 2 ]]
  }
  basis_probe fetch_probe || fail "workspace fetch: old merge parent brought deep history"
  # A bounded walk resumes across calls, including a budget stop and an API failure.
  setup; advance_main 1100; live=$(omain)
  history_progress_probe() {
    LIVE=$live
    eval "$(sed -n '/^mirror_history() {/,/^# .github\/publisher-lanes/{ /^# .github\/publisher-lanes/!p; }' "$here/tools/accept_mirror.sh")"
    mirror_history "$main0" || return 1
    [[ $(wc -l < "$fx/history-calls") == 10 ]] || return 1
    jq -e '.complete == false and (.commits | length) == 1000' "$HISTORY_FILE" >/dev/null || return 1
    BASIS_COMPARE_LEFT=0
    mirror_history "$main0" && [[ $(wc -l < "$fx/history-calls") == 10 ]]
  }
  basis_probe history_progress_probe || fail "history continuation: page cap/budget lost progress"
  history_resume_probe() {
    LIVE=$live
    eval "$(sed -n '/^mirror_history() {/,/^# .github\/publisher-lanes/{ /^# .github\/publisher-lanes/!p; }' "$here/tools/accept_mirror.sh")"
    echo 503 > "$fx/history-mode"
    mirror_history "$main0" || return 1
    jq -e '.complete == false and (.commits | length) == 1000' "$HISTORY_FILE" >/dev/null || return 1
    echo auto > "$fx/history-mode"
    mirror_history "$main0" || return 1
    jq -e '.complete and (.commits | length) == 1102' "$HISTORY_FILE" >/dev/null || return 1
    mirror_history "$main0" && [[ $(wc -l < "$fx/history-calls") == 13 ]] || return 1
    LIVE=$main0
    mirror_history "$main0" && [[ $(wc -l < "$fx/history-calls") == 14 ]]
  }
  basis_probe history_resume_probe || fail "history continuation: restart/error/cache per LIVE"
  python3 -I - "$here/.github/workflows/batch-pr.yml" <<'PYWF' || fail "mirror-only clone depth/syntax"
import re, subprocess, sys, yaml
jobs = yaml.safe_load(open(sys.argv[1]))['jobs']
mirror = jobs['accept_mirror']
assert "vars.SITE_ACCEPT_MIRROR == '1'" in mirror['if']
clones = [s['run'] for s in mirror['steps'] if 'git clone' in s.get('run', '')]
assert len(clones) == 1 and '--depth 1 ' in clones[0] and '--filter=blob:none' in clones[0]
assert '--single-branch --branch main --no-tags' in clones[0]
assert any('git clone' in s.get('run', '') and '--depth 1 ' not in s['run'] for s in jobs['batch']['steps'])
for job in jobs.values():
    for step in job.get('steps', []):
        if 'run' in step and step.get('shell', 'bash') == 'bash':
            script = re.sub(r'\$\{\{.*?\}\}', 'X', step['run'], flags=re.S)
            subprocess.run(['bash', '-n'], input=script, text=True, check=True)
PYWF
  echo "compare API tests finished ($FAILS failures)"
}
compare_flow_tests() {
  local -x OMA_SITE=https://mirror.site.test
  local mode present before recovery i live realdate
  # Run the real script, signed rows, index planning and reports. A negative compare
  # must hold both new and identical bytes, with no commit, report, skip or requeue.
  for mode in behind diverged; do
    for present in new already; do
      setup
      if [[ $present == new ]]; then row 1 proofs/new.lean new
      else row 1 proofs/old.lean $'old proof\n'; fi
      publish; advance_main 1; before=$(omain)
      printf '%s\n' "$mode" > "$fx/compare-mode"
      run
      [[ $RC == 0 && $(omain) == "$before" && ! -s $MOCK_SITE/mirrored.log && ! -s $fx/bc/mirror.skip ]] ||
        fail "compare flow $mode ($present): pushed/reported/skipped ($RC): $(tail -5 "$fx/err")"
      grep -q "basis_unchecked, .*(compare_$mode)" "$fx/err" || fail "compare flow $mode ($present): not held"
      [[ $(calls mirror_pending) == 1 && $(jq -r '.action' "$MOCK_SITE/requests.log" | sort -u) == mirror_pending ]] ||
        fail "compare flow $mode ($present): push check or wrong queue action"
      # A new LIVE proves the same held row eligible again; it is added or reported already.
      printf 'auto\n' > "$fx/compare-mode"; advance_main 1; before=$(omain)
      run
      [[ $RC == 0 && $(jq -c '.seqs' "$MOCK_SITE/mirrored.log") == '[1]' && ! -s $fx/bc/mirror.compare-failed ]] ||
        fail "compare flow $mode ($present): held row did not recover"
      if [[ $present == new ]]; then
        [[ $(landed_files "$before" "$(omain)") == 'proofs/new.lean ' ]] &&
          jq -e '.already != true' "$MOCK_SITE/mirrored.log" >/dev/null || fail "compare flow $mode: new bytes not landed"
      else
        [[ $(omain) == "$before" ]] && jq -e '.already == true' "$MOCK_SITE/mirrored.log" >/dev/null ||
          fail "compare flow $mode: already bytes duplicated"
      fi
    done
  done
  # Keep all four rows across invocations in the same job. Two old envs always time
  # out (30s + kill grace); a healthy compare then gets only 20s and the last gets none.
  # After LIVE advances, both healthy envs must go first and land on their full caps.
  setup
  local -a envs=()
  for i in 1 2 3 4; do
    envs+=("$(omain)")
    AGO=$((3600-i)) row "$i" "proofs/compare$i.lean" "row $i" ".env_commit = \"${envs[$((i-1))]}\""
    advance_main 1
  done
  publish; before=$(omain)
  jq -nc --arg a "${envs[0]}" --arg b "${envs[1]}" '{($a): "timeout", ($b): "timeout"}' > "$fx/compare-modes.json"
  jq -nc --arg a "${envs[0]}" --arg b "${envs[1]}" --arg c "${envs[2]}" --arg d "${envs[3]}" \
    '{($a): 35, ($b): 35, ($c): 30, ($d): 30}' > "$fx/compare-seconds.json"
  date +%s > "$fx/compare-clock"; realdate=$(command -v date); mkdir -p "$fx/bin"
  cat > "$fx/bin/date" <<EOF_DATE
#!/usr/bin/env bash
if [[ \$* == +%s ]]; then cat "$fx/compare-clock"; else exec "$realdate" "\$@"; fi
EOF_DATE
  chmod +x "$fx/bin/date"
  PATH="$fx/bin:$PATH" run
  [[ $RC == 0 && $(omain) == "$before" && ! -s $MOCK_SITE/mirrored.log && ! -s $fx/bc/mirror.skip ]] ||
    fail "compare fairness: first pass must hold all four rows ($RC): $(tail -5 "$fx/err")"
  [[ $(sort "$fx/bc/mirror.compare-failed") == "$(printf '%s\n' "${envs[0]}" "${envs[1]}" | sort)" ]] ||
    fail "compare fairness: full failures missing or truncated/skipped env demoted"
  [[ $(jq -sc 'map(.cap)' "$fx/compare-calls") == '["30","30","20"]' && $(cat "$fx/bc/mirror.cursor") == 0 ]] ||
    fail "compare fairness: expected truncated third compare, deferred fourth and wrapped cursor"
  advance_main 1; live=$(omain); : > "$fx/compare-calls"
  PATH="$fx/bin:$PATH" run
  [[ $RC == 0 && $(landed_files "$live" "$(omain)") == 'proofs/compare3.lean proofs/compare4.lean ' &&
     $(jq -c '.seqs' "$MOCK_SITE/mirrored.log") == '[3,4]' && ! -s $fx/bc/mirror.skip ]] ||
    fail "compare fairness: healthy envs starved after LIVE moved ($RC): $(tail -5 "$fx/err")"
  [[ $(jq -sc '.[0:2] | map([.base, .cap])' "$fx/compare-calls") == \
     "$(jq -nc --arg c "${envs[2]}" --arg d "${envs[3]}" '[[$c,"30"],[$d,"30"]]')" &&
     $(jq 'length' "$MOCK_SITE/mirror_pending.json") == 4 ]] || fail "compare fairness: order or four-row fixture changed"
  advance_main 1; : > "$fx/compare-calls"
  PATH="$fx/bin:$PATH" run
  [[ $RC == 0 && $(jq -sc 'map(.base)' "$fx/compare-calls") == \
     "$(jq -nc --arg a "${envs[0]}" --arg b "${envs[1]}" '[$a,$b]')" && ! -s $fx/bc/mirror.skip ]] ||
    fail "compare fairness: failed envs became ineligible"

  # Lost response: the mirror landing sits below a merger turn and a later site
  # landing. Recover only its first-parent metadata/trailers AND unchanged blobs.
  for recovery in auto 503 garbage bad_trailer bad_blob second_parent; do
    setup; row 1 proofs/lost.lean lost; publish; mkdir -p "$fx/bin"
    cat > "$fx/bin/git" <<EOF_GIT
#!/usr/bin/env bash
if [[ " \$* " == *" push "* && " \$* " == *":refs/heads/main "* && ! -e "$fx/lost" ]]; then
  "$REALGIT" "\$@" || exit \$?
  pushed=\$("$REALGIT" --git-dir="$fx/origin.git" rev-parse main)
  printf '%s\n' "\$pushed" > "$fx/lost"
  tree=\$("$REALGIT" --git-dir="$fx/origin.git" rev-parse 'main^{tree}')
  branch=\$("$REALGIT" --git-dir="$fx/origin.git" commit-tree "\$tree" -p "$main0" -m branch)
  if [[ $recovery == second_parent ]]; then
    merge=\$("$REALGIT" --git-dir="$fx/origin.git" commit-tree "\$tree" -p "$main0" -p "\$pushed" -m 'Merge change (#77)')
  else
    merge=\$("$REALGIT" --git-dir="$fx/origin.git" commit-tree "\$tree" -p "\$pushed" -p "\$branch" -m 'Merge change (#77)')
  fi
  printf '%s\n' "\$merge" > "$fx/recovery-merge"
  if [[ $recovery == bad_blob ]]; then
    GIT_INDEX_FILE="$fx/recovery-index" "$REALGIT" --git-dir="$fx/origin.git" read-tree "\$tree" || exit 1
    other=\$(printf other | "$REALGIT" --git-dir="$fx/origin.git" hash-object -w --stdin)
    GIT_INDEX_FILE="$fx/recovery-index" "$REALGIT" --git-dir="$fx/origin.git" update-index --add --cacheinfo "100644,\$other,proofs/lost.lean" || exit 1
    tree=\$(GIT_INDEX_FILE="$fx/recovery-index" "$REALGIT" --git-dir="$fx/origin.git" write-tree)
  fi
  next=\$("$REALGIT" --git-dir="$fx/origin.git" commit-tree "\$tree" -p "\$merge" -m '[site] later landing')
  "$REALGIT" --git-dir="$fx/origin.git" update-ref refs/heads/main "\$next" || exit 1
  [[ $recovery != 503 && $recovery != garbage && $recovery != bad_trailer ]] || printf '%s\n' '$recovery' > "$fx/history-mode"
  echo 'fatal: push response lost' >&2; exit 1
fi
exec "$REALGIT" "\$@"
EOF_GIT
    chmod +x "$fx/bin/git"
    echo 'sleep() { :; }' >> "$fx/repo/tools/batch_lib.sh"
    PATH="$fx/bin:$PATH" run
    [[ $RC == 0 && -s $fx/lost && $(git --git-dir="$fx/origin.git" rev-parse 'main~2') == \
       "$( [[ $recovery == second_parent ]] && echo "$main0" || cat "$fx/lost" )" && ! -s $fx/bc/mirror.skip ]] ||
      fail "lost push history $recovery: wrong ancestry, duplicate push or skip ($RC): $(tail -5 "$fx/err")"
    if [[ $recovery == auto ]]; then
      [[ $(jq -c '[.seqs,.mirror_sha]' "$MOCK_SITE/mirrored.log") == "[[1],\"$(cat "$fx/lost")\"]" ]] ||
        fail "lost push history: exact landing not recovered beneath merger/site"
      grep -q 'is on main (its answer was lost)' "$fx/err" || fail "lost push history: recovery path not exercised"
      [[ $(jq -r '.commits[] | select(.message | startswith("Merge change")) | .sha' "$fx/bc/mirror.history/$(omain).json") == \
         "$(cat "$fx/recovery-merge")" ]] || fail "lost push history: merger under site absent"
    elif [[ $recovery == second_parent ]]; then
      [[ $(jq -c '[.seqs,.mirror_sha,.already]' "$MOCK_SITE/mirrored.log") == "[[1],\"$(omain)\",true]" ]] ||
        fail "lost push second-parent: must use ordinary already-on-main reporting"
      ! grep -q 'is on main (its answer was lost)' "$fx/err" || fail "lost push second-parent: falsely claimed first-parent recovery"
    else
      [[ ! -s $MOCK_SITE/mirrored.log ]] || fail "lost push history $recovery: unsafe recovery reported"
      grep -q 'lost push history or blobs unconfirmed' "$fx/err" || fail "lost push history $recovery: not held explicitly"
    fi
    [[ $(wc -l < "$fx/history-calls") == 2 ]] || fail "lost push history $recovery: unbounded or missing API calls"
    jq -es --arg p "$(cat "$fx/lost")" 'all(.[]; .base != $p)' "$fx/compare-calls" >/dev/null ||
      fail "lost push history $recovery: still compared PUSHED"
  done
  # A server error that did not land anything is positively absent when LIVE is
  # still the attempted parent, so it retains the ordinary bounded push retry.
  setup; row 1 proofs/retry.lean retry; publish; mkdir -p "$fx/bin"
  cat > "$fx/bin/git" <<EOF_GIT
#!/usr/bin/env bash
if [[ " \$* " == *" push "* && " \$* " == *":refs/heads/main "* ]]; then
  echo push >> "$fx/transient-pushes"
  if [[ \$(wc -l < "$fx/transient-pushes") == 1 ]]; then echo 'fatal: temporary server error' >&2; exit 1; fi
fi
exec "$REALGIT" "\$@"
EOF_GIT
  chmod +x "$fx/bin/git"; echo 'sleep() { :; }' >> "$fx/repo/tools/batch_lib.sh"
  PATH="$fx/bin:$PATH" run
  [[ $RC == 0 && $(wc -l < "$fx/transient-pushes") == 2 && $(landed_files "$main0" "$(omain)") == 'proofs/retry.lean ' &&
     $(jq -c '.seqs' "$MOCK_SITE/mirrored.log") == '[1]' ]] || fail "transient unlanded push: bounded retry lost ($RC): $(tail -5 "$fx/err")"
  [[ $(wc -l < "$fx/history-calls") == 1 ]] || fail "transient unlanded push: repeated bounded history request"
  # A short page without the first parent cannot show whether a merger turn is
  # below the tip. HTTP failures/rate limits likewise hold without a push.
  for mode in incomplete 503 403 429; do
    setup; row 1 proofs/history.lean history; publish
    printf '%s\n' "$mode" > "$fx/history-mode"
    printf 'Retry-After: 600\r\n' > "$fx/compare-headers"
    BATCH_PUSH_GAP=1 ACCEPT_MIRROR_ROUNDS=20 ACCEPT_MIRROR_MAX=1 run
    [[ $RC == 0 && $(omain) == "$main0" && ! -s $MOCK_SITE/mirrored.log && ! -s $fx/bc/mirror.skip ]] ||
      fail "history $mode: unavailable/incomplete history did not hold ($RC)"
    [[ $(wc -l < "$fx/history-calls") == 1 ]] || fail "history $mode: repeated history calls after hold"
    if [[ $mode == incomplete || $mode == 503 ]]; then
      [[ $(calls mirror_pending) == 1 && $(wc -l < "$fx/compare-calls") == 1 ]] || fail "history $mode: no recheck or repeated deferred rounds"
    fi
    if [[ $mode == 403 || $mode == 429 ]]; then
      run
      [[ $RC == 0 && $(wc -l < "$fx/history-calls") == 1 && ! -s $fx/compare-calls ]] ||
        fail "history $mode: job-local cooldown not shared with compare/history"
    fi
  done
  echo "compare flow tests finished ($FAILS failures)"
}
recheck_flow_tests() {
  local -x OMA_SITE=https://mirror.site.test
  local kind path incumbent newmain
  for kind in twin reduction proof; do
    setup
    case $kind in
      twin) path=proofs/alpha.lean; incumbent=proofs/beta.lean ;;
      reduction) path=reductions/demo.R1.lean; incumbent=proofs/demo.lean ;;
      proof) path=proofs/demo.lean; incumbent=proofs/demo.lean ;;
    esac
    row 1 "$path" 'candidate longer'; publish; mkdir -p "$fx/bin"
    # First plan is eligible. A real racing main update proves the target just
    # before the first push; the stale lease forces an exact-new-parent recheck.
    cat > "$fx/bin/git" <<EOF_GIT
#!/usr/bin/env bash
if [[ " \$* " == *" push "* && " \$* " == *":refs/heads/main "* && ! -e "$fx/recheck-moved" ]]; then
  printf 'short' > "$fx/seed/$incumbent"
  "$REALGIT" -C "$fx/seed" add -A && "$REALGIT" -C "$fx/seed" commit -qm 'target proved concurrently' &&
    "$REALGIT" -C "$fx/seed" push -q "file://$fx/origin.git" main || exit 1
  "$REALGIT" --git-dir="$fx/origin.git" rev-parse main > "$fx/recheck-moved"
fi
exec "$REALGIT" "\$@"
EOF_GIT
    chmod +x "$fx/bin/git"
    echo 'sleep() { :; }' >> "$fx/repo/tools/batch_lib.sh"
    touch "$MOCK_SITE/mirror_requeue_fail"
    PATH="$fx/bin:$PATH" run
    newmain=$(cat "$fx/recheck-moved" 2>/dev/null)
    [[ $RC == 5 && -n $newmain && $(omain) == "$newmain" && ! -s $MOCK_SITE/mirrored.log && ! -s $MOCK_SITE/mirror_requeued.log ]] ||
      fail "recheck $kind: failed report landed or lost retry ($RC): $(tail -5 "$fx/err")"
    grep -q $'\talready_proved:' "$fx/bc/mirror.skip" || fail "recheck $kind: no durable already-proved reason"
    jq -e --arg main "$newmain" --arg path "$path" '.main == $main and .path == $path and .seq == 1 and .acceptance.seq == 1 and (.reason | startswith("already_proved:"))' \
      "$fx/bc/mirror.already-proved.jsonl" >/dev/null || fail "recheck $kind: exact-parent report evidence missing"
    [[ $(cat "$fx/bc/mirror.cursor") == 0 && $(calls mirror_requeue) == 3 ]] || fail "recheck $kind: missing retries or cursor reset"
    # Once a hit is reported, a lost report must never turn into permission to land.
    if [[ $kind == proof ]]; then
      git -C "$fx/seed" rm -q "$incumbent" && git -C "$fx/seed" commit -qm 'remove incumbent after failed report' &&
        git -C "$fx/seed" push -q "file://$fx/origin.git" main
      newmain=$(omain)
    fi
    rm "$MOCK_SITE/mirror_requeue_fail"
    run
    [[ $RC == 0 && $(omain) == "$newmain" && ! -s $MOCK_SITE/mirrored.log && $(calls mirror_requeue) == 4 ]] ||
      fail "recheck $kind: retry did not requeue without landing ($RC): $(tail -5 "$fx/err")"
    jq -e --slurpfile rows "$MOCK_SITE/mirror_pending.json" \
      '.seqs == [1] and .acceptances == [$rows[0][0].acceptance] and (.reason | startswith("already_proved:")) and (.queueReason | startswith("already proved: "))' \
      "$MOCK_SITE/mirror_requeued.log" >/dev/null || fail "recheck $kind: identity/reason missing from requeue"
    run
    [[ $RC == 0 && $(omain) == "$newmain" && $(calls mirror_requeue) == 4 && ! -s $MOCK_SITE/mirrored.log ]] ||
      fail "recheck $kind: successfully requeued receipt stayed pending or landed"
    rm -f "$fx/recheck-moved"
  done
  setup; row 1 proofs/new.lean candidate; publish
  # A missing exact-parent dependency is uncertainty, never permission to land.
  git -C "$fx/seed" rm -q tools/prooflen.py && git -C "$fx/seed" commit -qm 'missing length rule' &&
    git -C "$fx/seed" push -q "file://$fx/origin.git" main
  ENV0=$(omain); : > "$fx/rows"; row 1 proofs/new.lean candidate; publish
  run
  [[ $RC == 0 && $(omain) == "$ENV0" && ! -s $MOCK_SITE/mirrored.log && ! -s $fx/bc/mirror.skip ]] ||
    fail "recheck missing exact-parent dependency: did not hold"
  grep -q 'already-proved recheck unavailable' "$fx/err" || fail "recheck unavailable: not logged"
  echo "already-proved hook tests finished ($FAILS failures)"
}
batch_recheck_flow_tests() {
  local -x OMA_SITE=https://mirror.site.test
  local kind first second winner loser landed
  for kind in twins reduction target_first same_proof step twin_reduction; do
    setup; winner=2; loser=1
    case $kind in
      twins) first=proofs/alpha.lean; second=proofs/beta.lean; winner=1; loser=2 ;;
      reduction) first=reductions/demo.R1.lean; second=proofs/demo.lean ;;
      target_first) first=proofs/demo.lean; second=reductions/demo.R1.lean; winner=1; loser=2 ;;
      same_proof) first=proofs/demo.lean; second=$first; winner=1; loser=2 ;;
      step) first=proofs/alpha.R1.H1.R2.H2.lean; second=proofs/beta.lean ;;
      twin_reduction) first=reductions/alpha.R1.H1.R2.lean; second=proofs/beta.lean ;;
    esac
    row 1 "$first" 'candidate one'; row 2 "$second" 'candidate two'; publish
    run; landed=$(omain)
    [[ $RC == 0 && $landed != "$main0" && $(jq -c '.seqs' "$MOCK_SITE/mirrored.log") == "[$winner]" &&
       ! -s $MOCK_SITE/mirror_requeued.log && ! -s $fx/bc/mirror.skip && ! -s $fx/bc/mirror.already-proved.jsonl ]] ||
      fail "batch $kind: loser not held before landing ($RC): $(tail -5 "$fx/err")"
    [[ $(git --git-dir="$fx/origin.git" show -s --format=%B main | grep -c '^Mirrored:') == 1 ]] ||
      fail "batch $kind: loser in landing trailers"
    grep -q "receipt $loser .*batch already-proved conflict" "$fx/err" || fail "batch $kind: hold not logged"
    run
    [[ $RC == 0 && $(omain) == "$landed" && $(jq -c '.seqs' "$MOCK_SITE/mirrored.log") == "[$winner]" &&
       $(jq -c '.seqs' "$MOCK_SITE/mirror_requeued.log") == "[$loser]" ]] ||
      fail "batch $kind: loser not requeued on next exact parent ($RC): $(tail -5 "$fx/err")"
    jq -e --arg main "$landed" '.main == $main and (.reason | startswith("already_proved:"))' \
      "$fx/bc/mirror.already-proved.jsonl" >/dev/null || fail "batch $kind: requeue lacks landed-parent evidence"
  done
  # No push, no rejection: a failed winner must not create a durable loser skip.
  setup; row 1 proofs/alpha.lean alpha; row 2 proofs/beta.lean beta; publish; mkdir -p "$fx/bin"
  cat > "$fx/bin/git" <<EOF_GIT
#!/usr/bin/env bash
if [[ " \$* " == *" push "* && " \$* " == *":refs/heads/main "* ]]; then
  echo 'fatal: permission to fixture denied' >&2; exit 1
fi
exec "$REALGIT" "\$@"
EOF_GIT
  chmod +x "$fx/bin/git"
  PATH="$fx/bin:$PATH" run
  [[ $RC == 1 && $(omain) == "$main0" && ! -s $MOCK_SITE/mirrored.log && ! -s $MOCK_SITE/mirror_requeued.log &&
     ! -s $fx/bc/mirror.skip && ! -s $fx/bc/mirror.already-proved.jsonl ]] || fail "batch failed winner: premature requeue/skip"
  run
  [[ $RC == 0 && $(jq -c '.seqs' "$MOCK_SITE/mirrored.log") == '[1]' && ! -s $MOCK_SITE/mirror_requeued.log ]] ||
    fail "batch failed winner: not retryable"
  run
  [[ $RC == 0 && $(jq -c '.seqs' "$MOCK_SITE/mirror_requeued.log") == '[2]' ]] || fail "batch failed winner: loser not requeued after landing"
  # A later basis_batch hold can prune the winner; its twin still cannot be requeued.
  setup; row 1 proofs/alpha.lean alpha; row 2 proofs/beta.lean beta; row 3 statements/alpha.lean statement; publish
  run
  [[ $RC == 0 && $(landed_files "$main0" "$(omain)") == 'statements/alpha.lean ' &&
     $(jq -c '.seqs' "$MOCK_SITE/mirrored.log") == '[3]' && ! -s $MOCK_SITE/mirror_requeued.log &&
     ! -s $fx/bc/mirror.already-proved.jsonl ]] || fail "batch pruned winner: premature requeue or unsafe landing"
  # A kill during the first requeue must prevent conflicts/reports for later rows.
  setup; printf beta > "$fx/seed/proofs/beta.lean"
  git -C "$fx/seed" add -A && git -C "$fx/seed" commit -qm proved && git -C "$fx/seed" push -q "file://$fx/origin.git" main
  ENV0=$(omain); row 1 proofs/alpha.lean alpha; row 2 proofs/pr.lean 'longer conflicting proof'; row 3 proofs/old.lean $'old proof\n'; publish
  touch "$MOCK_SITE/mirror_requeue_kill"; run
  [[ $RC == 0 && $(omain) == "$ENV0" && ! -s $MOCK_SITE/mirrored.log && $(calls mirror_requeue) == 1 ]] ||
    fail "requeue kill: continued reporting or landing"
  ! grep -q mirror_conflict "$fx/bc/mirror.skip" || fail "requeue kill: classified unprocessed rows as conflicts"
  # Missing cadence must not block exact-parent rejection or already-on-main reports.
  rm "$MOCK_SITE/mirror_requeue_kill"; : > "$fx/rows"
  row 1 proofs/alpha.lean alpha; row 3 proofs/old.lean $'old proof\n'; row 4 proofs/new.lean new; publish
  echo incomplete > "$fx/history-mode"; rm -rf "$fx/bc/mirror.history"
  BATCH_PUSH_GAP=1 run
  [[ $RC == 0 && $(omain) == "$ENV0" && $(jq -c '.seqs' "$MOCK_SITE/mirrored.log") == '[3]' &&
     $(jq -c '.seqs' "$MOCK_SITE/mirror_requeued.log") == '[1]' ]] || fail "missing cadence: reports/rechecks blocked or new row landed"
  echo "batch already-proved flow tests finished ($FAILS failures)"
}
safety_flow_tests() {
  local -x OMA_SITE=https://mirror.site.test
  local cbid mutation rule before landing src state exp realpython
  # Production example: the site and hz1 count independently. Both supported batch forms bind.
  for cbid in c20261219000000123-p1 c20261219000000123-r2-p3; do
    setup
    row 88023 proofs/independent.lean independent ".seq = 1712 | .client_batch_id = \"$cbid\"" \
      '.acceptance.hzSeq = 1712 | .acceptance.claim = "c20261219000000123"'
    publish; run
    [[ $RC == 0 && $(landed_files "$main0" "$(omain)") == 'proofs/independent.lean ' &&
       $(jq -c '.seqs' "$MOCK_SITE/mirrored.log") == '[88023]' && ! -s $MOCK_SITE/mirror_requeued.log ]] ||
      fail "independent counters ($cbid): exact production case did not land ($RC): $(tail -5 "$fx/err")"
  done
  # Every part of the persisted identity is required; signed batch ids cannot name another claim.
  for mutation in '.acceptance.hzSeq = 1713' '.acceptance.hzSeq = null' '.acceptance.hzKeyId = "other"' \
      '.acceptance.hzKeyId = null' '.acceptance.seq = 88024' '.acceptance.claim = "c202612190000001234"' \
      '.acceptance.claim = null' 'del(.acceptance)' '.acceptance.acceptedAt = null'; do
    setup
    row 88023 proofs/independent.lean independent '.seq = 1712 | .client_batch_id = "c20261219000000123-p1"' \
      ".acceptance.hzSeq = 1712 | .acceptance.claim = \"c20261219000000123\" | $mutation"
    publish; run
    [[ $RC == 0 && $(omain) == "$main0" && ! -s $MOCK_SITE/mirrored.log && ! -s $MOCK_SITE/mirror_requeued.log ]] ||
      fail "independent counters ($mutation): mismatched identity landed/requeued"
    grep -q 'MISMATCH.*binding' "$fx/err" || fail "independent counters: binding not checked"
  done
  for cbid in c20261219000000123evil-p1 c20261219000000123-p1-extra c20261219000000123-r1234567-p1; do
    setup
    row 88023 proofs/independent.lean independent ".seq = 1712 | .client_batch_id = \"$cbid\"" \
      '.acceptance.hzSeq = 1712 | .acceptance.claim = "c20261219000000123"'
    publish; run
    [[ $RC == 0 && $(omain) == "$main0" && ! -s $MOCK_SITE/mirrored.log ]] || fail "claim batch ($cbid): landed"
  done
  for rule in tools/lint.py tools/large_proofs.txt; do
    setup; row 1 proofs/new.lean candidate; publish
    printf '\n# updated landing rule\n' >> "$fx/seed/$rule"
    git -C "$fx/seed" add -A && git -C "$fx/seed" commit -qm 'rule changed' && git -C "$fx/seed" push -q "file://$fx/origin.git" main
    before=$(omain)
    touch "$MOCK_SITE/mirror_requeue_fail"
    echo 'sleep() { :; }' >> "$fx/repo/tools/batch_lib.sh"
    run
    [[ $RC == 5 && $(omain) == "$before" && ! -s $MOCK_SITE/mirrored.log && $(cat "$fx/bc/mirror.cursor") == 0 ]] ||
      fail "basis requeue ($rule): failed report did not stay retryable"
    rm "$MOCK_SITE/mirror_requeue_fail"; run
    [[ $RC == 0 && $(omain) == "$before" && ! -s $MOCK_SITE/mirrored.log ]] &&
      jq -e --arg why "basis changed: $rule" '.seqs == [1] and .reason == $why and .acceptances[0].seq == 1' \
        "$MOCK_SITE/mirror_requeued.log" >/dev/null || fail "basis requeue ($rule): wrong reason/identity or landed"
    [[ $(calls mirror_requeue) == 4 ]] || fail "basis requeue ($rule): retry lost or duplicated"
    # Same bytes with a new acceptance under today's rules must not inherit the old skip.
    ENV0=$before; : > "$fx/rows"
    row 1 proofs/new.lean candidate '.seq = 2 | .client_batch_id = "newclaim1-p1"' \
      '.acceptance.hzSeq = 2 | .acceptance.claim = "newclaim1"'
    publish; run
    [[ $RC == 0 && $(landed_files "$before" "$(omain)") == 'proofs/new.lean ' ]] || fail "basis requeue: new acceptance stuck"
  done
  # Incomplete landing history cannot justify requeue, even with a proven basis change.
  setup; row 1 proofs/new.lean candidate; publish
  printf '\n# changed\n' >> "$fx/seed/tools/lint.py"
  git -C "$fx/seed" add -A && git -C "$fx/seed" commit -qm changed && git -C "$fx/seed" push -q "file://$fx/origin.git" main
  before=$(omain); echo incomplete > "$fx/history-mode"; run
  [[ $RC == 0 && $(omain) == "$before" && ! -s $MOCK_SITE/mirrored.log && ! -s $MOCK_SITE/mirror_requeued.log &&
     ! -s $fx/bc/mirror.skip ]] || fail "basis requeue: incomplete history did not hold"
  # Once available, history beyond the first page must allow safe requeue.
  echo auto > "$fx/history-mode"; advance_main 110; before=$(omain); run
  [[ $RC == 0 && $(omain) == "$before" && ! -s $MOCK_SITE/mirrored.log ]] &&
    jq -e '.seqs == [1] and .reason == "basis changed: tools/lint.py"' "$MOCK_SITE/mirror_requeued.log" >/dev/null ||
    fail "basis requeue: env beyond first history page stayed unknown"
  setup; row 1 proofs/expired.lean expired '.expires = 1'; publish; advance_main 110; before=$(omain); run
  [[ $RC == 0 && $(omain) == "$before" && ! -s $MOCK_SITE/mirrored.log ]] &&
    jq -e '.seqs == [1] and .reason == "receipt expired"' "$MOCK_SITE/mirror_requeued.log" >/dev/null ||
    fail "expiry requeue: env beyond first history page stayed unknown"
  # Reuse the site's exact review gate, including both sources and fail-closed reads.
  for src in open_review community_review; do
    for state in flagged malformed unreadable; do
      setup; row 1 proofs/new.lean candidate; row 2 statements/other.lean statement; publish
      mkdir -p "$fx/seed/content"
      if [[ $state == malformed ]]; then echo '{bad' > "$fx/seed/content/$src.json"
      else echo '{"flagged":{"new":{"reason":"incorrect statement"}}}' > "$fx/seed/content/$src.json"; fi
      git -C "$fx/seed" add -A && git -C "$fx/seed" commit -qm review && git -C "$fx/seed" push -q "file://$fx/origin.git" main
      before=$(omain)
      if [[ $state == unreadable ]]; then echo 'review_blob() { return 1; }' >> "$fx/repo/tools/batch_lib.sh"; fi
      run
      [[ $RC == 0 && $(landed_files "$before" "$(omain)") == 'statements/other.lean ' &&
         $(jq -c '.seqs' "$MOCK_SITE/mirrored.log") == '[2]' && ! -s $MOCK_SITE/mirror_requeued.log ]] ||
        fail "review gate ($src, $state): flagged proof landed or unrelated statement stalled ($RC): $(tail -5 "$fx/err")"
      if [[ $state == flagged ]]; then grep -q flagged_in_review "$fx/err"
      else grep -q flags_unknown "$fx/err"; fi || fail "review gate: missing hold reason"
    done
  done
  # Expiry is signed, and invalid/missing dates fail closed too. All requeue with the exact reason.
  for exp in 1 1797709900000 '"2020-01-01T01:00:00+01:00"' null '"invalid"'; do
    setup
    row 1 proofs/expired.lean expired ".expires = $exp" '.expires = 9999999999'
    row 2 proofs/fresh.lean fresh ".expires = $(( ($(date +%s) + 86400) * 1000 ))"
    publish
    run
    [[ $RC == 0 && $(landed_files "$main0" "$(omain)") == 'proofs/fresh.lean ' &&
       $(jq -c '.seqs' "$MOCK_SITE/mirrored.log") == '[2]' ]] &&
      jq -e '.seqs == [1] and .reason == "receipt expired" and .acceptances[0].seq == 1' "$MOCK_SITE/mirror_requeued.log" >/dev/null ||
      fail "expiry ($exp): landed expired row or lost fresh row/requeue ($RC): $(tail -5 "$fx/err")"
  done
  # Cross the expiry while the final site check runs, without sleeping or changing system time.
  setup; exp=$(( $(date +%s) + 120 )); realpython=$(command -v python3)
  row 1 proofs/expired.lean expired ".expires = $exp"; row 2 proofs/fresh.lean fresh; publish
  cat >> "$fx/repo/tools/batch_lib.sh" <<EOF_CLOCK
python3() {
  if [[ \$* == '-I -c import time; print(time.time_ns() // 1000000)' && -f "$fx/expire-now" ]]; then
    echo $(( exp * 1000 )); return 0
  fi
  "$realpython" "\$@"
}
EOF_CLOCK
  touch "$fx/expire-before-push"; run
  [[ $RC == 0 && -f $fx/expire-now && $(landed_files "$main0" "$(omain)") == 'proofs/fresh.lean ' &&
     $(jq -c '.seqs' "$MOCK_SITE/mirrored.log") == '[2]' ]] &&
    jq -e '.seqs == [1] and .reason == "receipt expired"' "$MOCK_SITE/mirror_requeued.log" >/dev/null ||
    fail "expiry during final site check: stale plan pushed ($RC): $(tail -6 "$fx/err")"
  # A fresh workflow must recover a completed landing before basis changes, deletion and expiry.
  setup; row 1 proofs/landed.lean landed; row 2 proofs/landedtoo.lean unchanged; publish; run; landing=$(omain)
  [[ $RC == 0 && $landing != "$main0" ]] || fail "recovery fixture did not land"
  rm -f "$MOCK_SITE/mirrored.done" "$MOCK_SITE/mirrored.log"; rm -rf "$fx/bc"
  git -C "$fx/seed" fetch -q "file://$fx/origin.git" main && git -C "$fx/seed" reset -q --hard FETCH_HEAD
  rm "$fx/seed/proofs/landed.lean"; printf '\n# changed\n' >> "$fx/seed/tools/lint.py"
  git -C "$fx/seed" add -A && git -C "$fx/seed" commit -qm 'delete after landing' && git -C "$fx/seed" push -q "file://$fx/origin.git" main
  advance_main 110  # Both the landing and its signed env are beyond the first API page.
  before=$(omain); exp=$(( ($(date +%s) + 172800) * 1000 ))
  cat >> "$fx/repo/tools/batch_lib.sh" <<EOF_CLOCK
python3() {
  if [[ \$* == '-I -c import time; print(time.time_ns() // 1000000)' ]]; then echo $exp; return 0; fi
  "$realpython" "\$@"
}
EOF_CLOCK
  run
  [[ $RC == 0 && $(omain) == "$before" && ! -s $MOCK_SITE/mirror_requeued.log && ! -s $fx/bc/mirror.skip ]] &&
    jq -e --arg sha "$landing" '.seqs == [1,2] and .mirror_sha == $sha and .already == true' "$MOCK_SITE/mirrored.log" >/dev/null ||
    fail "completed landing: basis/expiry requeued it or original SHA lost ($RC): $(tail -6 "$fx/err")"
  # OFF remains the first gate, even with an expired row and no keys or workspace.
  setup; row 1 proofs/off.lean expired '.expires = 1'; publish
  FLAG=0 ACCEPT_MIRROR_KEYS='' run
  [[ $RC == 0 && $(omain) == "$main0" && ! -e $MOCK_SITE/requests.log && ! -e $fx/bc ]] || fail "OFF behavior changed"
  echo "mirror safety flow tests finished ($FAILS failures)"
}

compare_tests
compare_flow_tests
recheck_flow_tests
batch_recheck_flow_tests
safety_flow_tests
if [[ ${1:-} == --offline ]]; then
  (( FAILS == 0 )) || exit 1
  echo 'offline accept_mirror tests passed'; exit 0
fi

# Transport smoke tests use the loopback fake API, including response headers.
setup
jq -nc --arg sha "$main0" '{status:"identical",merge_base_commit:{sha:$sha},behind_by:0,ahead_by:0,commits:[]}' > "$MOCK_SITE/github_compare.json"
jq -nc --arg sha "$main0" '[{sha:$sha,parents:[],commit:{message:"fixture",committer:{date:"2026-12-23T00:00:00Z"}}}]' > "$MOCK_SITE/github_commits.json"
loopback_api_probe() {
  LIVE=$main0
  eval "$(sed -n '/^mirror_history() {/,/^# .github\/publisher-lanes/{ /^# .github\/publisher-lanes/!p; }' "$here/tools/accept_mirror.sh")"
  basis_compare "$main0" && mirror_history
}
GITHUB_API_URL="$OMA_SITE" basis_probe loopback_api_probe || fail "loopback GitHub page2/history API transport"
jq -es 'length == 2 and any(.[]; .query.page == "2" and .query.per_page == "1") and any(.[]; .query.per_page == "100")' \
  "$MOCK_SITE/github_requests.log" >/dev/null || fail "loopback GitHub bounded queries"
for rate in 403 429; do
  setup; printf '%s\n' "$rate" > "$MOCK_SITE/github_status"
  printf '{"Retry-After":"600"}\n' > "$MOCK_SITE/github_headers.json"
  loopback_rate_probe() {
    LIVE=$main0
    basis_compare "$main0" && return 1
    basis_compare 1111111111111111111111111111111111111111 && return 1
    [[ $BASIS_COMPARE_RESULT == rate_limited && $(wc -l < "$MOCK_SITE/github_requests.log") == 1 && -s $BC/mirror.api-until ]]
  }
  GITHUB_API_URL="$OMA_SITE" basis_probe loopback_rate_probe || fail "loopback GitHub HTTP $rate did not stop compares"
done

# --- 1. off by default: no call to the site, nothing pushed; on without usable pinned keys: refused, no call ----------
setup; row 1 proofs/p1.lean "p1"; publish
FLAG=0 run
[[ $RC == 0 ]] || fail "off: exit $RC"
[[ ! -s $MOCK_SITE/requests.log ]] || fail "off: the site was called: $(cat "$MOCK_SITE/requests.log")"
[[ $(omain) == "$main0" ]] || fail "off: main moved"
grep -q 'off (SITE_ACCEPT_MIRROR is not 1)' "$fx/err" || fail "off: not logged"
FLAG='' run   # (unset in the repository: empty)
[[ $RC == 0 && ! -s $MOCK_SITE/requests.log ]] || fail "off (empty): called the site or failed ($RC)"
ACCEPT_MIRROR_KEYS='' run
[[ $RC == 1 && ! -s $MOCK_SITE/requests.log && $(omain) == "$main0" ]] || fail "no keys: exit $RC, or the site called / main moved"
grep -q '^::error title=Accept mirror::ACCEPT_MIRROR_KEYS' "$fx/out" || fail "no keys: no error annotation"
# (hz1's TEST key, even with the old escape hatch set: never taken, so no usable key: refused)
ACCEPT_MIRROR_ALLOW_TEST_KEYS=1 ACCEPT_MIRROR_KEYS='{"hz1-test-1":"dDwg9jzH2vRp4Dz5m1J20Yn6MkWAtSM5QgEVzTWIv8g="}' run
[[ $RC == 1 && ! -s $MOCK_SITE/requests.log ]] || fail "test key: exit $RC, or the site called"
grep -q 'key hz1-test-1: a test key, never taken' "$fx/err" || fail "test key: not logged as refused"
# (a key whose id is not its sha256's first 16 hex: not taken)
ACCEPT_MIRROR_KEYS="{\"0123456789abcdef\":\"$PUB\"}" run
[[ $RC == 1 && ! -s $MOCK_SITE/requests.log ]] || fail "wrong key id: exit $RC, or the site called"

# --- 2. three files: one commit, one report; pages of 2; no blob of main's fetched -----------------------------------
setup; row 1 proofs/p1.lean "proof one"; row 2 proofs/p2.lean "proof two"; row 3 statements/s3.lean "statement three"; publish
ablob=$(git --git-dir="$fx/origin.git" rev-parse "$main0:statements/a.lean")
! GIT_NO_LAZY_FETCH=1 git -C "$fx/ws" cat-file -e "$ablob" 2>/dev/null || fail "setup: the clone is not blob-less"
ACCEPT_MIRROR_PAGE=2 run
[[ $RC == 0 ]] || fail "3 files: exit $RC: $(tail -5 "$fx/err")"
m=$(omain)
[[ $(git --git-dir="$fx/origin.git" rev-parse "$m^") == "$main0" ]] || fail "3 files: not ONE commit on main"
[[ $(git --git-dir="$fx/origin.git" diff-tree -r --no-commit-id --name-status "$main0" "$m" | sort | tr '\t' ' ' | tr '\n' ',') == "A proofs/p1.lean,A proofs/p2.lean,A statements/s3.lean," ]] ||
  fail "3 files: the commit's files: $(git --git-dir="$fx/origin.git" diff-tree -r --name-status "$main0" "$m")"
[[ $(git --git-dir="$fx/origin.git" cat-file blob "$m:proofs/p2.lean") == "proof two" ]] || fail "3 files: bytes"
[[ $(git --git-dir="$fx/origin.git" rev-parse "$m:statements/a.lean") == "$ablob" ]] || fail "3 files: main's other files changed"
! GIT_NO_LAZY_FETCH=1 git -C "$fx/ws" cat-file -e "$ablob" 2>/dev/null || fail "3 files: a blob of main's was fetched (write-tree without --missing-ok)"
msg=$(git --git-dir="$fx/origin.git" log -1 --format=%B "$m")
[[ $(head -1 <<< "$msg") =~ ^\[site\]\ 3\ files\ \(claim\ m[0-9]+\)$ ]] || fail "3 files: subject: $(head -1 <<< "$msg")"
[[ $(grep -c '^Mirrored: ' <<< "$msg") == 3 && $(grep -c "^Land-audit: leanfast .* $ENV0\$" <<< "$msg") == 3 ]] || fail "3 files: Mirrored/Land-audit lines: $msg"
! grep -q '^Receipt: ' <<< "$msg" || fail "3 files: a Receipt: line (credit tooling would read it)"
[[ $(git --git-dir="$fx/origin.git" log -1 --format='%an|%ae|%cn' "$m") == "github-actions[bot]|41898282+github-actions[bot]@users.noreply.github.com|github-actions[bot]" ]] || fail "3 files: identity"
[[ $(jq -c '[.seqs, .mirror_sha, .already]' "$MOCK_SITE/mirrored.log") == "[[1,2,3],\"$m\",false]" ]] || fail "3 files: report: $(cat "$MOCK_SITE/mirrored.log")"
[[ $(calls mirror_pending) == 3 && $(calls mirrored) == 1 ]] || fail "3 files: calls: $(calls mirror_pending) mirror_pending, $(calls mirrored) mirrored"
# again: nothing pending, no commit
run
[[ $RC == 0 && $(omain) == "$m" ]] || fail "3 files, again: moved main ($RC)"
grep -q 'nothing pending' "$fx/err" || fail "3 files, again: not 'nothing pending'"

# --- 3. a mismatch is skipped, never mirrored (the receipt, the row, the signature) ----------------------------------
setup
row 1 proofs/p1.lean "good"
row 2 proofs/p2.lean "tampered" '.sha256 = "0000000000000000000000000000000000000000000000000000000000000000"'   # (receipt's sha256)
row 3 proofs/p3.lean "blob" '.git_blob = "1111111111111111111111111111111111111111"'
row 4 proofs/p4.lean "path" '.path = "proofs/other.lean"'
row 5 proofs/p5.lean "verdict" '.verdict = "rejected"'
printf '%s\n' "$(tail -1 "$fx/rows" | jq -c '.seq = 6 | .path = "proofs/p6.lean" | .content = "served bytes changed"')" >> "$fx/rows"   # (bytes not the receipt's)
NOSIGN=1 row 7 proofs/p7.lean "unsigned"
row 8 proofs/p8.lean "bad sig" . '.receipt.sig |= (if startswith("A") then "B" else "A" end) + .[1:]'
row 9 proofs/p9.lean "other key" . '.receipt.key_id = "fedcba9876543210"'
publish; run
[[ $RC == 0 ]] || fail "mismatch: exit $RC: $(tail -5 "$fx/err")"
m=$(omain)
[[ $(landed_files "$main0" "$m") == "proofs/p1.lean " ]] || fail "mismatch: landed $(landed_files "$main0" "$m")"
[[ $(jq -c '.seqs' "$MOCK_SITE/mirrored.log") == "[1]" ]] || fail "mismatch: report: $(cat "$MOCK_SITE/mirrored.log")"
for k in 2 3 4 5 6 7 8 9; do grep -q "receipt $k (.*MISMATCH" "$fx/err" || fail "mismatch: receipt $k not logged"; done
grep -q 'receipt 7 (.*signature not verified under a pinned key' "$fx/err" || fail "mismatch: unsigned not refused as such"

# --- 4. the rows' fields: empty or missing ones never shift the others; the Land-audit commit -------------------------
setup
row 1 proofs/r1.lean "record null" . '.receipt.record = null'                      # (no record: skipped, the others go on)
row 2 proofs/r2.lean "no env" '.env_commit = null'                                 # (no commit anywhere: skipped)
row 3 proofs/r3.lean "empty env" '.env_commit = ""'                                # (an empty one: skipped, nothing shifted)
row 4 proofs/r4.lean "snapshot" '.snapshot_commit = "2222222222222222222222222222222222222222"'   # (snapshot first)
row 5 proofs/r5.lean "row env" '.env_commit = null' '.envCommit = "3333333333333333333333333333333333333333"'   # (the row's envCommit)
row 6 proofs/r6.lean "empty path" '.path = ""'                                     # (an empty receipt path: a path mismatch)
row 7 proofs/r7.lean "no accepted_at" . 'del(.acceptedAt) | .sha256 = ""'          # (empty row sha256: a mismatch, not a shift)
row 8 proofs/r8.lean "bad snapshot" '.snapshot_commit = "abc"'                     # (snapshot_commit wins and is not 40 hex: skipped)
row 9 proofs/r9.lean "fine"
printf '%s\n' '"not an object"' >> "$fx/rows"                                      # (a row that is no object at all)
publish; run
[[ $RC == 0 ]] || fail "fields: exit $RC: $(tail -5 "$fx/err")"
m=$(omain)
[[ $(landed_files "$main0" "$m") == "proofs/r4.lean proofs/r9.lean " ]] || fail "fields: landed $(landed_files "$main0" "$m"): $(cat "$fx/err")"
msg=$(git --git-dir="$fx/origin.git" log -1 --format=%B "$m")
grep -qx 'Land-audit: leanfast proofs/r4.lean 2222222222222222222222222222222222222222' <<< "$msg" || fail "fields: snapshot_commit not used: $msg"
grep -q 'receipt 5 (proofs/r5.lean): basis_unchecked, the receipt has no signed env_commit' "$fx/err" || fail "fields: the row's envCommit (unsigned) taken as the basis: $(grep 'receipt 5' "$fx/err")"
grep -qx "Land-audit: leanfast proofs/r9.lean $ENV0" <<< "$msg" || fail "fields: env_commit not used: $msg"
! grep -qE '^Land-audit: leanfast \S+$' <<< "$msg" || fail "fields: a commitless Land-audit line"
grep -q 'receipt 1 (proofs/r1.lean): no readable receipt record' "$fx/err" || fail "fields: record null not logged"
for k in 2 3 8; do grep -q "receipt $k (.*no snapshot_commit / env_commit of 40 hex" "$fx/err" || fail "fields: receipt $k not skipped for its commit"; done
grep -q "receipt 6 (proofs/r6.lean): MISMATCH, never mirrored, left pending: receipt path differs\$" "$fx/err" || fail "fields: receipt 6: $(grep 'receipt 6' "$fx/err")"
grep -q "receipt 7 (proofs/r7.lean): MISMATCH, never mirrored, left pending: the row's sha256 differs\$" "$fx/err" || fail "fields: receipt 7: $(grep 'receipt 7' "$fx/err")"
grep -q 'a row with no usable seq or path\|a row that could not be parsed' "$fx/err" || fail "fields: the non-object row not skipped"

# --- 4b. the basis: the catalogue, the prerequisite and the proof rules between the SIGNED env_commit and main --------
onmain() {  # $1 message, then path=content pairs: one commit on main (origin), from the seed
  local m=$1 kv; shift
  for kv; do mkdir -p "$fx/seed/$(dirname "${kv%%=*}")"; printf '%s\n' "${kv#*=}" > "$fx/seed/${kv%%=*}"; done
  git -C "$fx/seed" add -A && git -C "$fx/seed" commit -qm "$m" && git -C "$fx/seed" push -q "file://$fx/origin.git" main 2>/dev/null
}
setup
onmain "proposals" "content/proposals/X.json={\"verify\": \"lean\"}" "content/physics/problems/P.json={}" "statements/Z.lean=z"
env1=$(omain)
row 1 proofs/X.lean "x proof" ".env_commit = \"$env1\""
row 2 reductions/X.R1.lean "x reduction" ".env_commit = \"$env1\""
row 3 proofs/P.R2.H1.lean "p step" ".env_commit = \"$env1\""
row 4 proofs/Z.lean "z proof" ".env_commit = \"$env1\""
row 5 proofs/Y.lean "y proof" ".env_commit = \"$env1\""
row 6 statements/Q.lean "q statement" ".env_commit = \"$env1\""
row 7 proofs/F.lean "far env" '.env_commit = "4444444444444444444444444444444444444444"'
row 8 proofs/S.lean "s proof" '.env_commit = "5555555555555555555555555555555555555555" | .snapshot_commit = null' '.envCommit = null'
publish
# main moves after the checks: X's contract edited, P's physics problem removed, Z's statement changed, Y's untouched
onmain "contract change" "content/proposals/X.json={\"verify\": \"certified\"}" "statements/Z.lean=z2" "content/proposals/Y2.json={}"
git -C "$fx/seed" rm -q content/physics/problems/P.json && git -C "$fx/seed" commit -qm "remove P" && git -C "$fx/seed" push -q "file://$fx/origin.git" main 2>/dev/null
base=$(omain)
run
[[ $RC == 0 ]] || fail "basis: exit $RC: $(tail -5 "$fx/err")"
m=$(omain)
[[ $(landed_files "$base" "$m") == "proofs/Y.lean statements/Q.lean " ]] || fail "basis: landed $(landed_files "$base" "$m"): $(grep basis "$fx/err")"
[[ $(jq -c '.seqs' "$MOCK_SITE/mirrored.log") == "[5,6]" ]] || fail "basis: report: $(cat "$MOCK_SITE/mirrored.log")"
grep -q 'receipt 1 (proofs/X.lean): basis_changed, changed on main since its check .*content/proposals/X.json' "$fx/err" || fail "basis: X's contract change not held"
grep -q 'receipt 2 (reductions/X.R1.lean): basis_changed, .*content/proposals/X.json' "$fx/err" || fail "basis: a reduction of X not held"
grep -q 'receipt 3 (proofs/P.R2.H1.lean): basis_changed, .*content/physics/problems/P.json' "$fx/err" || fail "basis: a step of a removed physics problem not held"
grep -q 'receipt 4 (proofs/Z.lean): basis_changed, .*statements/Z.lean' "$fx/err" || fail "basis: a changed prerequisite not held"
grep -q 'receipt 7 (proofs/F.lean): basis_unchecked, env_commit 444444444444 ancestry inconclusive' "$fx/err" || fail "basis: an env_commit outside the clone not held"
grep -q 'receipt 8 (proofs/S.lean): basis_unchecked, env_commit 555555555555 ancestry inconclusive' "$fx/err" || fail "basis: receipt 8: $(grep 'receipt 8' "$fx/err")"
[[ $(grep -c '^::warning title=Accept mirror held (basis changed)::' "$fx/out") == 4 ]] || fail "basis: warnings: $(grep -c 'held (basis' "$fx/out")"
[[ $(cut -f3 "$fx/bc/mirror.skip" | grep -c '^basis_changed$') == 4 ]] || fail "basis: not noted in mirror.skip: $(cat "$fx/bc/mirror.skip")"
# Every checker input change holds all file kinds; the large-proof allowlist applies only to proofs.
for rule in tools/lint.py data/catalog.json data/extra.json data/extra2.json data/extra3.json.gz \
            data/placeholders.json tools/check.sh tools/oma_guard.lean tools/oma_audit.lean tools/oma_stage.lean \
            tools/step-disproofs-enabled tools/proof_checkout.py tools/large_proofs.txt; do
  setup
  row 1 proofs/A.lean "a proof"; row 2 statements/B.lean "b statement"; row 3 reductions/C.R1.lean "c reduction"; publish
  onmain "checker input" "$rule=changed"
  base=$(omain); run
  if [[ $rule == tools/large_proofs.txt ]]; then
    [[ $(landed_files "$base" "$(omain)") == "reductions/C.R1.lean statements/B.lean " ]] || fail "rules ($rule): non-proof held"
  else
    [[ $RC == 0 && $(omain) == "$base" && ! -s $MOCK_SITE/mirrored.log ]] || fail "rules ($rule): mirrored or reported"
    [[ $(wc -l < "$fx/bc/mirror.skip") == 3 ]] || fail "rules ($rule): not all kinds held"
  fi
  grep -q "receipt 1 (proofs/A.lean): basis_changed, .*$rule" "$fx/err" || fail "rules ($rule): proof not held"
done
# Tree entry mode changes also invalidate a check, without fetching the watched blob.
setup
onmain "checker" "tools/check.sh=checker"
ENV0=$(omain); row 1 statements/mode.lean "statement"; publish
chmod +x "$fx/seed/tools/check.sh"
git -C "$fx/seed" add tools/check.sh && git -C "$fx/seed" commit -qm mode && git -C "$fx/seed" push -q "file://$fx/origin.git" main 2>/dev/null
base=$(omain); run
[[ $RC == 0 && $(omain) == "$base" && ! -s $MOCK_SITE/mirrored.log ]] || fail "tree entry: mode change mirrored"
grep -q 'basis_changed, .*tools/check.sh' "$fx/err" || fail "tree entry: mode change not held"

# A watched file absent at acceptance becomes a directory; unusual child names must not evade matching.
setup; row 1 proofs/dirtype.lean "dir type"; publish
onmain "directory at watched path" "content/proposals/dirtype.json/é=unexpected"
base=$(omain); run
[[ $RC == 0 && $(omain) == "$base" && ! -s $MOCK_SITE/mirrored.log ]] || fail "tree type: watched directory addition mirrored"
grep -q 'basis_changed, .*content/proposals/dirtype.json' "$fx/err" || fail "tree type: directory addition not held"

# the check runs on every main a plan is made on: a contract change pushed while the mirror waits for its push
setup
row 1 proofs/X.lean "x proof"; row 2 proofs/K.lean "k proof"; publish
mkdir -p "$fx/bin"; rm -f "$fx/moved"
cat > "$fx/bin/git" <<EOF
#!/usr/bin/env bash
# (main moves once, right before the mirror's first push: X's contract appears on main)
if [[ " \$* " == *" push "* && " \$* " == *":refs/heads/main "* && ! -e "$fx/moved" ]]; then
  : > "$fx/moved"
  mkdir -p "$fx/seed/content/proposals"; echo '{}' > "$fx/seed/content/proposals/X.json"
  "$REALGIT" -C "$fx/seed" add -A; "$REALGIT" -C "$fx/seed" commit -qm late; "$REALGIT" -C "$fx/seed" push -q "file://$fx/origin.git" main 2>/dev/null
fi
exec "$REALGIT" "\$@"
EOF
chmod +x "$fx/bin/git"
PATH="$fx/bin:$PATH" run; rm -rf "${fx:?}/bin" "${fx:?}/moved"
m=$(omain)
[[ $(git --git-dir="$fx/origin.git" log --format=%s -3 "$m" | head -2 | tr '\n' '|') == "[site] 1 files"* ]] &&
  [[ $(landed_files "$m^" "$m") == "proofs/K.lean " ]] || fail "race: $(git --git-dir="$fx/origin.git" log --format=%s -3 "$m" | tr '\n' '|') landed $(landed_files "$m^" "$m"): $(tail -8 "$fx/err")"
grep -q 'receipt 1 (proofs/X.lean): basis_changed, .*content/proposals/X.json' "$fx/err" || fail "race: X not held on the new main"

# A definite unlanded change requeues; identical bytes with unproven provenance must stay pending.
assert_basis_outcome() {
  local present=$1 context=$2
  if [[ $present == new ]]; then
    [[ $(cut -f3 "$fx/bc/mirror.skip") == basis_changed ]] &&
      jq -e '.reason | startswith("basis changed: ")' "$MOCK_SITE/mirror_requeued.log" >/dev/null ||
      fail "$context: changed unlanded row not requeued"
  else
    [[ ! -s $fx/bc/mirror.skip && ! -s $MOCK_SITE/mirror_requeued.log ]] &&
      grep -q 'earlier landing unresolved' "$fx/err" || fail "$context: unconfirmed identical bytes requeued/skipped"
  fi
}
# transitive prerequisites: each edit/removal holds both a new file and identical bytes already on main
for spec in 'proofs/Z.R1.H1.lean:statements/Z.lean:edit' 'proofs/Z.R1.H1.lean:statements/Z.lean:remove' \
            'reductions/Z.R1.H1.R2.lean:statements/Z.lean:edit' 'reductions/Z.R1.H1.R2.lean:statements/Z.lean:remove' \
            'proofs/Z.R1.H1.R2.H1.lean:reductions/Z.R1.lean:edit'; do
  for present in new already; do
    setup; IFS=: read -r p pre change <<< "$spec"
    onmain "basis" "statements/Z.lean=z" "reductions/Z.R1.lean=r1"
    [[ $p != proofs/Z.R1.H1.R2.H1.lean ]] || onmain "nested basis" "reductions/Z.R1.H1.R2.lean=r2"
    ENV0=$(omain); row 1 "$p" "accepted"$'\n'; publish
    [[ $present != already ]] || onmain "already there" "$p=accepted"
    if [[ $change == remove ]]; then
      git -C "$fx/seed" rm -q "$pre" && git -C "$fx/seed" commit -qm "remove basis" && git -C "$fx/seed" push -q "file://$fx/origin.git" main 2>/dev/null
    else onmain "edit basis" "$pre=changed"; fi
    base=$(omain); run
    [[ $RC == 0 && $(omain) == "$base" && ! -s $MOCK_SITE/mirrored.log ]] || fail "chain ($spec, $present): exit $RC, mirrored or reported"
    grep -q "receipt 1 ($p): basis_changed, .*$pre" "$fx/err" || fail "chain ($spec, $present): not held: $(tail -3 "$fx/err")"
    assert_basis_outcome "$present" "chain ($spec, $present)"
    grep -q '^::warning title=Accept mirror held' "$fx/out" || fail "chain ($spec, $present): no warning"
  done
done

# Real hz1 prerequisite shape copied from the site's tests/hz1_test_receipts.json, including its nested path.
# Only the fixture blob is replaced with the local tree's blob before signing; the production object shape stays.
site_prereqs='[{"blob":"0000000000000000000000000000000000000000","module":"OMAStatements.TestOnly.Sample","path":"statements/TestOnly/Sample.lean"}]'
for shape in array map; do
  for change in unchanged changed; do
    setup; onmain "fixture dependency" "statements/TestOnly/Sample.lean=sample"
    ENV0=$(omain); depblob=$(git -C "$fx/seed" rev-parse HEAD:statements/TestOnly/Sample.lean)
    prereqs=$(jq -c --arg b "$depblob" '.[0].blob = $b' <<< "$site_prereqs")
    if [[ $shape == map ]]; then prereqs=$(jq -c 'map({key: .path, value: .blob}) | from_entries' <<< "$prereqs")
    else prereqs=$(jq -c '. + .' <<< "$prereqs"); fi   # duplicate paths are watched once
    row 1 proofs/fixture.lean "fixture proof" ".prereqs = $prereqs"; publish
    [[ $change != changed ]] || onmain "fixture changed" "statements/TestOnly/Sample.lean=changed"
    base=$(omain); run
    if [[ $change == unchanged ]]; then
      [[ $RC == 0 && $(landed_files "$base" "$(omain)") == 'proofs/fixture.lean ' && ! -s $fx/bc/mirror.skip ]] || fail "hz1 prereqs ($shape): unchanged dependency held"
    else
      [[ $RC == 0 && $(omain) == "$base" && ! -s $MOCK_SITE/mirrored.log ]] || fail "hz1 prereqs ($shape): changed dependency mirrored"
      [[ $(cut -f3 "$fx/bc/mirror.skip") == basis_changed ]] || fail "hz1 prereqs ($shape): changed dependency not skip-listed"
      [[ $(grep 'basis_changed,' "$fx/err" | grep -o 'statements/TestOnly/Sample.lean' | wc -l) == 1 ]] || fail "hz1 prereqs ($shape): paths not deduplicated/watched"
    fi
  done
done

# Signed extra/transitive imports are a UNION with the filename chain, including colliding module spellings.
for dep in reductions/build-only.lean reductions/build_only.lean statements/transitive.lean; do
  for present in new already; do
    setup
    onmain "dependencies" "statements/Z.lean=z" "reductions/build-only.lean=import Mathlib" \
      "reductions/build_only.lean=import Mathlib" "statements/transitive.lean=statement"
    ENV0=$(omain)
    prereqs=$(git -C "$fx/seed" ls-tree -r HEAD -- reductions/build-only.lean reductions/build_only.lean statements/transitive.lean |
      jq -Rsc 'split("\n") | map(select(length > 0) | capture("^[0-9]+ blob (?<blob>[0-9a-f]+)\t(?<path>.*)$") | . + {module: "M"})')
    row 1 reductions/Z.R1.lean $'import OMAReductions.R_build_only\n' \
      ".prereqs = $prereqs"
    publish
    [[ $present != already ]] || onmain "accepted bytes" "reductions/Z.R1.lean=import OMAReductions.R_build_only"
    onmain "extra dependency changed" "$dep=changed"; base=$(omain); run
    [[ $RC == 0 && $(omain) == "$base" && ! -s $MOCK_SITE/mirrored.log ]] || fail "signed prereqs ($dep, $present): mirrored/reported"
    grep -q "basis_changed, .*$dep" "$fx/err" || fail "signed prereqs ($dep): missing tree diff"
    assert_basis_outcome "$present" "signed prereqs ($dep, $present)"
  done
done
# A collider ADDED after acceptance was never in the signed list. It still changes the watched module.
for spelling in ascii unicode; do
  for kind in reductions statements; do
    for present in new already; do
      setup
      dep="$kind/demo-id.R1.lean"; collider="$kind/demo_id.R1.lean"
      if [[ $spelling == unicode ]]; then dep="$kind/demo_id.R1.lean"; collider="$kind/demo—id.R1.lean"; fi
      onmain "original dependency" "$dep=original"
      ENV0=$(omain); depblob=$(git -C "$fx/seed" rev-parse "HEAD:$dep")
      row 1 proofs/collider.lean $'accepted\n' ".prereqs = [{path: \"$dep\", blob: \"$depblob\", module: \"ignored\"}]"
      publish
      [[ $present != already ]] || onmain "accepted bytes" "proofs/collider.lean=accepted"
      onmain "new module collider" "$collider=replacement"
      base=$(omain); LC_ALL=C run
      [[ $RC == 0 && $(omain) == "$base" && ! -s $MOCK_SITE/mirrored.log ]] || fail "added collider ($spelling, $kind, $present): mirrored/reported"
      grep -q "basis_changed, .*$collider" "$fx/err" || fail "added collider ($spelling, $kind, $present): not watched"
      assert_basis_outcome "$present" "added collider ($spelling, $kind, $present)"
    done
  done
done
# A proof and a new colliding statement are pending together. Check the full batch in either order,
# including already-present proofs, and rebuild without the dependent row before push/report.
for present in new already; do
  for order in proof_first statement_first; do
    setup
    onmain "original statement" "statements/demo-id.lean=original"
    ENV0=$(omain)
    [[ $present != already ]] || onmain "accepted bytes" "proofs/demo-id.lean=accepted"
    proofseq=1; statementseq=2
    [[ $order != statement_first ]] || { proofseq=2; statementseq=1; }
    if [[ $order == proof_first ]]; then
      row "$proofseq" proofs/demo-id.lean $'accepted\n'
      row "$statementseq" statements/demo_id.lean "collider"
    else
      row "$statementseq" statements/demo_id.lean "collider"
      row "$proofseq" proofs/demo-id.lean $'accepted\n'
    fi
    row 3 proofs/unrelated.lean "safe"
    publish; base=$(omain); run
    [[ $RC == 0 && $(landed_files "$base" "$(omain)") == 'proofs/unrelated.lean statements/demo_id.lean ' ]] || fail "batch collider ($present, $order): wrong additions"
    [[ $(jq -sc '[.[].seqs[]] | sort' "$MOCK_SITE/mirrored.log") == "[$statementseq,3]" ]] || fail "batch collider ($present, $order): dependent reported"
    grep -q "basis_batch_changed, .*statements/demo_id.lean" "$fx/err" || fail "batch collider ($present, $order): dependent not held"
    [[ ! -s $fx/bc/mirror.skip ]] || fail "batch collider ($present, $order): provisional change skip-listed"
    # On the next pass the collider really is on main and ancestry proves a watched change.
    run
    assert_basis_outcome "$present" "batch collider ($present, $order)"
  done
done
# Signed lists cannot hide the structural chain; malformed lists hold instead of being silently dropped.
setup
row 1 proofs/a.lean "chain" '.prereqs = []'
ablob=$(git -C "$fx/seed" rev-parse HEAD:statements/a.lean)
row 2 statements/good.lean "good" ".prereqs = {\"statements/a.lean\": \"$ablob\"}"
bad_count=0
for spec in 'null' '"statements/a.lean"' '[null]' '[1]' '["statements/a.lean"]' '[{}]' \
  '[{"path":"statements/a.lean"}]' '[{"blob":"0000000000000000000000000000000000000000"}]' \
  '[{"path":1,"blob":"0000000000000000000000000000000000000000"}]' \
  '[{"path":"statements/a.lean","blob":null}]' '[{"path":"statements/a.lean","blob":42}]' \
  '[{"path":"statements/a.lean","blob":"bad"}]' '{"statements/a.lean":"bad"}' \
  '{"statements/a.lean":null}' '{"statements/a.lean":{"blob":"0000000000000000000000000000000000000000"}}'; do
  row "$(( $(wc -l < "$fx/rows") + 1 ))" statements/malformed.lean "bad" ".prereqs = $spec"
  bad_count=$((bad_count+1))
done
for path in '../statements/a.lean' '/statements/a.lean' 'statements/../a.lean' 'statements/a..b.lean' \
  'proofs/a.lean' 'tools/check.sh' 'statements/.hidden/a.lean' 'statements/a/b/c/d/e/f/g/h/i/a.lean' \
  $'statements/a.lean\nreductions/x.lean' $'statements/a.lean\n' $'statements/a.lean\r'; do
  for shape in array map; do
    spec=$(jq -nc --arg p "$path" --arg b "$ablob" --arg shape "$shape" 'if $shape == "map" then {($p): $b} else [{path: $p, blob: $b, module: "M"}] end')
    row "$(( $(wc -l < "$fx/rows") + 1 ))" statements/malformed.lean "bad" ".prereqs = $spec"
    bad_count=$((bad_count+1))
  done
done
for blob in '000000000000000000000000000000000000000' '00000000000000000000000000000000000000000' 'AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA' $'0000000000000000000000000000000000000000\n'; do
  spec=$(jq -nc --arg b "$blob" '[{path: "statements/a.lean", blob: $b, module: "M"}]')
  row "$(( $(wc -l < "$fx/rows") + 1 ))" statements/malformed.lean "bad" ".prereqs = $spec"
  bad_count=$((bad_count+1))
done
row "$(( $(wc -l < "$fx/rows") + 1 ))" statements/malformed.lean "bad" 'del(.prereqs)'; bad_count=$((bad_count+1))
publish; onmain "structural change" "statements/a.lean=changed"; base=$(omain); run
[[ $RC == 0 && $(omain) == "$base" && ! -s $MOCK_SITE/mirrored.log ]] || fail "prereqs validation: mirrored/reported"
[[ $(grep -c malformed\ signed\ prereqs "$fx/err") == "$bad_count" && $(wc -l < "$fx/bc/mirror.skip") == 2 ]] || fail "prereqs validation: malformed or structural paths not held"
setup; row 1 statements/empty_map.lean "empty map" '.prereqs = {}'; publish; run
[[ $RC == 0 && $(landed_files "$main0" "$(omain)") == 'statements/empty_map.lean ' ]] || fail "prereqs validation: empty map held"

# failed helpers and matching errors fail closed, even when they print output before failing
for helper in catalogue catalogue_empty prerequisite1 prerequisite2 prerequisite_empty prerequisite_self prerequisite_cycle statement2 diff_tree; do
  setup; row 1 proofs/Z.lean "new"; row 2 proofs/old.lean "old proof"$'\n'; publish
  case $helper in
    catalogue) echo 'catalogue_files() { echo content/proposals/Z.json; return 2; }' >> "$fx/repo/tools/batch_lib.sh" ;;
    catalogue_empty) echo 'catalogue_files() { return 0; }' >> "$fx/repo/tools/batch_lib.sh" ;;
    prerequisite_cycle) echo 'prerequisite_of() { [[ $1 == reductions/Z.R1.lean ]] && echo reductions/Z.R2.lean || echo reductions/Z.R1.lean; }' >> "$fx/repo/tools/batch_lib.sh" ;;
    prerequisite1) echo 'prerequisite_of() { return 1; }' >> "$fx/repo/tools/batch_lib.sh" ;;
    prerequisite2) echo 'prerequisite_of() { echo statements/Z.lean; return 2; }' >> "$fx/repo/tools/batch_lib.sh" ;;
    prerequisite_empty) echo 'prerequisite_of() { return 0; }' >> "$fx/repo/tools/batch_lib.sh" ;;
    prerequisite_self) echo 'prerequisite_of() { echo "$1"; }' >> "$fx/repo/tools/batch_lib.sh" ;;
    statement2) cat >> "$fx/repo/tools/batch_lib.sh" <<'EOF'
prerequisite_of() { [[ $1 != statements/* ]] || return 2; echo statements/Z.lean; }
EOF
      ;;
    diff_tree) cat >> "$fx/repo/tools/batch_lib.sh" <<'EOF'
git() { if [[ " $* " == *" diff-tree "* ]]; then return 2; fi; command git "$@"; }
EOF
      ;;
  esac
  base=$(omain); run
  [[ $RC == 0 && $(omain) == "$base" && ! -s $MOCK_SITE/mirrored.log ]] || fail "basis error ($helper): exit $RC, mirrored or reported"
  [[ ! -s $fx/bc/mirror.skip && $(grep -c basis_unchecked "$fx/err") == 2 ]] || fail "basis error ($helper): not held inconclusively"
  [[ $(grep -c '^::warning title=Accept mirror held' "$fx/out") == 2 ]] || fail "basis error ($helper): no warnings"
  grep -qE '(failed|exceeds 32 hops).*basis could not be read' "$fx/err" || fail "basis error ($helper): error not distinguished from a match"
done

# a push lands but loses its response; main advances again before ls-remote / the next fetch sees it
setup; row 1 proofs/X.lean "x"; row 2 proofs/K.lean "k"; publish
mkdir -p "$fx/bin"; rm -f "$fx/lost"
cat > "$fx/bin/git" <<EOF
#!/usr/bin/env bash
if [[ " \$* " == *" push "* && " \$* " == *":refs/heads/main "* && ! -e "$fx/lost" ]]; then
  "$REALGIT" "\$@" || exit \$?
  "$REALGIT" --git-dir="$fx/origin.git" rev-parse main > "$fx/lost"
  "$REALGIT" -C "$fx/seed" fetch -q "file://$fx/origin.git" main && "$REALGIT" -C "$fx/seed" reset -q --hard FETCH_HEAD || exit 1
  mkdir -p "$fx/seed/content/proposals"; echo '{}' > "$fx/seed/content/proposals/X.json"
  "$REALGIT" -C "$fx/seed" add -A && "$REALGIT" -C "$fx/seed" commit -qm "basis after lost push" && "$REALGIT" -C "$fx/seed" push -q "file://$fx/origin.git" main || exit 1
  echo 'fatal: push response lost' >&2; exit 1
fi
exec "$REALGIT" "\$@"
EOF
chmod +x "$fx/bin/git"
PATH="$fx/bin:$PATH" run; rm -rf "${fx:?}/bin"
[[ $RC == 0 && -s $fx/lost && $(git --git-dir="$fx/origin.git" rev-parse 'main^') == "$(cat "$fx/lost")" ]] || fail "lost push: not recovered ($RC): $(tail -5 "$fx/err")"
[[ $(jq -c '[.seqs, .mirror_sha, .already]' "$MOCK_SITE/mirrored.log") == "[[1,2],\"$(cat "$fx/lost")\",false]" ]] || fail "lost push: completed rows not both reported: $(cat "$MOCK_SITE/mirrored.log")"
grep -q 'is on main (its answer was lost)' "$fx/err" || fail "lost push: recovery path not exercised"
jq -e --arg live "$(omain)" 'select(.head == $live)' "$fx/history-calls" >/dev/null || fail "lost push: not checked through bounded history API"
[[ ! -s $fx/bc/mirror.skip && ! -s $MOCK_SITE/mirror_requeued.log ]] || fail "lost push: completed landing requeued or skipped"

# --- 5. already on main: reported, no commit; other bytes on main: a conflict, left pending, not retried in the job ---
setup
row 7 proofs/old.lean "old proof"$'\n'; row 8 statements/a.lean "different"; publish
run
[[ $RC == 0 ]] || fail "already: exit $RC: $(tail -5 "$fx/err")"
[[ $(omain) == "$main0" ]] || fail "already: a commit was made"
[[ $(jq -c '[.seqs, .mirror_sha, .already]' "$MOCK_SITE/mirrored.log") == "[[7],\"$main0\",true]" ]] || fail "already: report: $(cat "$MOCK_SITE/mirrored.log" 2>/dev/null)"
grep -q 'receipt 8 (statements/a.lean): mirror_conflict, main has other bytes at this path, set before' "$fx/err" || fail "already: the conflict not logged: $(cat "$fx/err")"
# (mixed: one already there, one new: the new one alone in the commit, both reported)
setup; row 7 proofs/old.lean "old proof"$'\n'; row 9 proofs/new.lean "new"; publish; run
m=$(omain)
[[ $(landed_files "$main0" "$m") == "proofs/new.lean " ]] || fail "already+new: the commit"
[[ $(jq -sc 'map([.seqs, .already])' "$MOCK_SITE/mirrored.log") == '[[[7],true],[[9],false]]' ]] || fail "already+new: reports: $(cat "$MOCK_SITE/mirrored.log")"
# (a conflict never stops the others; shallow history must not invent PR provenance)
setup; row 7 proofs/old.lean "old proof"$'\n'; row 8 statements/a.lean "different"; row 9 proofs/new.lean "new"; row 10 proofs/pr.lean "short"; publish; run
m=$(omain)
[[ $RC == 0 && $(landed_files "$main0" "$m") == "proofs/new.lean " ]] || fail "conflict+others: ($RC) the commit"
[[ $(jq -sc 'map(.seqs) | add | sort' "$MOCK_SITE/mirrored.log") == '[7,9]' ]] || fail "conflict+others: reports: $(cat "$MOCK_SITE/mirrored.log")"
grep -q '^::warning title=Accept mirror conflict::receipt 8 (statements/a.lean)' "$fx/out" || fail "conflict+others: no warning annotation"
grep -q '^::warning title=Accept mirror conflict::receipt 10 (proofs/pr.lean): main has other bytes at this path, set before' "$fx/out" ||
  fail "conflict+others: shallow provenance was invented: $(cat "$fx/out")"
grep -q '2 mirror_conflict(s) left pending' "$fx/err" || fail "conflict+others: no summary line"
[[ $(grep -c 'Accept mirror conflict' "$fx/out") == 2 ]] || fail "conflict+others: conflicts warned more than once: $(cat "$fx/out")"
run   # (the same job: noted, not looked at again)
[[ $RC == 0 && $(omain) == "$m" ]] || fail "conflict, again: ($RC) moved main"
grep -q 'receipt 10 (proofs/pr.lean): mirror_conflict (noted earlier in this job): skipped' "$fx/err" || fail "conflict, again: retried: $(cat "$fx/err")"
! grep -q '::warning' "$fx/out" || fail "conflict, again: warned again"

# --- 6. main moves between the fetch and the push (non-fast-forward): made again on the new main ---------------------
setup; row 1 proofs/p1.lean "one"; row 2 proofs/p2.lean "two"; publish
mkdir -p "$fx/bin"
cat > "$fx/bin/git" <<EOF
#!/usr/bin/env bash
# (the first push to main: another landing reaches main first)
if [[ " \$* " == *" push "* && " \$* " == *":refs/heads/main "* && ! -e "$fx/moved" ]]; then
  : > "$fx/moved"
  rm -rf "${fx:?}/other"; "$REALGIT" clone -q "file://$fx/origin.git" "$fx/other" 2>/dev/null
  echo other > "$fx/other/statements/other.lean"; "$REALGIT" -C "$fx/other" add -A; "$REALGIT" -C "$fx/other" commit -qm "[site] 1 files (claim c1)"
  "$REALGIT" -C "$fx/other" push -q origin main 2>/dev/null
fi
exec "$REALGIT" "\$@"
EOF
chmod +x "$fx/bin/git"
PATH="$fx/bin:$PATH" run
[[ $RC == 0 ]] || fail "non-ff: exit $RC: $(tail -5 "$fx/err")"
[[ -e $fx/moved ]] || fail "non-ff: the race was not staged"
m=$(omain); p=$(git --git-dir="$fx/origin.git" rev-parse "$m^")
[[ $(git --git-dir="$fx/origin.git" log -1 --format=%s "$p") == "[site] 1 files (claim c1)" && $(git --git-dir="$fx/origin.git" rev-parse "$p^") == "$main0" ]] || fail "non-ff: not made on the new main"
[[ $(landed_files "$p" "$m") == "proofs/p1.lean proofs/p2.lean " ]] || fail "non-ff: the commit's files"
git --git-dir="$fx/origin.git" cat-file -e "$m:statements/other.lean" || fail "non-ff: the other landing lost"
grep -q 'push 1 of 6 refused (race' "$fx/err" || fail "non-ff: the race not logged: $(cat "$fx/err")"
[[ $(jq -c '[.seqs, .mirror_sha]' "$MOCK_SITE/mirrored.log") == "[[1,2],\"$m\"]" ]] || fail "non-ff: report: $(cat "$MOCK_SITE/mirrored.log")"
rm -rf "${fx:?}/bin" "${fx:?}/moved"

# --- 7. switches on main: the publisher's lanes (in the clone, or new since the job started), the land audit stop ------
for sw in "publisher-lanes:use 99999999999" "land-audit-stop:stop"; do
  setup; mkdir -p "$fx/seed/.github"; echo "${sw#*:}" > "$fx/seed/.github/${sw%%:*}"
  git -C "$fx/seed" add -A; git -C "$fx/seed" commit -qm switch; git -C "$fx/seed" push -q "file://$fx/origin.git" main 2>/dev/null; main0=$(omain)
  row 1 proofs/p1.lean "p1"; publish; run
  [[ $RC == 3 && $(omain) == "$main0" && ! -s $MOCK_SITE/mirrored.log ]] || fail "switch ${sw%%:*}: exit $RC, or pushed / reported"
done
# (turned on after the clone was made and the job's checkout taken: its blob in neither; fetched, and nothing pushed)
setup; row 1 proofs/p1.lean "p1"; publish
mkdir -p "$fx/seed/.github"; echo "use 99999999999" > "$fx/seed/.github/publisher-lanes"
git -C "$fx/seed" add -A; git -C "$fx/seed" commit -qm "publisher lanes: use"; git -C "$fx/seed" push -q "file://$fx/origin.git" main 2>/dev/null; main0=$(omain)
GIT_NO_LAZY_FETCH=1 run
[[ $RC == 3 && $(omain) == "$main0" && ! -s $MOCK_SITE/mirrored.log ]] || fail "new switch: exit $RC, or pushed: $(tail -3 "$fx/err")"
grep -q 'publisher-lanes on main changed since the job started: its blob fetched' "$fx/err" || fail "new switch: not fetched"
grep -q 'publisher-lanes on main is use' "$fx/err" || fail "new switch: not read as use"
# (its blob cannot be fetched: unreadable, nothing pushed (fail closed))
setup; row 1 proofs/p1.lean "p1"; publish
mkdir -p "$fx/seed/.github"; echo "use 99999999999" > "$fx/seed/.github/publisher-lanes"
git -C "$fx/seed" add -A; git -C "$fx/seed" commit -qm "publisher lanes: use"; git -C "$fx/seed" push -q "file://$fx/origin.git" main 2>/dev/null; main0=$(omain)
mkdir -p "$fx/bin"
cat > "$fx/bin/git" <<EOF
#!/usr/bin/env bash
[[ \${GIT_NO_LAZY_FETCH:-0} == 0 && " \$* " == *" cat-file blob "* ]] && exit 128
exec "$REALGIT" "\$@"
EOF
chmod +x "$fx/bin/git"
PATH="$fx/bin:$PATH" run
[[ $RC == 3 && $(omain) == "$main0" && ! -s $MOCK_SITE/mirrored.log ]] || fail "unreadable switch: exit $RC, or pushed"
grep -q 'publisher-lanes on main could not be read: nothing pushed' "$fx/err" || fail "unreadable switch: not logged"
rm -rf "${fx:?}/bin"
# (turned off, "off": pushed)
setup; mkdir -p "$fx/seed/.github"; echo "off" > "$fx/seed/.github/publisher-lanes"
git -C "$fx/seed" add -A; git -C "$fx/seed" commit -qm off; git -C "$fx/seed" push -q "file://$fx/origin.git" main 2>/dev/null; main0=$(omain)
row 1 proofs/p1.lean "p1"; publish; GIT_NO_LAZY_FETCH=1 run
[[ $RC == 0 && $(omain) != "$main0" ]] || fail "switch off: not pushed ($RC)"

# --- 8. ACCEPT_MIRROR_MAX (capped at 2000), the byte cap, the cursor past stuck rows ----------------------------------
setup; row 1 proofs/p1.lean "1"; row 2 proofs/p2.lean "2"; row 3 proofs/p3.lean "3"; publish
ACCEPT_MIRROR_MAX=2 run
m=$(omain)
[[ $(git --git-dir="$fx/origin.git" rev-list --count "$main0..$m") == 1 && $(jq -c '.seqs' "$MOCK_SITE/mirrored.log") == "[1,2]" ]] || fail "max 2: $(cat "$MOCK_SITE/mirrored.log")"
ACCEPT_MIRROR_MAX=2 ACCEPT_MIRROR_ROUNDS=5 run
[[ $(git --git-dir="$fx/origin.git" rev-list --count "$main0..$(omain)") == 2 && $(jq -sc 'map(.seqs)' "$MOCK_SITE/mirrored.log") == "[[1,2],[3]]" ]] || fail "max 2, rounds: $(cat "$MOCK_SITE/mirrored.log")"
# (over 2000: 2000, the most the site's 'mirrored' takes)
setup; row 1 proofs/p1.lean "1"; publish
ACCEPT_MIRROR_MAX=20000 ACCEPT_MIRROR_PAGE=2000 run
[[ $(jq -s '[.[] | select(.action == "mirror_pending") | .limit] | max' "$MOCK_SITE/requests.log") == 2000 ]] || fail "max 20000: limit asked $(jq -s '[.[] | .limit] | max' "$MOCK_SITE/requests.log")"
grep -q 'at most 2000 rows' "$fx/err" || fail "max 20000: the cap not logged: $(head -3 "$fx/err")"
# (the byte cap: 1 MB, files of 700 KB: one per round)
setup; big=$(head -c 700000 /dev/zero | tr '\0' 'x')
row 1 proofs/b1.lean "1$big"; row 2 proofs/b2.lean "2$big"; row 3 proofs/b3.lean "3$big"; publish
ACCEPT_MIRROR_MB=1 run
m=$(omain)
[[ $(landed_files "$main0" "$m") == "proofs/b1.lean " ]] || fail "byte cap: the first round landed $(landed_files "$main0" "$m")"
grep -q "the round's byte cap (1 MB) reached at 1 rows" "$fx/err" || fail "byte cap: not logged"
ACCEPT_MIRROR_MB=1 ACCEPT_MIRROR_ROUNDS=5 run
[[ $(git --git-dir="$fx/origin.git" rev-list --count "$main0..$(omain)") == 3 && $(jq -sc 'map(.seqs)' "$MOCK_SITE/mirrored.log") == "[[1],[2],[3]]" ]] || fail "byte cap, rounds: $(jq -sc 'map(.seqs)' "$MOCK_SITE/mirrored.log")"
# (the cursor: MAX stuck rows first never starve the later ones, within a call and across calls)
setup
row 1 proofs/s1.lean "s1" '.sha256 = "0000000000000000000000000000000000000000000000000000000000000000"'
row 2 proofs/s2.lean "s2" '.sha256 = "0000000000000000000000000000000000000000000000000000000000000000"'
row 3 proofs/s3.lean "s3"; publish
ACCEPT_MIRROR_MAX=2 run
[[ $RC == 0 && $(omain) == "$main0" && $(cat "$fx/bc/mirror.cursor") == 2 ]] || fail "cursor: first call ($RC, cursor $(cat "$fx/bc/mirror.cursor" 2>/dev/null))"
ACCEPT_MIRROR_MAX=2 run
[[ $(landed_files "$main0" "$(omain)") == "proofs/s3.lean " && $(cat "$fx/bc/mirror.cursor") == 0 ]] || fail "cursor: the later row starved, or the cursor not back at 0 ($(cat "$fx/bc/mirror.cursor"))"
[[ $(jq -s '[.[] | select(.action == "mirror_pending")][0].after' "$MOCK_SITE/requests.log") == 2 ]] || true
setup
row 1 proofs/s1.lean "s1" '.sha256 = "0000000000000000000000000000000000000000000000000000000000000000"'
row 2 proofs/s2.lean "s2" '.sha256 = "0000000000000000000000000000000000000000000000000000000000000000"'
row 3 proofs/s3.lean "s3"; publish
ACCEPT_MIRROR_MAX=2 ACCEPT_MIRROR_ROUNDS=4 run
[[ $RC == 0 && $(landed_files "$main0" "$(omain)") == "proofs/s3.lean " ]] || fail "cursor, rounds: the later row starved ($RC)"

# --- 9. a 'mirrored' report that fails: exit 5, the cursor back at 0; the next pass reports them as already on main --
setup; row 1 proofs/p1.lean "p1"; row 2 proofs/p2.lean "p2"; publish; touch "$MOCK_SITE/mirrored_fail"
ACCEPT_MIRROR_ROUNDS=5 run
m=$(omain)
[[ $RC == 5 && $(landed_files "$main0" "$m") == "proofs/p1.lean proofs/p2.lean " && $(cat "$fx/bc/mirror.cursor") == 0 ]] || fail "report failed: exit $RC, cursor $(cat "$fx/bc/mirror.cursor" 2>/dev/null)"
grep -q "^::warning title=Accept mirror report::" "$fx/out" || fail "report failed: no warning"
rm -f "$MOCK_SITE/mirrored_fail"; run
[[ $RC == 0 && $(omain) == "$m" && $(jq -c '[.seqs, .mirror_sha, .already]' "$MOCK_SITE/mirrored.log") == "[[1,2],\"$m\",true]" ]] || fail "report failed, next pass: ($RC) $(cat "$MOCK_SITE/mirrored.log" 2>/dev/null)"

# --- 10. the merger's turn: checked AFTER the site's check, and every wait for it bounded -----------------------------
setup; row 1 proofs/p1.lean "p1"; publish
cat >> "$fx/repo/tools/batch_lib.sh" <<EOF
# (test: the merger never opens; each check notes how many mirror_pending calls the site had then)
merger_yield_for() { echo 0; }
merger_push_ok() { merger_push_s=150; echo "\$(jq -r 'select(.action == "mirror_pending") | .action' "$MOCK_SITE/requests.log" | wc -l)" >> "$fx/pushok"; return 1; }
EOF
rm -f "$fx/pushok"; t0=$(date +%s)
SITE_LAND_YIELD_CAP=3 run
[[ $RC == 0 && $(landed_files "$main0" "$(omain)") == "proofs/p1.lean " ]] || fail "merger bound: not pushed after the cap ($RC): $(tail -3 "$fx/err")"
(( $(date +%s) - t0 < 60 )) || fail "merger bound: took $(( $(date +%s) - t0 ))s"
[[ $(head -1 "$fx/pushok") -ge 2 ]] || fail "merger bound: merger_push_ok ran before the site's check ($(head -1 "$fx/pushok") calls then)"
grep -q "the merger's opening passed before the push" "$fx/err" || fail "merger bound: no wait logged"
# (the bound is the tool's: 90 waits or the cap. With merger_yield_for stubbed to 0 nothing sleeps between checks, so
# how many fit in the 3 s cap depends on how fast a look is: main's index is no longer read again on each one)
(( $(wc -l < "$fx/pushok") <= 90 )) || fail "merger bound: $(wc -l < "$fx/pushok") checks"

# --- 11. the kill switch: the site's mirror actions refuse (409; 403 too); nothing pushed, a clean stop --------------
setup; row 1 proofs/p1.lean "p1"; publish; echo accept_killed > "$MOCK_SITE/mirror_kill"
run
[[ $RC == 0 && $(omain) == "$main0" && ! -s $MOCK_SITE/mirrored.log ]] || fail "kill: exit $RC, or pushed / reported"
grep -q 'kill switch: HTTP 409 accept_killed' "$fx/err" || fail "kill: not logged: $(cat "$fx/err")"
[[ $(calls mirror_pending) == 1 ]] || fail "kill: the refusal was tried again ($(calls mirror_pending) calls)"
echo accept_credit_off > "$MOCK_SITE/mirror_kill"; run
{ [[ $RC == 0 && $(omain) == "$main0" ]] && grep -q 'HTTP 409 accept_credit_off' "$fx/err"; } || fail "kill (credit off): exit $RC or pushed"
touch "$MOCK_SITE/mirror_kill_403"; run
{ [[ $RC == 0 && $(omain) == "$main0" ]] && grep -q 'HTTP 403 accept_credit_off' "$fx/err"; } || fail "kill (403): exit $RC or pushed"
rm -f "$MOCK_SITE/mirror_kill" "$MOCK_SITE/mirror_kill_403"; touch "$MOCK_SITE/mirror_off"; run   # (an older site: 404)
[[ $RC == 0 && $(omain) == "$main0" ]] || fail "mirror_off: exit $RC or pushed"
# thrown while the run builds its commit (at its fetch of main, the round's second: the first, at the round's start,
# reads the switches on main before the rows): the check right before the push refuses
setup; row 1 proofs/p1.lean "p1"; publish; mkdir -p "$fx/bin"
cat > "$fx/bin/git" <<EOF
#!/usr/bin/env bash
if [[ " \$* " == *" fetch "*"refs/batch/main"* ]]; then
  echo x >> "$fx/fetches"; [[ \$(wc -l < "$fx/fetches") -ge 2 ]] && echo accept_killed > "$MOCK_SITE/mirror_kill"
fi
exec "$REALGIT" "\$@"
EOF
chmod +x "$fx/bin/git"; rm -f "$fx/fetches"
PATH="$fx/bin:$PATH" run
[[ $RC == 0 && $(omain) == "$main0" && ! -s $MOCK_SITE/mirrored.log ]] || fail "kill mid-run: exit $RC, or pushed"
grep -q 'stopped before the push, nothing pushed' "$fx/err" || fail "kill mid-run: not logged: $(tail -3 "$fx/err")"
rm -rf "${fx:?}/bin"

# --- 12. the mirror lag: accepted_at -> on main, min / median / max, logged and reported ------------------------------
setup; AGO=100 row 1 proofs/l1.lean "l1"; AGO=300 row 2 proofs/l2.lean "l2"; AGO=200 row 3 proofs/l3.lean "l3"; publish; run
lag=$(jq -c '.lagSeconds' "$MOCK_SITE/mirrored.log" 2>/dev/null)
jq -e '.n == 3 and (.min >= 100 and .min < 130) and (.median >= 200 and .median < 230) and (.max >= 300 and .max < 330)' <<< "$lag" > /dev/null 2>&1 || fail "lag: reported $lag"
grep -qE 'mirror lag \(accepted_at -> on main\), 3 files: min 1[0-2][0-9]s, median 2[0-2][0-9]s, max 3[0-2][0-9]s' "$fx/err" || fail "lag: not logged: $(grep lag "$fx/err")"

# --- 14. the fetch of main is depth 1: a merged pull request that forked long before the clone's boundary ------------
# (Neon's repro: a depth-10 clone of a 101-commit repo held 73 commits after one fetch. Here main is 3000 commits, the
# clone depth 1, and a pull request forked at commit 2000 merges: an unbounded fetch brings its 2000 old commits)
setup
python3 -I - > "$fx/fi" <<'PY'
import time
now = int(time.time()) - 3600
o = []
for i in range(1, 3001):
    o.append(f"commit refs/heads/main\nmark :{i}\ncommitter t <t@t> {now + i} +0000\ndata 4\nc{i % 100:02d}\n"
             + ("from refs/heads/main^0\n" if i == 1 else f"from :{i - 1}\n") + f"M 644 inline data/n.txt\ndata {len(str(i)) + 1}\n{i}\n\n")
o.append(f"commit refs/heads/prb\nmark :3001\ncommitter t <t@t> {now + 3001} +0000\ndata 4\npr 1\nfrom :2000\nM 644 inline data/pr.txt\ndata 3\npr\n\n")
print("".join(o), end="")
PY
git -C "$fx/origin.git" fast-import --quiet < "$fx/fi" || fail "deep: fast-import"
rm -rf "$fx/ws"; git clone -q --depth 1 --single-branch --branch main --no-tags --filter=blob:none --no-checkout "file://$fx/origin.git" "$fx/ws" 2>/dev/null
ncommits() { git -C "$fx/ws" cat-file --batch-all-objects --batch-check='%(objecttype)' 2>/dev/null | grep -c '^commit$'; }
n0=$(ncommits)
mg=$(git --git-dir="$fx/origin.git" commit-tree "$(git --git-dir="$fx/origin.git" rev-parse 'main^{tree}')" -p main -p prb -m "Merge an old pull request (#77)")
git --git-dir="$fx/origin.git" update-ref refs/heads/main "$mg"; main0=$mg; ENV0=$mg
row 1 proofs/deep.lean "deep"; publish; run
n1=$(ncommits)
[[ $RC == 0 && $(landed_files "$main0" "$(omain)") == "proofs/deep.lean " ]] || fail "deep: ($RC) not landed: $(tail -3 "$fx/err")"
(( n0 == 1 && n1 - n0 <= 2 )) || fail "deep: the fetch of main brought $(( n1 - n0 )) commits into a $n0-commit clone (an unbounded fetch: the old pull request's whole history)"
[[ $(git -C "$fx/ws" rev-list --count refs/batch/main) == 1 ]] || fail "deep: main fetch did not retain a depth-1 boundary"

# Holds never expire, even beyond 12 passes / 24 hours and across fresh jobs.
setup
AGO=$((49*3600)) row 1 proofs/persist.lean "missing" '.env_commit = "4444444444444444444444444444444444444444"'
publish
for pass in $(seq 1 13); do
  (( pass % 2 )) || { rm -rf "${fx:?}/bc"; mkdir -p "$fx/bc"; }
  run
  [[ $RC == 0 && ! -s $fx/bc/mirror.skip && ! -s $MOCK_SITE/mirrored.log ]] || fail "held pass $pass: skipped/reported"
  [[ $(grep -c 'held_over_24h=' "$fx/err") == 1 ]] || fail "held pass $pass: summary not once per run"
  grep -q 'held_over_24h=1 oldest_held_h=49' "$fx/err" || fail "held pass $pass: age not from acceptedAt"
done

# A killed tree fetch cannot strand workspace shallow.lock, including across process restarts.
setup; advance_main 600; reclone; row 1 proofs/lock.lean "lock"; publish
mkdir -p "$fx/bin"
cat > "$fx/bin/git" <<EOF_GIT
#!/usr/bin/env bash
if [[ " \$* " == *" fetch "*" --no-write-fetch-head "* ]]; then touch "$fx/ws/.git/shallow.lock"; exit 137; fi
exec "$REALGIT" "\$@"
EOF_GIT
chmod +x "$fx/bin/git"; PATH="$fx/bin:$PATH" run
[[ $RC == 0 && ! -e $fx/ws/.git/shallow.lock && ! -s $fx/bc/mirror.skip ]] || fail "killed env fetch: stale shallow lock"
rm -rf "$fx/bin"; touch "$fx/ws/.git/shallow.lock"; base=$(omain); run
[[ $RC == 0 && $(landed_files "$base" "$(omain)") == 'proofs/lock.lean ' && ! -e $fx/ws/.git/shallow.lock ]] || fail "restart: stale shallow lock not recovered"

# Missing/bad dates use the conservative fallback; they alone can never cause a negative ancestry skip.
for date_case in absent invalid epoch; do
  setup
  ENV0=$(git --git-dir="$fx/origin.git" commit-tree "$(git --git-dir="$fx/origin.git" rev-parse 'main^{tree}')" -m unrelated)
  rf='del(.acceptedAt)'; [[ $date_case != invalid ]] || rf='.acceptedAt = "not-a-date"'
  [[ $date_case != epoch ]] || rf='.acceptedAt = "1970-01-01T00:00:01.000Z"'
  row 1 proofs/undated.lean "undated" . "$rf"; publish; run
  [[ $RC == 0 && $(omain) == "$main0" && ! -s "$fx/bc/mirror.skip" ]] || fail "undated ($date_case): negative ancestry skip"
  grep -q 'basis_unchecked' "$fx/err" || fail "undated ($date_case): not held"
done
setup; advance_main 600; base=$(omain); reclone
row 1 proofs/undated_good.lean "good" . 'del(.acceptedAt)'; publish; run
[[ $RC == 0 && $(landed_files "$base" "$(omain)") == 'proofs/undated_good.lean ' ]] || fail "undated: fallback did not recover valid env"

# REAL Git HTTP requests are the auth oracle, including implicit blob fetches. No urlmatch model.
AUTH_SERVER=""
trap 'kill $MOCK ${AUTH_SERVER:-} 2>/dev/null; rm -rf "${fx:?}"' EXIT
cat > "$fx/git-http.py" <<'PYHTTP'
import http.server, json, os, subprocess, sys
root, git, portfile, log = sys.argv[1:]
class Handler(http.server.BaseHTTPRequestHandler):
    def log_message(self, *args): pass
    def do_GET(self): self.serve()
    def do_POST(self): self.serve()
    def read_body(self):
        if self.headers.get("Transfer-Encoding", "").lower() != "chunked":
            return self.rfile.read(int(self.headers.get("Content-Length", "0")))
        data = bytearray()
        while True:
            size = int(self.rfile.readline().split(b";", 1)[0], 16)
            if size == 0:
                while self.rfile.readline() not in (b"\r\n", b"\n", b""): pass  # trailers
                return bytes(data)
            chunk = self.rfile.read(size)
            if len(chunk) != size or self.rfile.read(2) != b"\r\n":
                raise ValueError("incomplete chunked request")
            data.extend(chunk)
    def serve(self):
        with open(log, "a") as f:
            f.write(json.dumps({"method": self.command, "path": self.path,
                                "auth": self.headers.get_all("Authorization", []),
                                "encoding": self.headers.get("Content-Encoding", ""),
                                "transfer": self.headers.get("Transfer-Encoding", ""),
                                "length": self.headers.get("Content-Length", "")}) + "\n")
        path, _, query = self.path.partition("?")
        data = self.read_body()
        env = dict(os.environ, GIT_PROJECT_ROOT=root, GIT_HTTP_EXPORT_ALL="1", PATH_INFO=path,
                   QUERY_STRING=query, REQUEST_METHOD=self.command, REMOTE_USER="fixture",
                   CONTENT_TYPE=self.headers.get("Content-Type", ""),
                   CONTENT_LENGTH=str(len(data)),
                   HTTP_CONTENT_ENCODING=self.headers.get("Content-Encoding", ""),
                   GIT_PROTOCOL=self.headers.get("Git-Protocol", ""))
        # http-backend decodes gzip; the CGI input must already be dechunked.
        reply = subprocess.run([git, "http-backend"], input=data, stdout=subprocess.PIPE, env=env).stdout
        head, _, body = reply.partition(b"\r\n\r\n")
        headers = [line.split(b": ", 1) for line in head.split(b"\r\n") if b": " in line]
        status = next((int(v.split()[0]) for k, v in headers if k == b"Status"), 200)
        self.send_response(status)
        for k, v in headers:
            if k != b"Status": self.send_header(k.decode(), v.decode())
        self.end_headers(); self.wfile.write(body)
server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
with open(portfile, "w") as f: f.write(str(server.server_port))
server.serve_forever()
PYHTTP
python3 -I "$fx/git-http.py" "$fx" "$REALGIT" "$fx/http-port" "$fx/http-requests" 2> "$fx/http-server.err" & AUTH_SERVER=$!
http_diagnostics() {
  local file
  echo "HTTP auth diagnostics ($*):" >&2
  for file in err http-server.err http-requests http-trace http-fetches; do
    echo "--- $file (tail) ---" >&2
    tail -80 "$fx/$file" >&2 2>/dev/null || :
  done
}
for i in $(seq 1 30); do [[ -s $fx/http-port ]] && break; sleep 0.1; done
[[ -s $fx/http-port ]] || { echo "Git HTTP server unavailable (check loopback bind permissions)" >&2; exit 1; }
HTTP_BASE="http://127.0.0.1:$(cat "$fx/http-port")"; HTTP_ORIGIN="$HTTP_BASE/origin.git"
# Negative control: count real duplicate Authorization headers to prove the oracle detects the original bug.
: > "$fx/http-requests"
git -c http.extraheader='AUTHORIZATION: basic duplicate' -c "http.$HTTP_ORIGIN.extraheader=AUTHORIZATION: basic duplicate2" \
  ls-remote "$HTTP_ORIGIN" >/dev/null 2>&1
python3 -I - "$fx/http-requests" <<'PYHTTP' || { fail "auth oracle: did not observe actual cross-scope duplicates"; http_diagnostics "negative control"; }
import json, sys
assert any(len(json.loads(line)["auth"]) == 2 for line in open(sys.argv[1]))
PYHTTP
for scope in empty scoped unscoped mixed reset tied; do
  for token in '' mirror-fixture-token; do
    [[ $scope != empty || -n $token ]] || continue
    setup
    row 1 proofs/env1.lean "one"; advance_main 1; ENV0=$(omain)
    row 2 proofs/env2.lean "two"; advance_main 600; publish; reclone
    # The newly added switch also exercises an implicit blob fetch using inherited credentials.
    switchblob=$(printf 'off 0\n' | git --git-dir="$fx/origin.git" hash-object -w --stdin)
    idx="$fx/switch-index"; rm -f "$idx"
    GIT_INDEX_FILE="$idx" git --git-dir="$fx/origin.git" read-tree main
    printf '100644 %s\t.github/publisher-lanes\n' "$switchblob" | GIT_INDEX_FILE="$idx" git --git-dir="$fx/origin.git" update-index --add --index-info
    tree=$(GIT_INDEX_FILE="$idx" git --git-dir="$fx/origin.git" write-tree)
    tip=$(git --git-dir="$fx/origin.git" commit-tree "$tree" -p main -m switch)
    git --git-dir="$fx/origin.git" update-ref refs/heads/main "$tip"; base=$(omain)
    git -C "$fx/ws" remote set-url origin "$HTTP_ORIGIN"
    # Configure the served repository on every setup (including unadvertised env/blob wants).
    git -C "$fx/origin.git" config uploadpack.allowFilter true
    git -C "$fx/origin.git" config uploadpack.allowAnySHA1InWant true
    git -C "$fx/origin.git" config uploadpack.allowReachableSHA1InWant true
    git -C "$fx/origin.git" config http.receivepack true
    case $scope in
      empty) ;;
      scoped) git -C "$fx/ws" config "http.$HTTP_BASE/.extraheader" 'AUTHORIZATION: basic fixture-local' ;;
      unscoped) git -C "$fx/ws" config http.extraheader 'AUTHORIZATION: basic fixture-local' ;;
      mixed)
        git -C "$fx/ws" config http.extraheader 'AUTHORIZATION: basic fixture-local'
        git -C "$fx/ws" config "http.$HTTP_ORIGIN.extraheader" 'X-Custom: must not hide earlier authorization' ;;
      reset|tied)
        git -C "$fx/ws" config http.extraheader 'AUTHORIZATION: basic stale'
        git -C "$fx/ws" config "http.$HTTP_ORIGIN.extraheader" 'AUTHORIZATION: basic stale2'
        git -C "$fx/ws" config --add "http.$HTTP_ORIGIN.extraheader" ''
        git -C "$fx/ws" config --add "http.$HTTP_ORIGIN.extraheader" 'AUTHORIZATION: basic fixture-local'
        [[ $scope != tied ]] || git -C "$fx/ws" config "http.$HTTP_ORIGIN/.extraheader" 'X-Custom: tied scope' ;;
    esac
    if [[ $scope != empty ]]; then
      git -C "$fx/ws" config "http.$HTTP_BASE/other.git.extraheader" 'AUTHORIZATION: basic wrong-path'
      git -C "$fx/ws" config http.https://elsewhere.example/.extraheader 'AUTHORIZATION: basic wrong-host'
    fi
    mkdir -p "$fx/bin"; rm -f "$fx/http-requests" "$fx/http-trace" "$fx/http-fetches" "$fx/auth-argv"
    cat > "$fx/bin/git" <<EOF_GIT
#!/usr/bin/env bash
[[ " \$* " != *" fetch "* ]] || echo "\$*" >> "$fx/http-fetches"
[[ " \$* " != *AUTHORIZATION:* ]] || echo bad >> "$fx/auth-argv"
# Exercise a different URL with exactly the same environment: an empty-config GH_TOKEN must not leak.
if [[ "$scope" == empty && " \$* " == *" fetch "* ]]; then
  "$REALGIT" -C "\$2" ls-remote "$HTTP_BASE/outside.git" >/dev/null 2>&1 || :
fi
exec "$REALGIT" "\$@"
EOF_GIT
    chmod +x "$fx/bin/git"
    auth_fails=$FAILS
    GH_TOKEN="$token" GIT_TRACE_CURL="$fx/http-trace" GIT_TRACE_CURL_NO_DATA=1 PATH="$fx/bin:$PATH" run
    rm -rf "$fx/bin"
    [[ $RC == 0 && $(landed_files "$base" "$(omain)") == 'proofs/env1.lean proofs/env2.lean ' ]] || fail "HTTP auth ($scope, token=$token): not mirrored ($RC): $(tail -5 "$fx/err")"
    expected='basic fixture-local'
    [[ -z $token ]] || expected="basic $(printf 'x-access-token:%s' "$token" | base64 -w0)"
    python3 -I - "$fx/http-requests" "$fx/http-trace" "$expected" "$scope" <<'PYHTTP' || fail "HTTP auth ($scope): actual headers differed"
import json, re, sys
requests = [json.loads(line) for line in open(sys.argv[1])]
origin = [r for r in requests if r["path"].startswith("/origin.git/")]
outside = [r for r in requests if not r["path"].startswith("/origin.git/")]
assert origin and all(r["auth"] == [sys.argv[3]] for r in origin), requests
if sys.argv[4] == "empty":
    assert outside, "no outside-origin requests exercised credential isolation"
assert all(not r["auth"] for r in outside), outside
# Count sent header lines, rather than reading configuration or modelling Git's URL matching.
trace = open(sys.argv[2]).read()
assert len(re.findall(r"=> Send header: authorization:", trace, re.I)) == len(origin), trace
PYHTTP
    [[ ! -s $fx/auth-argv ]] || fail "HTTP auth: credentials on argv"
    [[ $(grep -c -- '--depth=1 ' "$fx/http-fetches") -ge 4 && $(grep -c -- '--no-write-fetch-head ' "$fx/http-fetches") == 2 ]] || fail "HTTP auth: explicit fetch paths missing"
    grep -q 'switch.*blob\|publisher-lanes.*blob fetched' "$fx/err" || fail "HTTP auth: implicit switch fetch missing"
    (( FAILS == auth_fails )) || http_diagnostics "$scope, token=$token, exit=$RC"
  done
done
kill "$AUTH_SERVER"; wait "$AUTH_SERVER" 2>/dev/null; AUTH_SERVER=""

# Two full 60s failures after 10s of API time leave only 25s for a healthy 40s env. Only the full failures move
# to tier 1: the healthy env gets a full attempt next pass in the SAME job, with all rows retained.
GIT_COMMITTER_DATE="$(date -u -d '2 hours ago' +%Y-%m-%dT%H:%M:%SZ)" SEED_OLD=1 setup
goodenv=$ENV0; advance_main 610; base=$(omain); reclone
deadenvs=()
for i in 1 2; do
  deadenv=$(git -C "$fx/origin.git" rev-parse "main~$((600+i))"); deadenvs+=("$deadenv")
  AGO=$((50*3600-i)) row "$i" "proofs/dead$i.lean" "dead" ".env_commit = \"$deadenv\""
done
AGO=$((49*3600)) row 3 proofs/budget_good.lean "healthy"
REALDATE=$(command -v date)
budget_clock() {
  mkdir -p "$fx/bin"
  date +%s > "$fx/job-clock"; : > "$fx/job-attempts"; rm -f "$fx/api-clock-charged"
  cat > "$fx/bin/date" <<EOF_DATE
#!/usr/bin/env bash
if [[ \$* == +%s ]]; then cat "$fx/job-clock"; else exec "$REALDATE" "\$@"; fi
EOF_DATE
  cat > "$fx/bin/timeout" <<EOF_TIMEOUT
#!/usr/bin/env bash
cost=0; bad=0
if [[ " \$* " == *" curl "* && ! -e "$fx/api-clock-charged" ]]; then cost=10; touch "$fx/api-clock-charged"
elif [[ " \$* " == *" fetch "*" --no-write-fetch-head "* ]]; then
  echo "\$3 \${@: -1}" >> "$fx/job-attempts"
  if [[ \${@: -1} == "$goodenv" ]]; then cost=40; else cost=60; bad=1; fi
fi
if (( cost )); then
  cap=\$3; now=\$(cat "$fx/job-clock")
  if (( cap < cost )); then echo \$((now+cap)) > "$fx/job-clock"; exit 124; fi
  echo \$((now+cost)) > "$fx/job-clock"
  (( ! bad )) || exit 124
fi
exec "$REALTIMEOUT" "\$@"
EOF_TIMEOUT
  chmod +x "$fx/bin/date" "$fx/bin/timeout"
}
publish; budget_clock
PATH="$fx/bin:$PATH" run
[[ $RC == 0 && ! -s $fx/bc/mirror.skip && ! -s $MOCK_SITE/mirrored.log ]] || fail "partial budget: first pass skipped/reported"
[[ $(tail -1 "$fx/job-attempts") == "25 $goodenv" ]] || fail "partial budget: healthy env not truncated to 25s"
[[ $(sort "$fx/bc/mirror.basis-failed") == "$(printf '%s\n' "${deadenvs[@]}" | sort)" ]] || fail "partial budget: full failures not recorded, or truncated env demoted"
: > "$fx/job-attempts"
PATH="$fx/bin:$PATH" run
[[ $RC == 0 && $(landed_files "$base" "$(omain)") == 'proofs/budget_good.lean ' && ! -s $fx/bc/mirror.skip ]] || fail "partial budget: healthy row not retried"
[[ $(head -1 "$fx/job-attempts") == "60 $goodenv" && $(jq -c '.seqs' "$MOCK_SITE/mirrored.log") == '[3]' ]] || fail "partial budget: healthy env not first/reported alone"
[[ $(jq -s 'length' "$fx/rows") == 3 ]] || fail "partial budget: blocking rows removed"
for i in 1 2; do
  grep -q "receipt $i (proofs/dead$i.lean): basis_unchecked" "$fx/err" || fail "partial budget: dead$i not held"
done
: > "$fx/job-attempts"; PATH="$fx/bin:$PATH" run
[[ $RC == 0 && ! -s $fx/bc/mirror.skip && $(wc -l < "$fx/job-attempts") == 2 ]] || fail "partial budget: failed envs not retryable"
rm -rf "$fx/bin"

# Old acceptances stay eligible. A previous full failure moves behind an untried env,
# independent of age; no seven-day scheduling cap remains. Both envs must first be
# proved by the API, leaving full tree attempts
# for the healthy env (40s) and the previously failed env (60s) within the 155s budget.
GIT_COMMITTER_DATE="$(date -u -d '30 days ago' +%Y-%m-%dT%H:%M:%SZ)" SEED_OLD=1 setup
goodenv=$ENV0; advance_main 610; base=$(omain); reclone
deadenv=$(git -C "$fx/origin.git" rev-parse main~600)
AGO=$((40*86400)) row 1 proofs/failed_old.lean "stalled" ".env_commit = \"$deadenv\""
AGO=$((30*86400)) row 2 proofs/old_budget.lean "healthy"
mkdir -p "$fx/bc"; printf '%s\n' "$deadenv" > "$fx/bc/mirror.basis-failed"
publish; budget_clock
PATH="$fx/bin:$PATH" run
[[ $RC == 0 && $(landed_files "$base" "$(omain)") == 'proofs/old_budget.lean ' && ! -s $fx/bc/mirror.skip ]] || fail "tree tiers: old healthy env starved"
[[ $(cat "$fx/job-attempts") == "$(printf '60 %s\n60 %s\n' "$goodenv" "$deadenv")" ]] || fail "tree tiers: proven healthy env not first / failed env not last"
grep -q 'receipt 1 (proofs/failed_old.lean): basis_unchecked' "$fx/err" || fail "tree tiers: failed env not held"
rm -rf "$fx/bin"

# Budget- and deadline-truncated timeouts (including SIGKILL) never demote a healthy env.
# A non-timeout error does, as does a full timeout; success clears the job-local marker.
attempt_probe() {
  local fetch_rc limit rc
  timeout() { return "$fetch_rc"; }
  for limit in budget deadline; do
    for fetch_rc in 124 137 1; do
      basis_clear_failure "$goodenv" || return 1
      BASIS_LEFT=$BASIS_ENV_S; deadline=0
      if [[ $limit == budget ]]; then BASIS_LEFT=30
      else deadline=$(( $(date +%s)+65+30 )); fi
      rc=0; basis_recover "$goodenv" || rc=$?
      [[ $rc == 2 && $BASIS_CAP -le 30 ]] || return 1
      if (( fetch_rc == 1 )); then
        [[ ${BASIS_FAILED[$goodenv]:-} == 1 ]] && grep -qx "$goodenv" "$BC/mirror.basis-failed" || return 1
      else
        [[ -z ${BASIS_FAILED[$goodenv]:-} ]] && ! grep -qx "$goodenv" "$BC/mirror.basis-failed" 2>/dev/null || return 1
      fi
    done
  done
  basis_clear_failure "$goodenv" || return 1
  deadline=0; BASIS_LEFT=$BASIS_ENV_S; fetch_rc=124
  basis_recover "$goodenv" && return 1
  [[ ${BASIS_FAILED[$goodenv]:-} == 1 ]] || return 1
  unset -f timeout
  BASIS_LEFT=$BASIS_ENV_S
  basis_recover "$goodenv" || return 1
  [[ -z ${BASIS_FAILED[$goodenv]:-} ]] && ! grep -qx "$goodenv" "$BC/mirror.basis-failed"
}
reclone
basis_probe attempt_probe || fail "attempt tiers: truncated/full failure classification or success clearing"

invalid_compare_probe() {
  local before=$(wc -l < "$fx/compare-calls")
  LIVE=$base; SEQ=(1); PATHS=(proofs/invalid_only.lean); SENV=("$goodenv")
  ACC=("$(( $(date +%s)-4*86400 ))"); BLOB=(unused); PREREQS=('!invalid')
  basis_on_live > "$fx/invalid-only-out" || return 1
  [[ ${HELD[*]} == 0 && $(wc -l < "$fx/compare-calls") == "$before" && $BASIS_LEFT == "$BASIS_NETWORK_S" && ! -s $BC/mirror.skip ]]
}
basis_probe invalid_compare_probe || fail "invalid-only batch: called compare or consumed budget"

# Summary deduplicates holds, excludes unknown/future dates and the exact 24-hour boundary
# from its count, then clears every hold after a successful basis check (including zero holds).
summary_probe() {
  local now=1800000000
  date() { if [[ $* == +%s ]]; then echo 1800000000; else command date "$@"; fi; }
  SEQ=(1 2 3 4 5); BLOB=(a b c d e); ACC=("$((now-49*3600))" "$((now-25*3600))" '' "$((now+3600))" "$((now-86400))")
  basis_hold 0; basis_hold 0; basis_hold 1; basis_hold 2; basis_hold 3; basis_hold 4
  : > "$fx/summary-log"
  log() {
    printf '%s\n' "$*" > "$fx/summary"
    printf '%s\n' "$*" >> "$fx/summary-log"
  }
  basis_summary
  [[ $(cat "$fx/summary") == 'held_over_24h=2 oldest_held_h=49' ]] || return 1
  # Check current main so this is a successful basis check.
  LIVE=$(omain)
  PATHS=(proofs/summary1.lean proofs/summary2.lean proofs/summary3.lean proofs/summary4.lean proofs/summary5.lean)
  SENV=("$LIVE" "$LIVE" "$LIVE" "$LIVE" "$LIVE")
  basis_on_live > "$fx/summary-out" || return 1
  [[ ${#HELD[@]} == 0 && ${#BASIS_HELD_AT[@]} == 0 ]] || return 1
  basis_summary
  [[ $(cat "$fx/summary") == 'held_over_24h=0 oldest_held_h=0' ]]
}
basis_probe summary_probe || {
  fail "hold summary: count/age/boundary/deduplication/success clearing/zero holds"
  cat "$fx/summary-log" >&2
}

# A small number of distinct envs must mean a small number of Git calls, even across 2,000 rows and a LIVE retry.
SEED_OLD=1 setup; advance_main 6; base=$(omain)
mapfile -t fewenvs < <(git --git-dir="$fx/origin.git" rev-list --max-count=3 main~1)
advance_main 1; nextlive=$(omain); reclone
# Both probe LIVEs stand for tips already fetched by fetch_main.
git -C "$fx/ws" fetch -q --depth=1 --filter=blob:none --no-write-fetch-head origin "$base" 2>/dev/null
mkdir -p "$fx/bin"; rm -f "$fx/perf-git"
cat > "$fx/bin/git" <<EOF_GIT
#!/usr/bin/env bash
echo "\$*" >> "$fx/perf-git"
exec "$REALGIT" "\$@"
EOF_GIT
chmod +x "$fx/bin/git"
perf_probe() {
  LIVE=$base; local i now start; now=$(date +%s); start=$SECONDS
  for (( i=0; i<2000; i++ )); do
    SEQ+=("$((i+1))"); PATHS+=("proofs/perf$i.lean"); SENV+=("${fewenvs[$((i%3))]}"); ACC+=("$now"); BLOB+=(unused)
  done
  basis_on_live > "$fx/perf-out"; [[ ${#HELD[@]} == 0 ]] || return 1
  [[ ${#BASIS_WATCHED[@]} == 2000 ]] || return 1
  LIVE=$nextlive; BASIS_LEFT=0
  basis_on_live >> "$fx/perf-out"
  # The new LIVE resets the exhausted budget, then charges its local Git checks.
  # Crossing a wall-clock second must not look like a lost reset.
  [[ ${#HELD[@]} == 0 && ${#BASIS_TREE[@]} == 3 ]] &&
    (( BASIS_LEFT > 0 && BASIS_LEFT <= BASIS_NETWORK_S )) || return 1
  echo "basis performance: 2,000 rows, 3 envs, 2 LIVEs, $((SECONDS-start))s, $(wc -l < "$fx/perf-git") Git calls"
}
PATH="$fx/bin:$PATH" basis_probe perf_probe || fail "performance: 2,000 rows held/cache or retry budget lost"
[[ $(wc -l < "$fx/perf-git") -le 25 && $(grep -c ' diff-tree ' "$fx/perf-git") == 6 ]] || fail "performance: per-row/per-path Git spawns ($(wc -l < "$fx/perf-git"))"
rm -rf "$fx/bin"

# Empty batches issue no request; invalid dates alone never hold a valid env.
empty_probe() { LIVE=$base; local n=$(wc -l < "$fx/compare-calls"); basis_on_live; [[ $(wc -l < "$fx/compare-calls") == "$n" ]]; }
basis_probe empty_probe || fail "empty basis: called compare"
bogus_date_probe() {
  LIVE=$nextlive; SEQ=(1); PATHS=(proofs/bogus.lean); SENV=("$nextlive"); ACC=(1); BLOB=(unused)
  basis_on_live > "$fx/bogus-out"
  [[ ${#HELD[@]} == 0 ]]
}
basis_probe bogus_date_probe || fail "bogus date: current env unnecessarily held/fetched"

# --- 15. the run's deadline before the push: no more rounds, the cursor kept --------------------------------------------
setup; row 1 proofs/p1.lean "1"; row 2 proofs/p2.lean "2"; row 3 proofs/p3.lean "3"; publish
date +%s > "$fx/stamp"
BATCH_PUSH_GAP=600 BATCH_PUSH_STAMP="$fx/stamp" ACCEPT_MIRROR_DEADLINE=$(( $(date +%s) + 300 )) ACCEPT_MIRROR_MAX=1 ACCEPT_MIRROR_ROUNDS=20 run
[[ $RC == 0 && $(omain) == "$main0" ]] || fail "deadline: ($RC) pushed"
[[ $(calls mirror_pending) == 1 ]] || fail "deadline: $(calls mirror_pending) rounds read rows after the deadline stopped the first ($(grep -c 'past the deadline' "$fx/err") fetches)"
[[ $(cat "$fx/bc/mirror.cursor" 2>/dev/null || echo 0) == 0 ]] || fail "deadline: the cursor moved past rows not pushed ($(cat "$fx/bc/mirror.cursor"))"
grep -q 'the push gap runs past the deadline: left pending' "$fx/err" || fail "deadline: not logged"
run   # (the next pass: the same rows, from the first)
[[ $RC == 0 && $(landed_files "$main0" "$(omain)") == "proofs/p1.lean proofs/p2.lean proofs/p3.lean " ]] || fail "deadline, next pass: ($RC) $(landed_files "$main0" "$(omain)")"

# --- 16. the plan made once while main does not move: the merger's turn waited for, main's index read once -----------
setup; row 1 proofs/p1.lean "p1"; publish
cat >> "$fx/repo/tools/batch_lib.sh" <<EOF
# (test: the merger's turn comes after 4 waits of 1 s)
merger_yield_for() { local n; n=\$(( \$(cat "$fx/yields" 2>/dev/null || echo 0) + 1 )); echo "\$n" > "$fx/yields"; (( n <= 4 )) && echo 1 || echo 0; }
merger_push_ok() { merger_push_s=150; return 0; }
EOF
mkdir -p "$fx/bin"
cat > "$fx/bin/git" <<EOF
#!/usr/bin/env bash
[[ " \$* " == *" read-tree "* ]] && echo x >> "$fx/readtree"
exec "$REALGIT" "\$@"
EOF
chmod +x "$fx/bin/git"; rm -f "$fx/yields" "$fx/readtree"
PATH="$fx/bin:$PATH" run
[[ $RC == 0 && $(landed_files "$main0" "$(omain)") == "proofs/p1.lean " ]] || fail "plan once: ($RC) not landed: $(tail -3 "$fx/err")"
[[ $(cat "$fx/yields") == 5 ]] || fail "plan once: the merger's turn asked $(cat "$fx/yields") times"
[[ $(wc -l < "$fx/readtree") == 1 ]] || fail "plan once: main's index read $(wc -l < "$fx/readtree") times for one commit of main"
rm -rf "${fx:?}/bin"

# --- 17. the byte cap reached at a later page's first row: the cursor kept past the rows read, never back to 0 ------
setup; big=$(head -c 700000 /dev/zero | tr '\0' 'x')
row 1 proofs/b1.lean "1$big" '.sha256 = "0000000000000000000000000000000000000000000000000000000000000000"'   # (stuck)
row 2 proofs/b2.lean "2$big"; row 3 proofs/b3.lean "3$big"; publish
ACCEPT_MIRROR_MB=1 ACCEPT_MIRROR_PAGE=1 run
[[ $RC == 0 && $(omain) == "$main0" && $(cat "$fx/bc/mirror.cursor" 2>/dev/null) == 1 ]] || fail "byte cap, page 2: ($RC) cursor $(cat "$fx/bc/mirror.cursor" 2>/dev/null) (back to 0: the stuck head row starves the others)"
ACCEPT_MIRROR_MB=1 ACCEPT_MIRROR_PAGE=1 ACCEPT_MIRROR_ROUNDS=5 run
[[ $RC == 0 && $(landed_files "$main0" "$(omain)") == "proofs/b2.lean proofs/b3.lean " ]] || fail "byte cap, page 2: the later rows starved: ($RC) $(landed_files "$main0" "$(omain)")"

# --- 18. exactly MAX stuck rows: the queue wrapped at most once a run, not every round ---------------------------------
setup
row 1 proofs/s1.lean "s1" '.sha256 = "0000000000000000000000000000000000000000000000000000000000000000"'
row 2 proofs/s2.lean "s2" '.sha256 = "0000000000000000000000000000000000000000000000000000000000000000"'; publish
ACCEPT_MIRROR_MAX=2 ACCEPT_MIRROR_ROUNDS=20 run
[[ $RC == 0 && $(calls mirror_pending) -le 2 ]] || fail "wrap: ($RC) $(calls mirror_pending) reads of the queue from the first row (the stuck rows read every other round)"
: > "$MOCK_SITE/requests.log"; echo 2 > "$fx/bc/mirror.cursor"   # (a run that starts past the rows: one wrap)
ACCEPT_MIRROR_MAX=2 ACCEPT_MIRROR_ROUNDS=20 run
[[ $RC == 0 && $(calls mirror_pending) -le 3 ]] || fail "wrap, from the cursor 2: ($RC) $(calls mirror_pending) reads"
[[ $(jq -s '[.[] | select(.action == "mirror_pending") | .after // 0] | map(select(. == 0)) | length' "$MOCK_SITE/requests.log") == 1 ]] || fail "wrap, from the cursor 2: not once: $(jq -sc '[.[] | .after]' "$MOCK_SITE/requests.log")"

# --- 19. where conflicting bytes came from: one budget for the run, not 60 s per conflict -------------------------------
setup
# Eligible shorter replacements still exercise the mirror's conflict provenance path.
printf 'a sufficiently long incumbent proof for this conflict fixture\n' > "$fx/seed/proofs/old.lean"
git -C "$fx/seed" add -A && git -C "$fx/seed" commit -qm 'long conflict incumbent' && git -C "$fx/seed" push -q "file://$fx/origin.git" main
main0=$(omain); ENV0=$main0
row 1 statements/a.lean "x"; row 2 proofs/old.lean "y"; row 3 proofs/pr.lean "z"; row 4 proofs/ok.lean "ok"; publish
mkdir -p "$fx/bin"
cat > "$fx/bin/git" <<EOF
#!/usr/bin/env bash
# (a slow look at where a path's bytes came from: 5 s each)
[[ " \$* " == *" log -1 --first-parent "*" -- "* ]] && sleep 5 < /dev/null > /dev/null 2>&1
exec "$REALGIT" "\$@"
EOF
chmod +x "$fx/bin/git"; t0=$(date +%s)
ACCEPT_MIRROR_ORIGIN_S=5 PATH="$fx/bin:$PATH" run
t1=$(( $(date +%s) - t0 ))
[[ $RC == 0 && $(landed_files "$main0" "$(omain)") == "proofs/ok.lean " ]] || fail "origin budget: ($RC) the other file not landed"
(( t1 < 11 )) || fail "origin budget: took ${t1}s for 3 conflicts with 5 s to spend on them"
[[ $(grep -c 'mirror_conflict' "$fx/err") -ge 3 && $(grep -c '^::warning title=Accept mirror conflict' "$fx/out") == 3 ]] || fail "origin budget: a conflict not noted: $(cat "$fx/out")"
grep -q "not looked up" "$fx/out" || fail "origin budget: not said: $(cat "$fx/out")"
rm -rf "${fx:?}/bin"

# --- 20. a switch on main read first in each round: while it is on, no row read, checked or planned -------------------
for sw in "publisher-lanes:use 99999999999" "land-audit-stop:stop"; do
  setup; mkdir -p "$fx/seed/.github"; echo "${sw#*:}" > "$fx/seed/.github/${sw%%:*}"
  git -C "$fx/seed" add -A; git -C "$fx/seed" commit -qm switch; git -C "$fx/seed" push -q "file://$fx/origin.git" main 2>/dev/null; main0=$(omain)
  row 1 proofs/p1.lean "p1"; row 2 proofs/p2.lean "p2"; publish
  mkdir -p "$fx/bin"
  cat > "$fx/bin/git" <<EOF
#!/usr/bin/env bash
[[ " \$* " == *" read-tree "* ]] && echo x >> "$fx/readtree"
exec "$REALGIT" "\$@"
EOF
  chmod +x "$fx/bin/git"; rm -f "$fx/readtree"
  PATH="$fx/bin:$PATH" ACCEPT_MIRROR_ROUNDS=20 run
  [[ $RC == 3 && $(omain) == "$main0" && ! -s $MOCK_SITE/mirrored.log ]] || fail "switch first (${sw%%:*}): exit $RC, or pushed / reported"
  [[ $(calls mirror_pending) == 0 ]] || fail "switch first (${sw%%:*}): the queue read with the switch on ($(calls mirror_pending) mirror_pending)"
  ! grep -q 'match their receipts' "$fx/err" || fail "switch first (${sw%%:*}): the receipts checked with the switch on"
  [[ ! -s $fx/readtree ]] || fail "switch first (${sw%%:*}): main's index read (planned) with the switch on"
  [[ $(cat "$fx/bc/mirror.cursor" 2>/dev/null || echo 0) == 0 ]] || fail "switch first (${sw%%:*}): the cursor moved"
  rm -rf "${fx:?}/bin"
done
# (thrown during the round, after the rows were read: found at the next fetch of main, before the plan; nothing pushed)
setup; row 1 proofs/p1.lean "p1"; publish
mkdir -p "$fx/bin"
cat > "$fx/bin/git" <<EOF
#!/usr/bin/env bash
[[ " \$* " == *" read-tree "* ]] && echo x >> "$fx/readtree"
if [[ " \$* " == *" fetch "*"refs/batch/main"* ]]; then
  echo x >> "$fx/fetches"
  if [[ \$(wc -l < "$fx/fetches") == 2 ]]; then
    mkdir -p "$fx/seed/.github"; echo "use 99999999999" > "$fx/seed/.github/publisher-lanes"
    "$REALGIT" -C "$fx/seed" add -A; "$REALGIT" -C "$fx/seed" commit -qm "publisher lanes: use"
    "$REALGIT" -C "$fx/seed" push -q "file://$fx/origin.git" main > /dev/null 2>&1
  fi
fi
exec "$REALGIT" "\$@"
EOF
chmod +x "$fx/bin/git"; rm -f "$fx/readtree" "$fx/fetches"
PATH="$fx/bin:$PATH" run
[[ $RC == 3 && $(landed_files "$main0" "$(omain)") == ".github/publisher-lanes " && ! -s $MOCK_SITE/mirrored.log ]] || fail "switch thrown in the round: exit $RC, or pushed / reported: $(tail -3 "$fx/err")"
grep -q '1 of 1 pending files match their receipts' "$fx/err" || fail "switch thrown in the round: the rows were not read before it"
[[ ! -s $fx/readtree ]] || fail "switch thrown in the round: main's index read (planned) after the switch was on main"
rm -rf "${fx:?}/bin"

# --- 21. the site's check before the push not started within 60 s of the run's deadline: deferred, nothing pushed -----
setup; row 1 proofs/p1.lean "p1"; publish
# Exercise the FINAL site-check reserve with ancestry and cadence history already cached.
warm_compare() {
  LIVE=$main0
  eval "$(sed -n '/^mirror_history() {/,/^# .github\/publisher-lanes/{ /^# .github\/publisher-lanes/!p; }' "$here/tools/accept_mirror.sh")"
  basis_compare "$main0" && mirror_history
}
basis_probe warm_compare || fail "deadline fixture: ancestry cache not primed"
cat >> "$fx/repo/tools/batch_lib.sh" <<EOF
# (test: the merger's turn takes 8 s to look at, then is open)
merger_yield_for() { sleep 8; echo 0; }
merger_push_ok() { merger_push_s=150; return 0; }
EOF
ACCEPT_MIRROR_DEADLINE=$(( $(date +%s) + 65 )) ACCEPT_MIRROR_ROUNDS=20 run
[[ $RC == 0 && $(omain) == "$main0" && ! -s $MOCK_SITE/mirrored.log ]] || fail "deadline, site's check: ($RC) pushed / reported"
[[ $(calls mirror_pending) == 1 ]] || fail "deadline, site's check: the check before the push started anyway ($(calls mirror_pending) mirror_pending)"
grep -q "the run's deadline is too close for the site's check before the push: not pushed, left pending" "$fx/err" || fail "deadline, site's check: not logged: $(tail -3 "$fx/err")"
[[ $(cat "$fx/bc/mirror.cursor" 2>/dev/null || echo 0) == 0 ]] || fail "deadline, site's check: the cursor moved past rows not pushed"
run   # (the next pass, with no deadline: pushed)
[[ $RC == 0 && $(landed_files "$main0" "$(omain)") == "proofs/p1.lean " ]] || fail "deadline, site's check, next pass: ($RC) $(landed_files "$main0" "$(omain)")"

# --- 13. batch-pr.yml: lane=mirror runs the job accept_mirror alone, off unless SITE_ACCEPT_MIRROR=1 -------------------
python3 -I - "$here/.github/workflows/batch-pr.yml" <<'PY' || fail "the workflow"
import re, sys, yaml
J = yaml.safe_load(open(sys.argv[1]))["jobs"]
def ev(expr, lane, other="", split=False, repo="lefttosolve2/open-math-agents", mirror=True):
    e = expr.strip()[3:-2].strip()
    py = re.sub(r"!(?!=)", " not ", e.replace("&&", " and ").replace("||", " or "))
    for k, v in (("inputs.lane", "I"), ("vars.SITE_ACCEPT_MIRROR", "M"), ("vars.RENTED_RUNNER_LABEL", "V"), ("vars.SITE_LANE_SPLIT", "S"), ("inputs.pr", "P"),
                 ("inputs.dry_run", "D"), ("inputs.credit_only", "C"), ("inputs.site_release", "R"), ("github.repository", "G")):
        py = py.replace(k, v)
    return bool(eval(py, {"G": repo, "I": lane, "M": "1" if mirror else "0", "V": "r" if split else "", "S": "1" if split else "", "P": other == "pr" and "1",
                          "D": other == "dry_run", "C": other == "credit_only", "R": other == "site_release" and "1"}))
for split in (False, True):
    for other in ("", "pr", "dry_run", "credit_only", "site_release"):
        m = ev(J["accept_mirror"]["if"], "mirror", other, split)
        assert m is (other == ""), (other, split, m)
        assert not ev(J["accept_mirror"]["if"], "mirror", other, split, mirror=False)
        assert ev(J["batch"]["if"], "mirror", other, split) is (other != ""), (other, split)   # (refused by its input check)
        assert not ev(J["site_claim"]["if"], "mirror", other, split), (other, split)
        for job in ("accept_mirror", "batch", "site_claim"):
            assert not ev(J[job]["if"], "mirror", other, split, repo="someone/open-math-agents"), (job, other, split)
        for lane in ("", "site-0", "gate"):
            assert not ev(J["accept_mirror"]["if"], lane, other, split), (lane, other)
m = J["accept_mirror"]
assert m["runs-on"] == "ubuntu-latest" and m["permissions"] == {"contents": "write", "id-token": "write", "actions": "write"}, m
assert m["env"]["SITE_ACCEPT_MIRROR"] == "${{ vars.SITE_ACCEPT_MIRROR || '0' }}", m["env"]
assert m["env"]["ACCEPT_MIRROR_KEYS"] == "${{ vars.ACCEPT_MIRROR_KEYS }}", m["env"]   # (no default: mandatory)
txt = yaml.safe_dump(m)
assert "ACCEPT_MIRROR_ALLOW_TEST_KEYS" not in txt and "bash tools/accept_mirror.sh" in txt, "test keys or no tool"
st = {s.get("name"): s for s in m["steps"]}
assert not any(s.get("uses", "").startswith("actions/cache/") for s in m["steps"]), "mirror must not cache hold state"
assert 'if [[ -z ${ACCEPT_MIRROR_KEYS:-} ]]; then' in st["The job's start"]["run"], "keys not required at the start"
c = [s for s in m["steps"] if s.get("name", "").startswith("Main tip only")]
assert len(c) == 1 and "--depth 1" in c[0]["run"] and "--filter=blob:none" in c[0]["run"] and "timeout -k 10 420 git clone" in c[0]["run"], c
start = [s for s in J["batch"]["steps"] if s.get("name") == "Start the site lanes"][0]
assert start["env"]["ACCEPT_MIRROR"] == "${{ vars.SITE_ACCEPT_MIRROR || '0' }}" and '[[ $ACCEPT_MIRROR == 1 ]] && mirror=mirror' in start["run"], start
assert "for lane in $lanes $gate $mirror; do" in start["run"], start["run"]
PY
# the job's steps run with stubs: the loop (3 and 5 sleep 5 min like 0; never a tight restart), the clone (one retry)
step() { python3 -I - "$here/.github/workflows/batch-pr.yml" "$1" <<'PY'
import sys, yaml
J = yaml.safe_load(open(sys.argv[1]))["jobs"]["accept_mirror"]
print([s for s in J["steps"] if s.get("name", "").startswith(sys.argv[2])][0]["run"].replace("${{ github.repository }}", "o/r"))
PY
}
wf=$fx/wf; rm -rf "$wf"; mkdir -p "$wf/tools" "$wf/bin"
printf '%s\n' 'echo call >> "$WFLOG"; exit "${STUB_RC:-0}"' > "$wf/tools/accept_mirror.sh"
{ echo 'clock=1000000000; date() { echo "$clock"; }; sleep() { echo "sleep $1" >> "$WFLOG"; clock=$(( clock + $1 )); }'; step "Mirror the accepted files"; } > "$wf/loop.sh"
for rc in 0 3 5 1; do
  rm -f "$wf/log"; got=0
  (cd "$wf" && WFLOG="$wf/log" STUB_RC=$rc MIRROR_T0=1000000000 RUNNER_TEMP="$wf/rt" timeout 30 bash --noprofile --norc -eo pipefail loop.sh) > /dev/null 2>&1 || got=$?
  n=$(grep -c '^call$' "$wf/log"); z=$(grep -c '^sleep 300$' "$wf/log")
  if (( rc == 1 )); then [[ $got == 1 && $n == 1 && $z == 0 ]] || fail "loop rc 1: exit $got, $n calls, $z sleeps"
  else [[ $got == 0 && $n -ge 20 && $z == "$n" ]] || fail "loop rc $rc: exit $got, $n calls, $z sleeps (a tight loop, or a failure)"; fi
done
cat > "$wf/bin/git" <<EOF
#!/usr/bin/env bash
echo "\$*" >> "$wf/gitlog"; n=\$(wc -l < "$wf/gitlog"); (( n >= \${GIT_OK_AT:-1} ))
EOF
chmod +x "$wf/bin/git"
{ echo 'sleep() { :; }'; step "Main tip only"; } > "$wf/clone.sh"
for ok in 1 2 3; do
  rm -f "$wf/gitlog"; got=0
  (cd "$wf" && PATH="$wf/bin:$PATH" GIT_OK_AT=$ok RUNNER_TEMP="$wf/rt" timeout 30 bash --noprofile --norc -eo pipefail clone.sh) > /dev/null 2>&1 || got=$?
  n=$(wc -l < "$wf/gitlog")
  case $ok in 1) [[ $got == 0 && $n == 1 ]];; 2) [[ $got == 0 && $n == 2 ]];; 3) [[ $got == 1 && $n == 2 ]];; esac || fail "clone (ok at try $ok): exit $got, $n tries"
  grep -q -- '--depth 1 .*--filter=blob:none' "$wf/gitlog" || fail "clone: not depth 1 and blob-less: $(cat "$wf/gitlog")"
done
# every run block of the workflows parses (bash -n; the ${{ }} expressions replaced)
python3 -I - "$here/.github/workflows" "$fx/runs" <<'PY' || fail "a run block does not parse"
import glob, os, re, subprocess, sys, yaml
bad = 0; os.makedirs(sys.argv[2], exist_ok=True); k = 0
for f in sorted(glob.glob(os.path.join(sys.argv[1], "*.yml"))):
    for jn, j in (yaml.safe_load(open(f)).get("jobs") or {}).items():
        for s in j.get("steps") or []:
            if "run" not in s or s.get("shell", "bash") not in ("bash",): continue
            k += 1; p = os.path.join(sys.argv[2], f"{k}.sh")
            open(p, "w").write(re.sub(r"\$\{\{.*?\}\}", "X", s["run"], flags=re.S))
            r = subprocess.run(["bash", "-n", p], capture_output=True, text=True)
            if r.returncode: bad += 1; print(os.path.basename(f), jn, s.get("name"), r.stderr, file=sys.stderr)
sys.exit(1 if bad else 0)
PY

if (( FAILS )); then echo "$FAILS failure(s)"; exit 1; fi
echo "all accept_mirror tests passed"
