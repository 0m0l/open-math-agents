#!/usr/bin/env bash
# Offline real Git bundles/repos plus transport stubs, as in test_batch_setup.sh/test_ws_cache_fetch.sh.
set -uo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d) || exit 1
trap 'rm -rf "$T"' EXIT
export OMA_MIRROR_ENV_FILE="$T/no-production-env"
export OMA_MIRROR_GITHUB_TOKEN_FILE="$T/no-production-token"
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
# Trap interception makes this safe even if a test regresses past the failed mktemp.
python3 - "$ROOT" "${1:-}" <<'PYTEST' || fail 'mktemp failure did not exit before trap/fixtures'
import pathlib, subprocess, sys
names = ('test_mirror.sh',) if sys.argv[2] == '--artifact-only' else ('test_mirror.sh', 'test_ws_cache_fetch.sh', 'test_batch_setup.sh')
for name in names:
    result = subprocess.run(['bash', '-c', '''
mktemp() { return 1; }
trap() { exit 99; }
export -f mktemp trap
exec bash "$1"
''', 'mktemp-guard', str(pathlib.Path(sys.argv[1]) / 'tests' / name)], capture_output=True)
    assert result.returncode == 1 and not result.stdout and not result.stderr, (name, result)
PYTEST
export FX=$T REAL_GIT=$(command -v git) REAL_CP=$(command -v cp) GIT_ALLOW_PROTOCOL=file
export REAL_TIMEOUT=$(command -v timeout)
# Only synthetic secrets are used, including config metacharacters to test escaping.
export FIXTURE_WRITE_SECRET='write-secret-"-\-fixture' FIXTURE_READ_SECRET='read-secret-"-\-fixture'
export FIXTURE_TOKEN='github-token-fixture'
export FIXTURE_BASIC=$(printf 'x-access-token:%s' "$FIXTURE_TOKEN" | base64 | tr -d '\n')
export GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
mkdir -p "$T/bin" "$T/store" "$T/mnt/oma" "$T/workspace" "$T/runtime"
cat > "$T/bin/git" <<'GIT'
#!/usr/bin/env bash
for secret in "$FIXTURE_WRITE_SECRET" "$FIXTURE_READ_SECRET" "$FIXTURE_TOKEN" "$FIXTURE_BASIC"; do
  if [[ $* == *"$secret"* ]]; then echo 'git argv leaked credentials' >> "$FX/violations"; exit 99; fi
done
[[ $* != *" remote get-url "* ]] || exec "$REAL_GIT" "$@"
if [[ $* == *' bundle create '* ]]; then echo "bundle-create $*" >> "$FX/calls"; fi
if [[ $* == *' bundle verify '* ]]; then echo "bundle-verify $*" >> "$FX/calls"; fi
if [[ $* == *' bundle unbundle '* ]]; then echo "bundle-unbundle $*" >> "$FX/calls"; fi
if [[ $* == *' index-pack '* ]]; then
  echo "index-pack $*" >> "$FX/calls"
  [[ ${FAIL_INDEX_PACK:-0} != 1 ]] || exit 1
fi
if [[ $* == *' fsck '* ]]; then
  echo "fsck $*" >> "$FX/calls"
  [[ ${FAIL_CONNECTIVITY:-0} != 1 ]] || exit 1
fi
if [[ ${CHECK_ARTIFACT_DISK:-0} == 1 && ( $* == *' bundle unbundle '* || $* == *' index-pack '* ) ]]; then
  [[ $1 == -C && $2 == */verify.git && ! -e ${2%/*}/build.git ]] || {
    echo 'artifact source clone overlaps verification import' >> "$FX/violations"; exit 99;
  }
fi
if [[ ${TRUNCATE_BUNDLE:-0} == 1 && $* == *' bundle create '* ]]; then
  "$REAL_GIT" "$@" || exit
  while (( $# )); do
    if [[ $1 == create ]]; then
      python3 - "$2" <<'PYTRUNCATE'
import pathlib,sys
p=pathlib.Path(sys.argv[1]); p.write_bytes(p.read_bytes()[:-20])
PYTRUNCATE
      exit 0
    fi
    shift
  done
fi
if [[ ${FAIL_BUNDLE_CREATE:-0} == 1 && $* == *' bundle create '* ]]; then
  while (( $# )); do
    if [[ $1 == create ]]; then printf partial > "$2"; exit 1; fi
    shift
  done
fi
for a in "$@"; do
  case "$a" in
    fetch)
      if [[ $* == *'.bundle '* ]]; then
        echo "bundle-fetch $*" >> "$FX/calls"
        if [[ ${CHECK_PRODUCER:-0} == 1 && $* == *'/seed.bundle '* ]]; then
          for setting in 'core.packedGitLimit' 'core.deltaBaseCacheLimit' 'pack.threads' 'pack.windowMemory'; do
            key=$setting
            [[ -z $("$REAL_GIT" config --get "$key") ]] || { echo 'seed memory capped' >> "$FX/violations"; exit 99; }
          done
        fi
        continue
      fi
      echo "fetch $*" >> "$FX/calls"
      if [[ ${CHECK_PRODUCER:-0} == 1 ]]; then
        [[ $(stat -c %a "$GIT_CONFIG_GLOBAL") == 600 ]] || { echo 'git config mode' >> "$FX/violations"; exit 99; }
        [[ ! -v OMA_MIRROR_GITHUB_TOKEN ]] || { echo 'token remained in git environment' >> "$FX/violations"; exit 99; }
        echo "$GIT_CONFIG_GLOBAL" >> "$FX/credential-files"
        if [[ ${EXPECT_GITHUB_TOKEN:-0} == 1 ]]; then
          [[ $(<"$GIT_CONFIG_GLOBAL") == *"extraHeader = Authorization: Basic $FIXTURE_BASIC"* ]] || { echo 'missing token header' >> "$FX/violations"; exit 99; }
        else
          ! grep -q extraHeader "$GIT_CONFIG_GLOBAL" || { echo 'anonymous fetch authenticated' >> "$FX/violations"; exit 99; }
        fi
        [[ $* == *"+refs/heads/main:refs/"* && $* != *--depth* && $* != *--filter=* ]] || exit 99
        n=$(cat "$FX/fetch-count" 2>/dev/null || echo 0); n=$((n + 1)); echo "$n" > "$FX/fetch-count"
        if (( n <= ${FETCH_FAILURES:-0} )); then echo 'HTTP 429: too many requests' >&2; exit 128; fi
      fi
      [[ ${FAIL_FETCH:-0} != 1 ]] || exit 128
      if [[ ${FAIL_FETCH_ONCE:-0} == 1 && ! -e $FX/fetch.failed ]]; then touch "$FX/fetch.failed"; exit 128; fi
      [[ ${NOOP_FETCH:-0} != 1 ]] || exit 0 ;;
    ls-remote)
      echo "ls-remote $*" >> "$FX/calls" ;;
    sparse-checkout) [[ ${FAIL_SPARSE:-0} != 1 ]] || exit 128 ;;
    clone)
      echo "clone $*" >> "$FX/calls"
      if [[ $* == *'https://github.com/o/r'* ]]; then echo github-clone >> "$FX/calls"; fi ;;
  esac
done
exec "$REAL_GIT" -c "url.file://$FX/origin.git.insteadOf=https://github.com/o/r" \
  -c "url.file://$FX/origin.git.insteadOf=https://github.com/lefttosolve2/open-math-agents" "$@"
GIT
cat > "$T/bin/curl" <<'CURL'
#!/usr/bin/env python3
import hashlib, json, os, pathlib, re, shutil, subprocess, sys, time, urllib.parse, xml.etree.ElementTree as ET
p = pathlib.Path(os.environ['FX']); args = sys.argv[1:]
def check(condition, message):
    if not condition:
        with (p / 'violations').open('a') as f: f.write(message + '\n')
        sys.exit(99)
def arg(flag): return args[args.index(flag) + 1]
def record(value):
    with (p / 'calls').open('a') as f: f.write(value + '\n')
def pause(stage):
    if os.environ.get('PAUSE_STAGE') != stage: return
    gate = pathlib.Path(os.environ['PUBLISH_GATE'])
    gate.with_suffix('.ready').touch()
    deadline = time.monotonic() + 30
    while not gate.with_suffix('.resume').exists():
        check(time.monotonic() < deadline, 'publisher gate timed out')
        time.sleep(0.02)
for name in ('FIXTURE_WRITE_SECRET', 'FIXTURE_READ_SECRET', 'FIXTURE_TOKEN', 'FIXTURE_BASIC'):
    check(not any(os.environ[name] in a for a in args), 'curl argv leaked credentials')
check(args[0] == '-q', 'ambient curl config enabled')
check('--user' not in args, 'credentials in argv')
check('--location' not in args and '-L' not in args, 'mirror redirect enabled')
upload = '--upload-file' in args
producer = os.environ.get('CHECK_PRODUCER') == '1'
signed = producer or os.environ.get('EXPECT_READ_AUTH') == '1'
if signed:
    check('--config' in args and '--aws-sigv4' in args, 'missing signed curl config')
    config = pathlib.Path(arg('--config'))
    check(config.stat().st_mode & 0o777 == 0o600, 'curl config mode')
    with (p / 'credential-files').open('a') as f: f.write(str(config) + '\n')
    key = 'WRITEKEY' if producer else 'READKEY'
    secret = os.environ['FIXTURE_WRITE_SECRET' if producer else 'FIXTURE_READ_SECRET']
    escaped = (key + ':' + secret).replace('\\', '\\\\').replace('"', '\\"')
    check(config.read_text() == f'user = "{escaped}"\n', 'curl config credentials/escaping')
    check(arg('--aws-sigv4') == 'aws:amz:auto:s3', 'sigv4 region/service')
    check('--location' not in args, 'signed redirect enabled')
else:
    check('--config' not in args and '--aws-sigv4' not in args, 'public GET authenticated')
url = args[-1]
prefix = ('https://' + 'a' * 32 + '.r2.cloudflarestorage.com/oma-mirror' if producer else os.environ['OMA_MIRROR_URL'].rstrip('/')) + '/'
check(url.startswith(prefix), 'base URL was rewritten')
name, _, query = url[len(prefix):].partition('?')
params = urllib.parse.parse_qs(query, keep_blank_values=True)
method = 'HEAD' if '--head' in args else (arg('--request') if '--request' in args else ('PUT' if upload else 'GET'))
headers = [args[i+1] for i, a in enumerate(args) if a == '--header']
check(name == 'manifest.json' or re.fullmatch(r'(?:base/[0-9a-f]{64}|inc/[0-9a-f]{12}-[0-9a-f]{12})\.bundle', name), 'unexpected object URL')
if method == 'HEAD':
    record('head ' + name)
    src = p / 'store' / name
    length = src.stat().st_size if src.exists() else 0
    if os.environ.get('BAD_HEAD_SIZE') == '1': length += 1
    pathlib.Path(arg('--dump-header')).write_text(f'Content-Length: {length}\r\n')
    print('200' if src.exists() else '404', end=''); sys.exit(0)
if query:
    check(producer, 'unsigned multipart')
    root = p / 'multipart'; root.mkdir(exist_ok=True)
    def response(body, code='200'):
        pathlib.Path(arg('--output')).write_text(body)
        print(code, end=''); sys.exit(0)
    if query == 'uploads':
        check(method == 'POST' and not upload, 'bad multipart initiation')
        check('Cache-Control: public, max-age=31536000, immutable' in headers, 'multipart cache headers')
        count = p / 'upload-counter'; n = int(count.read_text()) + 1 if count.exists() else 1
        count.write_text(str(n)); upload_id = f'upload+{n}/='  # must be URL encoded on later requests
        session = root / str(n); session.mkdir(); (session / 'key').write_text(name)
        record('initiate ' + name)
        response(f'<InitiateMultipartUploadResult xmlns="http://s3.amazonaws.com/doc/2006-03-01/"><UploadId>{upload_id}</UploadId></InitiateMultipartUploadResult>', '503' if os.environ.get('INIT_ERROR_WITH_ID') == '1' else '200')
    upload_id = params['uploadId'][0]
    check(re.fullmatch(r'upload\+\d+/=', upload_id), 'upload ID not encoded')
    session = root / upload_id.split('+')[1].split('/')[0]
    if method == 'DELETE':
        record('abort ' + name); shutil.rmtree(session, ignore_errors=True)
        print('204', end=''); sys.exit(0)
    check((session / 'key').read_text() == name, 'multipart key mismatch')
    body = pathlib.Path(arg('--upload-file')).read_bytes()
    check('x-amz-content-sha256: ' + hashlib.sha256(body).hexdigest() in headers, 'multipart payload hash')
    if method == 'PUT':
        part = int(params['partNumber'][0]); record(f'part {part} {name}')
        check(0 < len(body) <= 64 * 1024**2, 'part size')
        if os.environ.get('FAIL_PART') == str(part): print('503', end=''); sys.exit(0)
        failed = p / 'part.failed'
        if os.environ.get('FAIL_PART_ONCE') == '1' and not failed.exists():
            failed.touch(); print('503', end=''); sys.exit(0)
        (session / str(part)).write_bytes(body)
        pathlib.Path(arg('--dump-header')).write_text('ETag: "' + hashlib.sha256(body).hexdigest() + '"\r\n')
        print('200', end=''); sys.exit(0)
    check(method == 'POST', 'bad multipart method')
    record('complete ' + name)
    check('If-None-Match: *' in headers, 'multipart conditional create missing')
    if os.environ.get('COMPLETE_ERROR') == '1': response('<Error><Code>InternalError</Code></Error>')
    if (p / 'store' / name).exists(): response('<Error/>', '412')
    parts = ET.fromstring(body); assembled = bytearray()
    for index, part in enumerate(parts, 1):
        check(part.findtext('PartNumber') == str(index), 'part order')
        data = (session / str(index)).read_bytes()
        check(part.findtext('ETag') == '"' + hashlib.sha256(data).hexdigest() + '"', 'completion ETag')
        check(index == len(parts) or len(data) == 64 * 1024**2, 'non-final part not 64 MiB')
        assembled.extend(data)
    if os.environ.get('CORRUPT_MULTIPART') == '1': assembled[0] ^= 1
    target = p / 'store' / name; target.parent.mkdir(exist_ok=True, parents=True); target.write_bytes(assembled)
    shutil.rmtree(session)
    response('<CompleteMultipartUploadResult xmlns="http://s3.amazonaws.com/doc/2006-03-01/"/>')
if method == 'DELETE':
    m = json.loads((p / 'store/manifest.json').read_text())
    check(not any(b['url'] == name for b in [m['base'], *m['chain']]), 'pruned live chain')
    record('delete ' + name)
    (p / 'store' / name).unlink(missing_ok=True)
    print('204', end=''); sys.exit(0)
if upload:
    src = pathlib.Path(arg('--upload-file')); body = src.read_bytes()
    headers = [args[i+1] for i, a in enumerate(args) if a == '--header']
    check('x-amz-content-sha256: ' + hashlib.sha256(body).hexdigest() in headers, 'payload hash')
    if name == 'manifest.json':
        check('Cache-Control: no-cache, max-age=0' in headers, 'manifest cache headers')
        check('--retry' not in args and '--retry-max-time' not in args, 'ambiguous manifest PUT could retry')
        manifest = json.loads(body)
        for b in [manifest['base'], *manifest['chain']]:
            bundle = p / 'store' / b['url']
            check(bundle.exists() and bundle.stat().st_size == b['size'], 'manifest preceded bundle')
            check(hashlib.sha256(bundle.read_bytes()).hexdigest() == b['sha256'], 'manifest bundle checksum')
        previous = p / 'store/manifest.json'
        expected = 'If-Match: "' + hashlib.sha256(previous.read_bytes()).hexdigest() + '"' if previous.exists() else 'If-None-Match: *'
        check(any(h.startswith(('If-Match: ', 'If-None-Match: ')) for h in headers), 'manifest compare-and-swap missing')
        if expected not in headers:
            record('conflict manifest.json'); print(os.environ.get('MANIFEST_CONFLICT_STATUS', '412'), end=''); sys.exit(22)
        if os.environ.get('RACE_MANIFEST') == '1':
            record('conflict manifest.json'); print(os.environ.get('MANIFEST_CONFLICT_STATUS', '412'), end=''); sys.exit(22)
        conflicts = int(os.environ.get('MANIFEST_CONFLICTS', '0'))
        count_file = p / 'manifest-conflicts'
        count = int(count_file.read_text()) if count_file.exists() else 0
        if count < conflicts:
            count_file.write_text(str(count + 1))
            competing = json.loads(previous.read_text()); competing['failures'] += 1
            previous.write_text(json.dumps(competing))
            record('conflict manifest.json'); print(os.environ.get('MANIFEST_CONFLICT_STATUS', '412'), end=''); sys.exit(22)
    else:
        check(name == 'base/' + hashlib.sha256(body).hexdigest() + '.bundle' or re.fullmatch(r'inc/[0-9a-f]{12}-[0-9a-f]{12}\.bundle', name), 'bundle key')
        check('Cache-Control: public, max-age=31536000, immutable' in headers, 'bundle cache headers')
        if name.startswith('inc/'):
            check('If-None-Match: *' in headers, 'incremental conditional create missing')
            if (p / 'store' / name).exists():
                if os.environ.get('ADVANCE_DURING_BASE') == '1':
                    check(body != (p / 'store' / name).read_bytes(), 'concurrent fixture has identical packing')
                record('conflict ' + name)
                print(os.environ.get('OBJECT_CONFLICT_STATUS', '412'), end=''); sys.exit(22)
    record('upload ' + name)
    check(arg('--write-out') == '%{http_code}', 'PUT status unchecked')
    if os.environ.get('REDIRECT_UPLOAD') == '1': print('307', end=''); sys.exit(0)
    if name != 'manifest.json' and os.environ.get('FAIL_BUNDLE_UPLOAD') == '1': sys.exit(22)
    (p / 'store' / name).parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(src, p / 'store' / name)
    if name.startswith('base/'): pause('base-uploaded')
    if name == 'manifest.json': pause('manifest-published')
    if name != 'manifest.json' and os.environ.get('ADVANCE_DURING_BASE') == '1' and not (p/'advanced').exists():
        (p/'advanced').touch()
        shutil.copyfile(p/'concurrent-manifest', p/'store/manifest.json')
        subprocess.run([os.environ['REAL_GIT'], '-C', str(p/'origin.git'), 'update-ref', 'refs/heads/main', (p/'concurrent-tip').read_text().strip()], check=True)
    if name == 'manifest.json' and os.environ.get('LOST_MANIFEST_REPLY') == '1': sys.exit(22)
    print('200', end='')
else:
    record('download ' + name)
    streaming = arg('--output') == '-'
    if producer and streaming:
        check('--retry' not in args and '--fail' in args, 'stream GET cannot retry into the hash')
        check('--write-out' not in args, 'stream hash contaminated by HTTP status')
        check(not (pathlib.Path(arg('--dump-header')).parent / 'upload-check.bundle').exists(), 'verification download stored on disk')
        record('stream ' + name)
    elif producer:
        check(arg('--retry') == '2' and arg('--retry-delay') == '5', 'producer GET retry policy')
        check(arg('--retry-max-time') == arg('--max-time'), 'producer GET retry budget')
    elif name.endswith('.bundle'):
        check((arg('--max-time'), arg('--speed-limit'), arg('--speed-time')) == ('900', '5242880', '30'), 'bundle GET limits')
        if os.environ.get('FAIL_BUNDLE_READ') == '1': print('503', end=''); sys.exit(22)
    else: check(arg('--max-time') == '300', 'manifest GET limit')
    if os.environ.get('REDIRECT_READ') == name:
        # A 302 succeeds under curl --fail but yields no bundle/manifest; it must never be followed.
        if streaming:
            pathlib.Path(arg('--dump-header')).write_text('HTTP/2 302\r\n')
            sys.stdout.buffer.write((p / 'store' / name).read_bytes())
            sys.exit(0)
        pathlib.Path(arg('--output')).write_bytes(b''); sys.exit(0)
    if os.environ.get('CURL_FAIL_ONCE') == '1' and not (p / 'curl.failed').exists():
        (p / 'curl.failed').touch(); sys.exit(22)
    src = p / 'store' / name
    if not producer and name.startswith('base/'): pause('base-download')
    if not producer and name.startswith('inc/') and (
            os.environ.get('MISSING_ALL_LINKS') == '1' or name == os.environ.get('MISSING_LINK')):
        if os.environ.get('RETRY_MANIFEST'):
            shutil.copyfile(os.environ['RETRY_MANIFEST'], p / 'store/manifest.json')
        print('404', end=''); sys.exit(22)
    if not src.exists():
        print('404', end=''); sys.exit(0 if producer else 22)
    if src.stat().st_size > int(arg('--max-filesize')): sys.exit(63)
    if streaming:
        body = src.read_bytes()
        if os.environ.get('BAD_STREAM_HASH') == '1': body = bytes([body[0] ^ 1]) + body[1:]
        if os.environ.get('SHORT_STREAM') == '1': body = body[:-1]
        if os.environ.get('LONG_STREAM') == '1': body += b'!'
        pathlib.Path(arg('--dump-header')).write_text('HTTP/2 200\r\n')
        sys.stdout.buffer.write(body)
        sys.exit(22 if os.environ.get('FAILED_STREAM') == '1' else 0)
    shutil.copyfile(src, arg('--output'))
    if producer:
        pathlib.Path(arg('--dump-header')).write_text('ETag: "' + hashlib.sha256(src.read_bytes()).hexdigest() + '"\r\n')
    print('200', end='')
CURL
cat > "$T/bin/timeout" <<'TIMEOUT'
#!/usr/bin/env bash
if [[ ${CHECK_PRODUCER:-0} == 1 ]]; then
  echo "$*" >> "$FX/producer-timeouts"
  if [[ ${TIMEOUT_FETCH:-0} == 1 && $* == *' fetch '* ]]; then exit 124; fi
fi
exec "$REAL_TIMEOUT" "$@"
TIMEOUT
cat > "$T/bin/sleep" <<'SLEEP'
#!/usr/bin/env bash
echo "sleep $*" >> "$FX/calls"
SLEEP
cat > "$T/bin/sudo" <<'SUDO'
#!/usr/bin/env bash
exec "$@"
SUDO
cat > "$T/bin/cp" <<'COPY'
#!/usr/bin/env bash
if [[ ${FAIL_PUBLISH:-0} == 1 && $1 == *.bundle ]]; then printf partial > "$2"; exit 1; fi
exec "$REAL_CP" "$@"
COPY
chmod +x "$T/bin/"*
export PATH="$T/bin:$PATH"
git init -q --bare -b main "$T/origin.git"
git -C "$T/origin.git" config uploadpack.allowFilter true
git init -q -b main "$T/seed"
mkdir -p "$T/seed/tools" "$T/seed/data" "$T/seed/.github" "$T/seed/proofs"
printf 'old\n' > "$T/seed/tools/tool.sh"
printf 'data\n' > "$T/seed/data/a"
printf 'rules\n' > "$T/seed/.github/a"
printf 'excluded blob\n' > "$T/seed/proofs/excluded"
git -C "$T/seed" add -A; git -C "$T/seed" commit -qm initial
git -C "$T/seed" tag ignore-tag
git -C "$T/seed" branch ignore-branch
git -C "$T/seed" push -q "$T/origin.git" main ignore-branch --tags
python3 -I "$ROOT/tests/test_mirror_artifact.py" "$ROOT" "$T" || fail 'artifact build/publication regression'
if [[ ${1:-} == --artifact-only ]]; then
  (( FAILS == 0 )) || exit 1
  echo 'test_mirror: artifact checks passed (legacy consumer suite not run)'
  exit 0
fi
snapshot() {
  local state=state rc=0
  [[ ${1:-} != --base ]] || state=base-state
  CHECK_PRODUCER=1 EXPECT_GITHUB_TOKEN=${EXPECT_GITHUB_TOKEN:-1} OMA_MIRROR_GITHUB_TOKEN=${OMA_MIRROR_GITHUB_TOKEN-$FIXTURE_TOKEN} OMA_MIRROR_BASE_REPO="$T/seed" OMA_MIRROR_STATE="$T/$state" OMA_MIRROR_STORE=path OMA_MIRROR_PATH="$T/store" \
    bash -xv "$ROOT/tools/mirror_snapshot.sh" "$@" > "$T/producer.log" 2>&1 || rc=$?
  cat "$T/producer.log" >> "$T/producer-history.log"
  return "$rc"
}
snapshot && fail 'incremental run created a base implicitly'
grep -q 'publish a base with --base' "$T/producer.log" || fail 'missing base guard'
[[ ! -d $T/state/incremental.git ]] || fail 'unseeded producer created a repo'
snapshot --base || fail "initial producer: $(cat "$T/producer.log")"
grep -q -- '-k 5 20410 bash .*--base --within-slot' "$T/producer-timeouts" || fail 'base slot'
grep -q 'bundle-create .*pack.threads=0 -c pack.windowMemory=256m' "$T/calls" || fail 'base packing limits'
grep -q 'index-pack .*pack.threads=0 index-pack --stdin --strict --threads=0' "$T/calls" || fail 'base strict threaded import'
grep -q 'fsck .*fsck --connectivity-only --no-dangling' "$T/calls" || fail 'base connectivity check'
! grep -q 'fsck --full' "$T/calls" || fail 'base full fsck repeated'
snapshot && fail 'incremental seeded itself'
grep -q 'run --seed first' "$T/producer.log" || fail 'missing seed diagnostic'
cp "$T/store/manifest.json" "$T/before-seed"
: > "$T/calls"; : > "$T/producer-timeouts"
snapshot --seed || fail "seed producer: $(cat "$T/producer.log")"
cmp -s "$T/before-seed" "$T/store/manifest.json" || fail 'seed published a manifest'
! grep -qE '^fetch |^upload ' "$T/calls" || fail 'seed fetched GitHub or published'
grep -q -- '-k 5 10790 bash .*--seed --within-slot' "$T/producer-timeouts" || fail 'seed short slot'
snapshot || fail "seeded incremental producer: $(cat "$T/producer.log")"
[[ $(git -C "$T/state/incremental.git" for-each-ref --format='%(refname)') == refs/heads/main ]] || fail 'producer fetched other refs'
[[ -z $(git -C "$T/state/incremental.git" config --get remote.origin.partialclonefilter) ]] || fail 'producer is filtered'
[[ ! -f $T/state/incremental.git/shallow ]] || fail 'producer is shallow'
OLD=$(git -C "$T/seed" rev-parse main)
cp "$T/store/manifest.json" "$T/old-manifest"
python3 - "$T/old-manifest" <<'PYTEST' || fail 'base manifest interface'
import json,sys
m=json.load(open(sys.argv[1]))
assert set(m) == {'base','chain','fetched_at','failures','created_at'}
assert set(m['base']) == {'url','sha256','tip','size'}
assert m['chain'] == [] and m['failures'] == 0
assert m['base']['url'] == f"base/{m['base']['sha256']}.bundle"
PYTEST
# Cache fixture at the snapshot; no blobs, no index. GitHub then advances beyond the bundle.
git clone -q --single-branch --branch main --no-tags --filter=blob:none --no-checkout "file://$T/origin.git" "$T/cache"
git -C "$T/cache" remote set-url origin https://github.com/o/r
printf 'new tool\n' > "$T/seed/tools/tool.sh"
git -C "$T/seed" add -A; git -C "$T/seed" commit -qm delta
git -C "$T/seed" push -q "$T/origin.git" main
TIP=$(git -C "$T/seed" rev-parse main)
export WS="$T/mnt/oma/ws" URL=https://github.com/o/r GITHUB_WORKSPACE="$T/workspace" RUNNER_TEMP="$T/runtime"
export OMA_MIRROR_URL=https://mirror.example.org/snapshots GITHUB_OUTPUT="$T/output"
export TODAY=$(date -u +%Y%m%d) RESTORED="oma-ws-v1-$(date -u +%Y%m%d)"
reset_run() {
  rm -rf "$WS" "$GITHUB_WORKSPACE"; mkdir -p "$GITHUB_WORKSPACE"
  : > "$T/calls"; : > "$GITHUB_OUTPUT"
  cp "$T/old-manifest" "$T/store/manifest.json"
}
run() { RC=0; env "$@" bash "$ROOT/tools/ws_mirror_fetch.sh" mirror > "$T/log" 2>&1 || RC=$?; }
reset_run; run
(( RC == 0 )) && grep -qx ok=1 "$GITHUB_OUTPUT" || fail "bundle clone: $(cat "$T/log")"
[[ $(git -C "$WS" rev-parse main) == "$TIP" && $(git -C "$WS" remote get-url origin) == "$URL" ]] || fail 'WS tip/origin'
[[ $(git -C "$WS" config remote.origin.partialclonefilter) == blob:none && $(git -C "$WS" config remote.origin.promisor) == true && ! -e $WS/.git/index ]] || fail 'WS shape'
[[ $(git -C "$WS" rev-parse --is-shallow-repository) == false && $(git -C "$WS" tag) == '' ]] || fail 'WS shallow/tags'
[[ $(cat "$GITHUB_WORKSPACE/tools/tool.sh") == 'new tool' && ! -e $GITHUB_WORKSPACE/proofs/excluded ]] || fail 'bootstrap sparse checkout'
[[ $(git -C "$GITHUB_WORKSPACE" remote get-url origin) == "$URL" ]] || fail 'bootstrap origin'
[[ $(git -C "$GITHUB_WORKSPACE" rev-parse --is-shallow-repository) == true ]] || fail 'bootstrap depth'
[[ $(grep -c '^fetch ' "$T/calls") == 1 && $(grep -c '^ls-remote ' "$T/calls") == 0 ]] || fail "not one delta: $(cat "$T/calls")"
grep -q -- "--negotiation-tip=$OLD" "$T/calls" || fail 'missing negotiation tip'
# Confirm WS truly omits blobs, rather than just setting the promisor config on a full clone.
blob=$(git -C "$T/seed" rev-parse main:proofs/excluded)
GIT_NO_LAZY_FETCH=1 git -C "$WS" cat-file -e "$blob" 2>/dev/null && fail 'WS retained excluded blob'
grep -qE 'oma-source=mirror result=ok bytes=[0-9]+ seconds=[0-9]+' "$T/log" || fail 'mirror accounting'
grep -q "^clone .* $T/mnt/oma/oma-mirror\." "$T/calls" || fail 'mirror staged outside WS filesystem'
# An incremental pass preserves the bare repo and the base, and appends a connected bundle.
touch "$T/state/incremental.git/producer-marker"
: > "$T/calls"
snapshot || fail "incremental producer: $(cat "$T/producer.log")"
grep -q 'bundle-create .*pack.threads=1 -c pack.windowMemory=64m' "$T/calls" || fail 'incremental packing limits changed'
grep -q 'bundle-unbundle .*pack.threads=1 bundle unbundle' "$T/calls" || fail 'incremental import changed'
! grep -qE '^index-pack |^fsck ' "$T/calls" || fail 'incremental acquired base checks'
! grep -q 'oma-mirror: phase=' "$T/producer.log" || fail 'incremental acquired base phase logs'
[[ -f $T/state/incremental.git/producer-marker && $(git -C "$T/state/incremental.git" rev-parse main) == "$TIP" ]] || fail 'bare repo replaced'
oldsha=$(python3 -c 'import json,sys;print(json.load(open(sys.argv[1]))["base"]["sha256"])' "$T/old-manifest")
[[ -f $T/store/base/$oldsha.bundle ]] || fail 'old publication removed'
# A retry finds an already uploaded, differently packed incremental. Never overwrite it,
# even if corrupt or for a different tip; a valid orphan supplies its own hash and size.
inc="inc/${OLD:0:12}-${TIP:0:12}.bundle"
git -C "$T/seed" -c pack.compression=0 bundle create "$T/alternate.bundle" "$OLD..refs/heads/main"
cmp -s "$T/alternate.bundle" "$T/store/$inc" && fail 'immutable fixture has identical packing'
cp "$T/old-manifest" "$T/store/manifest.json"
printf corrupt > "$T/store/$inc"
snapshot && fail 'corrupt existing incremental accepted'
[[ $(cat "$T/store/$inc") == corrupt ]] || fail 'corrupt published key overwritten'
# A valid full bundle has the wrong main tip for this incremental key.
cp "$T/store/base/$oldsha.bundle" "$T/store/$inc"
snapshot && fail 'wrong-tip existing incremental accepted'
cmp -s "$T/store/base/$oldsha.bundle" "$T/store/$inc" || fail 'wrong-tip published key overwritten'
cp "$T/alternate.bundle" "$T/store/$inc"
snapshot || fail "reuse path incremental: $(cat "$T/producer.log")"
cmp -s "$T/alternate.bundle" "$T/store/$inc" || fail 'path incremental overwritten'
python3 - "$T" <<'PYTEST' || fail 'path conflict metadata reuse'
import hashlib,json,pathlib,sys
p=pathlib.Path(sys.argv[1]); b=(p/'alternate.bundle').read_bytes(); link=json.loads((p/'store/manifest.json').read_text())['chain'][-1]
assert link['sha256'] == hashlib.sha256(b).hexdigest() and link['size'] == len(b)
PYTEST
# Failed refresh republishes only the last good bytes with unchanged freshness and an increased failure count.
cp "$T/store/manifest.json" "$T/current-manifest"
FAIL_FETCH=1 snapshot && fail 'failed producer fetch accepted'
python3 - "$T" <<'PYTEST' || fail 'failed fetch changed snapshot/freshness or lost failure count'
import json, pathlib, sys
p=pathlib.Path(sys.argv[1]); old=json.loads((p/'current-manifest').read_text()); new=json.loads((p/'store/manifest.json').read_text())
assert new.pop('failures') == 1
old.pop('failures'); assert new == old
assert (p/'state/failures').read_text().strip() == '1'
PYTEST
mutate() { python3 - "$T/store/manifest.json" "$1" <<'PY'
import datetime, json, sys
p, case = sys.argv[1:]
m = json.load(open(p))
if case == 'sha':
    m['base']['sha256'] = '0' * 64
    m['base']['url'] = 'base/' + '0' * 64 + '.bundle'
elif case == 'size': m['base']['size'] += 1
elif case == 'tip': m['base']['tip'] = '1' * 40
elif case == 'stale': m['created_at'] = (datetime.datetime.now(datetime.timezone.utc) - datetime.timedelta(hours=7)).strftime('%Y-%m-%dT%H:%M:%SZ')
elif case == 'future': m['created_at'] = '2099-01-01T00:00:00Z'
elif case == 'fetched_stale': m['fetched_at'] = '2000-01-01T00:00:00Z'
elif case == 'fetched_future': m['fetched_at'] = '2099-01-01T00:00:00Z'
elif case == 'failures': m['failures'] = -1
json.dump(m, open(p, 'w'))
PY
}
reset_run; mutate sha; cp "$T/store/base/$oldsha.bundle" "$T/store/base/$(printf '%064d' 0).bundle"; run
(( RC != 0 )) && [[ ! -s $GITHUB_OUTPUT ]] && grep -q 'sha256 mismatch' "$T/log" || fail "bad sha: $(cat "$T/log")"
! grep -qE '^(fetch|ls-remote)' "$T/calls" || fail 'bad sha contacted GitHub'
for bad in stale future fetched_stale fetched_future failures size tip; do
  reset_run; mutate "$bad"; run
  (( RC != 0 )) && [[ ! -s $GITHUB_OUTPUT ]] || fail "$bad accepted: $(cat "$T/log")"
  ! grep -qE '^(fetch|ls-remote)' "$T/calls" || fail "$bad contacted GitHub"
  if [[ $bad == *stale || $bad == *future || $bad == failures ]]; then
    [[ $(grep -c '^download ' "$T/calls") == 1 ]] || fail "$bad downloaded bundle"
  fi
done
# Only the fetch from GitHub can say what main is: the bundle's own ref is never taken for it.
reset_run; run NOOP_FETCH=1 OMA_MIRROR_VERIFY_TIP=0 OMA_MIRROR_SKIP_TIP_CHECK=1
(( RC != 0 )) && [[ ! -s $GITHUB_OUTPUT ]] && grep -q 'GitHub main was not fetched' "$T/log" || fail "main not fetched, accepted: $(cat "$T/log")"
reset_run; run FAIL_FETCH=1
(( RC != 0 )) && [[ ! -s $GITHUB_OUTPUT ]] && [[ $(grep -c '^fetch ' "$T/calls") == 3 && $(grep -c '^sleep ' "$T/calls") == 2 ]] || fail 'delta tries, or a failed fetch accepted'
awk '/^sleep / { n++; if ($2 < 60 * n || $2 > 90 * n) bad = 1 } END { exit bad || n != 2 }' "$T/calls" || fail "delta pauses: $(grep '^sleep ' "$T/calls")"
reset_run; rm -f "$T/fetch.failed"; run FAIL_FETCH_ONCE=1
(( RC == 0 )) && grep -qx ok=1 "$GITHUB_OUTPUT" && [[ $(git -C "$WS" rev-parse main) == "$TIP" && $(grep -c '^fetch ' "$T/calls") == 2 ]] || fail "delta fetched at the second try: $(cat "$T/log")"
reset_run; run FAIL_BUNDLE_READ=1
(( RC != 0 )) && [[ ! -s $GITHUB_OUTPUT && $(grep -c '^download base/' "$T/calls") == 1 ]] && ! grep -qE '^(sleep|fetch) ' "$T/calls" || fail 'a refused bundle: one try, then the fallback'
reset_run; run CURL_FAIL_ONCE=1
(( RC == 0 )) && grep -q '^sleep ' "$T/calls" || fail 'download retry/backoff'
for redirected in manifest.json "base/$oldsha.bundle"; do
  reset_run; run REDIRECT_READ="$redirected"
  (( RC != 0 )) && [[ ! -s $GITHUB_OUTPUT ]] || fail 'mirror redirect accepted'
  ! grep -qE '^(fetch|ls-remote)' "$T/calls" || fail 'redirect contacted GitHub'
done
# Both root and trailing-slash base URLs preserve the manifest's relative paths.
for mirror_url in https://mirror.example.org https://mirror.example.org/snapshots/; do
  reset_run; run OMA_MIRROR_URL="$mirror_url"
  (( RC == 0 )) && grep -qx ok=1 "$GITHUB_OUTPUT" || fail "relative URL resolution: $mirror_url"
done
# An internally valid unrelated bundle cannot authorize main, even if its checksum and advertised tip agree.
git init -q -b main "$T/unrelated"
echo unrelated > "$T/unrelated/a"; git -C "$T/unrelated" add -A; git -C "$T/unrelated" commit -qm unrelated
git -C "$T/unrelated" bundle create "$T/unrelated.bundle" main
reset_run
python3 - "$T" <<'PY'
import hashlib, json, pathlib, subprocess, sys
p = pathlib.Path(sys.argv[1]); b = (p / 'unrelated.bundle').read_bytes(); sha = hashlib.sha256(b).hexdigest()
m = json.loads((p / 'store/manifest.json').read_text()); m.update(base=dict(url=f'base/{sha}.bundle', sha256=sha, size=len(b), tip=subprocess.check_output(['git', '-C', str(p / 'unrelated'), 'rev-parse', 'main'], text=True).strip()))
(p / 'store' / m['base']['url']).write_bytes(b); (p / 'store/manifest.json').write_text(json.dumps(m))
PY
run
(( RC != 0 )) && [[ ! -s $GITHUB_OUTPUT ]] && grep -q 'not on GitHub main' "$T/log" || fail "unrelated mirror accepted: $(cat "$T/log")"

# Private reads use the same configurable base URL, with credentials only in a 600 temp config.
reset_run
EXPECT_READ_AUTH=1 OMA_MIRROR_R2_READ_KEY_ID=READKEY OMA_MIRROR_R2_READ_SECRET="$FIXTURE_READ_SECRET" run
(( RC == 0 )) && grep -qx ok=1 "$GITHUB_OUTPUT" || fail "signed GET: $(cat "$T/log")"
reset_run
EXPECT_READ_AUTH=1 OMA_MIRROR_R2_READ_KEY_ID=READKEY OMA_MIRROR_R2_READ_SECRET="$FIXTURE_READ_SECRET" run NOOP_FETCH=1
(( RC != 0 )) && [[ ! -s $GITHUB_OUTPUT ]] || fail 'private mode skipped tip verification'
reset_run
OMA_MIRROR_R2_READ_KEY_ID=READKEY run
(( RC != 0 )) && ! grep -q '^download ' "$T/calls" || fail 'incomplete private credentials accepted'

# Repeated failures are durable, loud at N, and reset only after a full fresh publication.
: > "$T/calls"
FAIL_FETCH=1 OMA_MIRROR_WARN_AFTER=2 OMA_MIRROR_SHORT_FETCH_RETRY=0 snapshot && fail 'failed refresh accepted'
[[ $(cat "$T/state/failures") == 2 ]] && grep -q 'ALERT:.*2 consecutive' "$T/producer.log" || fail 'failure threshold/count'
python3 - "$T/store/manifest.json" <<'PYTEST' || fail 'manifest failure count'
import json,sys
assert json.load(open(sys.argv[1]))['failures'] == 2
PYTEST
python3 - "$T/calls" <<'PYTEST' || fail 'exponential producer backoff/slot'
import pathlib,sys
lines=pathlib.Path(sys.argv[1]).read_text().splitlines()
waits=[int(s.split()[1]) for s in lines if s.startswith('sleep ')]
assert len(waits) >= 3 and sum(waits) < 600, waits
for i, wait in enumerate(waits):
    base=min(30*2**i,600)
    assert base <= wait <= min(base + base//4,600), waits
assert sum(s.startswith('fetch ') for s in lines) == len(waits) + 1
PYTEST
snapshot || fail 'failure recovery'
[[ $(cat "$T/state/failures") == 0 ]] || fail 'success did not reset failures'
python3 - "$T/store/manifest.json" <<'PYTEST' || fail 'manifest recovery count'
import json,sys
assert json.load(open(sys.argv[1]))['failures'] == 0
PYTEST
: > "$T/calls"; rm -f "$T/fetch-count"
OMA_MIRROR_SHORT_FETCH_RETRY=0 FETCH_FAILURES=3 snapshot || fail '429 recovery'
[[ $(grep -c '^fetch ' "$T/calls") == 4 && $(grep -c '^sleep ' "$T/calls") == 3 ]] || fail '429 retry count'
# Across independent runs the jitter must vary, without slowing this offline test.
waits_seen=
for i in 1 2 3 4 5 6 7 8; do
  : > "$T/calls"; rm -f "$T/fetch-count"
  FETCH_FAILURES=1 snapshot || fail 'jitter retry'
  waits_seen="$waits_seen $(awk '/^sleep / {print $2}' "$T/calls")"
done
[[ $(tr ' ' '\n' <<< "$waits_seen" | sort -u | sed '/^$/d' | wc -l) -gt 1 ]] || fail 'producer backoff has no jitter'
: > "$T/producer-timeouts"; : > "$T/calls"
TIMEOUT_FETCH=1 snapshot && fail 'timed-out fetch accepted'
python3 - "$T" <<'PYTEST' || fail 'producer slot/attempt timeouts'
import pathlib,sys
p=pathlib.Path(sys.argv[1]); calls=(p/'producer-timeouts').read_text().splitlines()
assert calls[0].startswith('-k 5 890 bash ') and calls[0].endswith('--incremental --within-slot'), calls
fetches=[s.split() for s in calls if ' fetch ' in s]
assert len(fetches) > 1 and all(c[:2] == ['-k','2'] and 0 < int(c[2]) <= 600 for c in fetches), calls
assert all(int(b[2]) < int(a[2]) for a,b in zip(fetches,fetches[1:])), calls
assert sum(int(s.split()[1]) for s in (p/'calls').read_text().splitlines() if s.startswith('sleep ')) < 600
PYTEST
snapshot || fail 'producer recovery after fetch timeout'

# Opt-in lane policy stops refusals/429s after three tries, with two short pauses.
for failures in 2 3; do
  : > "$T/calls"; rm -f "$T/fetch-count"
  retry_rc=0
  OMA_MIRROR_SHORT_FETCH_RETRY=1 FETCH_FAILURES=$failures snapshot || retry_rc=$?
  if (( failures == 2 )); then (( retry_rc == 0 )) || fail 'short retry recovery'
  else
    (( retry_rc != 0 )) && grep -q 'GitHub fetch failed after 3 attempts' "$T/producer.log" || fail 'short retry failure diagnostic'
  fi
  [[ $(grep -c '^fetch ' "$T/calls") == 3 && $(grep -c '^sleep ' "$T/calls") == 2 ]] || fail 'short retry cap'
  awk '/^sleep / { n++; if (n == 1 && ($2 < 5 || $2 > 6)) bad=1; if (n == 2 && ($2 < 15 || $2 > 18)) bad=1 } END { exit bad || n != 2 }' "$T/calls" || fail 'short retry pauses'
done
snapshot || fail 'producer recovery after short retry refusal'

# A second process cannot fetch, count a failure, or publish while the state lock is held.
cp "$T/store/manifest.json" "$T/before-lock"
mkdir -p "$T/state/publish.orphan/seed.git"
printf abandoned > "$T/state/publish.orphan/curlconfig"
: > "$T/calls"
(exec 8> "$T/state/lock"; flock -n 8; snapshot) || fail 'contended lock did not skip'
grep -q 'already running; skipped' "$T/producer.log" || fail 'lock was not contended'
[[ ! -s $T/calls && $(cat "$T/state/failures") == 0 ]] || fail 'overlapping process did work'
cmp -s "$T/before-lock" "$T/store/manifest.json" || fail 'overlap changed publication'
[[ -f $T/state/publish.orphan/curlconfig ]] || fail 'contended run removed another producer state'
snapshot || fail 'orphan cleanup recovery'
[[ ! -e $T/state/publish.orphan ]] || fail 'abandoned state/credentials survived next run'

# Replace the cumulative bundle. A failed incremental must leave the previous chain/freshness intact.
cp "$T/store/manifest.json" "$T/before-partial"
printf 'third\n' >> "$T/seed/tools/tool.sh"
git -C "$T/seed" add -A; git -C "$T/seed" commit -qm third; git -C "$T/seed" push -q "$T/origin.git" main
NEWEST=$(git -C "$T/seed" rev-parse main)
FAIL_BUNDLE_CREATE=1 snapshot && fail 'partial bundle accepted'
TRUNCATE_BUNDLE=1 snapshot && fail 'truncated bundle accepted'
FAIL_PUBLISH=1 snapshot && fail 'partial path upload accepted'
python3 - "$T" <<'PYTEST' || fail 'partial bundle changed chain or freshness'
import json,pathlib,sys
p=pathlib.Path(sys.argv[1]); a=json.loads((p/'before-partial').read_text()); b=json.loads((p/'store/manifest.json').read_text())
a.pop('failures'); assert b.pop('failures') == 3; assert a == b
PYTEST
# Alternates must not hide unusable prerequisites or missing objects in an existing pack.
git -C "$T/seed" bundle create "$T/good-new.bundle" "$OLD..refs/heads/main"
git -C "$T/seed" pack-objects --stdout < /dev/null > "$T/empty.pack"
python3 - "$T" "$OLD" "$NEWEST" <<'PYTEST'
import pathlib,sys
p=pathlib.Path(sys.argv[1]); header,pack=(p/'good-new.bundle').read_bytes().split(b'\n\n',1)
(p/'future-prerequisite.bundle').write_bytes(header.replace(('-'+sys.argv[2]).encode(),('-'+sys.argv[3]).encode())+b'\n\n'+pack)
(p/'missing-objects.bundle').write_bytes(header+b'\n\n'+(p/'empty.pack').read_bytes())
PYTEST
inc="inc/${OLD:0:12}-${NEWEST:0:12}.bundle"
for bad in future-prerequisite missing-objects; do
  cp "$T/$bad.bundle" "$T/store/$inc"
  snapshot && fail "$bad existing incremental accepted"
  cmp -s "$T/$bad.bundle" "$T/store/$inc" || fail "$bad incremental overwritten"
  if [[ $bad == future-prerequisite ]]; then
    grep -q 'prerequisite is outside starting history' "$T/producer.log" || fail 'starting history was not checked'
  else
    grep -q 'missing required objects' "$T/producer.log" || fail 'pack completeness was not checked'
  fi
done
rm "$T/store/$inc"
snapshot || fail "cumulative build: $(cat "$T/producer.log")"
[[ -f $T/store/inc/${OLD:0:12}-${TIP:0:12}.bundle ]] || fail 'superseded cumulative pruned within grace'
cp "$T/store/manifest.json" "$T/chain-manifest"
python3 - "$T" "$OLD" "$TIP" "$NEWEST" <<'PYTEST' || fail 'cumulative chain shape'
import json,pathlib,sys
p=pathlib.Path(sys.argv[1]); m=json.loads((p/'chain-manifest').read_text())
assert m['base']['tip'] == sys.argv[2]
assert set(m) == {'base','chain','fetched_at','failures','created_at'}
assert [(b['from'], b['to']) for b in m['chain']] == [(sys.argv[2],sys.argv[4])]
assert all(set(b) == {'from','to','url','sha256','size'} for b in m['chain'])
assert [b['url'] for b in m['chain']] == [f'inc/{sys.argv[2][:12]}-{sys.argv[4][:12]}.bundle']
assert all((p/'store'/b['url']).exists() for b in m['chain'])
PYTEST
reset_run; cp "$T/chain-manifest" "$T/store/manifest.json"; run
(( RC == 0 )) && [[ $(git -C "$WS" rev-parse main) == "$NEWEST" ]] || fail "consume chain: $(cat "$T/log")"
[[ $(grep -c '^bundle-fetch ' "$T/calls") == 1 && $(grep -c '^fetch ' "$T/calls") == 1 && $(grep -c '^ls-remote ' "$T/calls") == 0 ]] || fail 'chain order / GitHub delta count'
python3 - "$T/calls" <<'PYTEST' || fail 'GitHub contacted before chain finished'
import pathlib,sys
calls=pathlib.Path(sys.argv[1]).read_text().splitlines()
assert max(i for i,c in enumerate(calls) if c.startswith('bundle-fetch ')) < next(i for i,c in enumerate(calls) if c.startswith('fetch '))
PYTEST
# Signed reads use the same relative base and incremental paths.
reset_run; cp "$T/chain-manifest" "$T/store/manifest.json"
EXPECT_READ_AUTH=1 OMA_MIRROR_R2_READ_KEY_ID=READKEY OMA_MIRROR_R2_READ_SECRET="$FIXTURE_READ_SECRET" run
(( RC == 0 )) && [[ $(git -C "$WS" rev-parse main) == "$NEWEST" ]] || fail "signed chain: $(cat "$T/log")"
# Reject unsafe or mismatched URLs anywhere in the manifest before ANY bundle/GitHub request.
python3 - "$ROOT" "$T" <<'PYTEST' || fail 'manifest URL confinement'
import copy,json,os,pathlib,subprocess,sys
root,p=map(pathlib.Path,sys.argv[1:]); original=json.loads((p/'chain-manifest').read_text())
cases = 0
for target in ('base','chain'):
    valid = original['base']['url'] if target == 'base' else original['chain'][-1]['url']
    bad_urls = [
        'https://elsewhere.invalid/' + valid,
        os.environ['OMA_MIRROR_URL'] + '/' + valid,
        '//elsewhere.invalid/' + valid, '/' + valid,
        '../' + valid, 'nested/../../' + valid,
        valid.replace('/', '/../'), valid.replace('/', '/%2e%2e/'),
        valid.replace('/', '%2f'), valid.replace('/', '\\'),
        'file:///tmp/' + valid, './' + valid,
        valid + '?download=1', valid + '#fragment', valid + '\n',
        valid.upper(), 'other/' + valid.split('/',1)[1],
        'base/' + '0'*64 + '.bundle', 'inc/' + '0'*12 + '-' + '1'*12 + '.bundle',
        valid + '/extra', '', None, 1, ['invalid'],
    ]
    for url in bad_urls + ['missing']:
        m=copy.deepcopy(original); entry=m['base'] if target == 'base' else m['chain'][-1]
        if url == 'missing': del entry['url']
        else: entry['url']=url
        (p/'store/manifest.json').write_text(json.dumps(m))
        (p/'calls').write_text(''); (p/'output').write_text('')
        result=subprocess.run(['bash',str(root/'tools/ws_mirror_fetch.sh'),'mirror'], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        assert result.returncode != 0 and not (p/'output').read_text(), (target,url,result.stdout)
        assert (p/'calls').read_text().splitlines() == ['download manifest.json'], (target,url,(p/'calls').read_text())
        cases += 1
print(f'manifest URL confinement: {cases} invalid base/chain paths rejected before bundle downloads')
PYTEST
# Broken chain is rejected before bundles; each incremental checksum is checked before GitHub.
for bad in broken sha; do
  reset_run; cp "$T/chain-manifest" "$T/store/manifest.json"
  python3 - "$T" "$bad" <<'PYTEST'
import json,pathlib,sys
p=pathlib.Path(sys.argv[1]); m=json.loads((p/'chain-manifest').read_text())
if sys.argv[2] == 'broken':
    b=m['chain'][0]; b['from']='0'*40
    b['url']=f"inc/{b['from'][:12]}-{b['to'][:12]}.bundle"
else:
    m['chain'][0]['sha256']='0'*64
(p/'store/manifest.json').write_text(json.dumps(m))
PYTEST
  run
  (( RC != 0 )) && [[ ! -s $GITHUB_OUTPUT ]] || fail "$bad chain accepted"
  ! grep -qE '^(fetch|ls-remote) ' "$T/calls" || fail "$bad chain contacted GitHub"
  if [[ $bad == broken ]]; then
    grep -q 'broken incremental chain' "$T/log" || fail 'chain continuity was not checked'
    [[ $(grep -c '^download ' "$T/calls") == 1 ]] || fail 'broken chain downloaded bundles'
    snapshot && fail 'producer accepted broken chain'
  else grep -q 'sha256 mismatch' "$T/log" || fail 'incremental sha not checked'; fi
done
cp "$T/chain-manifest" "$T/store/manifest.json"
# No-op ticks only refresh timestamps and failure count, never recreate/re-upload the base.
FAIL_BUNDLE_CREATE=1 snapshot || fail 'no-op tick tried to build a bundle'
# A new hz1 state seeds from base and all links, never GitHub full-clones or an existing oma.git.
mv "$T/state/incremental.git" "$T/saved-incremental.git"
: > "$T/calls"
snapshot --seed || fail "seed from chain: $(cat "$T/producer.log")"
[[ $(grep -c '^bundle-fetch ' "$T/calls") == 2 ]] || fail 'producer did not seed base + chain'
[[ $(grep -c 'bundle-fetch .*fetch.fsckObjects=false' "$T/calls") == 1 && $(grep -c 'bundle-fetch .*fetch.fsckObjects=true' "$T/calls") == 1 ]] || fail 'seed base runs full fsck or links skip checks'
[[ ! -e $T/state/incremental.git/objects/info/alternates ]] || fail 'producer borrowed live repo'
# File tokens take precedence, including paths with spaces and files without a final newline.
# The Git stub checks the header, mode, environment and argv; every run's log is checked below.
printf '%s\n' "$FIXTURE_TOKEN" > "$T/github read.token"
chmod 600 "$T/github read.token"
OMA_MIRROR_GITHUB_TOKEN_FILE="$T/github read.token" OMA_MIRROR_GITHUB_TOKEN= snapshot || fail 'token file was not used'
printf '%s' "$FIXTURE_TOKEN" > "$T/github read.token"
OMA_MIRROR_GITHUB_TOKEN_FILE="$T/github read.token" OMA_MIRROR_GITHUB_TOKEN="$FIXTURE_READ_SECRET" snapshot || fail 'token file did not take precedence'
printf ' \t%s\r\n' "$FIXTURE_TOKEN" > "$T/github read.token"
OMA_MIRROR_GITHUB_TOKEN_FILE="$T/github read.token" snapshot || fail 'padded CRLF token file rejected'
for invalid in $'embedded token' $'embedded\ttoken' $'embedded\ntoken' $'control\001token'; do
  printf '%s' "$invalid" > "$T/github read.token"
  : > "$T/calls"
  OMA_MIRROR_GITHUB_TOKEN_FILE="$T/github read.token" snapshot && fail 'invalid token file accepted'
  grep -q 'invalid GitHub token file' "$T/producer.log" || fail 'invalid file token diagnostic'
  [[ ! -s $T/calls ]] || fail 'invalid file token reached transport'
  OMA_MIRROR_GITHUB_TOKEN="$invalid" snapshot && fail 'invalid environment token accepted'
  [[ ! -s $T/calls ]] || fail 'invalid environment token reached transport'
done
printf 'embedded\0token' > "$T/github read.token"
OMA_MIRROR_GITHUB_TOKEN_FILE="$T/github read.token" snapshot && fail 'NUL token file accepted'
# Missing, unreadable, non-file and empty paths need a clear error before any transport.
printf '%s\n' "$FIXTURE_TOKEN" > "$T/unreadable.token"
chmod 000 "$T/unreadable.token"
mkdir "$T/token-directory"
: > "$T/empty.token"
printf ' \t\r\n' > "$T/whitespace.token"
bad_token_files=("$T/missing.token" "$T/token-directory" "$T/empty.token" "$T/whitespace.token")
# Root may still read a mode-000 file; exercise actual unreadability when supported.
[[ -r $T/unreadable.token ]] || bad_token_files+=("$T/unreadable.token")
for token_file in "${bad_token_files[@]}"; do
  : > "$T/calls"
  OMA_MIRROR_GITHUB_TOKEN_FILE="$token_file" OMA_MIRROR_GITHUB_TOKEN= OMA_MIRROR_ANON=0 snapshot && fail 'unusable token file accepted without fallback'
  grep -qF "GitHub token file is missing, unreadable or empty: $token_file" "$T/producer.log" || fail 'missing token file diagnostic'
  grep -qF 'OMA_MIRROR_GITHUB_TOKEN' "$T/producer.log" || fail 'missing token fallback diagnostic'
  [[ ! -s $T/calls ]] || fail 'unusable token file contacted store/GitHub'
  ! compgen -G "$T/state/publish.*" > /dev/null || fail 'failed token load left temporary config'
  OMA_MIRROR_GITHUB_TOKEN_FILE="$token_file" snapshot || fail 'environment token fallback failed'
done
chmod 600 "$T/unreadable.token"
# Mandatory token, explicit anonymous opt-in, and no credentials in argv (stub checks every call).
: > "$T/calls"
OMA_MIRROR_GITHUB_TOKEN= snapshot && fail 'implicit anonymous fetch accepted'
[[ ! -s $T/calls ]] || fail 'missing token contacted store/GitHub'
OMA_MIRROR_GITHUB_TOKEN= OMA_MIRROR_ANON=1 EXPECT_GITHUB_TOKEN=0 snapshot || fail 'explicit anonymous override failed'
# Older/divergent GitHub tips must never replace the published chain.
git -C "$T/origin.git" update-ref refs/heads/main "$OLD"
snapshot && fail 'producer accepted older tip'
grep -q 'refusing an older or divergent' "$T/producer.log" || fail 'older tip guard not reached'
git -C "$T/unrelated" push -q --force "$T/origin.git" main
snapshot && fail 'producer accepted divergent tip'
git -C "$T/origin.git" update-ref refs/heads/main "$NEWEST"
snapshot || fail 'producer recovery after rollback'
# Real bundle creation + signed R2 GET/PUT/DELETE stubs. Token is loaded from a protected env file.
{
  printf 'OMA_MIRROR_R2_ACCOUNT_ID=%s\n' aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  printf 'OMA_MIRROR_R2_BUCKET=oma-mirror\nOMA_MIRROR_R2_ACCESS_KEY_ID=WRITEKEY\n'
  printf 'OMA_MIRROR_R2_SECRET_ACCESS_KEY=%q\n' "$FIXTURE_WRITE_SECRET"
  printf 'OMA_MIRROR_GITHUB_TOKEN=%q\n' "$FIXTURE_TOKEN"
} > "$T/r2.env"
chmod 600 "$T/r2.env"
r2_snapshot() {
  local rc=0
  CHECK_PRODUCER=1 EXPECT_GITHUB_TOKEN=1 OMA_MIRROR_BASE_REPO=${OMA_MIRROR_BASE_REPO:-$T/seed} OMA_MIRROR_STATE="$T/r2-state" OMA_MIRROR_STORE=r2 OMA_MIRROR_ENV_FILE="$T/r2.env" \
    bash -xv "$ROOT/tools/mirror_snapshot.sh" "$@" > "$T/r2.log" 2>&1 || rc=$?
  cat "$T/r2.log" >> "$T/producer-history.log"
  return "$rc"
}
# Seed R2's private state explicitly; manufacture the old producer's two-link shape for race tests.
r2_snapshot --seed || fail "R2 seed: $(cat "$T/r2.log")"
git -C "$T/seed" bundle create "$T/legacy-last.bundle" "$TIP..refs/heads/main"
python3 - "$T" "$TIP" "$NEWEST" <<'PYTEST'
import hashlib,json,pathlib,sys
p=pathlib.Path(sys.argv[1]); m=json.loads((p/'current-manifest').read_text())
# current-manifest has the first range, whose alternate packing was saved before pruning.
(p/'store'/m['chain'][0]['url']).write_bytes((p/'alternate.bundle').read_bytes())
body=(p/'legacy-last.bundle').read_bytes(); start,end=sys.argv[2:]
url=f'inc/{start[:12]}-{end[:12]}.bundle'
(p/'store'/url).write_bytes(body)
m['chain'].append(dict(url=url, sha256=hashlib.sha256(body).hexdigest(), size=len(body), **{'from':start,'to':end}))
(p/'store/manifest.json').write_text(json.dumps(m))
PYTEST
# Two independent base publishers: B finishes uploading, C publishes and pauses before
# pruning B->C, then B reloads C. B must refuse publication, even though B->C still exists.
# Also replace the live manifest after publication to exercise the deletion-time guard.
python3 - "$ROOT" "$T" "$TIP" "$NEWEST" <<'PYTEST' || fail 'two-base-publisher/live-pruning regression'
import hashlib, json, os, pathlib, signal, subprocess, sys, time
root, p = map(pathlib.Path, sys.argv[1:3]); b, c = sys.argv[3:]
original = (p / 'store/manifest.json').read_bytes()
chain = json.loads(original)
saved_links = {link['url']: (p / 'store' / link['url']).read_bytes() for link in chain['chain']}
processes = []; logs = []
env = dict(os.environ, CHECK_PRODUCER='1', EXPECT_GITHUB_TOKEN='1',
           OMA_MIRROR_STORE='r2', OMA_MIRROR_ENV_FILE=str(p / 'r2.env'))
def git(*args):
    return subprocess.run([os.environ['REAL_GIT'], *args], check=True, capture_output=True, text=True).stdout.strip()
def live_manifest(body):
    temporary = p / 'race-manifest.tmp'; temporary.write_bytes(body)
    temporary.replace(p / 'store/manifest.json')
def restore():
    live_manifest(original)
    for url, body in saved_links.items(): (p / 'store' / url).write_bytes(body)
def start(name, stage):
    repo = p / (name + '.git'); git('init', '-q', '--initial-branch=main', str(repo))
    log = (p / (name + '.log')).open('w'); logs.append(log)
    proc = subprocess.Popen(['bash', str(root / 'tools/mirror_snapshot.sh'), '--base'],
        env={**env, 'OMA_MIRROR_BASE_REPO': str(repo), 'OMA_MIRROR_STATE': str(p / (name + '-state')),
             'PAUSE_STAGE': stage, 'PUBLISH_GATE': str(p / name)}, stdout=log, stderr=subprocess.STDOUT,
        start_new_session=True)
    processes.append(proc)
    deadline = time.monotonic() + 30
    while not (p / (name + '.ready')).exists():
        assert proc.poll() is None, (name, (p / (name + '.log')).read_text())
        assert time.monotonic() < deadline, (name, 'pause not reached')
        time.sleep(0.02)
    return proc
def resume(name, proc):
    # Force expiry after the publication gate to exercise deletion-time guards.
    for record in (p / (name + '-state') / 'published-incrementals').glob('*.record'):
        record.write_text('v2 1 ' + record.read_text().split(' ', 2)[2])
    (p / (name + '.resume')).touch()
    return proc.wait(timeout=30)
def assert_live():
    manifest = json.loads((p / 'store/manifest.json').read_text())
    for link in [manifest['base'], *manifest['chain']]:
        body = (p / 'store' / link['url']).read_bytes()
        assert len(body) == link['size'] and hashlib.sha256(body).hexdigest() == link['sha256']
    return manifest
try:
    before_b = json.loads(original); before_b['chain'] = before_b['chain'][:-1]
    assert before_b['chain'][-1]['to'] == b and chain['chain'][-1]['to'] == c
    live_manifest(json.dumps(before_b).encode())
    git('-C', str(p / 'origin.git'), 'update-ref', 'refs/heads/main', b)
    older = start('publisher-b', 'base-uploaded')
    restore()
    git('-C', str(p / 'origin.git'), 'update-ref', 'refs/heads/main', c)
    newer = start('publisher-c', 'manifest-published')
    assert resume('publisher-b', older) != 0
    assert 'refusing an older or divergent base tip' in (p / 'publisher-b.log').read_text()
    assert assert_live()['base']['tip'] == c
    assert all((p / 'store' / url).exists() for url in saved_links), 'C did not pause before pruning'
    assert resume('publisher-c', newer) == 0
    assert assert_live()['base']['tip'] == c
    assert all(not (p / 'store' / url).exists() for url in saved_links)
    # Both base tips can advance monotonically while their bridge ranges overlap:
    # base B + B->D must retain C->D for a pending base C builder.
    restore(); live_manifest(json.dumps(before_b).encode())
    git('-C', str(p / 'origin.git'), 'update-ref', 'refs/heads/main', b)
    bridge_b = start('bridge-b', 'base-uploaded')
    restore(); git('-C', str(p / 'origin.git'), 'update-ref', 'refs/heads/main', c)
    bridge_c = start('bridge-c', 'base-uploaded')
    tree = git('-C', str(p / 'origin.git'), 'rev-parse', c + '^{tree}')
    d = git('-C', str(p / 'origin.git'), 'commit-tree', tree, '-p', c, '-m', 'concurrent bridge')
    git('-C', str(p / 'origin.git'), 'update-ref', 'refs/heads/main', d)
    bundle = p / 'bridge-c-d.bundle'
    git('-C', str(p / 'origin.git'), 'bundle', 'create', str(bundle), c + '..refs/heads/main')
    body = bundle.read_bytes(); url = f'inc/{c[:12]}-{d[:12]}.bundle'
    (p / 'store' / url).write_bytes(body)
    advanced = json.loads(original)
    advanced['chain'].append(dict(url=url, sha256=hashlib.sha256(body).hexdigest(), size=len(body), **{'from': c, 'to': d}))
    live_manifest(json.dumps(advanced).encode())
    assert resume('bridge-b', bridge_b) == 0
    assert assert_live()['base']['tip'] == b
    assert (p / 'store' / url).read_bytes() == body, 'pruned a future base bridge'
    assert resume('bridge-c', bridge_c) == 0
    manifest = assert_live()
    assert manifest['base']['tip'] == c and manifest['chain'][-1]['url'] == url
    assert (p / 'store' / url).read_bytes() == body
    git('-C', str(p / 'origin.git'), 'update-ref', 'refs/heads/main', c)
    for case in ('referenced', 'unavailable', 'invalid'):
        restore(); (p / 'calls').write_text('')
        name = 'pruner-' + case; pruner = start(name, 'manifest-published')
        if case == 'referenced': live_manifest(original)
        elif case == 'unavailable': (p / 'store/manifest.json').unlink()
        else: live_manifest(b'{}')
        assert resume(name, pruner) == 0
        assert not any(line.startswith('delete ') for line in (p / 'calls').read_text().splitlines())
        assert all((p / 'store' / url).read_bytes() == body for url, body in saved_links.items())
        if case == 'referenced': assert_live()
        else: assert 'deferred pruning' in (p / (name + '.log')).read_text()
    print('two-base publishers: older base rejected; overlapping bridges and live/unavailable/invalid manifests retain incrementals')
finally:
    for proc in processes:
        if proc.poll() is None: os.killpg(proc.pid, signal.SIGKILL)
        proc.wait(timeout=5)
    for log in logs: log.close()
    for path in [p / 'publisher-b.log', p / 'publisher-c.log', *p.glob('bridge-*.log'), *p.glob('pruner-*.log')]:
        if path.exists():
            with (p / 'producer-history.log').open('a') as history: history.write(path.read_text())
    restore(); git('-C', str(p / 'origin.git'), 'update-ref', 'refs/heads/main', c)
PYTEST
python3 - "$T/store/manifest.json" <<'PYTEST'
import json,pathlib,sys
p=pathlib.Path(sys.argv[1]); m=json.loads(p.read_text()); m['failures']=7; p.write_text(json.dumps(m))
PYTEST
cp "$T/store/manifest.json" "$T/before-base"
: > "$T/calls"
FAIL_BUNDLE_UPLOAD=1 r2_snapshot --base && fail 'failed base upload accepted'
! grep -q '^delete ' "$T/calls" || fail 'pruned before base upload'
python3 - "$T" <<'PYTEST' || fail 'failed base changed chain'
import json,pathlib,sys
p=pathlib.Path(sys.argv[1]); a=json.loads((p/'before-base').read_text()); b=json.loads((p/'store/manifest.json').read_text())
assert a == b
assert all((p/'store'/b['url']).exists() for b in a['chain'])
PYTEST
: > "$T/calls"
RACE_MANIFEST=1 r2_snapshot --base && fail 'competing manifest accepted'
! grep -q '^delete ' "$T/calls" || fail 'pruned after publication conflict'
[[ $(grep -c '^conflict manifest.json$' "$T/calls") == 3 && $(grep -c '^upload base/' "$T/calls") == 1 ]] || fail 'base conflict retry limit/reupload'
: > "$T/calls"
REDIRECT_UPLOAD=1 r2_snapshot --base && fail 'redirect treated as successful upload'
! grep -q '^delete ' "$T/calls" || fail 'pruned after redirect'
: > "$T/calls"
python3 - "$T" <<'PYAGE'
import pathlib, sys
for record in pathlib.Path(sys.argv[1]).glob('r2-*/published-incrementals/*.record'):
    record.write_text('v2 1 ' + record.read_text().split(' ', 2)[2])
PYAGE
MANIFEST_CONFLICTS=2 MANIFEST_CONFLICT_STATUS=409 r2_snapshot --base || fail "R2 base conflict recovery: $(cat "$T/r2.log")"
[[ $(grep -c '^conflict manifest.json$' "$T/calls") == 2 && $(grep -c '^upload base/' "$T/calls") == 1 ]] || fail 'base CAS retries did not reuse uploaded base'
python3 - "$T" "$NEWEST" <<'PYTEST' || fail 'prune-after-base/order'
import json,pathlib,sys
p=pathlib.Path(sys.argv[1]); old=json.loads((p/'before-base').read_text()); m=json.loads((p/'store/manifest.json').read_text())
assert m['base']['tip'] == sys.argv[2] and m['chain'] == []
assert all((p/'store'/b['url']).exists() for b in old['chain']), 'base replacement skipped grace'
assert (p/'store'/old['base']['url']).exists(), 'old base deleted'
for record in p.glob('r2-*/published-incrementals/*.record'):
    record.write_text('v2 1 ' + record.read_text().split(' ', 2)[2])
PYTEST
r2_snapshot --base || fail "R2 base expiry: $(cat "$T/r2.log")"
python3 - "$T" <<'PYTEST' || fail 'prune-after-base/expiry'
import json,pathlib,sys
p=pathlib.Path(sys.argv[1]); old=json.loads((p/'before-base').read_text())
assert all(not (p/'store'/b['url']).exists() for b in old['chain'])
calls=(p/'calls').read_text().splitlines(); publication=calls.index('upload manifest.json')
assert {'delete ' + link['url'] for link in old['chain']} <= {c for c in calls if c.startswith('delete ')}
assert all(i > publication for i,c in enumerate(calls) if c.startswith('delete '))
PYTEST
# Existing hz1 state adopts the new base without replacing its private repo or rebuilding a full bundle.
touch "$T/state/incremental.git/producer-marker"
snapshot || fail 'new base adoption'
[[ -f $T/state/incremental.git/producer-marker ]] || fail 'base adoption replaced private repo'
# The base job can span timer ticks: an advanced chain during base upload is bridged without repacking the base.
printf 'concurrent\n' >> "$T/seed/tools/tool.sh"
git -C "$T/seed" add -A; git -C "$T/seed" commit -qm concurrent
RACE_TIP=$(git -C "$T/seed" rev-parse main)
printf '%s\n' "$RACE_TIP" > "$T/concurrent-tip"
git -C "$T/seed" -c pack.compression=0 bundle create "$T/concurrent.bundle" "$NEWEST..refs/heads/main"
python3 - "$T" "$RACE_TIP" <<'PYTEST'
import hashlib,json,pathlib,sys
p=pathlib.Path(sys.argv[1]); m=json.loads((p/'store/manifest.json').read_text()); body=(p/'concurrent.bundle').read_bytes(); sha=hashlib.sha256(body).hexdigest()
previous = m['chain'][-1]['to'] if m['chain'] else m['base']['tip']
url = f'inc/{previous[:12]}-{sys.argv[2][:12]}.bundle'
m['chain'].append({'from':previous, 'to':sys.argv[2], 'url':url, 'sha256':sha, 'size':len(body)})
(p/'store'/url).write_bytes(body); (p/'concurrent-manifest').write_text(json.dumps(m))
PYTEST
# Transfer the commit into the local origin without advancing main yet.
git -C "$T/seed" push -q "$T/origin.git" main:refs/heads/concurrent
cp "$T/store/manifest.json" "$T/before-overlap"
cp "$T/r2-state/last-tip" "$T/before-overlap-tip"
ADVANCE_DURING_BASE=1 RACE_MANIFEST=1 r2_snapshot --base && fail 'base overlap manifest conflict accepted'
cmp -s "$T/concurrent-manifest" "$T/store/manifest.json" || fail 'base conflict changed live manifest'
cmp -s "$T/concurrent.bundle" "$T/store/inc/${NEWEST:0:12}-${RACE_TIP:0:12}.bundle" || fail 'base conflict poisoned published incremental'
cp "$T/before-overlap" "$T/store/manifest.json"
cp "$T/before-overlap-tip" "$T/r2-state/last-tip"
git -C "$T/origin.git" update-ref refs/heads/main "$NEWEST"
rm "$T/advanced"
ADVANCE_DURING_BASE=1 OBJECT_CONFLICT_STATUS=409 r2_snapshot --base || fail "base/timer overlap: $(cat "$T/r2.log")"
python3 - "$T" "$NEWEST" "$RACE_TIP" <<'PYTEST' || fail 'base overlap bridge'
import hashlib,json,pathlib,sys
p=pathlib.Path(sys.argv[1]); m=json.loads((p/'store/manifest.json').read_text())
assert m['base']['tip'] == sys.argv[2] and m['chain'][-1]['to'] == sys.argv[3]
assert len(m['chain']) == 1 and m['chain'][0]['from'] == sys.argv[2]
b=(p/'concurrent.bundle').read_bytes(); link=m['chain'][0]
assert (p/'store'/link['url']).read_bytes() == b
assert link['sha256'] == hashlib.sha256(b).hexdigest() and link['size'] == len(b)
assert f"bytes={m['base']['size'] + link['size']} " in (p/'r2.log').read_text()
assert 'conflict ' + link['url'] in (p/'calls').read_text()
PYTEST
# --base may update refs/heads/main in its dedicated clone; restore the fixture writer's worktree too.
git -C "$T/seed" reset -q --hard "$RACE_TIP"
# A lost manifest reply cannot cause rollback and must not prune the old chain.
printf 'fourth\n' >> "$T/seed/tools/tool.sh"
git -C "$T/seed" add -A; git -C "$T/seed" commit -qm fourth; git -C "$T/seed" push -q "$T/origin.git" main
LATEST=$(git -C "$T/seed" rev-parse main)
r2_snapshot || fail "R2 incremental: $(cat "$T/r2.log")"
: > "$T/calls"
LOST_MANIFEST_REPLY=1 r2_snapshot --base && fail 'lost upload response accepted'
! grep -q '^delete ' "$T/calls" || fail 'ambiguous base pruned incrementals'
[[ $(grep -c '^upload manifest.json$' "$T/calls") == 1 ]] || fail 'ambiguous manifest PUT retried'
git -C "$T/origin.git" update-ref refs/heads/main "$NEWEST"
r2_snapshot && fail 'lost-response watermark allowed rollback'
python3 - "$T/store/manifest.json" "$LATEST" <<'PYTEST' || fail 'ambiguous-response rollback'
import json,sys
m = json.load(open(sys.argv[1]))
assert (m['chain'][-1]['to'] if m['chain'] else m['base']['tip']) == sys.argv[2]
PYTEST
git -C "$T/origin.git" update-ref refs/heads/main "$LATEST"
r2_snapshot || fail 'R2 recovery failed'
# The Actions base starts empty and its first full fetch uses the producer retry loop.
python3 - "$ROOT" "$T" <<'PYTEST' || fail 'base workflow initialization'
import os, pathlib, subprocess, sys
root, p = map(pathlib.Path, sys.argv[1:])
workflow = (root / '.github/workflows/mirror-base.yml').read_text()
block = workflow.split('name: Initialize the job-local repository', 1)[1].split('      - name:', 1)[0]
script = '\n'.join(line[10:] for line in block.split('run: |', 1)[1].splitlines() if line.startswith('          '))
subprocess.run(['bash', '-e', '-o', 'pipefail', '-c', script.replace('/mnt/oma', str(p / 'actions'))],
    env={**os.environ, 'WS': str(p / 'actions/ws')}, check=True)
PYTEST
: > "$T/calls"; rm -f "$T/fetch-count"
OMA_MIRROR_BASE_REPO="$T/actions/ws" FETCH_FAILURES=1 r2_snapshot --base || fail "empty base fetch recovery: $(cat "$T/r2.log")"
[[ $(grep -c '^fetch ' "$T/calls") == 2 && $(grep -c '^sleep ' "$T/calls") == 1 ]] || fail 'empty base fetch did not retry'
! grep -qE '^clone |--refetch' "$T/calls" || fail 'empty base cloned or hydrated twice'
# A manually supplied blobless clone remains supported and hydrates before full packing.
git clone -q --single-branch --branch main --no-tags --filter=blob:none --no-checkout "file://$T/origin.git" "$T/base-cache"
OMA_MIRROR_BASE_REPO="$T/base-cache" r2_snapshot --base || fail "cached base hydration: $(cat "$T/r2.log")"
grep -q -- '--refetch --no-filter' "$T/calls" || fail 'cached base was not hydrated in bulk'
# Byte threshold is independent of chain length; incompressible bytes keep this a real bundle test.
python3 - "$T/seed/proofs/large" <<'PYTEST'
import os,pathlib,sys
pathlib.Path(sys.argv[1]).write_bytes(os.urandom(1100000))
PYTEST
git -C "$T/seed" add -A; git -C "$T/seed" commit -qm large; git -C "$T/seed" push -q "$T/origin.git" main
OMA_MIRROR_MAX_MB=1 r2_snapshot || fail "byte threshold run: $(cat "$T/r2.log")"
grep -q 'next base due' "$T/r2.log" || fail 'chain byte threshold not logged'
chmod 644 "$T/r2.env"; : > "$T/calls"
r2_snapshot && fail 'world-readable env accepted'
[[ ! -s $T/calls ]] || fail 'insecure env used credentials'
chmod 600 "$T/r2.env"
# Hold an old-manifest reader in its base GET while a real tick replaces the cumulative.
# Simulate quiet main for >6 h before the reader, including legacy record migration.
python3 - "$ROOT" "$T" <<'PYTEST' || fail 'grace period / one manifest re-read'
import copy, hashlib, itertools, json, os, pathlib, shutil, signal, subprocess, sys, time
root, p = map(pathlib.Path, sys.argv[1:])
old = json.loads((p/'before-partial').read_text())
old_link = old['chain'][0]
def git(*args):
    return subprocess.run([os.environ['REAL_GIT'], *args], check=True, capture_output=True, text=True).stdout.strip()
for store_kind, replacement_mode in itertools.product(('path', 'r2'), ('--incremental', '--base')):
    fx = p / ('grace-' + store_kind + replacement_mode); fx.mkdir(); store = fx/'store'
    (store/'base').mkdir(parents=True); (store/'inc').mkdir()
    (store/'manifest.json').write_text(json.dumps(old))
    shutil.copyfile(p/'store'/old['base']['url'], store/old['base']['url'])
    shutil.copyfile(p/'alternate.bundle', store/old_link['url'])
    assert hashlib.sha256((store/old_link['url']).read_bytes()).hexdigest() == old_link['sha256']
    git('clone', '-q', '--bare', str(p/'origin.git'), str(fx/'origin.git'))
    git('init', '-q', '--bare', str(fx/'base.git'))
    git('-C', str(fx/'origin.git'), 'update-ref', 'refs/heads/main', old_link['to'])
    producer_env = dict(os.environ, FX=str(fx), CHECK_PRODUCER='1', EXPECT_GITHUB_TOKEN='1',
        OMA_MIRROR_STORE=store_kind, OMA_MIRROR_PATH=str(store), OMA_MIRROR_STATE=str(fx/'state'),
        OMA_MIRROR_BASE_REPO=str(fx/'base.git'),
        OMA_MIRROR_ENV_FILE=str(p/'r2.env'), OMA_MIRROR_GITHUB_TOKEN=os.environ['FIXTURE_TOKEN'])
    def snapshot(mode='--incremental', **extra):
        result = subprocess.run(['bash', str(root/'tools/mirror_snapshot.sh'), mode],
            env={**producer_env, **extra}, capture_output=True, text=True)
        return result
    result = snapshot('--seed'); assert result.returncode == 0, result.stderr
    records = fx/'state/published-incrementals'
    def record_for(link): return records/(link['url'].removeprefix('inc/') + '.record')
    def expire(record, age=21601):
        record.write_text('v2 ' + str(int(time.time()) - age) + ' ' + record.read_text().split(' ', 2)[2])
    old_record = record_for(old_link)
    # An amend6 record from a cumulative first published seven hours ago.
    old_record.write_text(str(int(time.time()) - 25200) + ' ' + old_record.read_text().split(' ', 2)[2])
    result = snapshot(); assert result.returncode == 0, result.stderr
    assert (store/old_link['url']).exists(), 'quiet tick deleted current cumulative'
    (fx/'calls').write_text('')
    consumer_env = dict(os.environ, FX=str(fx), CHECK_PRODUCER='0', WS=str(fx/'ws'),
        GITHUB_WORKSPACE=str(fx/'workspace'), GITHUB_OUTPUT=str(fx/'output'))
    (fx/'workspace').mkdir(); (fx/'output').write_text('')
    with (fx/'reader.log').open('w') as log:
        reader = subprocess.Popen(['bash', str(root/'tools/ws_mirror_fetch.sh'), 'mirror'],
            env={**consumer_env, 'PAUSE_STAGE':'base-download', 'PUBLISH_GATE':str(fx/'reader')},
            stdout=log, stderr=subprocess.STDOUT, start_new_session=True)
        try:
            deadline = time.monotonic() + 30
            while not (fx/'reader.ready').exists():
                assert reader.poll() is None, (fx/'reader.log').read_text()
                assert time.monotonic() < deadline, 'reader did not reach base GET'
                time.sleep(0.02)
            tip = json.loads((p/'chain-manifest').read_text())['chain'][0]['to']
            git('-C', str(fx/'origin.git'), 'update-ref', 'refs/heads/main', tip)
            supersession_start = int(time.time())
            if store_kind == 'r2':
                result = snapshot(replacement_mode, LOST_MANIFEST_REPLY='1')
                assert result.returncode != 0, 'lost manifest reply accepted'
                assert old_record.read_text().startswith('v2 active '), 'ambiguous PUT started grace'
                assert (store/old_link['url']).exists(), 'ambiguous PUT deleted old cumulative'
            result = snapshot(replacement_mode); assert result.returncode == 0, result.stderr
            current = json.loads((store/'manifest.json').read_text())
            assert (current['chain'][-1]['to'] if current['chain'] else current['base']['tip']) == tip
            assert current['chain'] != old['chain']
            assert int(old_record.read_text().split()[1]) >= supersession_start
            assert (store/old_link['url']).exists(), 'tick pruned the paused reader cumulative'
            assert (store/old['base']['url']).exists(), 'tick pruned the paused reader base'
            (fx/'reader.resume').touch()
            assert reader.wait(timeout=30) == 0, (fx/'reader.log').read_text()
            assert 'ok=1' in (fx/'output').read_text()
            calls = (fx/'calls').read_text().splitlines()
            assert calls.count('download ' + old_link['url']) == 1
            assert calls.count('download ' + old['base']['url']) == 1
            assert git('-C', str(fx/'ws'), 'rev-parse', 'main') == tip
        finally:
            if reader.poll() is None: os.killpg(reader.pid, signal.SIGKILL)
            reader.wait(timeout=5)
    # Another unreferenced recent cumulative remains, while an expired current link is protected.
    next_tip = git('-C', str(fx/'origin.git'), 'commit-tree', tip+'^{tree}', '-p', tip, '-m', 'next tick')
    git('-C', str(fx/'origin.git'), 'update-ref', 'refs/heads/main', next_tip)
    result = snapshot(); assert result.returncode == 0, result.stderr
    latest = json.loads((store/'manifest.json').read_text())
    observed = old_record.read_text()
    result = snapshot(); assert result.returncode == 0, result.stderr
    assert old_record.read_text() == observed, 'refresh reset supersession time'
    for link in (old_link, latest['chain'][0]):
        expire(record_for(link))
    result = snapshot(OMA_MIRROR_KEEP_PREVIOUS_SECONDS='43200')
    assert result.returncode == 0 and (store/old_link['url']).exists(), result.stderr
    result = snapshot(FAIL_FETCH='1')
    assert result.returncode != 0 and (store/old_link['url']).exists(), 'failed tick pruned'
    result = snapshot(); assert result.returncode == 0, result.stderr
    assert not (store/old_link['url']).exists() and not old_record.exists(), 'expired link not cleaned up'
    if current['chain']:
        assert (store/current['chain'][0]['url']).exists(), 'recent unreferenced link deleted'
    assert (store/latest['chain'][0]['url']).exists(), 'expired current link deleted'
    assert (store/old['base']['url']).exists(), 'base deleted'
    if store_kind == 'path' and replacement_mode == '--incremental':
        # 404 rereads exactly once, reuses the base, validates the replacement and fails closed.
        retry_file = fx/'retry-manifest'
        def consume(replacement, **extra):
            for directory in ('ws', 'workspace'): shutil.rmtree(fx/directory, ignore_errors=True)
            (fx/'workspace').mkdir(); (fx/'output').write_text(''); (fx/'calls').write_text('')
            (store/'manifest.json').write_text(json.dumps(old))
            retry_file.write_text(json.dumps(replacement))
            result = subprocess.run(['bash', str(root/'tools/ws_mirror_fetch.sh'), 'mirror'],
                env={**consumer_env, 'MISSING_LINK':old_link['url'], 'RETRY_MANIFEST':str(retry_file), **extra},
                capture_output=True, text=True)
            calls = (fx/'calls').read_text().splitlines()
            assert calls.count('download manifest.json') == 2, (calls, result.stderr)
            assert calls.count('download ' + old['base']['url']) == 1, 'base was downloaded again'
            return result, calls
        result, calls = consume(latest)
        assert result.returncode == 0 and 'ok=1' in (fx/'output').read_text(), result.stderr
        assert sum(c.startswith('fetch ') for c in calls) == 1
        result, calls = consume(latest, MISSING_ALL_LINKS='1')
        assert result.returncode != 0 and not (fx/'output').read_text()
        assert sum(c.startswith('download inc/') for c in calls) == 2
        assert not any(c.startswith(('ls-remote ', 'fetch ', 'sleep ')) for c in calls)
        for failure in ('checksum', 'continuity', 'write-once'):
            invalid = copy.deepcopy(latest)
            if failure == 'checksum': invalid['chain'][0]['sha256'] = '0'*64
            elif failure == 'continuity': invalid['chain'][0]['from'] = old_link['to']
            else:
                invalid = copy.deepcopy(old); invalid['chain'][0]['sha256'] = '0'*64
            result, calls = consume(invalid)
            assert result.returncode != 0 and not (fx/'output').read_text(), failure
            assert not any(c.startswith(('ls-remote ', 'fetch ')) for c in calls), failure
    assert not (fx/'violations').exists(), (fx/'violations').read_text() if (fx/'violations').exists() else ''
print('grace: already-old paused reader survives incremental/base replacement and lost replies; path/R2 expiry preserves current/recent/base; 404 refresh succeeds once, twice fails; replacement validation enforced')
PYTEST

# A hundred ticks must stay bounded, retire old cumulatives, and remain consumable.
# Separate fixtures keep these histories/watermarks out of the earlier rollback tests.
python3 - "$ROOT" "$T" <<'PYTEST' || fail '100 cumulatives / long-chain consumer'
import hashlib, json, os, pathlib, shutil, subprocess, sys
root, p = map(pathlib.Path, sys.argv[1:]); fx = p / 'stress'; fx.mkdir()
store = fx / 'store'; store.mkdir(); (store/'base').mkdir(); (store/'inc').mkdir()
original = json.loads((p/'old-manifest').read_text()); base = original['base']['tip']
(store/'manifest.json').write_text(json.dumps(original))
shutil.copyfile(p/'store'/original['base']['url'], store/original['base']['url'])
env = dict(os.environ, FX=str(fx), CHECK_PRODUCER='1', EXPECT_GITHUB_TOKEN='1',
           OMA_MIRROR_GITHUB_TOKEN=os.environ['FIXTURE_TOKEN'], OMA_MIRROR_STORE='path',
           OMA_MIRROR_PATH=str(store), OMA_MIRROR_STATE=str(fx/'state'))
def git(*args):
    return subprocess.run([os.environ['REAL_GIT'], *args], check=True, capture_output=True, text=True).stdout.strip()
git('clone', '-q', '--bare', str(p/'origin.git'), str(fx/'origin.git'))
git('-C', str(fx/'origin.git'), 'update-ref', 'refs/heads/main', base)
def snapshot(mode='--incremental'):
    proc = subprocess.run(['bash', str(root/'tools/mirror_snapshot.sh'), mode], env=env, capture_output=True, text=True)
    assert proc.returncode == 0, proc.stdout + proc.stderr
snapshot('--seed')
previous = base; legacy = json.loads(json.dumps(original)); old_url = None
for index in range(1, 101):
    tip = git('-C', str(fx/'origin.git'), 'commit-tree', base+'^{tree}', '-p', previous, '-m', f'tick {index}')
    git('-C', str(fx/'origin.git'), 'update-ref', 'refs/heads/main', tip)
    for record in (fx/'state/published-incrementals').glob('*.record'):
        version, timestamp, fields = record.read_text().split(' ', 2)
        if timestamp != 'active':
            record.write_text(f'{version} {int(timestamp) - 900} {fields}')
    snapshot()
    m = json.loads((store/'manifest.json').read_text()); assert len(m['chain']) == 1
    link = m['chain'][0]; assert link['from'] == base and link['to'] == tip and m['base'] == original['base']
    assert (store/link['url']).exists()
    if old_url: assert (store/old_url).exists(), 'previous tick lost within grace'
    retained = len(list((store/'inc').iterdir()))
    assert min(index, 25) <= retained <= min(index, 26), (index, retained)
    old_url = link['url']
    # The consumer must skip all legacy links once over the cap; they deliberately are not stored.
    if index <= 60:
        legacy['chain'].append(dict(url=f'inc/{previous[:12]}-{tip[:12]}.bundle', sha256='1'*64, size=1, **{'from':previous, 'to':tip}))
    previous = tip
final = (store/'manifest.json').read_bytes()
consumer_env = dict(env, CHECK_PRODUCER='0', WS=str(fx/'ws'), GITHUB_WORKSPACE=str(fx/'workspace'),
                    GITHUB_OUTPUT=str(fx/'output'))
for label, manifest, negotiation, count in [('one link', final, tip, 1), ('60 links', json.dumps(legacy).encode(), base, 0)]:
    shutil.rmtree(fx/'ws', ignore_errors=True); shutil.rmtree(fx/'workspace', ignore_errors=True); (fx/'workspace').mkdir()
    (store/'manifest.json').write_bytes(manifest); (fx/'output').write_text(''); (fx/'calls').write_text('')
    proc = subprocess.run(['bash', str(root/'tools/ws_mirror_fetch.sh'), 'mirror'], env=consumer_env, capture_output=True, text=True)
    assert proc.returncode == 0 and 'ok=1' in (fx/'output').read_text(), (label, proc.stdout, proc.stderr)
    calls = (fx/'calls').read_text().splitlines()
    assert sum(c.startswith('bundle-fetch ') for c in calls) == count
    assert sum(c.startswith('fetch ') for c in calls) == 1 and sum(c.startswith('ls-remote ') for c in calls) == 0
    assert any('--negotiation-tip='+negotiation in c for c in calls)
    assert sum(c.startswith('download ') for c in calls) == count + 2
    assert git('-C', str(fx/'ws'), 'rev-parse', 'main') == tip
# An unchanged main must also compact a legacy chain, reusing the already published cumulative.
legacy['chain'].append(dict(url=f'inc/{legacy["chain"][-1]["to"][:12]}-{tip[:12]}.bundle', sha256='2'*64,
                            size=1, **{'from':legacy['chain'][-1]['to'], 'to':tip}))
(store/'manifest.json').write_text(json.dumps(legacy)); snapshot()
assert json.loads((store/'manifest.json').read_text())['chain'] == json.loads(final)['chain']
assert not (fx/'violations').exists(), (fx/'violations').read_text() if (fx/'violations').exists() else ''
print('100 incremental publications: one link each, six-hour supersession retention bounded to 25–26 cumulatives; consumers: 1 link and 60 links + one GitHub delta')
PYTEST

# Real multi-part bytes with a low trigger: 64 MiB + final short part. All transport stays in the stub.
python3 - "$ROOT" "$T" <<'PYTEST' || fail 'multipart upload regression'
import hashlib, json, os, pathlib, shutil, subprocess, sys
root, p = map(pathlib.Path, sys.argv[1:]); fx = p/'multipart-tests'; fx.mkdir(); (fx/'store').mkdir()
def git(*args):
    return subprocess.run([os.environ['REAL_GIT'], *args], check=True, capture_output=True, text=True).stdout.strip()
git('init', '-q', '-b', 'main', str(fx/'writer'))
with (fx/'writer/random').open('wb') as f:
    for _ in range(65): f.write(os.urandom(1024**2))
git('-C', str(fx/'writer'), 'add', '.'); git('-C', str(fx/'writer'), 'commit', '-qm', 'multipart fixture')
git('clone', '-q', '--bare', str(fx/'writer'), str(fx/'origin.git'))
env = dict(os.environ, FX=str(fx), CHECK_PRODUCER='1', EXPECT_GITHUB_TOKEN='1',
           OMA_MIRROR_STORE='r2', OMA_MIRROR_ENV_FILE=str(p/'r2.env'),
           OMA_MIRROR_BASE_REPO=str(fx/'writer'), OMA_MIRROR_STATE=str(fx/'state'), OMA_MIRROR_MULTIPART_MB='1')
def run(**extra):
    (fx/'calls').write_text('')
    proc = subprocess.run(['bash', str(root/'tools/mirror_snapshot.sh'), '--base'], env={**env, **extra}, capture_output=True, text=True)
    calls = (fx/'calls').read_text().splitlines()
    assert not list((fx/'state').glob('publish.*'))
    return proc, calls
for injection in ({'INIT_ERROR_WITH_ID':'1'}, {'FAIL_PART':'2'}, {'COMPLETE_ERROR':'1'}, {'CORRUPT_MULTIPART':'1'}, {'BAD_HEAD_SIZE':'1'}):
    shutil.rmtree(fx/'store'); (fx/'store').mkdir()
    proc, calls = run(**injection)
    assert proc.returncode != 0, injection
    assert sum(c.startswith('abort ') for c in calls) == 1, (injection, calls, proc.stderr)
    assert not (fx/'store/manifest.json').exists() and 'upload manifest.json' not in calls
    if 'FAIL_PART' in injection:
        assert sum(c.startswith('part 2 ') for c in calls) == 3
        assert [c for c in calls if c.startswith('sleep ')] == ['sleep 5', 'sleep 10']
    assert not list((fx/'multipart').iterdir()), 'multipart session leaked'
shutil.rmtree(fx/'store'); (fx/'store').mkdir()
proc, calls = run(FAIL_PART_ONCE='1')
assert proc.returncode == 0, proc.stdout + proc.stderr
assert sum(c.startswith('part 1 ') for c in calls) == 2 and sum(c.startswith('part 2 ') for c in calls) == 1
assert 'sleep 5' in calls and not any(c.startswith('abort ') for c in calls)
m = json.loads((fx/'store/manifest.json').read_text()); obj = fx/'store'/m['base']['url']
assert obj.stat().st_size > 64 * 1024**2 and hashlib.sha256(obj.read_bytes()).hexdigest() == m['base']['sha256']
complete = next(i for i,c in enumerate(calls) if c.startswith('complete ')); published = calls.index('upload manifest.json')
assert any(c.startswith('head base/') for c in calls[complete+1:published])
assert any(c.startswith('download base/') for c in calls[complete+1:published])
# Existing identical content is verified and reused without starting another upload.
proc, calls = run()
assert proc.returncode == 0, proc.stdout + proc.stderr
assert not any(c.startswith(('initiate ', 'part ', 'complete ')) for c in calls)
assert any(c.startswith('download base/') for c in calls)
before = (fx/'store/manifest.json').read_bytes()
with obj.open('r+b') as f: f.write(b'!')
proc, calls = run()
assert proc.returncode != 0 and 'upload manifest.json' not in calls
assert (fx/'store/manifest.json').read_bytes() == before
assert not (fx/'violations').exists(), (fx/'violations').read_text() if (fx/'violations').exists() else ''
print('multipart: 64 MiB parts, retries, completion XML error, size/checksum verification, existing-object reuse, aborts and no failed publication')
PYTEST

# Restore shared fixture for the fallback integration; old bases remain available.
git -C "$T/origin.git" update-ref refs/heads/main "$TIP"
python3 - "$ROOT" "$T" <<'PYTEST' || fail 'systemd/workflow/temporary cleanup'
import pathlib,sys
root,t=map(pathlib.Path,sys.argv[1:]); service=(root/'deploy/oma-mirror.service').read_text(); timer=(root/'deploy/oma-mirror.timer').read_text()
for line in ('Nice=19','IOSchedulingClass=idle','CPUQuota=50%','MemoryMax=2G','TimeoutStartSec=895','TimeoutStopSec=3','Environment=OMA_MIRROR_KEEP_PREVIOUS_SECONDS=21600'):
    assert line in service, line
assert 'mirror_snapshot.sh --incremental' in service and '--base' not in service
assert 'OnCalendar=*:0/15' in timer
workflow=(root/'.github/workflows/mirror-base.yml').read_text()
for text in ('workflow_dispatch:', 'schedule:', 'git init -q --initial-branch=main "$WS"', 'bash tools/mirror_snapshot.sh --base', 'contents: read', 'persist-credentials: false'):
    assert text in workflow, text
for key in ('ACCOUNT_ID','BUCKET','ACCESS_KEY_ID','SECRET_ACCESS_KEY'):
    assert 'OMA_MIRROR_R2_' + key + ': ${{ secrets.OMA_MIRROR_R2_' + key + ' }}' in workflow
assert 'OMA_MIRROR_GITHUB_TOKEN: ${{ github.token }}' in workflow
assert 'OMA_MIRROR_STATE: /mnt/oma/mirror-base-state' in workflow
assert all(text not in workflow for text in ('actions/cache', 'ws_cache_fetch.sh', 'git clone', 'mirror-gitconfig'))
assert not list((t/'store').glob('.upload.*'))
assert not list((t/'mnt/oma').glob('oma-mirror.*'))
for state in ('state','r2-state','base-state'):
    assert not list((t/state).glob('publish.*'))
PYTEST

# Execute the workflow's actual bootstrap run blocks and if expressions, with cache/checkout actions simulated.
python3 -I - "$ROOT" "$T" <<'PY' || fail 'workflow fallback integration'
import json, os, pathlib, re, shutil, subprocess, sys
root, t = map(pathlib.Path, sys.argv[1:])
s = (root / '.github/workflows/batch-pr.yml').read_text().split('  batch:\n', 1)[1].split('  setup_retry:\n', 1)[0]
steps = {}
for index, block in enumerate(re.split(r'^      - ', s, flags=re.M)[1:]):
    match = re.search(r'^        id: (\S+)', block, re.M)
    id = match[1] if match else f'unnamed_{index}'
    condition = re.search(r'^        if: (.*)', block, re.M)
    run = re.search(r'^        run: (.*)(?:\n|$)', block, re.M)
    script = ''
    if run:
        script = run[1]
        if script == '|':
            script = '\n'.join(line[10:] for line in block[run.end():].splitlines() if line.startswith('          ') or not line)
    steps[id] = (condition[1].removeprefix('${{ ').removesuffix(' }}') if condition else 'True', script, block)
order = list(steps)
assert "(env.OMA_MIRROR_URL == '' || steps.co3.outcome != 'failure')" in steps['ws_art'][0], 'take needs a successful checkout'
clone_id = next(k for k in order if steps[k][2].startswith('name: Main with history,'))
assert order.index('co1') < order.index('ws_art') < order.index('ws_left') < order.index('ws_cache') < order.index('ws_reuse') < order.index('mirror') < order.index('mirror_cache') < order.index('mirror_cache_use') < order.index(clone_id)
assert steps['co1'][0] == 'True', 'checkout must supply main_clone.sh before artifact take'
assert "continue-on-error: ${{ env.OMA_MIRROR_URL != '' }}" in steps['co3'][2]
assert order[order.index('co3') + 1:order.index('co3') + 5] == ['co_mirror', 'co_cache', 'co_cache_use', 'co_ready']
assert order.index('co_ready') < order.index('stagger') < order.index('fc') < order.index('ws_art')
for id in ('co_mirror', 'co_cache', 'co_cache_use', 'co_ready'):
    assert "env.OMA_MIRROR_URL != '' && steps.co3.outcome == 'failure'" in steps[id][0]
for id in ('mirror', 'mirror_cache', 'mirror_cache_use'):
    assert "env.OMA_MIRROR_URL != ''" in steps[id][0], id
    assert "steps.ws_reuse.outputs.ok != '1'" in steps[id][0], id
    assert "steps.stagger.outputs.past != '1'" in steps[id][0], id
    assert "steps.co3.outcome != 'failure'" in steps[id][0], id
for id in order:
    for expression in re.findall(r'\$\{\{(.*?)\}\}', steps[id][2], re.S):
        for dependency in re.findall(r'steps\.([\w-]+)\.', expression):
            assert order.index(dependency) < order.index(id), (id, dependency)
assert "env.OMA_MIRROR_URL == ''" in steps['ws_cache'][0]
assert "steps.mirror_cache_use.outputs.stale != '1'" in steps['ws_room'][0]
assert "steps.stagger.outputs.past != '1'" in steps['ws_room'][0]
assert 'timeout-minutes: 25' in steps['mirror_cache_use'][2]
for key in ('OMA_MIRROR_R2_READ_KEY_ID', 'OMA_MIRROR_R2_READ_SECRET'):
    assert key + ': ${{ secrets.' + key + ' }}' in steps['mirror'][2]

reused = re.search(r'^          REUSED: \$\{\{ (.*) \}\}', s, re.M)[1]

def evaluate(expr, values):
    expr = expr.removeprefix('${{ ').removesuffix(' }}')
    expr = re.sub(r'(?:env|steps|vars|inputs|matrix|github|secrets)\.[a-zA-Z0-9_.-]+', lambda m: repr(values.get(m[0], '')), expr).replace('&&', ' and ').replace('||', ' or ')
    expr = re.sub(r'!(?!=)', ' not ', expr)
    return eval(expr.strip(), {'__builtins__': {}}, {'true': True, 'false': False,
                'format': lambda f, *args: f.format(*args), 'startsWith': lambda a, b: a.startswith(b)})

def enabled(expr, values, failed, cancelled):
    # Actions adds success() unless the expression itself contains a status function. Outcomes before
    # continue-on-error differ from conclusions: only a failure conclusion poisons later implicit guards.
    explicit = re.search(r'\b(success|failure|cancelled|always)\(\)', expr)
    for status, value in (('success', not failed and not cancelled), ('failure', failed), ('cancelled', cancelled), ('always', True)):
        expr = expr.replace(status + '()', str(value))
    return (bool(explicit) or not failed and not cancelled) and bool(evaluate(expr, values))

def scenario(name, mirror=True, good=True, cache=True, stale=False, damaged=False, sparse_fail=False, missing_chain=False, mirror_rc=0, mirror_ok=False, mirror_partial=False, artifact='missing', past=False, checkout_failures=0, cancel_after_checkout=False, prior_failure=False, rejected=''):
    for path in (t / 'mnt/oma/ws', t / 'workspace'):
        shutil.rmtree(path, ignore_errors=True)
    (t / 'workspace').mkdir()
    (t / 'calls').write_text('')
    manifest = json.loads((t / 'old-manifest').read_text())
    if not good: manifest['created_at'] = '2000-01-01T00:00:00Z'
    if missing_chain: manifest = json.loads((t / 'chain-manifest').read_text())
    (t / 'store/manifest.json').write_text(json.dumps(manifest))
    values = {'env.OMA_MIRROR_URL': 'https://mirror.invalid' if mirror else '',
              'vars.MAIN_CLONE_ARTIFACT': '0' if artifact == 'disabled' else '',
              'steps.nolocal.outputs.nolocal': '0', 'matrix.shard': 0,
              'github.repository': 'o/r', 'github.ref': 'refs/heads/main'}
    visited = []; logs = []; setup = []
    failed, cancelled = prior_failure, False
    sources = ('mirror_boot', 'co1', 'co2', 'co3', 'co_mirror', 'co_cache', 'co_cache_use', 'co_ready', 'ws_art', 'ws_left', 'mirror', 'mirror_cache', 'mirror_cache_use', 'ws_cache', 'ws_reuse')
    def finish(id, ok):
        nonlocal failed, cancelled
        values[f'steps.{id}.outcome'] = 'success' if ok else 'failure'
        policy = re.search(r'^        continue-on-error: (.*)', steps[id][2], re.M)
        tolerated = bool(policy and evaluate(policy[1], values))
        values[f'steps.{id}.conclusion'] = 'success' if ok or tolerated else 'failure'
        failed = failed or not ok and not tolerated
        if id == 'co3' and cancel_after_checkout: cancelled = True
    def has_checkout():
        return (t / 'workspace/checkout-sentinel').is_file() or (t / 'workspace/tools/tool.sh').is_file()
    env = dict(os.environ, OMA_MIRROR_URL=values['env.OMA_MIRROR_URL'], NOLOCAL='1', FAIL_FETCH='1' if stale else '0', FAIL_SPARSE='1' if sparse_fail else '0', MISSING_ALL_LINKS='1' if missing_chain else '0')
    for id in order[order.index('mirror_boot'):order.index('mirror_cache_use') + 1]:
        values[f'steps.{id}.outcome'] = 'skipped'
        values[f'steps.{id}.conclusion'] = 'skipped'
        cond, script, block = steps[id]
        if not enabled(cond, values, failed, cancelled): continue
        if id not in sources:
            # Simulate setup/actions without network, but evaluate every intervening condition and refuse
            # checkout-dependent setup without files. The retry waits intentionally need no checkout.
            if order.index(id) > order.index('co_ready'):
                assert has_checkout(), (name, id, 'setup ran without a checkout')
                setup.append(id)
            if id == 'stagger': values['steps.stagger.outputs.past'] = '1' if past else ''
            if id == 'ws_day': values['steps.ws_day.outputs.day'] = env['TODAY']
            if id == 'pinned_cache': values['steps.pinned_cache.outputs.cache-hit'] = 'true'
            finish(id, True)
            continue
        visited.append(id)
        if id in ('co_cache', 'mirror_cache', 'ws_cache'):
            if cache:
                (t / 'mnt/oma/ws').mkdir(parents=True, exist_ok=True)
                shutil.copytree(t / 'cache/.git', t / 'mnt/oma/ws/.git')
                if damaged: (t / 'mnt/oma/ws/.git/index').write_text('bad index')
                values[f'steps.{id}.outputs.cache-matched-key'] = env['RESTORED']
                values[f'steps.{id}.outputs.cache-hit'] = 'true'
            finish(id, True)
            continue
        if id in ('co1', 'co2', 'co3'):
            # A failed sparse/blob checkout can leave .git and partial files. Recovery must replace them.
            (t / 'workspace/.git').mkdir(exist_ok=True)
            ok = int(id[-1]) > checkout_failures
            if ok: (t / 'workspace/checkout-sentinel').write_text('trusted checkout')
            else: (t / 'workspace/.git/partial').write_text('incomplete checkout')
            finish(id, ok)
            continue  # actions/checkout supplies the artifact script before either clone source
        if id == 'ws_art':
            assert has_checkout() and checkout_failures < 3, 'take ran without a successful checkout action'
            # The real take is exercised by test_main_clone.sh; simulate its outcomes and partial leftovers here.
            if artifact == 'ok':
                shutil.copytree(t / 'cache', t / 'mnt/oma/ws')
                values['steps.ws_art.outputs.ok'] = '1'
                values['steps.ws_art.outputs.restored'] = env['RESTORED']
                if rejected:
                    (t / 'mnt/oma/ws/rejected-remnant').write_text('partial files')
                    if rejected == 'damaged': (t / 'mnt/oma/ws/.git/index').write_text('bad index')
                    else: values['steps.ws_art.outputs.restored'] = 'oma-ws-v1-20000101'
            else:
                (t / 'mnt/oma/ws/.git').mkdir(parents=True)
                (t / 'mnt/oma/ws/.git/partial').write_text('interrupted take')
            finish(id, artifact not in ('failed', 'timeout'))
            continue
        if id in ('co_mirror', 'mirror') and mirror_rc:
            # Model a failed/killed step, including one that already emitted its success output.
            prefix = script.split('bash "$RUNNER_TEMP/oma-bootstrap/ws_mirror_fetch.sh" mirror')[0]
            if mirror_partial:
                assert id == 'co_mirror'
                # The workspace move can install .git before all sparse checkout files arrive.
                prefix += '''mkdir -p "$GITHUB_WORKSPACE/.git" "$GITHUB_WORKSPACE/tools"
echo incomplete > "$GITHUB_WORKSPACE/.git/mirror-partial"
echo incomplete > "$GITHUB_WORKSPACE/tools/mirror-partial"
'''
            script = prefix + ('echo ok=1 >> "$GITHUB_OUTPUT"\n' if mirror_ok else '') + f'exit {mirror_rc}'
        script = script.replace('/mnt/oma', str(t / 'mnt/oma'))
        if id in ('ws_left', 'mirror'): script = script.replace('bash .github/main_clone.sh', f'bash "{root}/.github/main_clone.sh"')
        if id == 'ws_reuse': script = script.replace('bash tools/ws_cache_fetch.sh', f'bash "{root}/tools/ws_cache_fetch.sh"')
        step_env = dict(env)
        def expand(match):
            value = evaluate(match[1], values)
            return str(value).lower() if isinstance(value, bool) else str(value)
        for key, value in re.findall(r'^          ([A-Z_]+): (.*)', block.split('        run:')[0], re.M):
            value = re.sub(r'\$\{\{ (.*?) \}\}', expand, value)
            step_env[key] = value.strip('"')
        if id == 'mirror_boot': step_env['NOLOCAL'] = '1'  # fixture filesystem, no sudo
        output = t / 'integration-output'; output.write_text('')
        rc = subprocess.run(['bash', '-e', '-o', 'pipefail', '-c', script], env={**step_env, 'GITHUB_OUTPUT': str(output)}, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        logs.append((id, rc.returncode, rc.stdout))
        finish(id, rc.returncode == 0)
        if id == 'mirror_boot': assert rc.returncode == 0, rc.stdout
        if id == 'ws_left': assert rc.returncode == 0 and not (t / 'mnt/oma/ws').exists(), rc.stdout
        for line in output.read_text().splitlines():
            key, value = line.split('=', 1); values[f'steps.{id}.outputs.{key}'] = value
    want = (['mirror_boot'] if mirror else []) + ['co1'] + (['co2'] if checkout_failures >= 1 else []) + (['co3'] if checkout_failures >= 2 else [])
    exhausted = checkout_failures == 3
    if exhausted and mirror and not cancelled:
        want += ['co_mirror']
        if not good or stale or mirror_rc or sparse_fail:
            want += ['co_cache'] + (['co_cache_use'] if cache else [])
        want += ['co_ready']
    if not past and not exhausted:
        if artifact != 'disabled': want += ['ws_art'] + ([] if artifact == 'ok' else ['ws_left'])
        if artifact == 'ok': want += ['ws_reuse']
        if mirror and (artifact != 'ok' or rejected):
            want += ['mirror']
            if not good or stale or mirror_rc:
                want += ['mirror_cache'] + (['mirror_cache_use'] if cache else [])
        elif not mirror and artifact != 'ok': want += ['ws_cache'] + (['ws_reuse'] if cache else [])
    if prior_failure: want = []
    assert visited == want, (name, visited, want, logs)
    expected_reused = '1' if ((values.get('steps.co_mirror.outcome') == 'success' and values.get('steps.co_mirror.outputs.ok') == '1') or values.get('steps.co_cache_use.outputs.ws_ok') == '1' or (values.get('steps.mirror.outcome') == 'success' and values.get('steps.mirror.outputs.ok') == '1') or values.get('steps.mirror_cache_use.outputs.ws_ok') == '1' or values.get('steps.ws_reuse.outputs.ok') == '1') else ''
    assert evaluate(reused, values) == expected_reused, (name, values, logs)
    if not exhausted and not prior_failure:
        assert (t / 'workspace/checkout-sentinel').read_text() == 'trusted checkout'
        assert sorted(p.name for p in (t / 'workspace').iterdir()) == ['.git', 'checkout-sentinel'], 'fallback replaced checkout'
    if exhausted and mirror and not cancelled and not prior_failure:
        recovered = good and not stale and not mirror_rc and not sparse_fail or cache and not stale and not damaged and not sparse_fail
        assert failed == (not recovered), (name, values, logs)
        assert values['steps.co3.outcome'] == 'failure' and values['steps.co3.conclusion'] == 'success'
        assert 'ws_art' not in visited and 'ws_left' not in visited and 'mirror' not in visited and 'mirror_cache' not in visited
        assert not (t / 'workspace/.git/partial').exists(), 'failed checkout fooled the existing-checkout guard'
        if recovered:
            assert (t / 'workspace/tools/tool.sh').read_text() == 'new tool\n', logs
            assert (t / 'workspace/.github/a').is_file() and (t / 'workspace/data').is_dir()
            if mirror_partial:
                assert not (t / 'workspace/.git/mirror-partial').exists()
                assert not (t / 'workspace/tools/mirror-partial').exists()
            assert 'stagger' in setup and ('fc' in setup) == (not past)
            assert expected_reused == '1'
        else:
            assert not setup and values['steps.co_ready.outcome'] == 'failure'
        if values.get('steps.co_cache.outputs.cache-hit') == 'true':
            assert not enabled(steps['ws_room'][0], values, failed, cancelled), 'same-day recovery cache saved again'
    if exhausted and not mirror and not prior_failure:
        assert failed and values['steps.co3.conclusion'] == 'failure' and not setup, (name, values)
    if cancelled or prior_failure: assert not setup
    if failed or cancelled:
        assert not enabled(steps[clone_id][0], values, failed, cancelled)
        assert not enabled(steps['work'][0], values, failed, cancelled)
    if (artifact == 'ok' and not rejected or past) and not exhausted:
        assert not any(c.startswith('download ') for c in (t / 'calls').read_text().splitlines()), 'mirror used despite artifact/past lane'
    mirror_id, cache_id, use_id = ('co_mirror', 'co_cache', 'co_cache_use') if exhausted else ('mirror', 'mirror_cache', 'mirror_cache_use')
    if mirror_rc and not prior_failure and not cancelled:
        assert values[f'steps.{mirror_id}.outcome'] == 'failure', logs
        assert values.get(f'steps.{mirror_id}.outputs.ok', '') == ('1' if mirror_ok else ''), logs
        assert cache_id in visited, visited
        if not cache or damaged:
            assert not expected_reused, (visited, values)
    if sparse_fail:
        assert values[f'steps.{use_id}.outputs.ws_ok'] == '1', logs
    if stale:
        assert values[f'steps.{use_id}.outputs.stale'] == '1'
        assert values[f'steps.{use_id}.outputs.ws_ok'] == '1'
        assert f'steps.{use_id}.outputs.ok' not in values
        assert (t/'mnt/oma/ws/.git').is_dir(), 'stale WS discarded'
        assert not any(c.startswith('clone ') for c in (t/'calls').read_text().splitlines())
    if missing_chain:
        calls = (t/'calls').read_text().splitlines()
        assert calls.count('download manifest.json') == 2, calls
        assert sum(c.startswith('download inc/') for c in calls) == 2, calls
        assert not any(c.startswith(('fetch ', 'ls-remote ', 'sleep ')) for c in calls), calls
        assert not expected_reused, (visited, values)
    if rejected:
        # Run the actual validator and final clone block: late rejection must try the mirror first,
        # including its day-cache fallback, while OFF keeps exactly the original visited steps.
        assert values['steps.ws_art.outputs.ok'] == '1' and 'steps.ws_reuse.outputs.ok' not in values
        assert any(id == 'ws_reuse' and f'ws-cache={rejected}' in log for id, _, log in logs), logs
        if mirror:
            assert visited.index('ws_reuse') < visited.index('mirror')
            assert not (t / 'mnt/oma/ws/rejected-remnant').exists(), 'rejected WS not cleaned'
            assert bool(expected_reused) == (good or cache and not damaged), (name, values, logs)
        else:
            assert visited == ['co1', 'ws_art', 'ws_reuse'], visited
            assert not expected_reused
        clone = steps[clone_id][1].replace('${{ github.repository }}', 'o/r')
        result = subprocess.run(['bash', '-e', '-o', 'pipefail', '-c', clone], cwd=root,
            env={**env, 'REUSED': evaluate(reused, values), 'SHARD': '0', 'STEP': '60'},
            capture_output=True, text=True)
        assert result.returncode == 0, (name, result.stdout, result.stderr)
        calls = (t / 'calls').read_text().splitlines()
        assert ('github-clone' in calls) == (not expected_reused), (name, calls)
        if not expected_reused:
            if mirror: assert calls.index('download manifest.json') < calls.index('github-clone'), calls
            else: assert not any(c.startswith('download ') for c in calls), calls
            visited.append('github-clone')
    print('workflow:', name, '->', ', '.join(visited))
scenario('mirror success')
scenario('artifact first with mirror configured', artifact='ok')
for rejected in ('damaged', 'unusable'):
    scenario(f'artifact rejected late ({rejected}), mirror success', artifact='ok', rejected=rejected)
    scenario(f'artifact rejected late ({rejected}), mirror fails, day cache hit', artifact='ok', rejected=rejected, good=False)
    scenario(f'artifact rejected late ({rejected}), mirror fails, cache miss, GitHub', artifact='ok', rejected=rejected, good=False, cache=False)
    scenario(f'OFF artifact rejected late ({rejected}), GitHub', artifact='ok', rejected=rejected, mirror=False)
scenario('artifact failed, mirror success', artifact='failed')
scenario('artifact timed out, mirror success', artifact='timeout')
scenario('artifact disabled, mirror success', artifact='disabled')
scenario('past lane skips all clone sources', past=True)
scenario('mirror failed before output, GitHub', cache=False, mirror_rc=1)
scenario('mirror failed after ok=1, GitHub', cache=False, mirror_rc=1, mirror_ok=True)
scenario('mirror timed out after ok=1, GitHub', cache=False, mirror_rc=124, mirror_ok=True)
scenario('mirror terminated after ok=1, GitHub', cache=False, mirror_rc=143, mirror_ok=True)
scenario('mirror failed after ok=1, cache hit', mirror_rc=1, mirror_ok=True)
scenario('mirror failed after ok=1, damaged cache, GitHub', damaged=True, mirror_rc=1, mirror_ok=True)
scenario('mirror stale, cache hit', good=False)
scenario('mirror stale, cache miss, GitHub', good=False, cache=False)
scenario('chain 404 twice, cache miss, GitHub', good=False, cache=False, missing_chain=True)
scenario('cache fetch unavailable, keep stale', good=False, stale=True)
scenario('damaged cache, GitHub', good=False, damaged=True)
scenario('existing checkout needs no cache blob hydration', good=False, sparse_fail=True)
scenario('unset rollback', mirror=False)
scenario('unset with artifact', mirror=False, artifact='ok')
scenario('unset cache miss, GitHub', mirror=False, cache=False)
scenario('ON second checkout succeeds, artifact first', checkout_failures=1, artifact='ok')
scenario('ON third checkout succeeds, artifact first', checkout_failures=2, artifact='ok')
scenario('ON all checkouts fail, mirror supplies checkout and WS', checkout_failures=3)
scenario('ON all checkouts fail, artifact disabled, mirror supplies checkout', checkout_failures=3, artifact='disabled')
scenario('ON all checkouts fail, mirror fails, cache supplies checkout and WS', checkout_failures=3, good=False)
scenario('ON all checkouts fail, mirror and cache miss, fail before setup', checkout_failures=3, good=False, cache=False)
scenario('ON all checkouts fail, cache damaged, fail before setup', checkout_failures=3, good=False, damaged=True)
scenario('ON all checkouts fail, stale cache has WS but no checkout', checkout_failures=3, good=False, stale=True)
scenario('ON all checkouts fail, cache sparse checkout fails', checkout_failures=3, good=False, sparse_fail=True)
scenario('ON all checkouts fail, mirror times out after ok, cache recovers', checkout_failures=3, mirror_rc=124, mirror_ok=True)
scenario('ON all checkouts fail, mirror times out mid-install, cache replaces partial checkout', checkout_failures=3, mirror_rc=124, mirror_partial=True)
scenario('ON all checkouts fail, cancelled job does not recover', checkout_failures=3, cancel_after_checkout=True)
scenario('ON prior failure does not start checkout or recovery', prior_failure=True)
scenario('OFF second checkout succeeds', mirror=False, checkout_failures=1, artifact='ok')
scenario('OFF third checkout succeeds', mirror=False, checkout_failures=2, artifact='ok')
scenario('OFF all checkouts fail, third attempt fails the job', mirror=False, checkout_failures=3)
scenario('OFF all checkouts fail with artifact disabled', mirror=False, checkout_failures=3, artifact='disabled')
# Embedded code is exactly the locally tested tools, so no stale/mutable downloaded bootstrap is involved.
for name in ('ws_mirror_fetch.sh', 'ws_cache_fetch.sh', 'mirror_manifest.py'):
    assert (t / 'runtime/oma-bootstrap' / name).read_bytes() == (root / 'tools' / name).read_bytes()
PY
python3 "$ROOT/tools/mirror_workflow.py" --check || fail 'generated bootstrap stale'
[[ ! -s $T/violations ]] || fail "credential/transport violations: $(cat "$T/violations")"
while IFS= read -r credential_file; do
  [[ ! -e $credential_file ]] || fail 'credential file survived exit'
done < "$T/credential-files"
for log in "$T/producer-history.log" "$T/log" "$T/calls" "$T/producer-timeouts"; do
  for secret in "$FIXTURE_WRITE_SECRET" "$FIXTURE_READ_SECRET" "$FIXTURE_TOKEN" "$FIXTURE_BASIC"; do
    [[ $(<"$log") != *"$secret"* ]] || fail 'credential leaked in output'
  done
done
if (( FAILS )); then echo "test_mirror: $FAILS failure(s)"; exit 1; fi
echo 'test_mirror: all passed'
